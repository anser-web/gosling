// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// WebAssembly interpreter bytecode execution engine.
// Implements zero-allocation stack machine evaluation conforming strictly to W3C WebAssembly 1.0/2.0.
namespace gosling;

import std;
import core from "..";
import wasm.types;
import wasm.leb128;
import wasm.opcodes;
import wasm.memory;
import wasm.table;
import wasm.stack;
import wasm.module;
import wasm.wasi;

// Forward scanner to locate matching `end` or `else` for control flow skips
fn skip_to_matching_end_or_else(code: const u8[:], cursor: i64&, stop_at_else: bool) -> bool, bool {
    var depth: i64 = 0;
    while cursor < code.len {
        let op = code[cursor];
        cursor += 1;

        if op == OP_BLOCK || op == OP_LOOP || op == OP_IF {
            depth += 1;
            // Skip blocktype
            if cursor < code.len {
                let bt = code[cursor];
                if bt == 0x40 || (bt >= 0x7B && bt <= 0x7F) {
                    cursor += 1;
                } else {
                    let _, _ = decode_i32_leb(code, cursor);
                }
            }
        } else if op == OP_ELSE {
            if depth == 0 && stop_at_else {
                return true, true; // stopped at matching else
            }
        } else if op == OP_END {
            if depth == 0 {
                return true, false; // stopped at matching end
            }
            depth -= 1;
        } else {
            // Skip immediate arguments of instruction
            skip_op_immediates(code, cursor, op);
        }
    }
    return false, false;
}

fn skip_op_immediates(code: const u8[:], cursor: i64&, op: u8) {
    if op == OP_BR || op == OP_BR_IF {
        let _, _ = decode_u32_leb(code, cursor);
    } else if op == OP_BR_TABLE {
        let count, ok_c = decode_u32_leb(code, cursor);
        if ok_c {
            for _ in count {
                let _, _ = decode_u32_leb(code, cursor);
            }
            let _, _ = decode_u32_leb(code, cursor); // default target
        }
    } else if op == OP_CALL {
        let _, _ = decode_u32_leb(code, cursor);
    } else if op == OP_CALL_INDIRECT {
        let _, _ = decode_u32_leb(code, cursor); // type_idx
        let _, _ = decode_u32_leb(code, cursor); // table_idx
    } else if op >= OP_LOCAL_GET && op <= OP_GLOBAL_SET {
        let _, _ = decode_u32_leb(code, cursor);
    } else if op >= OP_I32_LOAD && op <= OP_I64_STORE32 {
        let _, _ = decode_u32_leb(code, cursor); // align
        let _, _ = decode_u32_leb(code, cursor); // offset
    } else if op == OP_MEMORY_SIZE || op == OP_MEMORY_GROW {
        cursor += 1; // 0x00 reserved memory index
    } else if op == OP_I32_CONST {
        let _, _ = decode_i32_leb(code, cursor);
    } else if op == OP_I64_CONST {
        let _, _ = decode_i64_leb(code, cursor);
    } else if op == OP_F32_CONST {
        cursor += 4;
    } else if op == OP_F64_CONST {
        cursor += 8;
    } else if op == OP_PREFIX_FC {
        let sub_op, ok_so = decode_u32_leb(code, cursor);
        if ok_so {
            if sub_op == OP_FC_MEMORY_INIT {
                let _, _ = decode_u32_leb(code, cursor);
                cursor += 1;
            } else if sub_op == OP_FC_DATA_DROP {
                let _, _ = decode_u32_leb(code, cursor);
            } else if sub_op == OP_FC_MEMORY_COPY {
                cursor += 2;
            } else if sub_op == OP_FC_MEMORY_FILL {
                cursor += 1;
            } else if sub_op == OP_FC_TABLE_INIT {
                let _, _ = decode_u32_leb(code, cursor);
                let _, _ = decode_u32_leb(code, cursor);
            } else if sub_op == OP_FC_ELEM_DROP {
                let _, _ = decode_u32_leb(code, cursor);
            } else if sub_op == OP_FC_TABLE_COPY {
                let _, _ = decode_u32_leb(code, cursor);
                let _, _ = decode_u32_leb(code, cursor);
            } else if sub_op >= OP_FC_TABLE_GROW && sub_op <= OP_FC_TABLE_FILL {
                let _, _ = decode_u32_leb(code, cursor);
            }
        }
    } else if op == OP_PREFIX_FD {
        let sub_op, ok_so = decode_u32_leb(code, cursor);
        if ok_so {
            if sub_op == OP_SIMD_V128_LOAD || sub_op == OP_SIMD_V128_STORE {
                let _, _ = decode_u32_leb(code, cursor);
                let _, _ = decode_u32_leb(code, cursor);
            } else if sub_op == OP_SIMD_V128_CONST {
                cursor += 16;
            }
        }
    }
}

// Global execution state representing an instantiated WebAssembly virtual machine
struct VM {
    mod: Module = Module { .. },
    mem: Memory = Memory { .. },
    tbl: Table = Table { .. },
    globals: Val[32] = [Val { .. }; 32],
    globals_count: i64 = 0,
    vs: ValueStack = ValueStack { .. },
    cs: ControlStack = ControlStack { .. },
    call_stack: CallStack = CallStack { .. },
    locals: LocalStorage = LocalStorage { .. },
    wasi_ctx: WasiContext = WasiContext { .. },
}

fn new_vm(mod: Module) -> VM {
    var vm = VM {
        mod: mod,
        mem: if mod.memories.len > 0 {
            new_memory(mod.memories[0].limits.min, mod.memories[0].limits.max, mod.memories[0].limits.has_max)
        } else {
            new_memory(0, 0, false)
        },
        tbl: if mod.tables.len > 0 {
            new_table(mod.tables[0].elem_type, mod.tables[0].limits.min, mod.tables[0].limits.max, mod.tables[0].limits.has_max)
        } else {
            new_table(ValType.FuncRef, 0, 0, false)
        },
        globals: [Val { .. }; 32],
        globals_count: mod.globals.len,
        vs: new_value_stack(),
        cs: new_control_stack(),
        call_stack: new_call_stack(),
        locals: new_local_storage(),
        wasi_ctx: new_wasi_context(true),
    };
    for i in mod.globals.len {
        vm.globals[i] = mod.globals[i].init_val;
    }
    // Initialize active data segments into linear memory (W3C WebAssembly Core Spec Section 4.5.3)
    for i in mod.data_segments.len {
        let seg = mod.data_segments[i];
        if !seg.is_passive && !seg.is_dropped && seg.bytes.len > 0 {
            gosling_mem_init(vm.mem.bytes[..], seg.offset, seg.bytes, seg.bytes.len);
        }
    }
    return vm;
}

// Executes an imported function call (e.g. WASI syscalls)
fn dispatch_import_call(vm: VM&, imp_idx: u32) -> TrapCode {
    guard imp_idx < vm.mod.import_funcs.len else {
        return TrapCode.InvalidFunctionIndex;
    }
    let imp = vm.mod.import_funcs[imp_idx];

    if imp.module_name[..] == "wasi_snapshot_preview1" {
        if imp.field_name[..] == "fd_write" {
            let nwritten_ptr, t1 = pop(vm.vs); guard t1 == TrapCode.None else { return t1; }
            let iovs_len, t2 = pop(vm.vs); guard t2 == TrapCode.None else { return t2; }
            let iovs_ptr, t3 = pop(vm.vs); guard t3 == TrapCode.None else { return t3; }
            let fd, t4 = pop(vm.vs); guard t4 == TrapCode.None else { return t4; }

            let ret_code = wasi_fd_write(vm.wasi_ctx, vm.mem, as_i32(fd), as_i32(iovs_ptr), as_i32(iovs_len), as_i32(nwritten_ptr));
            let t_push = push(vm.vs, val_i32(ret_code));
            return t_push;
        } else if imp.field_name[..] == "proc_exit" {
            let exit_code, t = pop(vm.vs); guard t == TrapCode.None else { return t; }
            wasi_proc_exit(vm.wasi_ctx, as_i32(exit_code));
            return TrapCode.WasiExit;
        } else if imp.field_name[..] == "clock_time_get" {
            let time_ptr, t1 = pop(vm.vs); guard t1 == TrapCode.None else { return t1; }
            let precision, t2 = pop(vm.vs); guard t2 == TrapCode.None else { return t2; }
            let clock_id, t3 = pop(vm.vs); guard t3 == TrapCode.None else { return t3; }
            let ret_code = wasi_clock_time_get(vm.mem, as_i32(clock_id), as_i64(precision), as_i32(time_ptr));
            return push(vm.vs, val_i32(ret_code));
        } else if imp.field_name[..] == "random_get" {
            let buf_len, t1 = pop(vm.vs); guard t1 == TrapCode.None else { return t1; }
            let buf_ptr, t2 = pop(vm.vs); guard t2 == TrapCode.None else { return t2; }
            let ret_code = wasi_random_get(vm.mem, as_i32(buf_ptr), as_i32(buf_len));
            return push(vm.vs, val_i32(ret_code));
        } else if imp.field_name[..] == "environ_sizes_get" {
            let buf_size_ptr, t1 = pop(vm.vs); guard t1 == TrapCode.None else { return t1; }
            let count_ptr, t2 = pop(vm.vs); guard t2 == TrapCode.None else { return t2; }
            let ret_code = wasi_environ_sizes_get(vm.mem, as_i32(count_ptr), as_i32(buf_size_ptr));
            return push(vm.vs, val_i32(ret_code));
        } else if imp.field_name[..] == "args_sizes_get" {
            let buf_size_ptr, t1 = pop(vm.vs); guard t1 == TrapCode.None else { return t1; }
            let argc_ptr, t2 = pop(vm.vs); guard t2 == TrapCode.None else { return t2; }
            let ret_code = wasi_args_sizes_get(vm.mem, as_i32(argc_ptr), as_i32(buf_size_ptr));
            return push(vm.vs, val_i32(ret_code));
        } else if imp.field_name[..] == "fd_fdstat_get" {
            let stat_ptr, t1 = pop(vm.vs); guard t1 == TrapCode.None else { return t1; }
            let fd, t2 = pop(vm.vs); guard t2 == TrapCode.None else { return t2; }
            let ret = wasi_fd_fdstat_get(vm.mem, as_i32(fd), as_i32(stat_ptr));
            return push(vm.vs, val_i32(ret));
        } else if imp.field_name[..] == "fd_read" {
            let nread_ptr, t1 = pop(vm.vs); guard t1 == TrapCode.None else { return t1; }
            let iovs_len, t2 = pop(vm.vs); guard t2 == TrapCode.None else { return t2; }
            let iovs_ptr, t3 = pop(vm.vs); guard t3 == TrapCode.None else { return t3; }
            let fd, t4 = pop(vm.vs); guard t4 == TrapCode.None else { return t4; }
            let ret = wasi_fd_read(vm.wasi_ctx, vm.mem, as_i32(fd), as_i32(iovs_ptr), as_i32(iovs_len), as_i32(nread_ptr));
            return push(vm.vs, val_i32(ret));
        } else if imp.field_name[..] == "fd_close" {
            let fd, t1 = pop(vm.vs); guard t1 == TrapCode.None else { return t1; }
            let ret = wasi_fd_close(as_i32(fd));
            return push(vm.vs, val_i32(ret));
        } else if imp.field_name[..] == "fd_seek" {
            let newoffset_ptr, t1 = pop(vm.vs); guard t1 == TrapCode.None else { return t1; }
            let whence, t2 = pop(vm.vs); guard t2 == TrapCode.None else { return t2; }
            let offset, t3 = pop(vm.vs); guard t3 == TrapCode.None else { return t3; }
            let fd, t4 = pop(vm.vs); guard t4 == TrapCode.None else { return t4; }
            let ret = wasi_fd_seek(vm.mem, as_i32(fd), as_i64(offset), as_i32(whence), as_i32(newoffset_ptr));
            return push(vm.vs, val_i32(ret));
        } else if imp.field_name[..] == "poll_oneoff" {
            let nevents_ptr, t1 = pop(vm.vs); guard t1 == TrapCode.None else { return t1; }
            let nsubscriptions, t2 = pop(vm.vs); guard t2 == TrapCode.None else { return t2; }
            let out_ptr, t3 = pop(vm.vs); guard t3 == TrapCode.None else { return t3; }
            let in_ptr, t4 = pop(vm.vs); guard t4 == TrapCode.None else { return t4; }
            let ret = wasi_poll_oneoff(vm.mem, as_i32(in_ptr), as_i32(out_ptr), as_i32(nsubscriptions), as_i32(nevents_ptr));
            return push(vm.vs, val_i32(ret));
        } else if imp.field_name[..] == "environ_get" {
            let environ_buf, t1 = pop(vm.vs); guard t1 == TrapCode.None else { return t1; }
            let environ_ptrs, t2 = pop(vm.vs); guard t2 == TrapCode.None else { return t2; }
            let ret = wasi_environ_get(vm.mem, as_i32(environ_ptrs), as_i32(environ_buf));
            return push(vm.vs, val_i32(ret));
        } else if imp.field_name[..] == "args_get" {
            let argv_buf, t1 = pop(vm.vs); guard t1 == TrapCode.None else { return t1; }
            let argv_ptrs, t2 = pop(vm.vs); guard t2 == TrapCode.None else { return t2; }
            let ret = wasi_args_get(vm.mem, as_i32(argv_ptrs), as_i32(argv_buf));
            return push(vm.vs, val_i32(ret));
        } else if imp.field_name[..] == "sock_recv" {
            let ro_flags_ptr, t1 = pop(vm.vs); guard t1 == TrapCode.None else { return t1; }
            let ro_datalen_ptr, t2 = pop(vm.vs); guard t2 == TrapCode.None else { return t2; }
            let ri_flags, t3 = pop(vm.vs); guard t3 == TrapCode.None else { return t3; }
            let ri_data_len, t4 = pop(vm.vs); guard t4 == TrapCode.None else { return t4; }
            let ri_data_ptr, t5 = pop(vm.vs); guard t5 == TrapCode.None else { return t5; }
            let fd, t6 = pop(vm.vs); guard t6 == TrapCode.None else { return t6; }
            let ret = wasi_sock_recv(vm.wasi_ctx, vm.mem, as_i32(fd), as_i32(ri_data_ptr), as_i32(ri_data_len), as_i32(ri_flags), as_i32(ro_datalen_ptr), as_i32(ro_flags_ptr));
            return push(vm.vs, val_i32(ret));
        } else if imp.field_name[..] == "sock_send" {
            let so_datalen_ptr, t1 = pop(vm.vs); guard t1 == TrapCode.None else { return t1; }
            let si_flags, t2 = pop(vm.vs); guard t2 == TrapCode.None else { return t2; }
            let si_data_len, t3 = pop(vm.vs); guard t3 == TrapCode.None else { return t3; }
            let si_data_ptr, t4 = pop(vm.vs); guard t4 == TrapCode.None else { return t4; }
            let fd, t5 = pop(vm.vs); guard t5 == TrapCode.None else { return t5; }
            let ret = wasi_sock_send(vm.wasi_ctx, vm.mem, as_i32(fd), as_i32(si_data_ptr), as_i32(si_data_len), as_i32(si_flags), as_i32(so_datalen_ptr));
            return push(vm.vs, val_i32(ret));
        } else if imp.field_name[..] == "sock_shutdown" {
            let how, t1 = pop(vm.vs); guard t1 == TrapCode.None else { return t1; }
            let fd, t2 = pop(vm.vs); guard t2 == TrapCode.None else { return t2; }
            let ret = wasi_sock_shutdown(as_i32(fd), as_i32(how));
            return push(vm.vs, val_i32(ret));
        }
    } else if imp.module_name[..] == "env" {
        if imp.field_name[..] == "wing_tcp_listen" {
            let port, t1 = pop(vm.vs); guard t1 == TrapCode.None else { return t1; }
            let fd = host_tcp_listen(vm.wasi_ctx, as_i32(port));
            return push(vm.vs, val_i64(fd));
        } else if imp.field_name[..] == "wing_tcp_connect" {
            let port, t1 = pop(vm.vs); guard t1 == TrapCode.None else { return t1; }
            let fd = host_tcp_connect(vm.wasi_ctx, as_i32(port));
            return push(vm.vs, val_i64(fd));
        } else if imp.field_name[..] == "wing_tcp_accept" {
            let lis_fd, t1 = pop(vm.vs); guard t1 == TrapCode.None else { return t1; }
            let fd = host_tcp_accept(vm.wasi_ctx, as_i64(lis_fd));
            return push(vm.vs, val_i64(fd));
        } else if imp.field_name[..] == "wing_tcp_send" {
            let len, t1 = pop(vm.vs); guard t1 == TrapCode.None else { return t1; }
            let ptr, t2 = pop(vm.vs); guard t2 == TrapCode.None else { return t2; }
            let sock_fd, t3 = pop(vm.vs); guard t3 == TrapCode.None else { return t3; }
            let sent = host_tcp_send(vm.wasi_ctx, vm.mem, as_i64(sock_fd), as_i32(ptr), as_i32(len));
            return push(vm.vs, val_i32(sent));
        } else if imp.field_name[..] == "wing_tcp_recv" {
            let len, t1 = pop(vm.vs); guard t1 == TrapCode.None else { return t1; }
            let ptr, t2 = pop(vm.vs); guard t2 == TrapCode.None else { return t2; }
            let sock_fd, t3 = pop(vm.vs); guard t3 == TrapCode.None else { return t3; }
            let rcvd = host_tcp_recv(vm.wasi_ctx, vm.mem, as_i64(sock_fd), as_i32(ptr), as_i32(len));
            return push(vm.vs, val_i32(rcvd));
        } else if imp.field_name[..] == "wing_tcp_close" {
            let sock_fd, t1 = pop(vm.vs); guard t1 == TrapCode.None else { return t1; }
            host_tcp_close(vm.wasi_ctx, as_i64(sock_fd));
            return TrapCode.None;
        }
    }

    return TrapCode.HostTrap;
}

// Unwinds value and control stacks for branching
fn perform_branch(vm: VM&, label_depth: u32, ip: i64&, code: const u8[:]) -> TrapCode {
    let target_frame, err = peek(vm.cs, label_depth);
    guard err == TrapCode.None else { return err; }

    var result_vals: Val[8] = [Val { .. }; 8];
    let count = target_frame.arity;
    var r = (count as! i64) - 1;
    while r >= 0 {
        let v, t = pop(vm.vs); guard t == TrapCode.None else { return t; }
        result_vals[r] = v;
        r -= 1;
    }

    // Reset value stack to target block height
    reset(vm.vs, target_frame.value_stack_height);
    for i in count {
        let t = push(vm.vs, result_vals[i]); guard t == TrapCode.None else { return t; }
    }

    if target_frame.is_loop {
        // Jump back to start of loop
        ip = target_frame.start_ip;
        // Pop intermediate control frames above the loop
        for _ in label_depth {
            let _, _ = pop(vm.cs);
        }
    } else {
        // Jump forward to end of target block
        var scan_ip = ip;
        // Pop all control frames up to and including the target
        for _ in (label_depth + 1) {
            let found, _ = skip_to_matching_end_or_else(code, scan_ip, false);
            guard found else { return TrapCode.InvalidCodeBody; }
            let _, _ = pop(vm.cs);
        }
        ip = scan_ip;
    }
    return TrapCode.None;
}

// Allocates and pushes a new CallFrame along with its parameters and initial body block
fn push_call_frame(vm: VM&, raw_func_idx: u32) -> TrapCode {
    guard raw_func_idx >= vm.mod.import_func_count else {
        return TrapCode.InvalidFunctionIndex;
    }
    let internal_idx = (raw_func_idx - vm.mod.import_func_count) as! i64;
    guard internal_idx >= 0 && internal_idx < vm.mod.funcs.len else {
        return TrapCode.InvalidFunctionIndex;
    }

    let fn_body = vm.mod.funcs[internal_idx];
    guard fn_body.type_idx < vm.mod.types.len else {
        return TrapCode.InvalidTypeIndex;
    }
    let fn_type = vm.mod.types[fn_body.type_idx];

    // Check call stack capacity
    guard vm.call_stack.top < MAX_CALL_FRAMES else {
        return TrapCode.CallStackExhausted;
    }

    // Set up local storage
    let local_base = vm.locals.top;
    let param_count = fn_type.params.len;
    let total_locals = (param_count as! u32) + fn_body.total_locals;
    guard local_base + total_locals <= MAX_LOCALS else {
        return TrapCode.CallStackExhausted;
    }

    // Pop arguments off value stack in reverse order and store into parameters
    var p_idx = param_count - 1;
    while p_idx >= 0 {
        let arg_val, trap_p = pop(vm.vs);
        guard trap_p == TrapCode.None else { return trap_p; }
        vm.locals.locals[local_base + p_idx] = arg_val;
        p_idx -= 1;
    }

    // Zero-initialize remainder of local variables
    var cur_local_offset = local_base + param_count;
    for group_idx in fn_body.locals.len {
        let grp = fn_body.locals[group_idx];
        let default_val = match grp.val_type {
            I32 => val_i32(0),
            I64 => val_i64(0),
            F32 => val_f32(0.0),
            F64 => val_f64(0.0),
            _ => val_i32(0),
        };
        for _ in grp.count {
            vm.locals.locals[cur_local_offset] = default_val;
            cur_local_offset += 1;
        }
    }
    vm.locals.top = local_base + total_locals;

    let call_frame = CallFrame {
        func_idx: raw_func_idx,
        ip: 0,
        return_ip: 0,
        local_base: local_base,
        local_count: total_locals,
        value_stack_base: vm.vs.top,
        control_stack_base: vm.cs.top,
        result_count: fn_type.results.len as! u32,
    };
    let trap_cf = push(vm.call_stack, call_frame);
    if trap_cf != TrapCode.None {
        vm.locals.top = local_base;
        return trap_cf;
    }

    // Push initial function body block to control stack
    let body_block = ControlFrame {
        is_loop: false,
        start_ip: 0,
        end_ip: fn_body.code.len,
        else_ip: -1,
        value_stack_height: vm.vs.top,
        result_type: if fn_type.results.len > 0 { fn_type.results[0] } else { ValType.EmptyBlock },
        arity: fn_type.results.len as! u32,
    };
    let trap_ctrl = push(vm.cs, body_block);
    if trap_ctrl != TrapCode.None {
        let _, _ = pop(vm.call_stack);
        vm.locals.top = local_base;
        return trap_ctrl;
    }

    return TrapCode.None;
}

// Pops the active CallFrame, preserves return values, and unwinds control and local stacks
fn pop_call_frame(vm: VM&) -> TrapCode {
    guard vm.call_stack.top > 0 else {
        return TrapCode.CallStackExhausted;
    }
    let frame = vm.call_stack.frames[vm.call_stack.top - 1];

    // Collect result values from top of value stack
    var results: Val[8] = [Val { .. }; 8];
    var r = (frame.result_count as! i64) - 1;
    while r >= 0 {
        let v, t = pop(vm.vs);
        guard t == TrapCode.None else { return t; }
        results[r] = v;
        r -= 1;
    }

    // Unwind value stack to value_stack_base (clearing any leftover temporaries)
    reset(vm.vs, frame.value_stack_base);

    // Push results back onto value stack for caller
    for i in frame.result_count {
        let t = push(vm.vs, results[i]);
        guard t == TrapCode.None else { return t; }
    }

    // Unwind control stack back to frame's entry height (clearing all nested blocks & body block)
    unwind_to(vm.cs, frame.control_stack_base);

    // Restore local storage top
    vm.locals.top = frame.local_base;

    // Pop the call frame
    let _, _ = pop(vm.call_stack);

    return TrapCode.None;
}

// Unwinds the VM state machine back to a specified call depth on trap
fn unwind_vm_to_depth(vm: VM&, entry_depth: i64) {
    while vm.call_stack.top > entry_depth {
        let frame = vm.call_stack.frames[vm.call_stack.top - 1];
        unwind_to(vm.cs, frame.control_stack_base);
        reset(vm.vs, frame.value_stack_base);
        vm.locals.top = frame.local_base;
        let _, _ = pop(vm.call_stack);
    }
}

// Executes an invocation of a WebAssembly function index using a stackless iterative state machine
fn execute_function(vm: VM&, raw_func_idx: u32) -> TrapCode {
    if raw_func_idx < vm.mod.import_func_count {
        return dispatch_import_call(vm, raw_func_idx);
    }

    let entry_depth = vm.call_stack.top;
    let trap_init = push_call_frame(vm, raw_func_idx);
    guard trap_init == TrapCode.None else { return trap_init; }

    while vm.call_stack.top > entry_depth {
        let frame_idx = vm.call_stack.top - 1;
        let cur_raw_func = vm.call_stack.frames[frame_idx].func_idx;
        let internal_idx = (cur_raw_func - vm.mod.import_func_count) as! i64;
        let fn_body = vm.mod.funcs[internal_idx];
        let code = fn_body.code;
        var ip = vm.call_stack.frames[frame_idx].ip;

        if ip >= code.len {
            // Function code exhausted without explicit return
            let trap_ret = pop_call_frame(vm);
            if trap_ret != TrapCode.None {
                unwind_vm_to_depth(vm, entry_depth);
                return trap_ret;
            }
            continue;
        }

        let op = code[ip];
        ip += 1;

        if op == OP_UNREACHABLE {
            unwind_vm_to_depth(vm, entry_depth);
            return TrapCode.Unreachable;
        } else if op == OP_NOP {
            vm.call_stack.frames[frame_idx].ip = ip;
        } else if op == OP_BLOCK {
            let bt_byte = code[ip];
            var res_type = ValType.EmptyBlock;
            if bt_byte == 0x40 {
                ip += 1;
            } else if bt_byte >= 0x7B && bt_byte <= 0x7F {
                let vt, _ = parse_val_type(bt_byte);
                res_type = vt;
                ip += 1;
            } else {
                let _, _ = decode_i32_leb(code, ip);
            }
            let blk = ControlFrame {
                is_loop: false,
                start_ip: ip,
                end_ip: -1,
                else_ip: -1,
                value_stack_height: vm.vs.top,
                result_type: res_type,
                arity: if res_type == ValType.EmptyBlock { 0 } else { 1 },
            };
            let t = push(vm.cs, blk);
            if t != TrapCode.None {
                unwind_vm_to_depth(vm, entry_depth);
                return t;
            }
            vm.call_stack.frames[frame_idx].ip = ip;
        } else if op == OP_LOOP {
            let bt_byte = code[ip];
            var res_type = ValType.EmptyBlock;
            if bt_byte == 0x40 {
                ip += 1;
            } else if bt_byte >= 0x7B && bt_byte <= 0x7F {
                let vt, _ = parse_val_type(bt_byte);
                res_type = vt;
                ip += 1;
            } else {
                let _, _ = decode_i32_leb(code, ip);
            }
            let loop_blk = ControlFrame {
                is_loop: true,
                start_ip: ip,
                end_ip: -1,
                else_ip: -1,
                value_stack_height: vm.vs.top,
                result_type: res_type,
                arity: 0,
            };
            let t = push(vm.cs, loop_blk);
            if t != TrapCode.None {
                unwind_vm_to_depth(vm, entry_depth);
                return t;
            }
            vm.call_stack.frames[frame_idx].ip = ip;
        } else if op == OP_IF {
            let cond_val, t_c = pop(vm.vs);
            if t_c != TrapCode.None {
                unwind_vm_to_depth(vm, entry_depth);
                return t_c;
            }
            let bt_byte = code[ip];
            var res_type = ValType.EmptyBlock;
            if bt_byte == 0x40 {
                ip += 1;
            } else if bt_byte >= 0x7B && bt_byte <= 0x7F {
                let vt, _ = parse_val_type(bt_byte);
                res_type = vt;
                ip += 1;
            } else {
                let _, _ = decode_i32_leb(code, ip);
            }
            let if_blk = ControlFrame {
                is_loop: false,
                start_ip: ip,
                end_ip: -1,
                else_ip: -1,
                value_stack_height: vm.vs.top,
                result_type: res_type,
                arity: if res_type == ValType.EmptyBlock { 0 } else { 1 },
            };
            let t = push(vm.cs, if_blk);
            if t != TrapCode.None {
                unwind_vm_to_depth(vm, entry_depth);
                return t;
            }

            if as_i32(cond_val) == 0 {
                var scan_ip = ip;
                let found, is_else = skip_to_matching_end_or_else(code, scan_ip, true);
                if !found {
                    unwind_vm_to_depth(vm, entry_depth);
                    return TrapCode.InvalidCodeBody;
                }
                ip = scan_ip;
                if !is_else {
                    let _, _ = pop(vm.cs);
                }
            }
            vm.call_stack.frames[frame_idx].ip = ip;
        } else if op == OP_ELSE {
            var scan_ip = ip;
            let found, _ = skip_to_matching_end_or_else(code, scan_ip, false);
            if !found {
                unwind_vm_to_depth(vm, entry_depth);
                return TrapCode.InvalidCodeBody;
            }
            ip = scan_ip;
            let _, _ = pop(vm.cs);
            vm.call_stack.frames[frame_idx].ip = ip;
        } else if op == OP_END {
            let frame = vm.call_stack.frames[frame_idx];
            if vm.cs.top <= frame.control_stack_base + 1 {
                // Outermost function body block closed -> function return
                let trap_ret = pop_call_frame(vm);
                if trap_ret != TrapCode.None {
                    unwind_vm_to_depth(vm, entry_depth);
                    return trap_ret;
                }
            } else {
                // Nested block closed
                let _, t_blk = pop(vm.cs);
                if t_blk != TrapCode.None {
                    unwind_vm_to_depth(vm, entry_depth);
                    return t_blk;
                }
                vm.call_stack.frames[frame_idx].ip = ip;
            }
        } else if op == OP_BR {
            let label_depth, ok_ld = decode_u32_leb(code, ip);
            if !ok_ld {
                unwind_vm_to_depth(vm, entry_depth);
                return TrapCode.InvalidCodeBody;
            }
            let trap_br = perform_branch(vm, label_depth, ip, code);
            if trap_br != TrapCode.None {
                unwind_vm_to_depth(vm, entry_depth);
                return trap_br;
            }
            let frame = vm.call_stack.frames[frame_idx];
            if vm.cs.top <= frame.control_stack_base {
                // Branched to outermost function frame -> function return
                let trap_ret = pop_call_frame(vm);
                if trap_ret != TrapCode.None {
                    unwind_vm_to_depth(vm, entry_depth);
                    return trap_ret;
                }
            } else {
                vm.call_stack.frames[frame_idx].ip = ip;
            }
        } else if op == OP_BR_IF {
            let label_depth, ok_ld = decode_u32_leb(code, ip);
            if !ok_ld {
                unwind_vm_to_depth(vm, entry_depth);
                return TrapCode.InvalidCodeBody;
            }
            let cond_val, t_c = pop(vm.vs);
            if t_c != TrapCode.None {
                unwind_vm_to_depth(vm, entry_depth);
                return t_c;
            }
            if as_i32(cond_val) != 0 {
                let trap_br = perform_branch(vm, label_depth, ip, code);
                if trap_br != TrapCode.None {
                    unwind_vm_to_depth(vm, entry_depth);
                    return trap_br;
                }
                let frame = vm.call_stack.frames[frame_idx];
                if vm.cs.top <= frame.control_stack_base {
                    let trap_ret = pop_call_frame(vm);
                    if trap_ret != TrapCode.None {
                        unwind_vm_to_depth(vm, entry_depth);
                        return trap_ret;
                    }
                } else {
                    vm.call_stack.frames[frame_idx].ip = ip;
                }
            } else {
                vm.call_stack.frames[frame_idx].ip = ip;
            }
        } else if op == OP_BR_TABLE {
            let count, ok_c = decode_u32_leb(code, ip);
            if !ok_c {
                unwind_vm_to_depth(vm, entry_depth);
                return TrapCode.InvalidCodeBody;
            }
            let idx_val, t_idx = pop(vm.vs);
            if t_idx != TrapCode.None {
                unwind_vm_to_depth(vm, entry_depth);
                return t_idx;
            }
            let target_idx = as_u32(idx_val);

            var chosen_depth: u32 = 0;
            var chosen = false;
            for i in count {
                let depth, ok_d = decode_u32_leb(code, ip);
                if !ok_d {
                    unwind_vm_to_depth(vm, entry_depth);
                    return TrapCode.InvalidCodeBody;
                }
                if i == target_idx {
                    chosen_depth = depth;
                    chosen = true;
                }
            }
            let default_depth, ok_def = decode_u32_leb(code, ip);
            if !ok_def {
                unwind_vm_to_depth(vm, entry_depth);
                return TrapCode.InvalidCodeBody;
            }
            if !chosen {
                chosen_depth = default_depth;
            }
            let trap_br = perform_branch(vm, chosen_depth, ip, code);
            if trap_br != TrapCode.None {
                unwind_vm_to_depth(vm, entry_depth);
                return trap_br;
            }
            let frame = vm.call_stack.frames[frame_idx];
            if vm.cs.top <= frame.control_stack_base {
                let trap_ret = pop_call_frame(vm);
                if trap_ret != TrapCode.None {
                    unwind_vm_to_depth(vm, entry_depth);
                    return trap_ret;
                }
            } else {
                vm.call_stack.frames[frame_idx].ip = ip;
            }
        } else if op == OP_RETURN {
            let trap_ret = pop_call_frame(vm);
            if trap_ret != TrapCode.None {
                unwind_vm_to_depth(vm, entry_depth);
                return trap_ret;
            }
        } else if op == OP_CALL {
            let target_func, ok_tf = decode_u32_leb(code, ip);
            if !ok_tf {
                unwind_vm_to_depth(vm, entry_depth);
                return TrapCode.InvalidCodeBody;
            }
            if target_func < vm.mod.import_func_count {
                let trap_call = dispatch_import_call(vm, target_func);
                if trap_call != TrapCode.None {
                    unwind_vm_to_depth(vm, entry_depth);
                    return trap_call;
                }
                vm.call_stack.frames[frame_idx].ip = ip;
            } else {
                // Save caller's updated ip before pushing callee frame
                vm.call_stack.frames[frame_idx].ip = ip;
                let trap_call = push_call_frame(vm, target_func);
                if trap_call != TrapCode.None {
                    unwind_vm_to_depth(vm, entry_depth);
                    return trap_call;
                }
            }
        } else if op == OP_CALL_INDIRECT {
            let type_idx, ok_ti = decode_u32_leb(code, ip);
            if !ok_ti {
                unwind_vm_to_depth(vm, entry_depth);
                return TrapCode.InvalidCodeBody;
            }
            let table_idx, ok_tbl = decode_u32_leb(code, ip);
            if !ok_tbl {
                unwind_vm_to_depth(vm, entry_depth);
                return TrapCode.InvalidCodeBody;
            }
            if table_idx != 0 {
                unwind_vm_to_depth(vm, entry_depth);
                return TrapCode.InvalidTableIndex;
            }

            let elem_idx_val, t_e = pop(vm.vs);
            if t_e != TrapCode.None {
                unwind_vm_to_depth(vm, entry_depth);
                return t_e;
            }
            let target_func, t_get = table_get(vm.tbl, as_u32(elem_idx_val));
            if t_get != TrapCode.None {
                unwind_vm_to_depth(vm, entry_depth);
                return t_get;
            }

            if type_idx >= vm.mod.types.len {
                unwind_vm_to_depth(vm, entry_depth);
                return TrapCode.InvalidTypeIndex;
            }
            let expected_type = vm.mod.types[type_idx];

            var actual_type = FuncType { params: [], results: [] };
            if target_func < vm.mod.import_func_count {
                let imp = vm.mod.import_funcs[target_func];
                actual_type = vm.mod.types[imp.type_idx];
            } else {
                let actual_body = vm.mod.funcs[target_func - vm.mod.import_func_count];
                actual_type = vm.mod.types[actual_body.type_idx];
            }
            if !func_type_equals(expected_type, actual_type) {
                unwind_vm_to_depth(vm, entry_depth);
                return TrapCode.IndirectCallTypeMismatch;
            }

            if target_func < vm.mod.import_func_count {
                let trap_call = dispatch_import_call(vm, target_func);
                if trap_call != TrapCode.None {
                    unwind_vm_to_depth(vm, entry_depth);
                    return trap_call;
                }
                vm.call_stack.frames[frame_idx].ip = ip;
            } else {
                vm.call_stack.frames[frame_idx].ip = ip;
                let trap_call = push_call_frame(vm, target_func);
                if trap_call != TrapCode.None {
                    unwind_vm_to_depth(vm, entry_depth);
                    return trap_call;
                }
            }
        } else if op == OP_DROP {
            let _, t_drop = pop(vm.vs);
            if t_drop != TrapCode.None {
                unwind_vm_to_depth(vm, entry_depth);
                return t_drop;
            }
            vm.call_stack.frames[frame_idx].ip = ip;
        } else if op == OP_SELECT {
            let c, t1 = pop(vm.vs);
            if t1 != TrapCode.None { unwind_vm_to_depth(vm, entry_depth); return t1; }
            let v2, t2 = pop(vm.vs);
            if t2 != TrapCode.None { unwind_vm_to_depth(vm, entry_depth); return t2; }
            let v1, t3 = pop(vm.vs);
            if t3 != TrapCode.None { unwind_vm_to_depth(vm, entry_depth); return t3; }
            let chosen = if as_i32(c) != 0 { v1 } else { v2 };
            let t_push = push(vm.vs, chosen);
            if t_push != TrapCode.None { unwind_vm_to_depth(vm, entry_depth); return t_push; }
            vm.call_stack.frames[frame_idx].ip = ip;
        } else if op == OP_LOCAL_GET {
            let l_idx, ok_li = decode_u32_leb(code, ip);
            if !ok_li { unwind_vm_to_depth(vm, entry_depth); return TrapCode.InvalidCodeBody; }
            let frame = vm.call_stack.frames[frame_idx];
            let v, t_get = get_local(vm.locals, frame.local_base, l_idx, frame.local_count);
            if t_get != TrapCode.None { unwind_vm_to_depth(vm, entry_depth); return t_get; }
            let t_push = push(vm.vs, v);
            if t_push != TrapCode.None { unwind_vm_to_depth(vm, entry_depth); return t_push; }
            vm.call_stack.frames[frame_idx].ip = ip;
        } else if op == OP_LOCAL_SET {
            let l_idx, ok_li = decode_u32_leb(code, ip);
            if !ok_li { unwind_vm_to_depth(vm, entry_depth); return TrapCode.InvalidCodeBody; }
            let v, t_pop = pop(vm.vs);
            if t_pop != TrapCode.None { unwind_vm_to_depth(vm, entry_depth); return t_pop; }
            let frame = vm.call_stack.frames[frame_idx];
            let t_set = set_local(vm.locals, frame.local_base, l_idx, frame.local_count, v);
            if t_set != TrapCode.None { unwind_vm_to_depth(vm, entry_depth); return t_set; }
            vm.call_stack.frames[frame_idx].ip = ip;
        } else if op == OP_LOCAL_TEE {
            let l_idx, ok_li = decode_u32_leb(code, ip);
            if !ok_li { unwind_vm_to_depth(vm, entry_depth); return TrapCode.InvalidCodeBody; }
            let v, t_peek = peek(vm.vs);
            if t_peek != TrapCode.None { unwind_vm_to_depth(vm, entry_depth); return t_peek; }
            let frame = vm.call_stack.frames[frame_idx];
            let t_set = set_local(vm.locals, frame.local_base, l_idx, frame.local_count, v);
            if t_set != TrapCode.None { unwind_vm_to_depth(vm, entry_depth); return t_set; }
            vm.call_stack.frames[frame_idx].ip = ip;
        } else if op == OP_GLOBAL_GET {
            let g_idx, ok_gi = decode_u32_leb(code, ip);
            if !ok_gi { unwind_vm_to_depth(vm, entry_depth); return TrapCode.InvalidCodeBody; }
            if g_idx >= vm.globals_count { unwind_vm_to_depth(vm, entry_depth); return TrapCode.InvalidGlobalIndex; }
            let t_push = push(vm.vs, vm.globals[g_idx]);
            if t_push != TrapCode.None { unwind_vm_to_depth(vm, entry_depth); return t_push; }
            vm.call_stack.frames[frame_idx].ip = ip;
        } else if op == OP_GLOBAL_SET {
            let g_idx, ok_gi = decode_u32_leb(code, ip);
            if !ok_gi { unwind_vm_to_depth(vm, entry_depth); return TrapCode.InvalidCodeBody; }
            if g_idx >= vm.globals_count { unwind_vm_to_depth(vm, entry_depth); return TrapCode.InvalidGlobalIndex; }
            if !vm.mod.globals[g_idx].global_type.is_mut { unwind_vm_to_depth(vm, entry_depth); return TrapCode.ImmutableGlobal; }
            let v, t_pop = pop(vm.vs);
            if t_pop != TrapCode.None { unwind_vm_to_depth(vm, entry_depth); return t_pop; }
            vm.globals[g_idx] = v;
            vm.call_stack.frames[frame_idx].ip = ip;
        } else if op == OP_I32_CONST {
            let val, ok_c = decode_i32_leb(code, ip);
            if !ok_c { unwind_vm_to_depth(vm, entry_depth); return TrapCode.InvalidCodeBody; }
            let t = push(vm.vs, val_i32(val));
            if t != TrapCode.None { unwind_vm_to_depth(vm, entry_depth); return t; }
            vm.call_stack.frames[frame_idx].ip = ip;
        } else if op == OP_I64_CONST {
            let val, ok_c = decode_i64_leb(code, ip);
            if !ok_c { unwind_vm_to_depth(vm, entry_depth); return TrapCode.InvalidCodeBody; }
            let t = push(vm.vs, val_i64(val));
            if t != TrapCode.None { unwind_vm_to_depth(vm, entry_depth); return t; }
            vm.call_stack.frames[frame_idx].ip = ip;
        } else if op == OP_F32_CONST {
            if ip + 4 > code.len { unwind_vm_to_depth(vm, entry_depth); return TrapCode.InvalidCodeBody; }
            let u = core::read_le_u32(code, ip);
            ip += 4;
            let t = push(vm.vs, Val { kind: ValType.F32, bits: u });
            if t != TrapCode.None { unwind_vm_to_depth(vm, entry_depth); return t; }
            vm.call_stack.frames[frame_idx].ip = ip;
        } else if op == OP_F64_CONST {
            if ip + 8 > code.len { unwind_vm_to_depth(vm, entry_depth); return TrapCode.InvalidCodeBody; }
            let u = core::read_le_u64(code, ip);
            ip += 8;
            let t = push(vm.vs, Val { kind: ValType.F64, bits: u });
            if t != TrapCode.None { unwind_vm_to_depth(vm, entry_depth); return t; }
            vm.call_stack.frames[frame_idx].ip = ip;
        } else if op >= OP_I32_LOAD && op <= OP_I64_STORE32 {
            let trap_mem = execute_memory_op(vm, op, code, ip);
            if trap_mem != TrapCode.None { unwind_vm_to_depth(vm, entry_depth); return trap_mem; }
            vm.call_stack.frames[frame_idx].ip = ip;
        } else if op == OP_MEMORY_SIZE {
            ip += 1;
            let t = push(vm.vs, val_u32(memory_size(vm.mem)));
            if t != TrapCode.None { unwind_vm_to_depth(vm, entry_depth); return t; }
            vm.call_stack.frames[frame_idx].ip = ip;
        } else if op == OP_MEMORY_GROW {
            ip += 1;
            let delta, t_pop = pop(vm.vs);
            if t_pop != TrapCode.None { unwind_vm_to_depth(vm, entry_depth); return t_pop; }
            let prev_p = memory_grow(vm.mem, as_u32(delta));
            let t = push(vm.vs, val_i32(prev_p));
            if t != TrapCode.None { unwind_vm_to_depth(vm, entry_depth); return t; }
            vm.call_stack.frames[frame_idx].ip = ip;
        } else if op == OP_PREFIX_FC {
            let trap_fc = execute_fc_op(vm, code, ip);
            if trap_fc != TrapCode.None { unwind_vm_to_depth(vm, entry_depth); return trap_fc; }
            vm.call_stack.frames[frame_idx].ip = ip;
        } else if op == OP_PREFIX_FD {
            let trap_fd = execute_fd_simd_op(vm, code, ip);
            if trap_fd != TrapCode.None { unwind_vm_to_depth(vm, entry_depth); return trap_fd; }
            vm.call_stack.frames[frame_idx].ip = ip;
        } else {
            // Arithmetic and conversions
            let trap_math = execute_numeric_op(vm, op);
            if trap_math != TrapCode.None { unwind_vm_to_depth(vm, entry_depth); return trap_math; }
            vm.call_stack.frames[frame_idx].ip = ip;
        }
    }

    return TrapCode.None;
}

// Memory load and store dispatcher
fn execute_memory_op(vm: VM&, op: u8, code: const u8[:], ip: i64&) -> TrapCode {
    let _, ok_a = decode_u32_leb(code, ip); guard ok_a else { return TrapCode.InvalidCodeBody; }
    let offset, ok_o = decode_u32_leb(code, ip); guard ok_o else { return TrapCode.InvalidCodeBody; }

    if op >= OP_I32_STORE && op <= OP_I64_STORE32 {
        let val_to_store, t1 = pop(vm.vs); guard t1 == TrapCode.None else { return t1; }
        let base_val, t2 = pop(vm.vs); guard t2 == TrapCode.None else { return t2; }
        let effective_addr = as_u32(base_val) + offset;

        return match op {
            OP_I32_STORE => store_u32_le(vm.mem, effective_addr, as_u32(val_to_store)),
            OP_I64_STORE => store_u64_le(vm.mem, effective_addr, as_u64(val_to_store)),
            OP_F32_STORE => store_f32(vm.mem, effective_addr, as_f32(val_to_store)),
            OP_F64_STORE => store_f64(vm.mem, effective_addr, as_f64(val_to_store)),
            OP_I32_STORE8 => store_u8(vm.mem, effective_addr, (as_u32(val_to_store) & 0xFF) as u8),
            OP_I32_STORE16 => store_u16_le(vm.mem, effective_addr, (as_u32(val_to_store) & 0xFFFF) as u16),
            OP_I64_STORE8 => store_u8(vm.mem, effective_addr, (as_u64(val_to_store) & 0xFF) as u8),
            OP_I64_STORE16 => store_u16_le(vm.mem, effective_addr, (as_u64(val_to_store) & 0xFFFF) as u16),
            OP_I64_STORE32 => store_u32_le(vm.mem, effective_addr, (as_u64(val_to_store) & 0xFFFFFFFF) as u32),
            _ => TrapCode.MemoryOutOfBounds,
        };
    } else {
        let base_val, t = pop(vm.vs); guard t == TrapCode.None else { return t; }
        let effective_addr = as_u32(base_val) + offset;

        if op == OP_I32_LOAD {
            let v, tr = load_i32(vm.mem, effective_addr); guard tr == TrapCode.None else { return tr; }
            return push(vm.vs, val_i32(v));
        } else if op == OP_I64_LOAD {
            let v, tr = load_i64(vm.mem, effective_addr); guard tr == TrapCode.None else { return tr; }
            return push(vm.vs, val_i64(v));
        } else if op == OP_F32_LOAD {
            let v, tr = load_f32(vm.mem, effective_addr); guard tr == TrapCode.None else { return tr; }
            return push(vm.vs, val_f32(v));
        } else if op == OP_F64_LOAD {
            let v, tr = load_f64(vm.mem, effective_addr); guard tr == TrapCode.None else { return tr; }
            return push(vm.vs, val_f64(v));
        } else if op == OP_I32_LOAD8_S {
            let v, tr = load_i8_s(vm.mem, effective_addr); guard tr == TrapCode.None else { return tr; }
            return push(vm.vs, val_i32(v));
        } else if op == OP_I32_LOAD8_U {
            let v, tr = load_u8(vm.mem, effective_addr); guard tr == TrapCode.None else { return tr; }
            return push(vm.vs, val_u32(v));
        } else if op == OP_I32_LOAD16_S {
            let v, tr = load_i16_s(vm.mem, effective_addr); guard tr == TrapCode.None else { return tr; }
            return push(vm.vs, val_i32(v));
        } else if op == OP_I32_LOAD16_U {
            let v, tr = load_u16_le(vm.mem, effective_addr); guard tr == TrapCode.None else { return tr; }
            return push(vm.vs, val_u32(v));
        } else if op == OP_I64_LOAD8_S {
            let v, tr = load_i8_s(vm.mem, effective_addr); guard tr == TrapCode.None else { return tr; }
            return push(vm.vs, val_i64(v));
        } else if op == OP_I64_LOAD8_U {
            let v, tr = load_u8(vm.mem, effective_addr); guard tr == TrapCode.None else { return tr; }
            return push(vm.vs, val_u64(v));
        } else if op == OP_I64_LOAD16_S {
            let v, tr = load_i16_s(vm.mem, effective_addr); guard tr == TrapCode.None else { return tr; }
            return push(vm.vs, val_i64(v));
        } else if op == OP_I64_LOAD16_U {
            let v, tr = load_u16_le(vm.mem, effective_addr); guard tr == TrapCode.None else { return tr; }
            return push(vm.vs, val_u64(v));
        } else if op == OP_I64_LOAD32_S {
            let v, tr = load_i32(vm.mem, effective_addr); guard tr == TrapCode.None else { return tr; }
            return push(vm.vs, val_i64(v));
        } else if op == OP_I64_LOAD32_U {
            let v, tr = load_u32_le(vm.mem, effective_addr); guard tr == TrapCode.None else { return tr; }
            return push(vm.vs, val_u64(v));
        }
    }
    return TrapCode.None;
}

// Prefix 0xFC multi-byte instruction dispatcher (Non-trapping float-to-int & Bulk memory)
fn execute_fc_op(vm: VM&, code: const u8[:], ip: i64&) -> TrapCode {
    let sub_op, ok_so = decode_u32_leb(code, ip);
    guard ok_so else { return TrapCode.InvalidCodeBody; }

    if sub_op == OP_FC_I32_TRUNC_SAT_F32_S {
        let v, t = pop(vm.vs); guard t == TrapCode.None else { return t; }
        return push(vm.vs, val_i32(native_trunc_sat_f32_s(as_f32(v))));
    } else if sub_op == OP_FC_I32_TRUNC_SAT_F32_U {
        let v, t = pop(vm.vs); guard t == TrapCode.None else { return t; }
        return push(vm.vs, val_u32(native_trunc_sat_f32_u(as_f32(v))));
    } else if sub_op == OP_FC_I32_TRUNC_SAT_F64_S {
        let v, t = pop(vm.vs); guard t == TrapCode.None else { return t; }
        return push(vm.vs, val_i32(native_trunc_sat_f64_s(as_f64(v))));
    } else if sub_op == OP_FC_I32_TRUNC_SAT_F64_U {
        let v, t = pop(vm.vs); guard t == TrapCode.None else { return t; }
        return push(vm.vs, val_u32(native_trunc_sat_f64_u(as_f64(v))));
    } else if sub_op == OP_FC_I64_TRUNC_SAT_F32_S {
        let v, t = pop(vm.vs); guard t == TrapCode.None else { return t; }
        return push(vm.vs, val_i64(native_trunc_sat_f32_s64(as_f32(v))));
    } else if sub_op == OP_FC_I64_TRUNC_SAT_F32_U {
        let v, t = pop(vm.vs); guard t == TrapCode.None else { return t; }
        return push(vm.vs, val_u64(native_trunc_sat_f32_u64(as_f32(v))));
    } else if sub_op == OP_FC_I64_TRUNC_SAT_F64_S {
        let v, t = pop(vm.vs); guard t == TrapCode.None else { return t; }
        return push(vm.vs, val_i64(native_trunc_sat_f64_s64(as_f64(v))));
    } else if sub_op == OP_FC_I64_TRUNC_SAT_F64_U {
        let v, t = pop(vm.vs); guard t == TrapCode.None else { return t; }
        return push(vm.vs, val_u64(native_trunc_sat_f64_u64(as_f64(v))));
    } else if sub_op == OP_FC_MEMORY_INIT {
        let data_idx, ok_di = decode_u32_leb(code, ip); guard ok_di else { return TrapCode.InvalidCodeBody; }
        guard ip < code.len else { return TrapCode.InvalidCodeBody; }
        let mem_idx = code[ip]; ip += 1;
        guard mem_idx == 0 else { return TrapCode.InvalidMemoryIndex; }

        let count_val, t1 = pop(vm.vs); guard t1 == TrapCode.None else { return t1; }
        let src_val, t2 = pop(vm.vs); guard t2 == TrapCode.None else { return t2; }
        let dst_val, t3 = pop(vm.vs); guard t3 == TrapCode.None else { return t3; }

        let count = as_u32(count_val);
        let src_offset = as_u32(src_val);
        let dst = as_u32(dst_val);

        guard data_idx < vm.mod.data_segments.len else { return TrapCode.MemoryOutOfBounds; }
        let seg = vm.mod.data_segments[data_idx];
        guard !seg.is_dropped else {
            guard count == 0 && src_offset == 0 else { return TrapCode.MemoryOutOfBounds; }
            guard check_bounds(vm.mem, dst, 0) else { return TrapCode.MemoryOutOfBounds; }
            return TrapCode.None;
        }

        let seg_len = seg.bytes.len;
        guard src_offset + count <= seg_len else {
            return TrapCode.MemoryOutOfBounds;
        }
        guard check_bounds(vm.mem, dst, count) else {
            return TrapCode.MemoryOutOfBounds;
        }
        if count > 0 {
            let slice = seg.bytes[src_offset..src_offset + count];
            gosling_mem_init(vm.mem.bytes[..], dst, slice, count);
        }
        return TrapCode.None;
    } else if sub_op == OP_FC_DATA_DROP {
        let data_idx, ok_di = decode_u32_leb(code, ip); guard ok_di else { return TrapCode.InvalidCodeBody; }
        guard data_idx < vm.mod.data_segments.len else { return TrapCode.MemoryOutOfBounds; }
        vm.mod.data_segments[data_idx].is_dropped = true;
        vm.mod.data_segments[data_idx].bytes = "";
        return TrapCode.None;
    } else if sub_op == OP_FC_MEMORY_COPY {
        guard ip + 2 <= code.len else { return TrapCode.InvalidCodeBody; }
        let dst_mem = code[ip];
        let src_mem = code[ip + 1];
        ip += 2;
        guard src_mem == 0 && dst_mem == 0 else { return TrapCode.InvalidMemoryIndex; }

        let count_val, t1 = pop(vm.vs); guard t1 == TrapCode.None else { return t1; }
        let src_val, t2 = pop(vm.vs); guard t2 == TrapCode.None else { return t2; }
        let dst_val, t3 = pop(vm.vs); guard t3 == TrapCode.None else { return t3; }

        return memory_copy(vm.mem, as_u32(dst_val), as_u32(src_val), as_u32(count_val));
    } else if sub_op == OP_FC_MEMORY_FILL {
        guard ip < code.len else { return TrapCode.InvalidCodeBody; }
        let mem_idx = code[ip]; ip += 1;
        guard mem_idx == 0 else { return TrapCode.InvalidMemoryIndex; }

        let count_val, t1 = pop(vm.vs); guard t1 == TrapCode.None else { return t1; }
        let fill_byte_val, t2 = pop(vm.vs); guard t2 == TrapCode.None else { return t2; }
        let dst_val, t3 = pop(vm.vs); guard t3 == TrapCode.None else { return t3; }

        return memory_fill(vm.mem, as_u32(dst_val), (as_u32(fill_byte_val) & 0xFF) as u8, as_u32(count_val));
    } else if sub_op == OP_FC_TABLE_INIT {
        let elem_idx, ok_ei = decode_u32_leb(code, ip); guard ok_ei else { return TrapCode.InvalidCodeBody; }
        let table_idx, ok_ti = decode_u32_leb(code, ip); guard ok_ti else { return TrapCode.InvalidCodeBody; }
        guard table_idx == 0 else { return TrapCode.InvalidTableIndex; }

        let count_val, t1 = pop(vm.vs); guard t1 == TrapCode.None else { return t1; }
        let src_val, t2 = pop(vm.vs); guard t2 == TrapCode.None else { return t2; }
        let dst_val, t3 = pop(vm.vs); guard t3 == TrapCode.None else { return t3; }

        guard elem_idx < vm.mod.elem_segments.len else { return TrapCode.TableOutOfBounds; }
        let elem_seg = vm.mod.elem_segments[elem_idx];
        let count = as_u32(count_val);
        let src_offset = as_u32(src_val);
        let dst = as_u32(dst_val);

        guard !elem_seg.is_dropped else {
            guard count == 0 && src_offset == 0 else { return TrapCode.TableOutOfBounds; }
            guard dst <= table_size(vm.tbl) else { return TrapCode.TableOutOfBounds; }
            return TrapCode.None;
        }

        let elem_len = elem_seg.func_indices.len;
        guard src_offset + count <= elem_len else {
            return TrapCode.TableOutOfBounds;
        }
        guard dst + count <= table_size(vm.tbl) else {
            return TrapCode.TableOutOfBounds;
        }
        for i in count {
            let func_idx = elem_seg.func_indices[src_offset + i];
            let t_set = table_set(vm.tbl, dst + i, func_idx);
            guard t_set == TrapCode.None else { return t_set; }
        }
        return TrapCode.None;
    } else if sub_op == OP_FC_ELEM_DROP {
        let elem_idx, ok_ei = decode_u32_leb(code, ip); guard ok_ei else { return TrapCode.InvalidCodeBody; }
        guard elem_idx < vm.mod.elem_segments.len else { return TrapCode.TableOutOfBounds; }
        vm.mod.elem_segments[elem_idx].is_dropped = true;
        vm.mod.elem_segments[elem_idx].func_indices = [];
        return TrapCode.None;
    } else if sub_op == OP_FC_TABLE_COPY {
        let dst_table, ok_dt = decode_u32_leb(code, ip); guard ok_dt else { return TrapCode.InvalidCodeBody; }
        let src_table, ok_st = decode_u32_leb(code, ip); guard ok_st else { return TrapCode.InvalidCodeBody; }
        guard dst_table == 0 && src_table == 0 else { return TrapCode.InvalidTableIndex; }

        let count_val, t1 = pop(vm.vs); guard t1 == TrapCode.None else { return t1; }
        let src_val, t2 = pop(vm.vs); guard t2 == TrapCode.None else { return t2; }
        let dst_val, t3 = pop(vm.vs); guard t3 == TrapCode.None else { return t3; }

        return table_copy(vm.tbl, as_u32(dst_val), as_u32(src_val), as_u32(count_val));
    } else if sub_op == OP_FC_TABLE_GROW {
        let table_idx, ok_ti = decode_u32_leb(code, ip); guard ok_ti else { return TrapCode.InvalidCodeBody; }
        guard table_idx == 0 else { return TrapCode.InvalidTableIndex; }

        let delta_val, t1 = pop(vm.vs); guard t1 == TrapCode.None else { return t1; }
        let init_val, t2 = pop(vm.vs); guard t2 == TrapCode.None else { return t2; }

        let prev_size = table_grow(vm.tbl, as_u32(delta_val), as_u32(init_val));
        return push(vm.vs, val_i32(prev_size));
    } else if sub_op == OP_FC_TABLE_SIZE {
        let table_idx, ok_ti = decode_u32_leb(code, ip); guard ok_ti else { return TrapCode.InvalidCodeBody; }
        guard table_idx == 0 else { return TrapCode.InvalidTableIndex; }

        return push(vm.vs, val_u32(table_size(vm.tbl)));
    } else if sub_op == OP_FC_TABLE_FILL {
        let table_idx, ok_ti = decode_u32_leb(code, ip); guard ok_ti else { return TrapCode.InvalidCodeBody; }
        guard table_idx == 0 else { return TrapCode.InvalidTableIndex; }

        let count_val, t1 = pop(vm.vs); guard t1 == TrapCode.None else { return t1; }
        let val_item, t2 = pop(vm.vs); guard t2 == TrapCode.None else { return t2; }
        let dst_val, t3 = pop(vm.vs); guard t3 == TrapCode.None else { return t3; }

        let count = as_u32(count_val);
        let dst = as_u32(dst_val);
        let f_val = as_u32(val_item);
        guard dst + count <= table_size(vm.tbl) else {
            return TrapCode.TableOutOfBounds;
        }
        for i in count {
            let t_set = table_set(vm.tbl, dst + i, f_val);
            guard t_set == TrapCode.None else { return t_set; }
        }
        return TrapCode.None;
    }

    return TrapCode.InvalidCodeBody;
}

fn v128_i8x16_splat(val: i32) -> u64, u64 {
    let b = (val & 0xFF) as u64;
    let word = b | (b << 8) | (b << 16) | (b << 24) | (b << 32) | (b << 40) | (b << 48) | (b << 56);
    return word, word;
}

fn v128_i8x16_eq(lo1: u64, hi1: u64, lo2: u64, hi2: u64) -> u64, u64 {
    var res_lo: u64 = 0;
    for i in 8 {
        let b1 = (lo1 >> ((i as u64) * 8)) & 0xFF;
        let b2 = (lo2 >> ((i as u64) * 8)) & 0xFF;
        if b1 == b2 {
            res_lo |= ((0xFF as u64) << ((i as u64) * 8));
        }
    }
    var res_hi: u64 = 0;
    for i in 8 {
        let b1 = (hi1 >> ((i as u64) * 8)) & 0xFF;
        let b2 = (hi2 >> ((i as u64) * 8)) & 0xFF;
        if b1 == b2 {
            res_hi |= ((0xFF as u64) << ((i as u64) * 8));
        }
    }
    return res_lo, res_hi;
}

fn v128_i8x16_bitmask(lo: u64, hi: u64) -> u32 {
    var mask: u32 = 0;
    for i in 8 {
        let b = ((lo >> ((i as u64) * 8)) & 0xFF) as u8;
        if (b & 0x80) != 0 {
            mask |= ((1 as u32) << (i as u32));
        }
    }
    for i in 8 {
        let b = ((hi >> ((i as u64) * 8)) & 0xFF) as u8;
        if (b & 0x80) != 0 {
            mask |= ((1 as u32) << ((i + 8) as u32));
        }
    }
    return mask;
}

fn v128_i32x4_add(lo1: u64, hi1: u64, lo2: u64, hi2: u64) -> u64, u64 {
    let w0 = ((lo1 as u32) + (lo2 as u32)) as u64;
    let w1 = (((lo1 >> 32) as u32) + ((lo2 >> 32) as u32)) as u64;
    let w2 = ((hi1 as u32) + (hi2 as u32)) as u64;
    let w3 = (((hi1 >> 32) as u32) + ((hi2 >> 32) as u32)) as u64;
    return (w0 | (w1 << 32)), (w2 | (w3 << 32));
}

fn v128_i64x2_add(lo1: u64, hi1: u64, lo2: u64, hi2: u64) -> u64, u64 {
    return (lo1 + lo2), (hi1 + hi2);
}

// Prefix 0xFD multi-byte instruction dispatcher (W3C WebAssembly 128-bit Fixed-Width SIMD)
fn execute_fd_simd_op(vm: VM&, code: const u8[:], ip: i64&) -> TrapCode {
    let sub_op, ok_sub = decode_u32_leb(code, ip);
    guard ok_sub else { return TrapCode.InvalidCodeBody; }

    if sub_op == OP_SIMD_V128_LOAD {
        let _, ok_a = decode_u32_leb(code, ip); guard ok_a else { return TrapCode.InvalidCodeBody; }
        let offset, ok_o = decode_u32_leb(code, ip); guard ok_o else { return TrapCode.InvalidCodeBody; }
        let base_val, t = pop(vm.vs); guard t == TrapCode.None else { return t; }
        let effective_addr = as_u32(base_val) + offset;
        let lo, tr_lo = load_u64_le(vm.mem, effective_addr); guard tr_lo == TrapCode.None else { return tr_lo; }
        let hi, tr_hi = load_u64_le(vm.mem, effective_addr + 8); guard tr_hi == TrapCode.None else { return tr_hi; }
        return push(vm.vs, val_v128(lo, hi));
    }
    if sub_op == OP_SIMD_V128_STORE {
        let _, ok_a = decode_u32_leb(code, ip); guard ok_a else { return TrapCode.InvalidCodeBody; }
        let offset, ok_o = decode_u32_leb(code, ip); guard ok_o else { return TrapCode.InvalidCodeBody; }
        let val_to_store, t1 = pop(vm.vs); guard t1 == TrapCode.None else { return t1; }
        let base_val, t2 = pop(vm.vs); guard t2 == TrapCode.None else { return t2; }
        let effective_addr = as_u32(base_val) + offset;
        let tr_lo = store_u64_le(vm.mem, effective_addr, val_to_store.bits); guard tr_lo == TrapCode.None else { return tr_lo; }
        let tr_hi = store_u64_le(vm.mem, effective_addr + 8, val_to_store.bits_hi); guard tr_hi == TrapCode.None else { return tr_hi; }
        return TrapCode.None;
    }
    if sub_op == OP_SIMD_V128_CONST {
        guard ip + 16 <= code.len else { return TrapCode.InvalidCodeBody; }
        let lo = gosling_read_u64_le(code, ip as u32);
        let hi = gosling_read_u64_le(code, (ip + 8) as u32);
        ip += 16;
        return push(vm.vs, val_v128(lo, hi));
    }
    if sub_op == OP_SIMD_I8X16_SPLAT {
        let v, t = pop(vm.vs); guard t == TrapCode.None else { return t; }
        let lo, hi = v128_i8x16_splat(as_i32(v));
        return push(vm.vs, val_v128(lo, hi));
    }
    if sub_op == OP_SIMD_I16X8_SPLAT {
        let v, t = pop(vm.vs); guard t == TrapCode.None else { return t; }
        let w16 = (as_u32(v) & 0xFFFF) as u64;
        let w = w16 | (w16 << 16) | (w16 << 32) | (w16 << 48);
        return push(vm.vs, val_v128(w, w));
    }
    if sub_op == OP_SIMD_I32X4_SPLAT {
        let v, t = pop(vm.vs); guard t == TrapCode.None else { return t; }
        let u = as_u32(v) as u64;
        let w32 = u | (u << 32);
        return push(vm.vs, val_v128(w32, w32));
    }
    if sub_op == OP_SIMD_I64X2_SPLAT {
        let v, t = pop(vm.vs); guard t == TrapCode.None else { return t; }
        return push(vm.vs, val_v128(v.bits, v.bits));
    }
    if sub_op == OP_SIMD_I8X16_EQ {
        let b, t2 = pop(vm.vs); guard t2 == TrapCode.None else { return t2; }
        let a, t1 = pop(vm.vs); guard t1 == TrapCode.None else { return t1; }
        let lo, hi = v128_i8x16_eq(a.bits, a.bits_hi, b.bits, b.bits_hi);
        return push(vm.vs, val_v128(lo, hi));
    }
    if sub_op == OP_SIMD_I8X16_NE {
        let b, t2 = pop(vm.vs); guard t2 == TrapCode.None else { return t2; }
        let a, t1 = pop(vm.vs); guard t1 == TrapCode.None else { return t1; }
        let lo, hi = v128_i8x16_eq(a.bits, a.bits_hi, b.bits, b.bits_hi);
        return push(vm.vs, val_v128(~lo, ~hi));
    }
    if sub_op == OP_SIMD_V128_NOT {
        let a, t = pop(vm.vs); guard t == TrapCode.None else { return t; }
        return push(vm.vs, val_v128(~a.bits, ~a.bits_hi));
    }
    if sub_op == OP_SIMD_V128_AND {
        let b, t2 = pop(vm.vs); guard t2 == TrapCode.None else { return t2; }
        let a, t1 = pop(vm.vs); guard t1 == TrapCode.None else { return t1; }
        return push(vm.vs, val_v128(a.bits & b.bits, a.bits_hi & b.bits_hi));
    }
    if sub_op == OP_SIMD_V128_ANDNOT {
        let b, t2 = pop(vm.vs); guard t2 == TrapCode.None else { return t2; }
        let a, t1 = pop(vm.vs); guard t1 == TrapCode.None else { return t1; }
        return push(vm.vs, val_v128(a.bits & (~b.bits), a.bits_hi & (~b.bits_hi)));
    }
    if sub_op == OP_SIMD_V128_OR {
        let b, t2 = pop(vm.vs); guard t2 == TrapCode.None else { return t2; }
        let a, t1 = pop(vm.vs); guard t1 == TrapCode.None else { return t1; }
        return push(vm.vs, val_v128(a.bits | b.bits, a.bits_hi | b.bits_hi));
    }
    if sub_op == OP_SIMD_V128_XOR {
        let b, t2 = pop(vm.vs); guard t2 == TrapCode.None else { return t2; }
        let a, t1 = pop(vm.vs); guard t1 == TrapCode.None else { return t1; }
        return push(vm.vs, val_v128(a.bits ^ b.bits, a.bits_hi ^ b.bits_hi));
    }
    if sub_op == OP_SIMD_I8X16_BITMASK {
        let a, t = pop(vm.vs); guard t == TrapCode.None else { return t; }
        let m = v128_i8x16_bitmask(a.bits, a.bits_hi);
        return push(vm.vs, val_u32(m));
    }
    if sub_op == OP_SIMD_I32X4_ADD {
        let b, t2 = pop(vm.vs); guard t2 == TrapCode.None else { return t2; }
        let a, t1 = pop(vm.vs); guard t1 == TrapCode.None else { return t1; }
        let lo, hi = v128_i32x4_add(a.bits, a.bits_hi, b.bits, b.bits_hi);
        return push(vm.vs, val_v128(lo, hi));
    }
    if sub_op == OP_SIMD_I64X2_ADD {
        let b, t2 = pop(vm.vs); guard t2 == TrapCode.None else { return t2; }
        let a, t1 = pop(vm.vs); guard t1 == TrapCode.None else { return t1; }
        let lo, hi = v128_i64x2_add(a.bits, a.bits_hi, b.bits, b.bits_hi);
        return push(vm.vs, val_v128(lo, hi));
    }
    return TrapCode.Unreachable;
}

// Numerical & comparison instruction dispatcher
fn execute_numeric_op(vm: VM&, op: u8) -> TrapCode {
    // i32 unary comparison
    if op == OP_I32_EQZ {
        let a, t = pop(vm.vs); guard t == TrapCode.None else { return t; }
        return push(vm.vs, val_i32(if as_i32(a) == 0 { 1 } else { 0 }));
    }
    if op == OP_I64_EQZ {
        let a, t = pop(vm.vs); guard t == TrapCode.None else { return t; }
        return push(vm.vs, val_i32(if as_i64(a) == 0 { 1 } else { 0 }));
    }

    // i32 unary bitwise
    if op == OP_I32_CLZ {
        let a, t = pop(vm.vs); guard t == TrapCode.None else { return t; }
        let u = as_u32(a);
        let res = if u == 0 { 32 as u32 } else { (clz(u) - 32) as! u32 };
        return push(vm.vs, val_u32(res));
    }
    if op == OP_I32_CTZ {
        let a, t = pop(vm.vs); guard t == TrapCode.None else { return t; }
        let u = as_u32(a);
        let res = if u == 0 { 32 as u32 } else { ctz(u) as! u32 };
        return push(vm.vs, val_u32(res));
    }
    if op == OP_I32_POPCNT {
        let a, t = pop(vm.vs); guard t == TrapCode.None else { return t; }
        let res = popcount(as_u32(a)) as! u32;
        return push(vm.vs, val_u32(res));
    }

    // i64 unary bitwise
    if op == OP_I64_CLZ {
        let a, t = pop(vm.vs); guard t == TrapCode.None else { return t; }
        let res = clz(as_u64(a)) as! u64;
        return push(vm.vs, val_u64(res));
    }
    if op == OP_I64_CTZ {
        let a, t = pop(vm.vs); guard t == TrapCode.None else { return t; }
        let res = ctz(as_u64(a)) as! u64;
        return push(vm.vs, val_u64(res));
    }
    if op == OP_I64_POPCNT {
        let a, t = pop(vm.vs); guard t == TrapCode.None else { return t; }
        let res = popcount(as_u64(a)) as! u64;
        return push(vm.vs, val_u64(res));
    }

    // i32 / i64 comparisons
    if op >= OP_I32_EQ && op <= OP_I32_GE_U {
        let b, t2 = pop(vm.vs); guard t2 == TrapCode.None else { return t2; }
        let a, t1 = pop(vm.vs); guard t1 == TrapCode.None else { return t1; }
        let s_a = as_i32(a);
        let s_b = as_i32(b);
        let u_a = as_u32(a);
        let u_b = as_u32(b);
        let res = match op {
            OP_I32_EQ => s_a == s_b,
            OP_I32_NE => s_a != s_b,
            OP_I32_LT_S => s_a < s_b,
            OP_I32_LT_U => u_a < u_b,
            OP_I32_GT_S => s_a > s_b,
            OP_I32_GT_U => u_a > u_b,
            OP_I32_LE_S => s_a <= s_b,
            OP_I32_LE_U => u_a <= u_b,
            OP_I32_GE_S => s_a >= s_b,
            OP_I32_GE_U => u_a >= u_b,
            _ => false,
        };
        return push(vm.vs, val_i32(if res { 1 } else { 0 }));
    }

    if op >= OP_I64_EQ && op <= OP_I64_GE_U {
        let b, t2 = pop(vm.vs); guard t2 == TrapCode.None else { return t2; }
        let a, t1 = pop(vm.vs); guard t1 == TrapCode.None else { return t1; }
        let s_a = as_i64(a);
        let s_b = as_i64(b);
        let u_a = as_u64(a);
        let u_b = as_u64(b);
        let res = match op {
            OP_I64_EQ => s_a == s_b,
            OP_I64_NE => s_a != s_b,
            OP_I64_LT_S => s_a < s_b,
            OP_I64_LT_U => u_a < u_b,
            OP_I64_GT_S => s_a > s_b,
            OP_I64_GT_U => u_a > u_b,
            OP_I64_LE_S => s_a <= s_b,
            OP_I64_LE_U => u_a <= u_b,
            OP_I64_GE_S => s_a >= s_b,
            OP_I64_GE_U => u_a >= u_b,
            _ => false,
        };
        return push(vm.vs, val_i32(if res { 1 } else { 0 }));
    }

    // i32 binary arithmetic
    if op >= OP_I32_ADD && op <= OP_I32_ROTR {
        let b, t2 = pop(vm.vs); guard t2 == TrapCode.None else { return t2; }
        let a, t1 = pop(vm.vs); guard t1 == TrapCode.None else { return t1; }
        let s_a = as_i32(a);
        let s_b = as_i32(b);
        let u_a = as_u32(a);
        let u_b = as_u32(b);

        if op == OP_I32_ADD { return push(vm.vs, val_u32(u_a + u_b)); }
        if op == OP_I32_SUB { return push(vm.vs, val_u32(u_a - u_b)); }
        if op == OP_I32_MUL { return push(vm.vs, val_u32(u_a * u_b)); }
        if op == OP_I32_DIV_S {
            guard s_b != 0 else { return TrapCode.IntegerDivideByZero; }
            guard !(s_a == (-2147483647 - 1) && s_b == -1) else { return TrapCode.IntegerOverflow; }
            return push(vm.vs, val_i32(s_a / s_b));
        }
        if op == OP_I32_DIV_U {
            guard u_b != 0 else { return TrapCode.IntegerDivideByZero; }
            return push(vm.vs, val_u32(u_a / u_b));
        }
        if op == OP_I32_REM_S {
            guard s_b != 0 else { return TrapCode.IntegerDivideByZero; }
            if s_a == (-2147483647 - 1) && s_b == -1 {
                return push(vm.vs, val_i32(0));
            }
            return push(vm.vs, val_i32(s_a % s_b));
        }
        if op == OP_I32_REM_U {
            guard u_b != 0 else { return TrapCode.IntegerDivideByZero; }
            return push(vm.vs, val_u32(u_a % u_b));
        }
        if op == OP_I32_AND { return push(vm.vs, val_u32(u_a & u_b)); }
        if op == OP_I32_OR { return push(vm.vs, val_u32(u_a | u_b)); }
        if op == OP_I32_XOR { return push(vm.vs, val_u32(u_a ^ u_b)); }
        if op == OP_I32_SHL { return push(vm.vs, val_u32(u_a << (u_b & 31))); }
        if op == OP_I32_SHR_S { return push(vm.vs, val_i32(s_a >> (u_b & 31))); }
        if op == OP_I32_SHR_U { return push(vm.vs, val_u32(u_a >> (u_b & 31))); }
        if op == OP_I32_ROTL { return push(vm.vs, val_u32(core::rotl32(u_a, u_b))); }
        if op == OP_I32_ROTR { return push(vm.vs, val_u32(core::rotr32(u_a, u_b))); }
    }

    // i64 binary arithmetic
    if op >= OP_I64_ADD && op <= OP_I64_ROTR {
        let b, t2 = pop(vm.vs); guard t2 == TrapCode.None else { return t2; }
        let a, t1 = pop(vm.vs); guard t1 == TrapCode.None else { return t1; }
        let s_a = as_i64(a);
        let s_b = as_i64(b);
        let u_a = as_u64(a);
        let u_b = as_u64(b);

        if op == OP_I64_ADD { return push(vm.vs, val_u64(u_a + u_b)); }
        if op == OP_I64_SUB { return push(vm.vs, val_u64(u_a - u_b)); }
        if op == OP_I64_MUL { return push(vm.vs, val_u64(u_a * u_b)); }
        if op == OP_I64_DIV_S {
            guard s_b != 0 else { return TrapCode.IntegerDivideByZero; }
            guard !(s_a == (-9223372036854775807 - 1) && s_b == -1) else { return TrapCode.IntegerOverflow; }
            return push(vm.vs, val_i64(s_a / s_b));
        }
        if op == OP_I64_DIV_U {
            guard u_b != 0 else { return TrapCode.IntegerDivideByZero; }
            return push(vm.vs, val_u64(u_a / u_b));
        }
        if op == OP_I64_REM_S {
            guard s_b != 0 else { return TrapCode.IntegerDivideByZero; }
            if s_a == (-9223372036854775807 - 1) && s_b == -1 {
                return push(vm.vs, val_i64(0));
            }
            return push(vm.vs, val_i64(s_a % s_b));
        }
        if op == OP_I64_REM_U {
            guard u_b != 0 else { return TrapCode.IntegerDivideByZero; }
            return push(vm.vs, val_u64(u_a % u_b));
        }
        if op == OP_I64_AND { return push(vm.vs, val_u64(u_a & u_b)); }
        if op == OP_I64_OR { return push(vm.vs, val_u64(u_a | u_b)); }
        if op == OP_I64_XOR { return push(vm.vs, val_u64(u_a ^ u_b)); }
        let sh_count = (u_b & 63) as u32;
        if op == OP_I64_SHL { return push(vm.vs, val_u64(u_a << sh_count)); }
        if op == OP_I64_SHR_S { return push(vm.vs, val_i64(s_a >> sh_count)); }
        if op == OP_I64_SHR_U { return push(vm.vs, val_u64(u_a >> sh_count)); }
        if op == OP_I64_ROTL { return push(vm.vs, val_u64(core::rotl64(u_a, sh_count))); }
        if op == OP_I64_ROTR { return push(vm.vs, val_u64(core::rotr64(u_a, sh_count))); }
    }

    // Conversions
    if op == OP_I32_WRAP_I64 {
        let v, t = pop(vm.vs); guard t == TrapCode.None else { return t; }
        return push(vm.vs, val_u32((as_u64(v) & 0xFFFFFFFF) as u32));
    }
    if op == OP_I64_EXTEND_I32_S {
        let v, t = pop(vm.vs); guard t == TrapCode.None else { return t; }
        return push(vm.vs, val_i64(as_i32(v)));
    }
    if op == OP_I64_EXTEND_I32_U {
        let v, t = pop(vm.vs); guard t == TrapCode.None else { return t; }
        return push(vm.vs, val_u64(as_u32(v)));
    }
    if op == OP_I32_EXTEND8_S {
        let v, t = pop(vm.vs); guard t == TrapCode.None else { return t; }
        let s = ((as_u32(v) & 0xFF) as u8) as i8;
        return push(vm.vs, val_i32(s));
    }
    if op == OP_I32_EXTEND16_S {
        let v, t = pop(vm.vs); guard t == TrapCode.None else { return t; }
        let s = ((as_u32(v) & 0xFFFF) as u16) as i16;
        return push(vm.vs, val_i32(s));
    }
    if op == OP_I64_EXTEND8_S {
        let v, t = pop(vm.vs); guard t == TrapCode.None else { return t; }
        let s = ((as_u64(v) & 0xFF) as u8) as i8;
        return push(vm.vs, val_i64(s));
    }
    if op == OP_I64_EXTEND16_S {
        let v, t = pop(vm.vs); guard t == TrapCode.None else { return t; }
        let s = ((as_u64(v) & 0xFFFF) as u16) as i16;
        return push(vm.vs, val_i64(s));
    }
    if op == OP_I64_EXTEND32_S {
        let v, t = pop(vm.vs); guard t == TrapCode.None else { return t; }
        let s = ((as_u64(v) & 0xFFFFFFFF) as u32) as i32;
        return push(vm.vs, val_i64(s));
    }

    return TrapCode.None;
}
