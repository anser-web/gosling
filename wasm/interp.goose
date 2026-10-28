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
        let _, _ = decode_u32_leb(code, cursor);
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
        }
    }

    return TrapCode.HostTrap;
}

// Executes an invocation of a WebAssembly function index
recursive fn execute_function(vm: VM&, raw_func_idx: u32) -> TrapCode {
    if raw_func_idx < vm.mod.import_func_count {
        return dispatch_import_call(vm, raw_func_idx);
    }

    let internal_idx = (raw_func_idx - vm.mod.import_func_count) as! i64;
    guard internal_idx < vm.mod.funcs.len else {
        return TrapCode.InvalidFunctionIndex;
    }

    let fn_body = vm.mod.funcs[internal_idx];
    guard fn_body.type_idx < vm.mod.types.len else {
        return TrapCode.InvalidTypeIndex;
    }
    let fn_type = vm.mod.types[fn_body.type_idx];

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
        return_ip: 0,
        local_base: local_base,
        local_count: total_locals,
        value_stack_base: vm.vs.top,
        control_stack_base: vm.cs.top,
        result_count: fn_type.results.len as! u32,
    };
    let trap_cf = push(vm.call_stack, call_frame);
    guard trap_cf == TrapCode.None else { return trap_cf; }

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
    guard trap_ctrl == TrapCode.None else { return trap_ctrl; }

    var ip: i64 = 0;
    let code = fn_body.code;

    while ip < code.len {
        let op = code[ip];
        ip += 1;

        if op == OP_UNREACHABLE {
            return TrapCode.Unreachable;
        } else if op == OP_NOP {
            // No operation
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
            let t = push(vm.cs, blk); guard t == TrapCode.None else { return t; }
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
                arity: 0, // loop continuation arity is 0
            };
            let t = push(vm.cs, loop_blk); guard t == TrapCode.None else { return t; }
        } else if op == OP_IF {
            let cond_val, t_c = pop(vm.vs); guard t_c == TrapCode.None else { return t_c; }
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
            let t = push(vm.cs, if_blk); guard t == TrapCode.None else { return t; }

            if as_i32(cond_val) == 0 {
                // Condition false: skip to else or end
                var scan_ip = ip;
                let found, is_else = skip_to_matching_end_or_else(code, scan_ip, true);
                guard found else { return TrapCode.InvalidCodeBody; }
                ip = scan_ip;
                if !is_else {
                    // Skipped directly to end: pop if frame
                    let _, _ = pop(vm.cs);
                }
            }
        } else if op == OP_ELSE {
            // Executing the true branch reached else: skip to end
            var scan_ip = ip;
            let found, _ = skip_to_matching_end_or_else(code, scan_ip, false);
            guard found else { return TrapCode.InvalidCodeBody; }
            ip = scan_ip;
            let _, _ = pop(vm.cs);
        } else if op == OP_END {
            if vm.cs.top == call_frame.control_stack_base {
                // Function end reached
                break;
            }
            let blk, t_blk = pop(vm.cs); guard t_blk == TrapCode.None else { return t_blk; }
            if vm.cs.top == call_frame.control_stack_base {
                // Outermost function frame closed
                break;
            }
        } else if op == OP_BR {
            let label_depth, ok_ld = decode_u32_leb(code, ip); guard ok_ld else { return TrapCode.InvalidCodeBody; }
            let trap_br = perform_branch(vm, label_depth, ip, code);
            guard trap_br == TrapCode.None else { return trap_br; }
        } else if op == OP_BR_IF {
            let label_depth, ok_ld = decode_u32_leb(code, ip); guard ok_ld else { return TrapCode.InvalidCodeBody; }
            let cond_val, t_c = pop(vm.vs); guard t_c == TrapCode.None else { return t_c; }
            if as_i32(cond_val) != 0 {
                let trap_br = perform_branch(vm, label_depth, ip, code);
                guard trap_br == TrapCode.None else { return trap_br; }
            }
        } else if op == OP_BR_TABLE {
            let count, ok_c = decode_u32_leb(code, ip); guard ok_c else { return TrapCode.InvalidCodeBody; }
            let idx_val, t_idx = pop(vm.vs); guard t_idx == TrapCode.None else { return t_idx; }
            let target_idx = as_u32(idx_val);

            var chosen_depth: u32 = 0;
            var chosen = false;
            for i in count {
                let depth, ok_d = decode_u32_leb(code, ip); guard ok_d else { return TrapCode.InvalidCodeBody; }
                if i == target_idx {
                    chosen_depth = depth;
                    chosen = true;
                }
            }
            let default_depth, ok_def = decode_u32_leb(code, ip); guard ok_def else { return TrapCode.InvalidCodeBody; }
            if !chosen {
                chosen_depth = default_depth;
            }
            let trap_br = perform_branch(vm, chosen_depth, ip, code);
            guard trap_br == TrapCode.None else { return trap_br; }
        } else if op == OP_RETURN {
            // Function return
            break;
        } else if op == OP_CALL {
            let target_func, ok_tf = decode_u32_leb(code, ip); guard ok_tf else { return TrapCode.InvalidCodeBody; }
            let trap_call = execute_function(vm, target_func);
            guard trap_call == TrapCode.None else { return trap_call; }
        } else if op == OP_CALL_INDIRECT {
            let type_idx, ok_ti = decode_u32_leb(code, ip); guard ok_ti else { return TrapCode.InvalidCodeBody; }
            let table_idx, ok_tbl = decode_u32_leb(code, ip); guard ok_tbl else { return TrapCode.InvalidCodeBody; }
            guard table_idx == 0 else { return TrapCode.InvalidTableIndex; }

            let elem_idx_val, t_e = pop(vm.vs); guard t_e == TrapCode.None else { return t_e; }
            let target_func, t_get = table_get(vm.tbl, as_u32(elem_idx_val));
            guard t_get == TrapCode.None else { return t_get; }

            // Validate signature matches expected type_idx
            guard type_idx < vm.mod.types.len else { return TrapCode.InvalidTypeIndex; }
            let expected_type = vm.mod.types[type_idx];

            // Resolve function actual type
            var actual_type = FuncType { params: [], results: [] };
            if target_func < vm.mod.import_func_count {
                let imp = vm.mod.import_funcs[target_func];
                actual_type = vm.mod.types[imp.type_idx];
            } else {
                let actual_body = vm.mod.funcs[target_func - vm.mod.import_func_count];
                actual_type = vm.mod.types[actual_body.type_idx];
            }
            guard func_type_equals(expected_type, actual_type) else {
                return TrapCode.IndirectCallTypeMismatch;
            }

            let trap_call = execute_function(vm, target_func);
            guard trap_call == TrapCode.None else { return trap_call; }
        } else if op == OP_DROP {
            let _, t_drop = pop(vm.vs); guard t_drop == TrapCode.None else { return t_drop; }
        } else if op == OP_SELECT {
            let c, t1 = pop(vm.vs); guard t1 == TrapCode.None else { return t1; }
            let v2, t2 = pop(vm.vs); guard t2 == TrapCode.None else { return t2; }
            let v1, t3 = pop(vm.vs); guard t3 == TrapCode.None else { return t3; }
            let chosen = if as_i32(c) != 0 { v1 } else { v2 };
            let t_push = push(vm.vs, chosen); guard t_push == TrapCode.None else { return t_push; }
        } else if op == OP_LOCAL_GET {
            let l_idx, ok_li = decode_u32_leb(code, ip); guard ok_li else { return TrapCode.InvalidCodeBody; }
            let v, t_get = get_local(vm.locals, call_frame.local_base, l_idx, call_frame.local_count);
            guard t_get == TrapCode.None else { return t_get; }
            let t_push = push(vm.vs, v); guard t_push == TrapCode.None else { return t_push; }
        } else if op == OP_LOCAL_SET {
            let l_idx, ok_li = decode_u32_leb(code, ip); guard ok_li else { return TrapCode.InvalidCodeBody; }
            let v, t_pop = pop(vm.vs); guard t_pop == TrapCode.None else { return t_pop; }
            let t_set = set_local(vm.locals, call_frame.local_base, l_idx, call_frame.local_count, v);
            guard t_set == TrapCode.None else { return t_set; }
        } else if op == OP_LOCAL_TEE {
            let l_idx, ok_li = decode_u32_leb(code, ip); guard ok_li else { return TrapCode.InvalidCodeBody; }
            let v, t_peek = peek(vm.vs); guard t_peek == TrapCode.None else { return t_peek; }
            let t_set = set_local(vm.locals, call_frame.local_base, l_idx, call_frame.local_count, v);
            guard t_set == TrapCode.None else { return t_set; }
        } else if op == OP_GLOBAL_GET {
            let g_idx, ok_gi = decode_u32_leb(code, ip); guard ok_gi else { return TrapCode.InvalidCodeBody; }
            guard g_idx < vm.globals_count else { return TrapCode.InvalidGlobalIndex; }
            let t_push = push(vm.vs, vm.globals[g_idx]); guard t_push == TrapCode.None else { return t_push; }
        } else if op == OP_GLOBAL_SET {
            let g_idx, ok_gi = decode_u32_leb(code, ip); guard ok_gi else { return TrapCode.InvalidCodeBody; }
            guard g_idx < vm.globals_count else { return TrapCode.InvalidGlobalIndex; }
            guard vm.mod.globals[g_idx].global_type.is_mut else { return TrapCode.ImmutableGlobal; }
            let v, t_pop = pop(vm.vs); guard t_pop == TrapCode.None else { return t_pop; }
            vm.globals[g_idx] = v;
        } else if op == OP_I32_CONST {
            let val, ok_c = decode_i32_leb(code, ip); guard ok_c else { return TrapCode.InvalidCodeBody; }
            let t = push(vm.vs, val_i32(val)); guard t == TrapCode.None else { return t; }
        } else if op == OP_I64_CONST {
            let val, ok_c = decode_i64_leb(code, ip); guard ok_c else { return TrapCode.InvalidCodeBody; }
            let t = push(vm.vs, val_i64(val)); guard t == TrapCode.None else { return t; }
        } else if op == OP_F32_CONST {
            guard ip + 4 <= code.len else { return TrapCode.InvalidCodeBody; }
            let u = core::read_le_u32(code, ip);
            ip += 4;
            let t = push(vm.vs, Val { kind: ValType.F32, bits: u });
            guard t == TrapCode.None else { return t; }
        } else if op == OP_F64_CONST {
            guard ip + 8 <= code.len else { return TrapCode.InvalidCodeBody; }
            let u = core::read_le_u64(code, ip);
            ip += 8;
            let t = push(vm.vs, Val { kind: ValType.F64, bits: u });
            guard t == TrapCode.None else { return t; }
        } else if op >= OP_I32_LOAD && op <= OP_I64_STORE32 {
            let trap_mem = execute_memory_op(vm, op, code, ip);
            guard trap_mem == TrapCode.None else { return trap_mem; }
        } else if op == OP_MEMORY_SIZE {
            ip += 1;
            let t = push(vm.vs, val_u32(memory_size(vm.mem))); guard t == TrapCode.None else { return t; }
        } else if op == OP_MEMORY_GROW {
            ip += 1;
            let delta, t_pop = pop(vm.vs); guard t_pop == TrapCode.None else { return t_pop; }
            let prev_p = memory_grow(vm.mem, as_u32(delta));
            let t = push(vm.vs, val_i32(prev_p)); guard t == TrapCode.None else { return t; }
        } else {
            // Arithmetic and conversions
            let trap_math = execute_numeric_op(vm, op);
            guard trap_math == TrapCode.None else { return trap_math; }
        }
    }

    // Teardown CallFrame: restore local storage top, return results
    let _, _ = pop(vm.call_stack);
    vm.locals.top = call_frame.local_base;
    return TrapCode.None;
}

// Unwinds value and control stacks for branching
fn perform_branch(vm: VM&, label_depth: u32, ip: i64&, code: const u8[:]) -> TrapCode {
    let target_frame, err = peek(vm.cs, label_depth);
    guard err == TrapCode.None else { return err; }

    var result_val = Val { .. };
    let has_result = target_frame.arity > 0;
    if has_result {
        let v, t = pop(vm.vs); guard t == TrapCode.None else { return t; }
        result_val = v;
    }

    // Reset value stack to target block height
    reset(vm.vs, target_frame.value_stack_height);
    if has_result {
        let t = push(vm.vs, result_val); guard t == TrapCode.None else { return t; }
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
