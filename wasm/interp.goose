// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// WebAssembly stackless bytecode interpreter and sandbox execution state.
// Implements W3C WebAssembly 1.0/2.0 with fuel metering, O(log K) jump targets, and u64 memory bounds.
namespace gosling;

import std;
import core;
import .types;
import .leb128;
import .opcodes;
import .memory;
import .table;
import .stack;
import .module;
import .validate;
import .wasi;

// Mutable sandbox execution state, decoupled from the immutable validated `Module` blueprint.
root struct Instance {
    limits:          SandboxLimits = SandboxLimits { .. },
    mem:             Memory        = Memory { .. },
    tbl:             Table         = Table { .. },
    globals:         Val[>..]      = [],
    vs:              ValueStack    = ValueStack { .. },
    cs:              ControlStack  = ControlStack { .. },
    call_stack:      CallStack     = CallStack { .. },
    locals:          LocalStorage  = LocalStorage { .. },
    data_dropped:    bool[>..]     = [],
    elem_dropped:    bool[>..]     = [],
    wasi:            WasiContext   = WasiContext { .. },
    fuel_remaining:  u64           = 0,
    fuel_enabled:    bool          = true,
    is_instantiated: bool          = false,
}

// Truncated-toward-zero signed 32-bit division and remainder (W3C Wasm Section 4.3.2).
// Computed via unsigned magnitudes because Goose `%` is Euclidean.
inline fn wasm_div_rem_i32_s(a: i32, b: i32) -> i32, i32 {
    let neg_a = a < 0;
    let neg_b = b < 0;
    let ua: u32 = if neg_a { 0 - (a as! u32) } else { a as! u32 };
    let ub: u32 = if neg_b { 0 - (b as! u32) } else { b as! u32 };
    let uq = ua / ub;
    let ur = ua % ub;
    let q = if neg_a != neg_b { (0 - uq) as! i32 } else { uq as! i32 };
    let r = if neg_a { (0 - ur) as! i32 } else { ur as! i32 };
    return q, r;
}

// Truncated-toward-zero signed 64-bit division and remainder (W3C Wasm Section 4.3.2).
inline fn wasm_div_rem_i64_s(a: i64, b: i64) -> i64, i64 {
    let neg_a = a < 0;
    let neg_b = b < 0;
    let ua: u64 = if neg_a { 0 - (a as! u64) } else { a as! u64 };
    let ub: u64 = if neg_b { 0 - (b as! u64) } else { b as! u64 };
    let uq = ua / ub;
    let ur = ua % ub;
    let q = if neg_a != neg_b { (0 - uq) as! i64 } else { uq as! i64 };
    let r = if neg_a { (0 - ur) as! i64 } else { ur as! i64 };
    return q, r;
}

// Dispatches an imported WASI Preview 1 host function call.
fn dispatch_import_call(inst: Instance&, mod: const Module&, imp_idx: u32) -> TrapCode {
    guard imp_idx < mod.import_funcs.len else {
        return TrapCode.InvalidFunctionIndex;
    }
    let imp = mod.import_funcs[imp_idx as i64];
    guard imp.module_name[..] == "wasi_snapshot_preview1" else {
        return TrapCode.HostTrap;
    }

    let name = imp.field_name[..];
    if name == "fd_write" {
        let nwritten_ptr, t1 = pop(inst.vs); guard t1 == TrapCode.None else { return t1; }
        let iovs_len, t2 = pop(inst.vs); guard t2 == TrapCode.None else { return t2; }
        let iovs_ptr, t3 = pop(inst.vs); guard t3 == TrapCode.None else { return t3; }
        let fd, t4 = pop(inst.vs); guard t4 == TrapCode.None else { return t4; }
        let ret = wasi_fd_write(
            inst.wasi, inst.mem, as_i32(fd), as_i32(iovs_ptr), as_i32(iovs_len), as_i32(nwritten_ptr),
        );
        return push(inst.vs, val_i32(ret));
    }
    if name == "proc_exit" {
        let exit_code, t = pop(inst.vs); guard t == TrapCode.None else { return t; }
        wasi_proc_exit(inst.wasi, as_i32(exit_code));
        return TrapCode.WasiExit;
    }
    if name == "clock_time_get" {
        let time_ptr, t1 = pop(inst.vs); guard t1 == TrapCode.None else { return t1; }
        let precision, t2 = pop(inst.vs); guard t2 == TrapCode.None else { return t2; }
        let clock_id, t3 = pop(inst.vs); guard t3 == TrapCode.None else { return t3; }
        let ret = wasi_clock_time_get(inst.mem, as_i32(clock_id), as_i64(precision), as_i32(time_ptr));
        return push(inst.vs, val_i32(ret));
    }
    if name == "random_get" {
        let buf_len, t1 = pop(inst.vs); guard t1 == TrapCode.None else { return t1; }
        let buf_ptr, t2 = pop(inst.vs); guard t2 == TrapCode.None else { return t2; }
        let ret = wasi_random_get(inst.wasi, inst.mem, as_i32(buf_ptr), as_i32(buf_len));
        return push(inst.vs, val_i32(ret));
    }
    if name == "environ_sizes_get" {
        let buf_size_ptr, t1 = pop(inst.vs); guard t1 == TrapCode.None else { return t1; }
        let count_ptr, t2 = pop(inst.vs); guard t2 == TrapCode.None else { return t2; }
        let ret = wasi_environ_sizes_get(inst.wasi, inst.mem, as_i32(count_ptr), as_i32(buf_size_ptr));
        return push(inst.vs, val_i32(ret));
    }
    if name == "environ_get" {
        let environ_buf, t1 = pop(inst.vs); guard t1 == TrapCode.None else { return t1; }
        let environ_ptrs, t2 = pop(inst.vs); guard t2 == TrapCode.None else { return t2; }
        let ret = wasi_environ_get(inst.wasi, inst.mem, as_i32(environ_ptrs), as_i32(environ_buf));
        return push(inst.vs, val_i32(ret));
    }
    if name == "args_sizes_get" {
        let buf_size_ptr, t1 = pop(inst.vs); guard t1 == TrapCode.None else { return t1; }
        let argc_ptr, t2 = pop(inst.vs); guard t2 == TrapCode.None else { return t2; }
        let ret = wasi_args_sizes_get(inst.wasi, inst.mem, as_i32(argc_ptr), as_i32(buf_size_ptr));
        return push(inst.vs, val_i32(ret));
    }
    if name == "args_get" {
        let argv_buf, t1 = pop(inst.vs); guard t1 == TrapCode.None else { return t1; }
        let argv_ptrs, t2 = pop(inst.vs); guard t2 == TrapCode.None else { return t2; }
        let ret = wasi_args_get(inst.wasi, inst.mem, as_i32(argv_ptrs), as_i32(argv_buf));
        return push(inst.vs, val_i32(ret));
    }
    if name == "fd_fdstat_get" {
        let stat_ptr, t1 = pop(inst.vs); guard t1 == TrapCode.None else { return t1; }
        let fd, t2 = pop(inst.vs); guard t2 == TrapCode.None else { return t2; }
        let ret = wasi_fd_fdstat_get(inst.mem, as_i32(fd), as_i32(stat_ptr));
        return push(inst.vs, val_i32(ret));
    }
    if name == "fd_read" {
        let nread_ptr, t1 = pop(inst.vs); guard t1 == TrapCode.None else { return t1; }
        let iovs_len, t2 = pop(inst.vs); guard t2 == TrapCode.None else { return t2; }
        let iovs_ptr, t3 = pop(inst.vs); guard t3 == TrapCode.None else { return t3; }
        let fd, t4 = pop(inst.vs); guard t4 == TrapCode.None else { return t4; }
        let ret = wasi_fd_read(
            inst.wasi, inst.mem, as_i32(fd), as_i32(iovs_ptr), as_i32(iovs_len), as_i32(nread_ptr),
        );
        return push(inst.vs, val_i32(ret));
    }
    if name == "fd_close" {
        let fd, t1 = pop(inst.vs); guard t1 == TrapCode.None else { return t1; }
        return push(inst.vs, val_i32(wasi_fd_close(as_i32(fd))));
    }
    if name == "fd_seek" {
        let newoffset_ptr, t1 = pop(inst.vs); guard t1 == TrapCode.None else { return t1; }
        let whence, t2 = pop(inst.vs); guard t2 == TrapCode.None else { return t2; }
        let offset, t3 = pop(inst.vs); guard t3 == TrapCode.None else { return t3; }
        let fd, t4 = pop(inst.vs); guard t4 == TrapCode.None else { return t4; }
        let ret = wasi_fd_seek(as_i32(fd), as_i64(offset), as_i32(whence), as_i32(newoffset_ptr));
        return push(inst.vs, val_i32(ret));
    }
    if name == "poll_oneoff" {
        let nevents_ptr, t1 = pop(inst.vs); guard t1 == TrapCode.None else { return t1; }
        let nsubscriptions, t2 = pop(inst.vs); guard t2 == TrapCode.None else { return t2; }
        let out_ptr, t3 = pop(inst.vs); guard t3 == TrapCode.None else { return t3; }
        let in_ptr, t4 = pop(inst.vs); guard t4 == TrapCode.None else { return t4; }
        let ret = wasi_poll_oneoff(as_i32(in_ptr), as_i32(out_ptr), as_i32(nsubscriptions), as_i32(nevents_ptr));
        return push(inst.vs, val_i32(ret));
    }
    if name == "sock_recv" {
        let ro_flags_ptr, t1 = pop(inst.vs); guard t1 == TrapCode.None else { return t1; }
        let ro_datalen_ptr, t2 = pop(inst.vs); guard t2 == TrapCode.None else { return t2; }
        let ri_flags, t3 = pop(inst.vs); guard t3 == TrapCode.None else { return t3; }
        let ri_data_len, t4 = pop(inst.vs); guard t4 == TrapCode.None else { return t4; }
        let ri_data_ptr, t5 = pop(inst.vs); guard t5 == TrapCode.None else { return t5; }
        let fd, t6 = pop(inst.vs); guard t6 == TrapCode.None else { return t6; }
        let ret = wasi_sock_recv(
            as_i32(fd), as_i32(ri_data_ptr), as_i32(ri_data_len),
            as_i32(ri_flags), as_i32(ro_datalen_ptr), as_i32(ro_flags_ptr),
        );
        return push(inst.vs, val_i32(ret));
    }
    if name == "sock_send" {
        let so_datalen_ptr, t1 = pop(inst.vs); guard t1 == TrapCode.None else { return t1; }
        let si_flags, t2 = pop(inst.vs); guard t2 == TrapCode.None else { return t2; }
        let si_data_len, t3 = pop(inst.vs); guard t3 == TrapCode.None else { return t3; }
        let si_data_ptr, t4 = pop(inst.vs); guard t4 == TrapCode.None else { return t4; }
        let fd, t5 = pop(inst.vs); guard t5 == TrapCode.None else { return t5; }
        let ret = wasi_sock_send(
            as_i32(fd), as_i32(si_data_ptr), as_i32(si_data_len), as_i32(si_flags), as_i32(so_datalen_ptr),
        );
        return push(inst.vs, val_i32(ret));
    }
    if name == "sock_shutdown" {
        let how, t1 = pop(inst.vs); guard t1 == TrapCode.None else { return t1; }
        let fd, t2 = pop(inst.vs); guard t2 == TrapCode.None else { return t2; }
        return push(inst.vs, val_i32(wasi_sock_shutdown(as_i32(fd), as_i32(how))));
    }
    return TrapCode.HostTrap;
}

// Performs an O(1) structured control-flow branch using precomputed jump targets in `ControlFrame`.
fn perform_branch(inst: Instance&, label_depth: u32, ip: i64&) -> TrapCode {
    let target_frame, err = peek(inst.cs, label_depth);
    guard err == TrapCode.None else { return err; }

    let count = target_frame.arity as i64;
    guard count <= 64 else { return TrapCode.ValueStackExhausted; }

    var result_vals: Val[64] = [Val { .. }; 64];
    var r = count - 1;
    while r >= 0 {
        let v, t = pop(inst.vs);
        guard t == TrapCode.None else { return t; }
        result_vals[r] = v;
        r -= 1;
    }

    reset(inst.vs, target_frame.value_stack_height);
    for i in count {
        let t = push(inst.vs, result_vals[i]);
        guard t == TrapCode.None else { return t; }
    }

    if target_frame.is_loop {
        ip = target_frame.start_ip;
        unwind_to(inst.cs, inst.cs.top - label_depth);
    } else {
        ip = target_frame.end_ip;
        unwind_to(inst.cs, inst.cs.top - label_depth - 1);
    }
    return TrapCode.None;
}

// Allocates a `CallFrame`, transfers parameters to local slots, and pushes the function body block.
fn push_call_frame(inst: Instance&, mod: const Module&, raw_func_idx: u32) -> TrapCode {
    guard raw_func_idx >= mod.import_func_count else { return TrapCode.InvalidFunctionIndex; }
    let internal_idx = (raw_func_idx - mod.import_func_count) as i64;
    guard internal_idx >= 0 && internal_idx < mod.funcs.len else {
        return TrapCode.InvalidFunctionIndex;
    }

    let fn_body = mod.funcs[internal_idx];
    guard fn_body.type_idx < mod.types.len else { return TrapCode.InvalidTypeIndex; }
    let fn_type = mod.types[fn_body.type_idx as i64];

    guard inst.call_stack.top < inst.call_stack.max_cap else { return TrapCode.CallStackExhausted; }

    let local_base = inst.locals.top;
    let param_count = fn_type.param_len as i64;
    let total_locals = param_count + fn_body.total_locals;
    let trap_res = reserve_locals(inst.locals, local_base + total_locals);
    guard trap_res == TrapCode.None else { return trap_res; }

    var p_idx = param_count - 1;
    while p_idx >= 0 {
        let arg_val, trap_p = pop(inst.vs);
        guard trap_p == TrapCode.None else { return trap_p; }
        inst.locals.locals[local_base + p_idx] = arg_val;
        p_idx -= 1;
    }

    var cur_local = local_base + param_count;
    let l_start = fn_body.local_start as i64;
    for g in fn_body.local_decl_len as i64 {
        let grp = mod.local_decls[l_start + g];
        let default_val = match grp.val_type {
            I32 => val_i32(0),
            I64 => val_i64(0),
            F32 => val_f32(0.0),
            F64 => val_f64(0.0),
            V128 => val_v128(0, 0),
            FuncRef => val_null_ref(ValType.FuncRef),
            ExternRef => val_null_ref(ValType.ExternRef),
            _ => val_i32(0),
        };
        for _ in grp.count as i64 {
            inst.locals.locals[cur_local] = default_val;
            cur_local += 1;
        }
    }
    inst.locals.top = local_base + total_locals;

    let call_frame = CallFrame {
        func_idx:           raw_func_idx,
        ip:                 0,
        return_ip:          0,
        local_base:         local_base,
        local_count:        total_locals,
        value_stack_base:   inst.vs.top,
        control_stack_base: inst.cs.top,
        result_count:       fn_type.result_len,
    };
    let trap_cf = push(inst.call_stack, call_frame);
    if trap_cf != TrapCode.None {
        inst.locals.top = local_base;
        return trap_cf;
    }

    let body_block = ControlFrame {
        is_loop:            false,
        start_ip:           0,
        end_ip:             fn_body.code_len,
        else_ip:            -1,
        value_stack_height: inst.vs.top,
        params_arity:       0,
        arity:              fn_type.result_len,
    };
    let trap_ctrl = push(inst.cs, body_block);
    if trap_ctrl != TrapCode.None {
        let _, _ = pop(inst.call_stack);
        inst.locals.top = local_base;
        return trap_ctrl;
    }
    return TrapCode.None;
}

// Pops the active `CallFrame`, preserves return values, and restores caller stacks.
fn pop_call_frame(inst: Instance&) -> TrapCode {
    guard inst.call_stack.top > 0 else { return TrapCode.CallStackExhausted; }
    let frame = inst.call_stack.frames[inst.call_stack.top - 1];
    let res_cnt = frame.result_count as i64;
    guard res_cnt <= 64 else { return TrapCode.ValueStackExhausted; }

    var results: Val[64] = [Val { .. }; 64];
    var r = res_cnt - 1;
    while r >= 0 {
        let v, t = pop(inst.vs);
        guard t == TrapCode.None else { return t; }
        results[r] = v;
        r -= 1;
    }

    reset(inst.vs, frame.value_stack_base);
    for i in res_cnt {
        let t = push(inst.vs, results[i]);
        guard t == TrapCode.None else { return t; }
    }

    unwind_to(inst.cs, frame.control_stack_base);
    inst.locals.top = frame.local_base;
    let _, _ = pop(inst.call_stack);
    return TrapCode.None;
}

// Unwinds all execution stacks cleanly back to `entry_depth` after any runtime trap.
fn unwind_instance_to_depth(inst: Instance&, entry_depth: i64) {
    while inst.call_stack.top > entry_depth {
        let frame = inst.call_stack.frames[inst.call_stack.top - 1];
        unwind_to(inst.cs, frame.control_stack_base);
        reset(inst.vs, frame.value_stack_base);
        inst.locals.top = frame.local_base;
        let _, _ = pop(inst.call_stack);
    }
}

fn finish_branch_step(inst: Instance&, frame_idx: i64, label_depth: u32, ip: i64&) -> TrapCode {
    let trap_br = perform_branch(inst, label_depth, ip);
    guard trap_br == TrapCode.None else { return trap_br; }
    let frame = inst.call_stack.frames[frame_idx];
    if inst.cs.top <= frame.control_stack_base {
        return pop_call_frame(inst);
    }
    inst.call_stack.frames[frame_idx].ip = ip;
    return TrapCode.None;
}

fn execute_control_op(
    inst:      Instance&,
    mod:       const Module&,
    fn_body:   const FunctionBody&,
    frame_idx: i64,
    op:        u8,
    code:      const u8[:],
    ip:        i64&,
) -> TrapCode {
    if op == OP_UNREACHABLE {
        return TrapCode.Unreachable;
    }
    if op == OP_NOP {
        inst.call_stack.frames[frame_idx].ip = ip;
        return TrapCode.None;
    }
    if op == OP_BLOCK || op == OP_LOOP {
        let p_arity, r_arity, ok_bt = parse_block_type(mod, code, ip);
        guard ok_bt else { return TrapCode.InvalidCodeBody; }
        let je, ok_je = find_jump_entry(mod, fn_body, ip as! u32);
        guard ok_je else { return TrapCode.InvalidCodeBody; }
        guard inst.vs.top >= p_arity else { return TrapCode.ValueStackUnderflow; }

        let is_loop = op == OP_LOOP;
        let blk = ControlFrame {
            is_loop:            is_loop,
            start_ip:           ip,
            end_ip:             je.end_ip,
            else_ip:            je.else_ip,
            value_stack_height: inst.vs.top - p_arity,
            params_arity:       p_arity,
            arity:              if is_loop { p_arity } else { r_arity },
        };
        let t = push(inst.cs, blk);
        guard t == TrapCode.None else { return t; }
        inst.call_stack.frames[frame_idx].ip = ip;
        return TrapCode.None;
    }
    if op == OP_IF {
        let cond_val, t_c = pop(inst.vs);
        guard t_c == TrapCode.None else { return t_c; }
        let p_arity, r_arity, ok_bt = parse_block_type(mod, code, ip);
        guard ok_bt else { return TrapCode.InvalidCodeBody; }
        let je, ok_je = find_jump_entry(mod, fn_body, ip as! u32);
        guard ok_je else { return TrapCode.InvalidCodeBody; }
        guard inst.vs.top >= p_arity else { return TrapCode.ValueStackUnderflow; }

        if as_i32(cond_val) == 0 {
            if je.else_ip >= 0 {
                let if_blk = ControlFrame {
                    is_loop:            false,
                    start_ip:           ip,
                    end_ip:             je.end_ip,
                    else_ip:            je.else_ip,
                    value_stack_height: inst.vs.top - p_arity,
                    params_arity:       p_arity,
                    arity:              r_arity,
                };
                let t = push(inst.cs, if_blk);
                guard t == TrapCode.None else { return t; }
                inst.call_stack.frames[frame_idx].ip = je.else_ip;
            } else {
                inst.call_stack.frames[frame_idx].ip = je.end_ip;
            }
            return TrapCode.None;
        }

        let if_blk = ControlFrame {
            is_loop:            false,
            start_ip:           ip,
            end_ip:             je.end_ip,
            else_ip:            je.else_ip,
            value_stack_height: inst.vs.top - p_arity,
            params_arity:       p_arity,
            arity:              r_arity,
        };
        let t = push(inst.cs, if_blk);
        guard t == TrapCode.None else { return t; }
        inst.call_stack.frames[frame_idx].ip = ip;
        return TrapCode.None;
    }
    if op == OP_ELSE {
        let blk, t_p = pop(inst.cs);
        guard t_p == TrapCode.None else { return t_p; }
        inst.call_stack.frames[frame_idx].ip = blk.end_ip;
        return TrapCode.None;
    }
    if op == OP_END {
        let frame = inst.call_stack.frames[frame_idx];
        if inst.cs.top <= frame.control_stack_base + 1 {
            return pop_call_frame(inst);
        }
        let _, t_blk = pop(inst.cs);
        guard t_blk == TrapCode.None else { return t_blk; }
        inst.call_stack.frames[frame_idx].ip = ip;
        return TrapCode.None;
    }
    if op == OP_BR {
        let label_depth, ok_ld = decode_u32_leb(code, ip);
        guard ok_ld else { return TrapCode.InvalidCodeBody; }
        return finish_branch_step(inst, frame_idx, label_depth, ip);
    }
    if op == OP_BR_IF {
        let label_depth, ok_ld = decode_u32_leb(code, ip);
        guard ok_ld else { return TrapCode.InvalidCodeBody; }
        let cond_val, t_c = pop(inst.vs);
        guard t_c == TrapCode.None else { return t_c; }
        if as_i32(cond_val) != 0 {
            return finish_branch_step(inst, frame_idx, label_depth, ip);
        }
        inst.call_stack.frames[frame_idx].ip = ip;
        return TrapCode.None;
    }
    if op == OP_BR_TABLE {
        let count, ok_c = decode_u32_leb(code, ip);
        guard ok_c else { return TrapCode.InvalidCodeBody; }
        let idx_val, t_idx = pop(inst.vs);
        guard t_idx == TrapCode.None else { return t_idx; }
        let target_idx = as_u32(idx_val);

        var chosen_depth: u32 = 0;
        var chosen = false;
        for i in count as i64 {
            let depth, ok_d = decode_u32_leb(code, ip);
            guard ok_d else { return TrapCode.InvalidCodeBody; }
            if (i as! u32) == target_idx {
                chosen_depth = depth;
                chosen = true;
            }
        }
        let default_depth, ok_def = decode_u32_leb(code, ip);
        guard ok_def else { return TrapCode.InvalidCodeBody; }
        if !chosen { chosen_depth = default_depth; }
        return finish_branch_step(inst, frame_idx, chosen_depth, ip);
    }
    if op == OP_RETURN {
        return pop_call_frame(inst);
    }
    if op == OP_CALL {
        let target_func, ok_tf = decode_u32_leb(code, ip);
        guard ok_tf else { return TrapCode.InvalidCodeBody; }
        if target_func < mod.import_func_count {
            let trap_call = dispatch_import_call(inst, mod, target_func);
            guard trap_call == TrapCode.None else { return trap_call; }
            inst.call_stack.frames[frame_idx].ip = ip;
            return TrapCode.None;
        }
        inst.call_stack.frames[frame_idx].ip = ip;
        return push_call_frame(inst, mod, target_func);
    }
    if op == OP_CALL_INDIRECT {
        let type_idx, ok_ti = decode_u32_leb(code, ip);
        let table_idx, ok_tbl = decode_u32_leb(code, ip);
        guard ok_ti && ok_tbl else { return TrapCode.InvalidCodeBody; }
        guard table_idx == 0 else { return TrapCode.InvalidTableIndex; }

        let elem_idx_val, t_e = pop(inst.vs);
        guard t_e == TrapCode.None else { return t_e; }
        let target_func, t_get = table_get(inst.tbl, as_u32(elem_idx_val));
        guard t_get == TrapCode.None else { return t_get; }
        guard type_idx < mod.types.len else { return TrapCode.InvalidTypeIndex; }

        let expected_type = mod.types[type_idx as i64];
        let actual_type = if target_func < mod.import_func_count {
            mod.types[mod.import_funcs[target_func as i64].type_idx as i64]
        } else {
            mod.types[mod.funcs[(target_func - mod.import_func_count) as i64].type_idx as i64]
        };
        guard func_type_equals(mod.type_vals[..], expected_type, actual_type) else {
            return TrapCode.IndirectCallTypeMismatch;
        }

        if target_func < mod.import_func_count {
            let trap_call = dispatch_import_call(inst, mod, target_func);
            guard trap_call == TrapCode.None else { return trap_call; }
            inst.call_stack.frames[frame_idx].ip = ip;
            return TrapCode.None;
        }
        inst.call_stack.frames[frame_idx].ip = ip;
        return push_call_frame(inst, mod, target_func);
    }
    return TrapCode.UnsupportedOpcode;
}

// Executes a WebAssembly function using a stackless iterative interpreter with fuel metering.
fn execute_function(inst: Instance&, mod: const Module&, raw_func_idx: u32) -> TrapCode {
    if raw_func_idx < mod.import_func_count {
        return dispatch_import_call(inst, mod, raw_func_idx);
    }

    let entry_depth = inst.call_stack.top;
    let trap_init = push_call_frame(inst, mod, raw_func_idx);
    guard trap_init == TrapCode.None else { return trap_init; }

    while inst.call_stack.top > entry_depth {
        if inst.fuel_enabled {
            if inst.fuel_remaining == 0 {
                unwind_instance_to_depth(inst, entry_depth);
                return TrapCode.OutOfFuel;
            }
            inst.fuel_remaining -= 1;
        }

        let frame_idx = inst.call_stack.top - 1;
        let cur_raw_func = inst.call_stack.frames[frame_idx].func_idx;
        let internal_idx = (cur_raw_func - mod.import_func_count) as i64;
        let fn_body = mod.funcs[internal_idx];
        let code = func_code_slice(mod, fn_body);
        var ip = inst.call_stack.frames[frame_idx].ip;

        if ip >= code.len {
            let trap_ret = pop_call_frame(inst);
            if trap_ret != TrapCode.None {
                unwind_instance_to_depth(inst, entry_depth);
                return trap_ret;
            }
            continue;
        }

        let op = code[ip];
        ip += 1;

        var trap = TrapCode.None;
        if op <= OP_CALL_INDIRECT {
            trap = execute_control_op(inst, mod, fn_body, frame_idx, op, code, ip);
        } else if op >= OP_I32_LOAD && op <= OP_I64_STORE32 {
            trap = execute_memory_op(inst, op, code, ip);
            if trap == TrapCode.None { inst.call_stack.frames[frame_idx].ip = ip; }
        } else if op == OP_PREFIX_FC {
            trap = execute_fc_op(inst, mod, code, ip);
            if trap == TrapCode.None { inst.call_stack.frames[frame_idx].ip = ip; }
        } else if op == OP_PREFIX_FD {
            trap = execute_fd_simd_op(inst, code, ip);
            if trap == TrapCode.None { inst.call_stack.frames[frame_idx].ip = ip; }
        } else if op >= OP_I32_EQZ && op <= OP_I64_EXTEND32_S {
            trap = execute_numeric_op(inst, op);
            if trap == TrapCode.None { inst.call_stack.frames[frame_idx].ip = ip; }
        } else {
            trap = execute_misc_op(inst, mod, frame_idx, op, code, ip);
            if trap == TrapCode.None { inst.call_stack.frames[frame_idx].ip = ip; }
        }

        if trap != TrapCode.None {
            unwind_instance_to_depth(inst, entry_depth);
            return trap;
        }
    }
    return TrapCode.None;
}

// Parametric, variable, table, constant, memory size/grow, and reference instructions.
fn execute_misc_op(
    inst:      Instance&,
    mod:       const Module&,
    frame_idx: i64,
    op:        u8,
    code:      const u8[:],
    ip:        i64&,
) -> TrapCode {
    if op == OP_DROP {
        let _, t = pop(inst.vs);
        return t;
    }
    if op == OP_SELECT || op == OP_SELECT_TYPED {
        if op == OP_SELECT_TYPED {
            let cnt, ok_c = decode_u32_leb(code, ip);
            guard ok_c && cnt == 1 && ip < code.len else { return TrapCode.InvalidCodeBody; }
            ip += 1;
        }
        let c, t1 = pop(inst.vs); guard t1 == TrapCode.None else { return t1; }
        let v2, t2 = pop(inst.vs); guard t2 == TrapCode.None else { return t2; }
        let v1, t3 = pop(inst.vs); guard t3 == TrapCode.None else { return t3; }
        return push(inst.vs, if as_i32(c) != 0 { v1 } else { v2 });
    }
    if op == OP_LOCAL_GET {
        let l_idx, ok_l = decode_u32_leb(code, ip);
        guard ok_l else { return TrapCode.InvalidCodeBody; }
        let frame = inst.call_stack.frames[frame_idx];
        let v, t = get_local(inst.locals, frame.local_base, l_idx, frame.local_count);
        guard t == TrapCode.None else { return t; }
        return push(inst.vs, v);
    }
    if op == OP_LOCAL_SET {
        let l_idx, ok_l = decode_u32_leb(code, ip);
        guard ok_l else { return TrapCode.InvalidCodeBody; }
        let v, t = pop(inst.vs); guard t == TrapCode.None else { return t; }
        let frame = inst.call_stack.frames[frame_idx];
        return set_local(inst.locals, frame.local_base, l_idx, frame.local_count, v);
    }
    if op == OP_LOCAL_TEE {
        let l_idx, ok_l = decode_u32_leb(code, ip);
        guard ok_l else { return TrapCode.InvalidCodeBody; }
        let v, t = peek(inst.vs); guard t == TrapCode.None else { return t; }
        let frame = inst.call_stack.frames[frame_idx];
        return set_local(inst.locals, frame.local_base, l_idx, frame.local_count, v);
    }
    if op == OP_GLOBAL_GET {
        let g_idx, ok_g = decode_u32_leb(code, ip);
        guard ok_g else { return TrapCode.InvalidCodeBody; }
        guard g_idx < inst.globals.len else { return TrapCode.InvalidGlobalIndex; }
        return push(inst.vs, inst.globals[g_idx as i64]);
    }
    if op == OP_GLOBAL_SET {
        let g_idx, ok_g = decode_u32_leb(code, ip);
        guard ok_g else { return TrapCode.InvalidCodeBody; }
        guard g_idx < inst.globals.len else { return TrapCode.InvalidGlobalIndex; }
        guard mod.globals[g_idx as i64].global_type.is_mut else { return TrapCode.ImmutableGlobal; }
        let v, t = pop(inst.vs); guard t == TrapCode.None else { return t; }
        inst.globals[g_idx as i64] = v;
        return TrapCode.None;
    }
    if op == OP_TABLE_GET {
        let t_idx, ok_t = decode_u32_leb(code, ip);
        guard ok_t && t_idx == 0 else { return TrapCode.InvalidTableIndex; }
        let idx_v, t1 = pop(inst.vs); guard t1 == TrapCode.None else { return t1; }
        let raw_ref, t2 = table_get_raw(inst.tbl, as_u32(idx_v));
        guard t2 == TrapCode.None else { return t2; }
        return push(inst.vs, Val { kind: inst.tbl.elem_type, bits: raw_ref });
    }
    if op == OP_TABLE_SET {
        let t_idx, ok_t = decode_u32_leb(code, ip);
        guard ok_t && t_idx == 0 else { return TrapCode.InvalidTableIndex; }
        let ref_v, t1 = pop(inst.vs); guard t1 == TrapCode.None else { return t1; }
        let idx_v, t2 = pop(inst.vs); guard t2 == TrapCode.None else { return t2; }
        return table_set(inst.tbl, as_u32(idx_v), as_u32(ref_v));
    }
    if op == OP_MEMORY_SIZE {
        guard ip < code.len && code[ip] == 0x00 else { return TrapCode.InvalidMemoryIndex; }
        ip += 1;
        return push(inst.vs, val_u32(memory_size(inst.mem)));
    }
    if op == OP_MEMORY_GROW {
        guard ip < code.len && code[ip] == 0x00 else { return TrapCode.InvalidMemoryIndex; }
        ip += 1;
        let delta, t = pop(inst.vs); guard t == TrapCode.None else { return t; }
        return push(inst.vs, val_i32(memory_grow(inst.mem, as_u32(delta))));
    }
    if op == OP_I32_CONST {
        let val, ok_c = decode_i32_leb(code, ip);
        guard ok_c else { return TrapCode.InvalidCodeBody; }
        return push(inst.vs, val_i32(val));
    }
    if op == OP_I64_CONST {
        let val, ok_c = decode_i64_leb(code, ip);
        guard ok_c else { return TrapCode.InvalidCodeBody; }
        return push(inst.vs, val_i64(val));
    }
    if op == OP_F32_CONST {
        guard ip + 4 <= code.len else { return TrapCode.InvalidCodeBody; }
        let u = core::read_le_u32(code, ip);
        ip += 4;
        return push(inst.vs, Val { kind: ValType.F32, bits: u });
    }
    if op == OP_F64_CONST {
        guard ip + 8 <= code.len else { return TrapCode.InvalidCodeBody; }
        let u = core::read_le_u64(code, ip);
        ip += 8;
        return push(inst.vs, Val { kind: ValType.F64, bits: u });
    }
    if op == OP_REF_NULL {
        guard ip < code.len else { return TrapCode.InvalidCodeBody; }
        let vt, ok_vt = parse_val_type(code[ip]);
        ip += 1;
        guard ok_vt && (vt == ValType.FuncRef || vt == ValType.ExternRef) else {
            return TrapCode.InvalidCodeBody;
        }
        return push(inst.vs, val_null_ref(vt));
    }
    if op == OP_REF_IS_NULL {
        let v, t = pop(inst.vs); guard t == TrapCode.None else { return t; }
        let is_null = as_u32(v) == (REF_NULL_BITS as! u32);
        return push(inst.vs, val_i32(if is_null { 1 } else { 0 }));
    }
    if op == OP_REF_FUNC {
        let f_idx, ok_f = decode_u32_leb(code, ip);
        guard ok_f else { return TrapCode.InvalidCodeBody; }
        return push(inst.vs, val_funcref(f_idx));
    }
    return TrapCode.UnsupportedOpcode;
}

// Memory load/store dispatcher using 64-bit effective addresses (prevents u32 wraparound).
fn execute_memory_op(inst: Instance&, op: u8, code: const u8[:], ip: i64&) -> TrapCode {
    let _, ok_a = decode_u32_leb(code, ip); guard ok_a else { return TrapCode.InvalidCodeBody; }
    let offset, ok_o = decode_u32_leb(code, ip); guard ok_o else { return TrapCode.InvalidCodeBody; }

    if op >= OP_I32_STORE && op <= OP_I64_STORE32 {
        let val_to_store, t1 = pop(inst.vs); guard t1 == TrapCode.None else { return t1; }
        let base_val, t2 = pop(inst.vs); guard t2 == TrapCode.None else { return t2; }
        let eff_addr = (as_u32(base_val) as u64) + offset;

        return match op {
            OP_I32_STORE => store_u32_le(inst.mem, eff_addr, as_u32(val_to_store)),
            OP_I64_STORE => store_u64_le(inst.mem, eff_addr, as_u64(val_to_store)),
            OP_F32_STORE => store_u32_le(inst.mem, eff_addr, as_u32(val_to_store)),
            OP_F64_STORE => store_u64_le(inst.mem, eff_addr, as_u64(val_to_store)),
            OP_I32_STORE8 => store_u8(inst.mem, eff_addr, (as_u32(val_to_store) & 0xFF) as! u8),
            OP_I32_STORE16 => store_u16_le(inst.mem, eff_addr, (as_u32(val_to_store) & 0xFFFF) as! u16),
            OP_I64_STORE8 => store_u8(inst.mem, eff_addr, (as_u64(val_to_store) & 0xFF) as! u8),
            OP_I64_STORE16 => store_u16_le(inst.mem, eff_addr, (as_u64(val_to_store) & 0xFFFF) as! u16),
            OP_I64_STORE32 => store_u32_le(inst.mem, eff_addr, (as_u64(val_to_store) & 0xFFFFFFFF) as! u32),
            _ => TrapCode.UnsupportedOpcode,
        };
    }

    let base_val, t = pop(inst.vs); guard t == TrapCode.None else { return t; }
    let eff_addr = (as_u32(base_val) as u64) + offset;

    if op == OP_I32_LOAD {
        let v, tr = load_i32(inst.mem, eff_addr); guard tr == TrapCode.None else { return tr; }
        return push(inst.vs, val_i32(v));
    }
    if op == OP_I64_LOAD {
        let v, tr = load_i64(inst.mem, eff_addr); guard tr == TrapCode.None else { return tr; }
        return push(inst.vs, val_i64(v));
    }
    if op == OP_F32_LOAD {
        let u, tr = load_u32_le(inst.mem, eff_addr); guard tr == TrapCode.None else { return tr; }
        return push(inst.vs, Val { kind: ValType.F32, bits: u });
    }
    if op == OP_F64_LOAD {
        let u, tr = load_u64_le(inst.mem, eff_addr); guard tr == TrapCode.None else { return tr; }
        return push(inst.vs, Val { kind: ValType.F64, bits: u });
    }
    if op == OP_I32_LOAD8_S {
        let v, tr = load_i8_s(inst.mem, eff_addr); guard tr == TrapCode.None else { return tr; }
        return push(inst.vs, val_i32(v));
    }
    if op == OP_I32_LOAD8_U {
        let v, tr = load_u8(inst.mem, eff_addr); guard tr == TrapCode.None else { return tr; }
        return push(inst.vs, val_u32(v));
    }
    if op == OP_I32_LOAD16_S {
        let v, tr = load_i16_s(inst.mem, eff_addr); guard tr == TrapCode.None else { return tr; }
        return push(inst.vs, val_i32(v));
    }
    if op == OP_I32_LOAD16_U {
        let v, tr = load_u16_le(inst.mem, eff_addr); guard tr == TrapCode.None else { return tr; }
        return push(inst.vs, val_u32(v));
    }
    if op == OP_I64_LOAD8_S {
        let v, tr = load_i8_s(inst.mem, eff_addr); guard tr == TrapCode.None else { return tr; }
        return push(inst.vs, val_i64(v));
    }
    if op == OP_I64_LOAD8_U {
        let v, tr = load_u8(inst.mem, eff_addr); guard tr == TrapCode.None else { return tr; }
        return push(inst.vs, val_u64(v));
    }
    if op == OP_I64_LOAD16_S {
        let v, tr = load_i16_s(inst.mem, eff_addr); guard tr == TrapCode.None else { return tr; }
        return push(inst.vs, val_i64(v));
    }
    if op == OP_I64_LOAD16_U {
        let v, tr = load_u16_le(inst.mem, eff_addr); guard tr == TrapCode.None else { return tr; }
        return push(inst.vs, val_u64(v));
    }
    if op == OP_I64_LOAD32_S {
        let v, tr = load_i32(inst.mem, eff_addr); guard tr == TrapCode.None else { return tr; }
        return push(inst.vs, val_i64(v));
    }
    if op == OP_I64_LOAD32_U {
        let v, tr = load_u32_le(inst.mem, eff_addr); guard tr == TrapCode.None else { return tr; }
        return push(inst.vs, val_u64(v));
    }
    return TrapCode.UnsupportedOpcode;
}

// Prefix 0xFC dispatcher (Non-trapping float-to-int & Bulk memory/table ops).
fn execute_fc_op(inst: Instance&, mod: const Module&, code: const u8[:], ip: i64&) -> TrapCode {
    let sub_op, ok_so = decode_u32_leb(code, ip);
    guard ok_so else { return TrapCode.InvalidCodeBody; }

    if sub_op == OP_FC_I32_TRUNC_SAT_F32_S {
        let v, t = pop(inst.vs); guard t == TrapCode.None else { return t; }
        return push(inst.vs, val_i32(native_trunc_sat_f32_s(as_f32(v))));
    }
    if sub_op == OP_FC_I32_TRUNC_SAT_F32_U {
        let v, t = pop(inst.vs); guard t == TrapCode.None else { return t; }
        return push(inst.vs, val_u32(native_trunc_sat_f32_u(as_f32(v))));
    }
    if sub_op == OP_FC_I32_TRUNC_SAT_F64_S {
        let v, t = pop(inst.vs); guard t == TrapCode.None else { return t; }
        return push(inst.vs, val_i32(native_trunc_sat_f64_s(as_f64(v))));
    }
    if sub_op == OP_FC_I32_TRUNC_SAT_F64_U {
        let v, t = pop(inst.vs); guard t == TrapCode.None else { return t; }
        return push(inst.vs, val_u32(native_trunc_sat_f64_u(as_f64(v))));
    }
    if sub_op == OP_FC_I64_TRUNC_SAT_F32_S {
        let v, t = pop(inst.vs); guard t == TrapCode.None else { return t; }
        return push(inst.vs, val_i64(native_trunc_sat_f32_s64(as_f32(v))));
    }
    if sub_op == OP_FC_I64_TRUNC_SAT_F32_U {
        let v, t = pop(inst.vs); guard t == TrapCode.None else { return t; }
        return push(inst.vs, val_u64(native_trunc_sat_f32_u64(as_f32(v))));
    }
    if sub_op == OP_FC_I64_TRUNC_SAT_F64_S {
        let v, t = pop(inst.vs); guard t == TrapCode.None else { return t; }
        return push(inst.vs, val_i64(native_trunc_sat_f64_s64(as_f64(v))));
    }
    if sub_op == OP_FC_I64_TRUNC_SAT_F64_U {
        let v, t = pop(inst.vs); guard t == TrapCode.None else { return t; }
        return push(inst.vs, val_u64(native_trunc_sat_f64_u64(as_f64(v))));
    }
    if sub_op == OP_FC_MEMORY_INIT {
        let data_idx, ok_di = decode_u32_leb(code, ip); guard ok_di else { return TrapCode.InvalidCodeBody; }
        guard ip < code.len && code[ip] == 0x00 else { return TrapCode.InvalidMemoryIndex; }
        ip += 1;

        let count_val, t1 = pop(inst.vs); guard t1 == TrapCode.None else { return t1; }
        let src_val, t2 = pop(inst.vs); guard t2 == TrapCode.None else { return t2; }
        let dst_val, t3 = pop(inst.vs); guard t3 == TrapCode.None else { return t3; }

        let count = as_u32(count_val);
        let src_offset = as_u32(src_val);
        let dst = as_u32(dst_val);
        guard data_idx < mod.data_segments.len else { return TrapCode.MemoryOutOfBounds; }
        if inst.data_dropped[data_idx as i64] {
            guard count == 0 && src_offset == 0 && check_bounds(inst.mem, dst, 0) else {
                return TrapCode.MemoryOutOfBounds;
            }
            return TrapCode.None;
        }

        let seg_bytes = data_segment_slice(mod, mod.data_segments[data_idx as i64]);
        let src_end = (src_offset as u64) + count;
        guard src_end <= (seg_bytes.len as u64) && check_bounds(inst.mem, dst, count) else {
            return TrapCode.MemoryOutOfBounds;
        }
        if count > 0 {
            let slice = seg_bytes[(src_offset as i64)..(src_end as i64)];
            gosling_mem_init(inst.mem.bytes[..], dst, slice, count);
        }
        return TrapCode.None;
    }
    if sub_op == OP_FC_DATA_DROP {
        let data_idx, ok_di = decode_u32_leb(code, ip); guard ok_di else { return TrapCode.InvalidCodeBody; }
        guard data_idx < inst.data_dropped.len else { return TrapCode.MemoryOutOfBounds; }
        inst.data_dropped[data_idx as i64] = true;
        return TrapCode.None;
    }
    if sub_op == OP_FC_MEMORY_COPY {
        guard ip + 2 <= code.len && code[ip] == 0x00 && code[ip + 1] == 0x00 else {
            return TrapCode.InvalidMemoryIndex;
        }
        ip += 2;
        let count_val, t1 = pop(inst.vs); guard t1 == TrapCode.None else { return t1; }
        let src_val, t2 = pop(inst.vs); guard t2 == TrapCode.None else { return t2; }
        let dst_val, t3 = pop(inst.vs); guard t3 == TrapCode.None else { return t3; }
        return memory_copy(inst.mem, as_u32(dst_val), as_u32(src_val), as_u32(count_val));
    }
    if sub_op == OP_FC_MEMORY_FILL {
        guard ip < code.len && code[ip] == 0x00 else { return TrapCode.InvalidMemoryIndex; }
        ip += 1;
        let count_val, t1 = pop(inst.vs); guard t1 == TrapCode.None else { return t1; }
        let fill_val, t2 = pop(inst.vs); guard t2 == TrapCode.None else { return t2; }
        let dst_val, t3 = pop(inst.vs); guard t3 == TrapCode.None else { return t3; }
        return memory_fill(inst.mem, as_u32(dst_val), (as_u32(fill_val) & 0xFF) as! u8, as_u32(count_val));
    }
    if sub_op == OP_FC_TABLE_INIT {
        let elem_idx, ok_ei = decode_u32_leb(code, ip); guard ok_ei else { return TrapCode.InvalidCodeBody; }
        let table_idx, ok_ti = decode_u32_leb(code, ip); guard ok_ti else { return TrapCode.InvalidCodeBody; }
        guard table_idx == 0 else { return TrapCode.InvalidTableIndex; }

        let count_val, t1 = pop(inst.vs); guard t1 == TrapCode.None else { return t1; }
        let src_val, t2 = pop(inst.vs); guard t2 == TrapCode.None else { return t2; }
        let dst_val, t3 = pop(inst.vs); guard t3 == TrapCode.None else { return t3; }

        let count = as_u32(count_val);
        let src_offset = as_u32(src_val);
        let dst = as_u32(dst_val);
        guard elem_idx < mod.elem_segments.len else { return TrapCode.TableOutOfBounds; }
        if inst.elem_dropped[elem_idx as i64] {
            guard count == 0 && src_offset == 0 && dst <= table_size(inst.tbl) else {
                return TrapCode.TableOutOfBounds;
            }
            return TrapCode.None;
        }

        let seg = mod.elem_segments[elem_idx as i64];
        let src_end = (src_offset as u64) + count;
        let dst_end = (dst as u64) + count;
        guard src_end <= seg.elem_len && dst_end <= table_size(inst.tbl) else {
            return TrapCode.TableOutOfBounds;
        }
        let base = (seg.elem_start as i64) + src_offset;
        for i in count as i64 {
            let t_set = table_set(inst.tbl, dst + (i as! u32), mod.elem_funcs[base + i]);
            guard t_set == TrapCode.None else { return t_set; }
        }
        return TrapCode.None;
    }
    if sub_op == OP_FC_ELEM_DROP {
        let elem_idx, ok_ei = decode_u32_leb(code, ip); guard ok_ei else { return TrapCode.InvalidCodeBody; }
        guard elem_idx < inst.elem_dropped.len else { return TrapCode.TableOutOfBounds; }
        inst.elem_dropped[elem_idx as i64] = true;
        return TrapCode.None;
    }
    if sub_op == OP_FC_TABLE_COPY {
        let dst_t, ok_dt = decode_u32_leb(code, ip); guard ok_dt else { return TrapCode.InvalidCodeBody; }
        let src_t, ok_st = decode_u32_leb(code, ip); guard ok_st else { return TrapCode.InvalidCodeBody; }
        guard dst_t == 0 && src_t == 0 else { return TrapCode.InvalidTableIndex; }
        let count_val, t1 = pop(inst.vs); guard t1 == TrapCode.None else { return t1; }
        let src_val, t2 = pop(inst.vs); guard t2 == TrapCode.None else { return t2; }
        let dst_val, t3 = pop(inst.vs); guard t3 == TrapCode.None else { return t3; }
        return table_copy(inst.tbl, as_u32(dst_val), as_u32(src_val), as_u32(count_val));
    }
    if sub_op == OP_FC_TABLE_GROW {
        let table_idx, ok_ti = decode_u32_leb(code, ip); guard ok_ti else { return TrapCode.InvalidCodeBody; }
        guard table_idx == 0 else { return TrapCode.InvalidTableIndex; }
        let delta_val, t1 = pop(inst.vs); guard t1 == TrapCode.None else { return t1; }
        let init_val, t2 = pop(inst.vs); guard t2 == TrapCode.None else { return t2; }
        return push(inst.vs, val_i32(table_grow(inst.tbl, as_u32(delta_val), as_u32(init_val))));
    }
    if sub_op == OP_FC_TABLE_SIZE {
        let table_idx, ok_ti = decode_u32_leb(code, ip); guard ok_ti else { return TrapCode.InvalidCodeBody; }
        guard table_idx == 0 else { return TrapCode.InvalidTableIndex; }
        return push(inst.vs, val_u32(table_size(inst.tbl)));
    }
    if sub_op == OP_FC_TABLE_FILL {
        let table_idx, ok_ti = decode_u32_leb(code, ip); guard ok_ti else { return TrapCode.InvalidCodeBody; }
        guard table_idx == 0 else { return TrapCode.InvalidTableIndex; }
        let count_val, t1 = pop(inst.vs); guard t1 == TrapCode.None else { return t1; }
        let val_item, t2 = pop(inst.vs); guard t2 == TrapCode.None else { return t2; }
        let dst_val, t3 = pop(inst.vs); guard t3 == TrapCode.None else { return t3; }
        return table_fill(inst.tbl, as_u32(dst_val), as_u32(val_item), as_u32(count_val));
    }
    return TrapCode.UnsupportedOpcode;
}

fn v128_i8x16_splat(val: i32) -> u64, u64 {
    let b = ((val as! u32) & 0xFF) as u64;
    let word = b | (b << 8) | (b << 16) | (b << 24) | (b << 32) | (b << 40) | (b << 48) | (b << 56);
    return word, word;
}

fn v128_i8x16_eq(lo1: u64, hi1: u64, lo2: u64, hi2: u64) -> u64, u64 {
    var res_lo: u64 = 0;
    var res_hi: u64 = 0;
    for i in 8 {
        let sh = (i as u64) * 8;
        if ((lo1 >> sh) & 0xFF) == ((lo2 >> sh) & 0xFF) { res_lo |= (0xFF as u64) << sh; }
        if ((hi1 >> sh) & 0xFF) == ((hi2 >> sh) & 0xFF) { res_hi |= (0xFF as u64) << sh; }
    }
    return res_lo, res_hi;
}

fn v128_i8x16_add_sub(lo1: u64, hi1: u64, lo2: u64, hi2: u64, is_sub: bool) -> u64, u64 {
    var res_lo: u64 = 0;
    var res_hi: u64 = 0;
    for i in 8 {
        let sh = (i as u64) * 8;
        let a_lo = ((lo1 >> sh) & 0xFF) as! u8;
        let b_lo = ((lo2 >> sh) & 0xFF) as! u8;
        let c_lo = if is_sub { a_lo - b_lo } else { a_lo + b_lo };
        res_lo |= (c_lo as u64) << sh;

        let a_hi = ((hi1 >> sh) & 0xFF) as! u8;
        let b_hi = ((hi2 >> sh) & 0xFF) as! u8;
        let c_hi = if is_sub { a_hi - b_hi } else { a_hi + b_hi };
        res_hi |= (c_hi as u64) << sh;
    }
    return res_lo, res_hi;
}

fn v128_i8x16_bitmask(lo: u64, hi: u64) -> u32 {
    var mask: u32 = 0;
    for i in 8 {
        let sh = (i as u64) * 8;
        if (((lo >> sh) & 0x80) != 0) { mask |= (1 as u32) << (i as! u32); }
        if (((hi >> sh) & 0x80) != 0) { mask |= (1 as u32) << ((i + 8) as! u32); }
    }
    return mask;
}

fn v128_i32x4_add_sub(lo1: u64, hi1: u64, lo2: u64, hi2: u64, is_sub: bool) -> u64, u64 {
    let a0 = lo1 as! u32;
    let b0 = lo2 as! u32;
    let a1 = (lo1 >> 32) as! u32;
    let b1 = (lo2 >> 32) as! u32;
    let a2 = hi1 as! u32;
    let b2 = hi2 as! u32;
    let a3 = (hi1 >> 32) as! u32;
    let b3 = (hi2 >> 32) as! u32;
    let w0 = (if is_sub { a0 - b0 } else { a0 + b0 }) as u64;
    let w1 = (if is_sub { a1 - b1 } else { a1 + b1 }) as u64;
    let w2 = (if is_sub { a2 - b2 } else { a2 + b2 }) as u64;
    let w3 = (if is_sub { a3 - b3 } else { a3 + b3 }) as u64;
    return w0 | (w1 << 32), w2 | (w3 << 32);
}

// Prefix 0xFD dispatcher (W3C WebAssembly 128-bit Fixed-Width SIMD).
fn execute_fd_simd_op(inst: Instance&, code: const u8[:], ip: i64&) -> TrapCode {
    let sub_op, ok_sub = decode_u32_leb(code, ip);
    guard ok_sub else { return TrapCode.InvalidCodeBody; }

    if sub_op == OP_SIMD_V128_LOAD {
        let _, ok_a = decode_u32_leb(code, ip); guard ok_a else { return TrapCode.InvalidCodeBody; }
        let offset, ok_o = decode_u32_leb(code, ip); guard ok_o else { return TrapCode.InvalidCodeBody; }
        let base_val, t = pop(inst.vs); guard t == TrapCode.None else { return t; }
        let eff_addr = (as_u32(base_val) as u64) + offset;
        guard check_bounds(inst.mem, eff_addr, 16) else { return TrapCode.MemoryOutOfBounds; }
        let lo, tr_lo = load_u64_le(inst.mem, eff_addr); guard tr_lo == TrapCode.None else { return tr_lo; }
        let hi, tr_hi = load_u64_le(inst.mem, eff_addr + 8); guard tr_hi == TrapCode.None else { return tr_hi; }
        return push(inst.vs, val_v128(lo, hi));
    }
    if sub_op == OP_SIMD_V128_STORE {
        let _, ok_a = decode_u32_leb(code, ip); guard ok_a else { return TrapCode.InvalidCodeBody; }
        let offset, ok_o = decode_u32_leb(code, ip); guard ok_o else { return TrapCode.InvalidCodeBody; }
        let val_to_store, t1 = pop(inst.vs); guard t1 == TrapCode.None else { return t1; }
        let base_val, t2 = pop(inst.vs); guard t2 == TrapCode.None else { return t2; }
        let eff_addr = (as_u32(base_val) as u64) + offset;
        guard check_bounds(inst.mem, eff_addr, 16) else { return TrapCode.MemoryOutOfBounds; }
        let tr_lo = store_u64_le(inst.mem, eff_addr, val_to_store.bits);
        guard tr_lo == TrapCode.None else { return tr_lo; }
        return store_u64_le(inst.mem, eff_addr + 8, val_to_store.bits_hi);
    }
    if sub_op == OP_SIMD_V128_CONST {
        guard ip + 16 <= code.len else { return TrapCode.InvalidCodeBody; }
        let lo = core::read_le_u64(code, ip);
        let hi = core::read_le_u64(code, ip + 8);
        ip += 16;
        return push(inst.vs, val_v128(lo, hi));
    }
    if sub_op == OP_SIMD_I8X16_SPLAT {
        let v, t = pop(inst.vs); guard t == TrapCode.None else { return t; }
        let lo, hi = v128_i8x16_splat(as_i32(v));
        return push(inst.vs, val_v128(lo, hi));
    }
    if sub_op == OP_SIMD_I16X8_SPLAT {
        let v, t = pop(inst.vs); guard t == TrapCode.None else { return t; }
        let w16 = (as_u32(v) & 0xFFFF) as u64;
        let w = w16 | (w16 << 16) | (w16 << 32) | (w16 << 48);
        return push(inst.vs, val_v128(w, w));
    }
    if sub_op == OP_SIMD_I32X4_SPLAT {
        let v, t = pop(inst.vs); guard t == TrapCode.None else { return t; }
        let u = as_u32(v) as u64;
        let w32 = u | (u << 32);
        return push(inst.vs, val_v128(w32, w32));
    }
    if sub_op == OP_SIMD_I64X2_SPLAT {
        let v, t = pop(inst.vs); guard t == TrapCode.None else { return t; }
        return push(inst.vs, val_v128(v.bits, v.bits));
    }
    if sub_op == OP_SIMD_V128_NOT {
        let a, t = pop(inst.vs); guard t == TrapCode.None else { return t; }
        return push(inst.vs, val_v128(~a.bits, ~a.bits_hi));
    }
    if sub_op == OP_SIMD_I8X16_BITMASK {
        let a, t = pop(inst.vs); guard t == TrapCode.None else { return t; }
        return push(inst.vs, val_u32(v128_i8x16_bitmask(a.bits, a.bits_hi)));
    }

    let b, t2 = pop(inst.vs); guard t2 == TrapCode.None else { return t2; }
    let a, t1 = pop(inst.vs); guard t1 == TrapCode.None else { return t1; }
    if sub_op == OP_SIMD_I8X16_EQ {
        let lo, hi = v128_i8x16_eq(a.bits, a.bits_hi, b.bits, b.bits_hi);
        return push(inst.vs, val_v128(lo, hi));
    }
    if sub_op == OP_SIMD_I8X16_NE {
        let lo, hi = v128_i8x16_eq(a.bits, a.bits_hi, b.bits, b.bits_hi);
        return push(inst.vs, val_v128(~lo, ~hi));
    }
    if sub_op == OP_SIMD_V128_AND {
        return push(inst.vs, val_v128(a.bits & b.bits, a.bits_hi & b.bits_hi));
    }
    if sub_op == OP_SIMD_V128_ANDNOT {
        return push(inst.vs, val_v128(a.bits & (~b.bits), a.bits_hi & (~b.bits_hi)));
    }
    if sub_op == OP_SIMD_V128_OR {
        return push(inst.vs, val_v128(a.bits | b.bits, a.bits_hi | b.bits_hi));
    }
    if sub_op == OP_SIMD_V128_XOR {
        return push(inst.vs, val_v128(a.bits ^ b.bits, a.bits_hi ^ b.bits_hi));
    }
    if sub_op == OP_SIMD_I8X16_ADD || sub_op == OP_SIMD_I8X16_SUB {
        let lo, hi = v128_i8x16_add_sub(a.bits, a.bits_hi, b.bits, b.bits_hi, sub_op == OP_SIMD_I8X16_SUB);
        return push(inst.vs, val_v128(lo, hi));
    }
    if sub_op == OP_SIMD_I32X4_ADD || sub_op == OP_SIMD_I32X4_SUB {
        let lo, hi = v128_i32x4_add_sub(a.bits, a.bits_hi, b.bits, b.bits_hi, sub_op == OP_SIMD_I32X4_SUB);
        return push(inst.vs, val_v128(lo, hi));
    }
    if sub_op == OP_SIMD_I64X2_ADD {
        return push(inst.vs, val_v128(a.bits + b.bits, a.bits_hi + b.bits_hi));
    }
    if sub_op == OP_SIMD_I64X2_SUB {
        return push(inst.vs, val_v128(a.bits - b.bits, a.bits_hi - b.bits_hi));
    }
    return TrapCode.UnsupportedOpcode;
}

inline fn trunc_status_to_trap(rc: i32) -> TrapCode {
    if rc == 1 { return TrapCode.InvalidConversionToInteger; }
    return TrapCode.IntegerOverflow;
}

fn execute_float_op(inst: Instance&, op: u8) -> TrapCode {
    if op >= OP_F32_EQ && op <= OP_F32_GE {
        let b, t2 = pop(inst.vs); guard t2 == TrapCode.None else { return t2; }
        let a, t1 = pop(inst.vs); guard t1 == TrapCode.None else { return t1; }
        let fa = as_f32(a);
        let fb = as_f32(b);
        let res = match op {
            OP_F32_EQ => fa == fb,
            OP_F32_NE => fa != fb,
            OP_F32_LT => fa < fb,
            OP_F32_GT => fa > fb,
            OP_F32_LE => fa <= fb,
            OP_F32_GE => fa >= fb,
            _ => false,
        };
        return push(inst.vs, val_i32(if res { 1 } else { 0 }));
    }
    if op >= OP_F64_EQ && op <= OP_F64_GE {
        let b, t2 = pop(inst.vs); guard t2 == TrapCode.None else { return t2; }
        let a, t1 = pop(inst.vs); guard t1 == TrapCode.None else { return t1; }
        let fa = as_f64(a);
        let fb = as_f64(b);
        let res = match op {
            OP_F64_EQ => fa == fb,
            OP_F64_NE => fa != fb,
            OP_F64_LT => fa < fb,
            OP_F64_GT => fa > fb,
            OP_F64_LE => fa <= fb,
            OP_F64_GE => fa >= fb,
            _ => false,
        };
        return push(inst.vs, val_i32(if res { 1 } else { 0 }));
    }
    if op >= OP_F32_ABS && op <= OP_F32_SQRT {
        let a, t = pop(inst.vs); guard t == TrapCode.None else { return t; }
        let x = as_f32(a);
        let res = match op {
            OP_F32_ABS => native_f32_abs(x),
            OP_F32_NEG => native_f32_neg(x),
            OP_F32_CEIL => native_f32_ceil(x),
            OP_F32_FLOOR => native_f32_floor(x),
            OP_F32_TRUNC => native_f32_trunc(x),
            OP_F32_NEAREST => native_f32_nearest(x),
            OP_F32_SQRT => native_f32_sqrt(x),
            _ => x,
        };
        return push(inst.vs, val_f32(res));
    }
    if op >= OP_F32_ADD && op <= OP_F32_COPYSIGN {
        let b, t2 = pop(inst.vs); guard t2 == TrapCode.None else { return t2; }
        let a, t1 = pop(inst.vs); guard t1 == TrapCode.None else { return t1; }
        let fa = as_f32(a);
        let fb = as_f32(b);
        let res = match op {
            OP_F32_ADD => fa + fb,
            OP_F32_SUB => fa - fb,
            OP_F32_MUL => fa * fb,
            OP_F32_DIV => fa / fb,
            OP_F32_MIN => native_f32_min(fa, fb),
            OP_F32_MAX => native_f32_max(fa, fb),
            OP_F32_COPYSIGN => native_f32_copysign(fa, fb),
            _ => fa,
        };
        return push(inst.vs, val_f32(res));
    }
    if op >= OP_F64_ABS && op <= OP_F64_SQRT {
        let a, t = pop(inst.vs); guard t == TrapCode.None else { return t; }
        let x = as_f64(a);
        let res = match op {
            OP_F64_ABS => native_f64_abs(x),
            OP_F64_NEG => native_f64_neg(x),
            OP_F64_CEIL => native_f64_ceil(x),
            OP_F64_FLOOR => native_f64_floor(x),
            OP_F64_TRUNC => native_f64_trunc(x),
            OP_F64_NEAREST => native_f64_nearest(x),
            OP_F64_SQRT => native_f64_sqrt(x),
            _ => x,
        };
        return push(inst.vs, val_f64(res));
    }
    if op >= OP_F64_ADD && op <= OP_F64_COPYSIGN {
        let b, t2 = pop(inst.vs); guard t2 == TrapCode.None else { return t2; }
        let a, t1 = pop(inst.vs); guard t1 == TrapCode.None else { return t1; }
        let fa = as_f64(a);
        let fb = as_f64(b);
        let res = match op {
            OP_F64_ADD => fa + fb,
            OP_F64_SUB => fa - fb,
            OP_F64_MUL => fa * fb,
            OP_F64_DIV => fa / fb,
            OP_F64_MIN => native_f64_min(fa, fb),
            OP_F64_MAX => native_f64_max(fa, fb),
            OP_F64_COPYSIGN => native_f64_copysign(fa, fb),
            _ => fa,
        };
        return push(inst.vs, val_f64(res));
    }
    return TrapCode.UnsupportedOpcode;
}

fn execute_conversion_op(inst: Instance&, op: u8) -> TrapCode {
    let v, t = pop(inst.vs); guard t == TrapCode.None else { return t; }

    if op == OP_I32_WRAP_I64 { return push(inst.vs, val_u32(as_u64(v) as! u32)); }
    if op == OP_I32_TRUNC_F32_S {
        var out: i32 = 0;
        let rc = native_trunc_f32_s(as_f32(v), out);
        guard rc == 0 else { return trunc_status_to_trap(rc); }
        return push(inst.vs, val_i32(out));
    }
    if op == OP_I32_TRUNC_F32_U {
        var out: u32 = 0;
        let rc = native_trunc_f32_u(as_f32(v), out);
        guard rc == 0 else { return trunc_status_to_trap(rc); }
        return push(inst.vs, val_u32(out));
    }
    if op == OP_I32_TRUNC_F64_S {
        var out: i32 = 0;
        let rc = native_trunc_f64_s(as_f64(v), out);
        guard rc == 0 else { return trunc_status_to_trap(rc); }
        return push(inst.vs, val_i32(out));
    }
    if op == OP_I32_TRUNC_F64_U {
        var out: u32 = 0;
        let rc = native_trunc_f64_u(as_f64(v), out);
        guard rc == 0 else { return trunc_status_to_trap(rc); }
        return push(inst.vs, val_u32(out));
    }
    if op == OP_I64_EXTEND_I32_S { return push(inst.vs, val_i64(as_i32(v))); }
    if op == OP_I64_EXTEND_I32_U { return push(inst.vs, val_u64(as_u32(v))); }
    if op == OP_I64_TRUNC_F32_S {
        var out: i64 = 0;
        let rc = native_trunc_f32_s64(as_f32(v), out);
        guard rc == 0 else { return trunc_status_to_trap(rc); }
        return push(inst.vs, val_i64(out));
    }
    if op == OP_I64_TRUNC_F32_U {
        var out: u64 = 0;
        let rc = native_trunc_f32_u64(as_f32(v), out);
        guard rc == 0 else { return trunc_status_to_trap(rc); }
        return push(inst.vs, val_u64(out));
    }
    if op == OP_I64_TRUNC_F64_S {
        var out: i64 = 0;
        let rc = native_trunc_f64_s64(as_f64(v), out);
        guard rc == 0 else { return trunc_status_to_trap(rc); }
        return push(inst.vs, val_i64(out));
    }
    if op == OP_I64_TRUNC_F64_U {
        var out: u64 = 0;
        let rc = native_trunc_f64_u64(as_f64(v), out);
        guard rc == 0 else { return trunc_status_to_trap(rc); }
        return push(inst.vs, val_u64(out));
    }
    if op == OP_F32_CONVERT_I32_S { return push(inst.vs, val_f32(as_i32(v))); }
    if op == OP_F32_CONVERT_I32_U { return push(inst.vs, val_f32(as_u32(v))); }
    if op == OP_F32_CONVERT_I64_S { return push(inst.vs, val_f32(as_i64(v))); }
    if op == OP_F32_CONVERT_I64_U { return push(inst.vs, val_f32(as_u64(v))); }
    if op == OP_F32_DEMOTE_F64 { return push(inst.vs, val_f32(as_f64(v) as! f32)); }
    if op == OP_F64_CONVERT_I32_S { return push(inst.vs, val_f64(as_i32(v))); }
    if op == OP_F64_CONVERT_I32_U { return push(inst.vs, val_f64(as_u32(v))); }
    if op == OP_F64_CONVERT_I64_S { return push(inst.vs, val_f64(as_i64(v))); }
    if op == OP_F64_CONVERT_I64_U { return push(inst.vs, val_f64(as_u64(v))); }
    if op == OP_F64_PROMOTE_F32 { return push(inst.vs, val_f64(as_f32(v))); }
    if op == OP_I32_REINTERPRET_F32 { return push(inst.vs, val_u32(as_u32(v))); }
    if op == OP_I64_REINTERPRET_F64 { return push(inst.vs, val_u64(as_u64(v))); }
    if op == OP_F32_REINTERPRET_I32 { return push(inst.vs, Val { kind: ValType.F32, bits: as_u32(v) }); }
    if op == OP_F64_REINTERPRET_I64 { return push(inst.vs, Val { kind: ValType.F64, bits: as_u64(v) }); }
    if op == OP_I32_EXTEND8_S {
        let s = ((as_u32(v) & 0xFF) as! u8) as! i8;
        return push(inst.vs, val_i32(s));
    }
    if op == OP_I32_EXTEND16_S {
        let s = ((as_u32(v) & 0xFFFF) as! u16) as! i16;
        return push(inst.vs, val_i32(s));
    }
    if op == OP_I64_EXTEND8_S {
        let s = ((as_u64(v) & 0xFF) as! u8) as! i8;
        return push(inst.vs, val_i64(s));
    }
    if op == OP_I64_EXTEND16_S {
        let s = ((as_u64(v) & 0xFFFF) as! u16) as! i16;
        return push(inst.vs, val_i64(s));
    }
    if op == OP_I64_EXTEND32_S {
        let s = ((as_u64(v) & 0xFFFFFFFF) as! u32) as! i32;
        return push(inst.vs, val_i64(s));
    }
    return TrapCode.UnsupportedOpcode;
}

// Numerical & comparison dispatcher covering all Wasm 1.0/2.0 scalar opcodes (0x45..0xC4).
fn execute_numeric_op(inst: Instance&, op: u8) -> TrapCode {
    if (op >= OP_F32_EQ && op <= OP_F64_GE) || (op >= OP_F32_ABS && op <= OP_F64_COPYSIGN) {
        return execute_float_op(inst, op);
    }
    if op >= OP_I32_WRAP_I64 && op <= OP_I64_EXTEND32_S {
        return execute_conversion_op(inst, op);
    }
    if op == OP_I32_EQZ {
        let a, t = pop(inst.vs); guard t == TrapCode.None else { return t; }
        return push(inst.vs, val_i32(if as_i32(a) == 0 { 1 } else { 0 }));
    }
    if op == OP_I64_EQZ {
        let a, t = pop(inst.vs); guard t == TrapCode.None else { return t; }
        return push(inst.vs, val_i32(if as_i64(a) == 0 { 1 } else { 0 }));
    }
    if op == OP_I32_CLZ {
        let a, t = pop(inst.vs); guard t == TrapCode.None else { return t; }
        let u = as_u32(a);
        return push(inst.vs, val_u32(if u == 0 { 32 } else { (clz(u) - 32) as! u32 }));
    }
    if op == OP_I32_CTZ {
        let a, t = pop(inst.vs); guard t == TrapCode.None else { return t; }
        let u = as_u32(a);
        return push(inst.vs, val_u32(if u == 0 { 32 } else { ctz(u) as! u32 }));
    }
    if op == OP_I32_POPCNT {
        let a, t = pop(inst.vs); guard t == TrapCode.None else { return t; }
        return push(inst.vs, val_u32(popcount(as_u32(a)) as! u32));
    }
    if op == OP_I64_CLZ {
        let a, t = pop(inst.vs); guard t == TrapCode.None else { return t; }
        return push(inst.vs, val_u64(clz(as_u64(a)) as! u64));
    }
    if op == OP_I64_CTZ {
        let a, t = pop(inst.vs); guard t == TrapCode.None else { return t; }
        return push(inst.vs, val_u64(ctz(as_u64(a)) as! u64));
    }
    if op == OP_I64_POPCNT {
        let a, t = pop(inst.vs); guard t == TrapCode.None else { return t; }
        return push(inst.vs, val_u64(popcount(as_u64(a)) as! u64));
    }

    if op >= OP_I32_EQ && op <= OP_I32_GE_U {
        let b, t2 = pop(inst.vs); guard t2 == TrapCode.None else { return t2; }
        let a, t1 = pop(inst.vs); guard t1 == TrapCode.None else { return t1; }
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
        return push(inst.vs, val_i32(if res { 1 } else { 0 }));
    }

    if op >= OP_I64_EQ && op <= OP_I64_GE_U {
        let b, t2 = pop(inst.vs); guard t2 == TrapCode.None else { return t2; }
        let a, t1 = pop(inst.vs); guard t1 == TrapCode.None else { return t1; }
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
        return push(inst.vs, val_i32(if res { 1 } else { 0 }));
    }

    if op >= OP_I32_ADD && op <= OP_I32_ROTR {
        let b, t2 = pop(inst.vs); guard t2 == TrapCode.None else { return t2; }
        let a, t1 = pop(inst.vs); guard t1 == TrapCode.None else { return t1; }
        let s_a = as_i32(a);
        let s_b = as_i32(b);
        let u_a = as_u32(a);
        let u_b = as_u32(b);

        if op == OP_I32_ADD { return push(inst.vs, val_u32(u_a + u_b)); }
        if op == OP_I32_SUB { return push(inst.vs, val_u32(u_a - u_b)); }
        if op == OP_I32_MUL { return push(inst.vs, val_u32(u_a * u_b)); }
        if op == OP_I32_DIV_S {
            guard s_b != 0 else { return TrapCode.IntegerDivideByZero; }
            guard !(s_a == (-2147483647 - 1) && s_b == -1) else { return TrapCode.IntegerOverflow; }
            let q, _ = wasm_div_rem_i32_s(s_a, s_b);
            return push(inst.vs, val_i32(q));
        }
        if op == OP_I32_DIV_U {
            guard u_b != 0 else { return TrapCode.IntegerDivideByZero; }
            return push(inst.vs, val_u32(u_a / u_b));
        }
        if op == OP_I32_REM_S {
            guard s_b != 0 else { return TrapCode.IntegerDivideByZero; }
            if s_a == (-2147483647 - 1) && s_b == -1 { return push(inst.vs, val_i32(0)); }
            let _, rem = wasm_div_rem_i32_s(s_a, s_b);
            return push(inst.vs, val_i32(rem));
        }
        if op == OP_I32_REM_U {
            guard u_b != 0 else { return TrapCode.IntegerDivideByZero; }
            return push(inst.vs, val_u32(u_a % u_b));
        }
        if op == OP_I32_AND { return push(inst.vs, val_u32(u_a & u_b)); }
        if op == OP_I32_OR { return push(inst.vs, val_u32(u_a | u_b)); }
        if op == OP_I32_XOR { return push(inst.vs, val_u32(u_a ^ u_b)); }
        if op == OP_I32_SHL { return push(inst.vs, val_u32(u_a << (u_b & 31))); }
        if op == OP_I32_SHR_S { return push(inst.vs, val_i32(s_a >> (u_b & 31))); }
        if op == OP_I32_SHR_U { return push(inst.vs, val_u32(u_a >> (u_b & 31))); }
        if op == OP_I32_ROTL { return push(inst.vs, val_u32(core::rotl32(u_a, u_b))); }
        if op == OP_I32_ROTR { return push(inst.vs, val_u32(core::rotr32(u_a, u_b))); }
    }

    if op >= OP_I64_ADD && op <= OP_I64_ROTR {
        let b, t2 = pop(inst.vs); guard t2 == TrapCode.None else { return t2; }
        let a, t1 = pop(inst.vs); guard t1 == TrapCode.None else { return t1; }
        let s_a = as_i64(a);
        let s_b = as_i64(b);
        let u_a = as_u64(a);
        let u_b = as_u64(b);

        if op == OP_I64_ADD { return push(inst.vs, val_u64(u_a + u_b)); }
        if op == OP_I64_SUB { return push(inst.vs, val_u64(u_a - u_b)); }
        if op == OP_I64_MUL { return push(inst.vs, val_u64(u_a * u_b)); }
        if op == OP_I64_DIV_S {
            guard s_b != 0 else { return TrapCode.IntegerDivideByZero; }
            guard !(s_a == (-9223372036854775807 - 1) && s_b == -1) else {
                return TrapCode.IntegerOverflow;
            }
            let q, _ = wasm_div_rem_i64_s(s_a, s_b);
            return push(inst.vs, val_i64(q));
        }
        if op == OP_I64_DIV_U {
            guard u_b != 0 else { return TrapCode.IntegerDivideByZero; }
            return push(inst.vs, val_u64(u_a / u_b));
        }
        if op == OP_I64_REM_S {
            guard s_b != 0 else { return TrapCode.IntegerDivideByZero; }
            if s_a == (-9223372036854775807 - 1) && s_b == -1 { return push(inst.vs, val_i64(0)); }
            let _, rem = wasm_div_rem_i64_s(s_a, s_b);
            return push(inst.vs, val_i64(rem));
        }
        if op == OP_I64_REM_U {
            guard u_b != 0 else { return TrapCode.IntegerDivideByZero; }
            return push(inst.vs, val_u64(u_a % u_b));
        }
        if op == OP_I64_AND { return push(inst.vs, val_u64(u_a & u_b)); }
        if op == OP_I64_OR { return push(inst.vs, val_u64(u_a | u_b)); }
        if op == OP_I64_XOR { return push(inst.vs, val_u64(u_a ^ u_b)); }
        let sh_count = (u_b & 63) as! u32;
        if op == OP_I64_SHL { return push(inst.vs, val_u64(u_a << sh_count)); }
        if op == OP_I64_SHR_S { return push(inst.vs, val_i64(s_a >> sh_count)); }
        if op == OP_I64_SHR_U { return push(inst.vs, val_u64(u_a >> sh_count)); }
        if op == OP_I64_ROTL { return push(inst.vs, val_u64(core::rotl64(u_a, sh_count))); }
        if op == OP_I64_ROTR { return push(inst.vs, val_u64(core::rotr64(u_a, sh_count))); }
    }
    return TrapCode.UnsupportedOpcode;
}
