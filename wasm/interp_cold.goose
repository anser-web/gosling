// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// Cold-path IR instruction handlers, WASI Preview 1 register dispatch, and v128 SIMD kernels.
// Separated from `run_ir_loop` so the hot register-machine loop stays compact in instruction cache.
namespace gosling;

import std;
import binary;
import core.math;
import .types;
import .opcodes;
import .ir;
import .memory;
import .table;
import .module;
import .wasi;
import .state;
import .vfs;

// Verifies that an imported function's declared Wasm signature matches exact expected parameter and result types.
checkfree fn check_import_sig(
    mod:         const Module&,
    type_idx:    u32,
    exp_params:  const ValType[:],
    exp_results: const ValType[:],
) -> bool {
    let ti: i64 = type_idx;
    guard ti >= 0 && ti < mod.types.len else { return false; }
    let ft = mod.types[ti];
    let p_len: i64 = ft.param_len;
    let r_len: i64 = ft.result_len;
    guard p_len == exp_params.len && r_len == exp_results.len else { return false; }
    let ps: i64 = ft.param_start;
    let pe = ps + p_len;
    let rs: i64 = ft.result_start;
    let re = rs + r_len;
    guard ps >= 0 && ps <= pe && pe <= mod.type_vals.len && pe <= mod.type_quals.len
        && rs >= 0 && rs <= re && re <= mod.type_vals.len && re <= mod.type_quals.len
    else {
        return false;
    }
    guard mod.type_vals[ps..pe] == exp_params && mod.type_vals[rs..re] == exp_results else { return false; }
    for q in mod.type_quals[ps..pe] {
        if q != 0 { return false; }
    }
    for q in mod.type_quals[rs..re] {
        if q != 0 { return false; }
    }
    return true;
}

// Validates that `wasi_snapshot_preview1.<name>` matches the exact WASI Preview 1 ABI signature.
checkfree fn check_wasi_import_sig(mod: const Module&, type_idx: u32, name: const u8[:]) -> bool {
    let r_none: ValType[0] = [];
    let r_i32:  ValType[1] = [ValType.I32];
    let p_1i:   ValType[1] = [ValType.I32];
    let p_2i:   ValType[2] = [ValType.I32, ValType.I32];
    let p_3i:   ValType[3] = [ValType.I32, ValType.I32, ValType.I32];
    let p_4i:   ValType[4] = [ValType.I32, ValType.I32, ValType.I32, ValType.I32];
    let p_5i:   ValType[5] = [ValType.I32, ValType.I32, ValType.I32, ValType.I32, ValType.I32];
    let p_6i:   ValType[6] = [ValType.I32, ValType.I32, ValType.I32, ValType.I32, ValType.I32, ValType.I32];
    let p_seek: ValType[4] = [ValType.I32, ValType.I64, ValType.I32, ValType.I32];
    let p_clk:  ValType[3] = [ValType.I32, ValType.I64, ValType.I32];
    let p_rdir: ValType[5] = [ValType.I32, ValType.I32, ValType.I32, ValType.I64, ValType.I32];
    let p_open: ValType[9] = [
        ValType.I32, ValType.I32, ValType.I32, ValType.I32, ValType.I32,
        ValType.I64, ValType.I64, ValType.I32, ValType.I32,
    ];
    if name == "proc_exit" { return check_import_sig(mod, type_idx, p_1i[..], r_none[..]); }
    if name == "fd_close" { return check_import_sig(mod, type_idx, p_1i[..], r_i32[..]); }
    if name == "fd_fdstat_get" || name == "fd_prestat_get" || name == "fd_filestat_get"
        || name == "random_get" || name == "environ_sizes_get" || name == "environ_get"
        || name == "args_sizes_get" || name == "args_get" || name == "sock_shutdown"
    {
        return check_import_sig(mod, type_idx, p_2i[..], r_i32[..]);
    }
    if name == "fd_prestat_dir_name" { return check_import_sig(mod, type_idx, p_3i[..], r_i32[..]); }
    if name == "fd_write" || name == "fd_read" || name == "poll_oneoff" {
        return check_import_sig(mod, type_idx, p_4i[..], r_i32[..]);
    }
    if name == "fd_seek" { return check_import_sig(mod, type_idx, p_seek[..], r_i32[..]); }
    if name == "clock_time_get" { return check_import_sig(mod, type_idx, p_clk[..], r_i32[..]); }
    if name == "path_filestat_get" || name == "sock_send" {
        return check_import_sig(mod, type_idx, p_5i[..], r_i32[..]);
    }
    if name == "fd_readdir" { return check_import_sig(mod, type_idx, p_rdir[..], r_i32[..]); }
    if name == "sock_recv" { return check_import_sig(mod, type_idx, p_6i[..], r_i32[..]); }
    if name == "path_open" { return check_import_sig(mod, type_idx, p_open[..], r_i32[..]); }
    return false;
}

// Dispatches an imported WASI Preview 1 host function directly from/to register slots.
fn dispatch_import_regs(inst: Instance&, mod: const Module&, imp_idx: u32, base: i64) -> TrapCode {
    guard imp_idx < mod.import_funcs.len else { return TrapCode.InvalidFunctionIndex; }
    let imp = mod.import_funcs[imp_idx as i64];
    guard imp.module_name[..] == "wasi_snapshot_preview1" else { return TrapCode.HostTrap; }
    let name = imp.field_name[..];
    guard check_wasi_import_sig(mod, imp.type_idx, name) else { return TrapCode.IncompatibleImportType; }
    guard base >= 0 && base <= inst.regs.len - 9 else { return TrapCode.ValueStackExhausted; }
    let r = inst.regs[base..base + 9];

    let a0 = (r[0] as! u32) as! i32;
    let a1 = (r[1] as! u32) as! i32;
    let a2 = (r[2] as! u32) as! i32;
    let a3 = (r[3] as! u32) as! i32;
    let a4 = (r[4] as! u32) as! i32;
    let a5 = (r[5] as! u32) as! i32;

    if name == "proc_exit" {
        wasi_proc_exit(inst.wasi, a0);
        return TrapCode.WasiExit;
    }
    let ret: i32 = if name == "fd_write" {
        if a0 >= WASI_VFS_FIRST_FD {
            wasi_vfs_fd_write(inst.vfs, inst.mem, a0, a1, a2, a3)
        } else {
            wasi_fd_write(inst.wasi, inst.mem, a0, a1, a2, a3)
        }
    } else if name == "fd_read" {
        if a0 >= WASI_VFS_FIRST_FD {
            wasi_vfs_fd_read(inst.vfs, inst.mem, a0, a1, a2, a3)
        } else {
            wasi_fd_read(inst.wasi, inst.mem, a0, a1, a2, a3)
        }
    } else if name == "fd_seek" {
        if a0 >= WASI_VFS_FIRST_FD {
            wasi_vfs_fd_seek(inst.vfs, inst.mem, a0, r[1] as! i64, a2, a3)
        } else {
            wasi_fd_seek(a0, r[1] as! i64, a2, a3)
        }
    } else if name == "fd_close" {
        if a0 >= WASI_VFS_FIRST_FD {
            wasi_vfs_fd_close(inst.vfs, a0)
        } else {
            wasi_fd_close(a0)
        }
    } else if name == "fd_fdstat_get" {
        if a0 >= WASI_VFS_FIRST_FD {
            wasi_vfs_fd_fdstat_get(inst.vfs, inst.mem, a0, a1)
        } else {
            wasi_fd_fdstat_get(inst.mem, a0, a1)
        }
    } else if name == "fd_prestat_get" {
        wasi_fd_prestat_get(inst.vfs, inst.mem, a0, a1)
    } else if name == "fd_prestat_dir_name" {
        wasi_fd_prestat_dir_name(inst.vfs, inst.mem, a0, a1, a2)
    } else if name == "path_open" {
        let a7 = (r[7] as! u32) as! i32;
        let a8 = (r[8] as! u32) as! i32;
        wasi_path_open(inst.vfs, inst.mem, a0, a1, a2, a3, a4, r[5], r[6], a7, a8)
    } else if name == "fd_filestat_get" {
        wasi_fd_filestat_get(inst.vfs, inst.mem, a0, a1)
    } else if name == "path_filestat_get" {
        wasi_path_filestat_get(inst.vfs, inst.mem, a0, a1, a2, a3, a4)
    } else if name == "fd_readdir" {
        wasi_fd_readdir(inst.vfs, inst.mem, a0, a1, a2, r[3], a4)
    } else if name == "clock_time_get" {
        wasi_clock_time_get(inst.mem, a0, r[1] as! i64, a2)
    } else if name == "random_get" {
        wasi_random_get(inst.wasi, inst.mem, a0, a1)
    } else if name == "environ_sizes_get" {
        wasi_environ_sizes_get(inst.wasi, inst.mem, a0, a1)
    } else if name == "environ_get" {
        wasi_environ_get(inst.wasi, inst.mem, a0, a1)
    } else if name == "args_sizes_get" {
        wasi_args_sizes_get(inst.wasi, inst.mem, a0, a1)
    } else if name == "args_get" {
        wasi_args_get(inst.wasi, inst.mem, a0, a1)
    } else if name == "poll_oneoff" {
        wasi_poll_oneoff(a0, a1, a2, a3)
    } else if name == "sock_recv" {
        wasi_sock_recv(a0, a1, a2, a3, a4, a5)
    } else if name == "sock_send" {
        wasi_sock_send(a0, a1, a2, a3, a4)
    } else if name == "sock_shutdown" {
        wasi_sock_shutdown(a0, a1)
    } else {
        return TrapCode.HostTrap;
    };
    r[0] = ret as! u32;
    return TrapCode.None;
}

fn init_ref_locals_for_fn(inst: Instance&, mod: const Module&, fn_body: const FunctionBody&, fp: i64) {
    var cur = fp + fn_body.param_count;
    let l_start: i64 = fn_body.local_start;
    let l_end = l_start + fn_body.local_decl_len;
    guard l_start >= 0 && l_start <= l_end && l_end <= mod.local_decls.len else { return; }
    for &grp in mod.local_decls[l_start..l_end] {
        let def_bits: u64 = if is_ref_type(grp.val_type) {
            REF_NULL_BITS
        } else {
            0
        };
        for _ in grp.count as i64 {
            guard cur >= 0 && cur < inst.regs.len else { return; }
            inst.regs[cur] = def_bits;
            if mod.uses_v128 && cur < inst.v128_hi.len { inst.v128_hi[cur] = 0; }
            cur += 1;
        }
    }
}

// Initializes an extended-frame function (>192 locals): moves params from `fp + 0..p_cnt-1`
// to `fp + 256..` and initializes all non-param locals (zero or `REF_NULL_BITS`).
fn init_ext_frame_for_fn(inst: Instance&, mod: const Module&, fn_body: const FunctionBody&, fp: i64) {
    let p_cnt: i64 = fn_body.param_count;
    let ext_base = fp + MAX_FRAME_SLOTS;
    let fp_end = fp + p_cnt;
    let ext_end = ext_base + p_cnt;
    guard fp >= 0 && fp <= fp_end && fp_end <= inst.regs.len && ext_base >= 0 && ext_base <= ext_end && ext_end <= inst.regs.len else {
        return;
    }
    inst.regs[ext_base..ext_end].move_from(inst.regs[fp..fp_end]);
    if mod.uses_v128 && fp_end <= inst.v128_hi.len && ext_end <= inst.v128_hi.len {
        inst.v128_hi[ext_base..ext_end].move_from(inst.v128_hi[fp..fp_end]);
    }
    var cur = ext_base + p_cnt;
    let l_start: i64 = fn_body.local_start;
    let l_end = l_start + fn_body.local_decl_len;
    guard l_start >= 0 && l_start <= l_end && l_end <= mod.local_decls.len else { return; }
    for &grp in mod.local_decls[l_start..l_end] {
        let def_bits: u64 = if is_ref_type(grp.val_type) {
            REF_NULL_BITS
        } else {
            0
        };
        for _ in grp.count as i64 {
            guard cur >= 0 && cur < inst.regs.len else { return; }
            inst.regs[cur] = def_bits;
            if mod.uses_v128 && cur < inst.v128_hi.len { inst.v128_hi[cur] = 0; }
            cur += 1;
        }
    }
}

fn find_fn_frame_slots(mod: const Module&, pc: i64) -> i64 {
    for i in mod.funcs.len {
        let f = mod.funcs[i];
        let st: i64 = f.ir_start;
        let ln: i64 = f.ir_len;
        if pc >= st && pc < st + ln {
            return max(f.frame_slots as i64, MAX_FRAME_SLOTS);
        }
    }
    return MAX_FRAME_SLOTS;
}

fn exec_cold_conv(regs: u64[:], fp: i64, ins: IrInstr) -> TrapCode {
    guard fp >= 0 && fp <= regs.len - MAX_FRAME_SLOTS else { return TrapCode.ValueStackExhausted; }
    let fregs = regs[fp..fp + MAX_FRAME_SLOTS];
    let src = fregs[ins.r1];
    let sub = ins.imm;

    if sub >= 200 {
        let f32v = binary::f32_of_bits(src as! u32);
        let f64v = binary::f64_of_bits(src);
        let res: u64 = match sub - 200 {
            OP_FC_I32_TRUNC_SAT_F32_S => native_trunc_sat_f32_s(f32v) as! u32,
            OP_FC_I32_TRUNC_SAT_F32_U => native_trunc_sat_f32_u(f32v),
            OP_FC_I32_TRUNC_SAT_F64_S => native_trunc_sat_f64_s(f64v) as! u32,
            OP_FC_I32_TRUNC_SAT_F64_U => native_trunc_sat_f64_u(f64v),
            OP_FC_I64_TRUNC_SAT_F32_S => native_trunc_sat_f32_s64(f32v) as! u64,
            OP_FC_I64_TRUNC_SAT_F32_U => native_trunc_sat_f32_u64(f32v),
            OP_FC_I64_TRUNC_SAT_F64_S => native_trunc_sat_f64_s64(f64v) as! u64,
            OP_FC_I64_TRUNC_SAT_F64_U => native_trunc_sat_f64_u64(f64v),
            _ => { return TrapCode.UnsupportedOpcode; },
        };
        fregs[ins.r0] = res;
        return TrapCode.None;
    }

    match sub {
        OP_F32_CONVERT_I64_S => { fregs[ins.r0] = binary::bits_of_f32(src as! i64); return TrapCode.None; },
        OP_F32_CONVERT_I64_U => { fregs[ins.r0] = binary::bits_of_f32(src); return TrapCode.None; },
        OP_F64_CONVERT_I64_S => { fregs[ins.r0] = binary::bits_of_f64(src as! i64); return TrapCode.None; },
        OP_F64_CONVERT_I64_U => { fregs[ins.r0] = binary::bits_of_f64(src); return TrapCode.None; },
        _ => {
            let bits, tr = eval_trunc_trap(sub as! u8, src);
            guard tr == TrapCode.None else { return tr; }
            fregs[ins.r0] = bits;
            return TrapCode.None;
        },
    }
}

fn charge_bulk_fuel(exec: ExecState&, count: u32) -> bool {
    if !exec.fuel_on { return true; }
    let cost: u64 = (count as u64) >> 6;
    if cost == 0 { return true; }
    if exec.fuel < cost {
        return false;
    }
    exec.fuel -= cost;
    return true;
}

// Executes Wasm 3.0 Wide Arithmetic (`i64.add128`, `i64.sub128`, `i64.mul_wide_s`, `i64.mul_wide_u`).
fn exec_cold_wide_arith(regs: u64[:], fp: i64, ins: IrInstr) -> TrapCode {
    guard fp >= 0 && fp <= regs.len - MAX_FRAME_SLOTS else { return TrapCode.ValueStackExhausted; }
    let fregs = regs[fp..fp + MAX_FRAME_SLOTS];
    let dst0: i64 = ins.r0;
    let dst1 = dst0 + 1;
    guard fregs.len == MAX_FRAME_SLOTS && dst0 >= 0 && dst0 < fregs.len && dst1 >= 0 && dst1 < fregs.len else {
        return TrapCode.ValueStackExhausted;
    }
    let sub = ins.imm >> 16;

    if sub == OP_FC_I64_ADD128 || sub == OP_FC_I64_SUB128 {
        let a_lo = fregs[ins.r1];
        let a_hi = fregs[ins.r2];
        let b_lo = fregs[ins.imm & 0xFF];
        let b_hi = fregs[(ins.imm >> 8) & 0xFF];
        if sub == OP_FC_I64_ADD128 {
            let lo = a_lo + b_lo;
            let carry: u64 = if lo < a_lo { 1 } else { 0 };
            fregs[dst0] = lo;
            fregs[dst1] = a_hi + b_hi + carry;
        } else {
            let lo = a_lo - b_lo;
            let borrow: u64 = if a_lo < b_lo { 1 } else { 0 };
            fregs[dst0] = lo;
            fregs[dst1] = a_hi - b_hi - borrow;
        }
        return TrapCode.None;
    }

    let ua = fregs[ins.r1];
    let ub = fregs[ins.r2];
    let lo, hi_u = mul_wide_u64(ua, ub);
    if sub == OP_FC_I64_MUL_WIDE_U {
        fregs[dst0] = lo;
        fregs[dst1] = hi_u;
        return TrapCode.None;
    }
    if sub == OP_FC_I64_MUL_WIDE_S {
        var hi = hi_u;
        if (ua as! i64) < 0 { hi -= ub; }
        if (ub as! i64) < 0 { hi -= ua; }
        fregs[dst0] = lo;
        fregs[dst1] = hi;
        return TrapCode.None;
    }
    return TrapCode.UnsupportedOpcode;
}

fn exec_cold_bulk(inst: Instance&, mod: const Module&, exec: ExecState&, fp: i64, ins: IrInstr) -> TrapCode {
    guard fp >= 0 && fp <= inst.regs.len - MAX_FRAME_SLOTS else { return TrapCode.ValueStackExhausted; }
    let fregs = inst.regs[fp..fp + MAX_FRAME_SLOTS];
    let sub = ins.imm >> 24;
    let seg_idx = ins.imm & 0x00FFFFFF;

    match sub {
        OP_FC_MEMORY_INIT => {
            let mem_idx = (ins.imm >> 20) & 0xF;
            let data_idx = ins.imm & 0x000FFFFF;
            let mi: i64 = mem_idx;
            let is_m64 = mi >= 0 && mi < mod.memories.len && mod.memories[mi].limits.is_mem64;
            if is_m64 {
                guard fregs[ins.r0] <= 0xFFFFFFFF else { return TrapCode.MemoryOutOfBounds; }
            }
            let dst = fregs[ins.r0] as! u32;
            let src_offset = fregs[ins.r1] as! u32;
            let count = fregs[ins.r2] as! u32;
            guard data_idx < mod.data_segments.len && data_idx < inst.data_dropped.len else {
                return TrapCode.MemoryOutOfBounds;
            }
            if inst.data_dropped[data_idx] {
                guard count == 0 && src_offset == 0 && inst_memory_check_bounds(inst, mem_idx, dst, 0) else {
                    return TrapCode.MemoryOutOfBounds;
                }
                return TrapCode.None;
            }
            let seg_bytes = data_segment_slice(mod, mod.data_segments[data_idx]);
            let src_end = (src_offset as u64) + count;
            guard src_end <= (seg_bytes.len as! u64) && inst_memory_check_bounds(inst, mem_idx, dst, count) else {
                return TrapCode.MemoryOutOfBounds;
            }
            guard charge_bulk_fuel(exec, count) else { return TrapCode.OutOfFuel; }
            if count > 0 {
                let so_i: i64 = src_offset;
                let se_i: i64 = src_end as! i64;
                guard so_i >= 0 && so_i <= se_i && se_i <= seg_bytes.len else {
                    return TrapCode.MemoryOutOfBounds;
                }
                return inst_memory_init(inst, mem_idx, dst, seg_bytes[so_i..se_i]);
            }
            return TrapCode.None;
        },
        OP_FC_DATA_DROP => {
            guard seg_idx < inst.data_dropped.len else { return TrapCode.MemoryOutOfBounds; }
            inst.data_dropped[seg_idx] = true;
            return TrapCode.None;
        },
        OP_FC_MEMORY_COPY => {
            let dst_m = (ins.imm >> 4) & 0xF;
            let src_m = ins.imm & 0xF;
            let dmi: i64 = dst_m;
            let smi: i64 = src_m;
            let dm64 = dmi >= 0 && dmi < mod.memories.len && mod.memories[dmi].limits.is_mem64;
            let sm64 = smi >= 0 && smi < mod.memories.len && mod.memories[smi].limits.is_mem64;
            if dm64 { guard fregs[ins.r0] <= 0xFFFFFFFF else { return TrapCode.MemoryOutOfBounds; } }
            if sm64 { guard fregs[ins.r1] <= 0xFFFFFFFF else { return TrapCode.MemoryOutOfBounds; } }
            if dm64 && sm64 { guard fregs[ins.r2] <= 0xFFFFFFFF else { return TrapCode.MemoryOutOfBounds; } }
            let dst = fregs[ins.r0] as! u32;
            let src = fregs[ins.r1] as! u32;
            let count = fregs[ins.r2] as! u32;
            guard inst_memory_check_bounds(inst, dst_m, dst, count)
                && inst_memory_check_bounds(inst, src_m, src, count)
            else {
                return TrapCode.MemoryOutOfBounds;
            }
            guard charge_bulk_fuel(exec, count) else { return TrapCode.OutOfFuel; }
            return inst_memory_copy(inst, dst_m, src_m, dst, src, count);
        },
        OP_FC_MEMORY_FILL => {
            let mem_idx = ins.imm & 0xF;
            let mi: i64 = mem_idx;
            let is_m64 = mi >= 0 && mi < mod.memories.len && mod.memories[mi].limits.is_mem64;
            if is_m64 {
                guard fregs[ins.r0] <= 0xFFFFFFFF && fregs[ins.r2] <= 0xFFFFFFFF else {
                    return TrapCode.MemoryOutOfBounds;
                }
            }
            let dst = fregs[ins.r0] as! u32;
            let val = (fregs[ins.r1] & 0xFF) as! u8;
            let count = fregs[ins.r2] as! u32;
            guard inst_memory_check_bounds(inst, mem_idx, dst, count) else {
                return TrapCode.MemoryOutOfBounds;
            }
            guard charge_bulk_fuel(exec, count) else { return TrapCode.OutOfFuel; }
            return inst_memory_fill(inst, mem_idx, dst, val, count);
        },
        OP_FC_TABLE_INIT => {
            let tbl_idx = (ins.imm >> 16) & 0xFF;
            let elem_idx = ins.imm & 0xFFFF;
            let ti: i64 = tbl_idx;
            let is_t64 = ti >= 0 && ti < mod.tables.len && mod.tables[ti].limits.is_mem64;
            if is_t64 {
                guard fregs[ins.r0] <= 0xFFFFFFFF else { return TrapCode.TableOutOfBounds; }
            }
            let dst = fregs[ins.r0] as! u32;
            let src_offset = fregs[ins.r1] as! u32;
            let count = fregs[ins.r2] as! u32;
            guard elem_idx < mod.elem_segments.len && elem_idx < inst.elem_dropped.len else {
                return TrapCode.TableOutOfBounds;
            }
            if inst.elem_dropped[elem_idx] {
                guard count == 0 && src_offset == 0 && dst <= inst_table_size(inst, tbl_idx) else {
                    return TrapCode.TableOutOfBounds;
                }
                return TrapCode.None;
            }
            let seg = mod.elem_segments[elem_idx];
            guard (src_offset as u64) + count <= seg.elem_len
                && (dst as u64) + count <= inst_table_size(inst, tbl_idx)
            else {
                return TrapCode.TableOutOfBounds;
            }
            let base: i64 = (seg.elem_start as i64) + src_offset;
            let end = base + count;
            guard base >= 0 && base <= end && end <= mod.elem_funcs.len else {
                return TrapCode.TableOutOfBounds;
            }
            guard charge_bulk_fuel(exec, count) else { return TrapCode.OutOfFuel; }
            for raw, i in mod.elem_funcs[base..end] {
                let resolved = if raw != (REF_NULL_BITS as! u32) && (raw & ELEM_GLOBAL_FLAG) != 0 {
                    let gi: i64 = raw & 0x7FFFFFFF;
                    guard gi >= 0 && gi < inst.globals.len else { return TrapCode.InvalidGlobalIndex; }
                    inst.globals[gi] as! u32
                } else {
                    raw
                };
                let t_set = inst_table_set(inst, tbl_idx, dst + (i as! u32), resolved);
                guard t_set == TrapCode.None else { return t_set; }
            }
            return TrapCode.None;
        },
        OP_FC_ELEM_DROP => {
            guard seg_idx < inst.elem_dropped.len else { return TrapCode.TableOutOfBounds; }
            inst.elem_dropped[seg_idx] = true;
            return TrapCode.None;
        },
        OP_FC_TABLE_COPY => {
            let dst_t = (ins.imm >> 8) & 0xFF;
            let src_t = ins.imm & 0xFF;
            let dti: i64 = dst_t;
            let sti: i64 = src_t;
            let dt64 = dti >= 0 && dti < mod.tables.len && mod.tables[dti].limits.is_mem64;
            let st64 = sti >= 0 && sti < mod.tables.len && mod.tables[sti].limits.is_mem64;
            if dt64 { guard fregs[ins.r0] <= 0xFFFFFFFF else { return TrapCode.TableOutOfBounds; } }
            if st64 { guard fregs[ins.r1] <= 0xFFFFFFFF else { return TrapCode.TableOutOfBounds; } }
            if dt64 && st64 { guard fregs[ins.r2] <= 0xFFFFFFFF else { return TrapCode.TableOutOfBounds; } }
            let dst = fregs[ins.r0] as! u32;
            let src = fregs[ins.r1] as! u32;
            let cnt = fregs[ins.r2] as! u32;
            guard (dst as u64) + cnt <= inst_table_size(inst, dst_t)
                && (src as u64) + cnt <= inst_table_size(inst, src_t)
            else {
                return TrapCode.TableOutOfBounds;
            }
            guard charge_bulk_fuel(exec, cnt) else { return TrapCode.OutOfFuel; }
            return inst_table_copy(inst, dst_t, src_t, dst, src, cnt);
        },
        OP_FC_TABLE_GROW => {
            let ti: i64 = seg_idx;
            let is_t64 = ti >= 0 && ti < mod.tables.len && mod.tables[ti].limits.is_mem64;
            if is_t64 {
                if fregs[ins.r2] > 0xFFFFFFFF {
                    fregs[ins.r0] = 0xFFFFFFFFFFFFFFFF;
                } else {
                    let prev = inst_table_grow(inst, seg_idx, fregs[ins.r2] as! u32, fregs[ins.r1] as! u32);
                    fregs[ins.r0] = if prev < 0 { 0xFFFFFFFFFFFFFFFF } else { prev as! u64 };
                }
            } else {
                fregs[ins.r0] = inst_table_grow(inst, seg_idx, fregs[ins.r2] as! u32, fregs[ins.r1] as! u32) as! u32;
            }
            return TrapCode.None;
        },
        OP_FC_TABLE_SIZE => {
            fregs[ins.r0] = inst_table_size(inst, seg_idx);
            return TrapCode.None;
        },
        OP_FC_TABLE_FILL => {
            let ti: i64 = seg_idx;
            let is_t64 = ti >= 0 && ti < mod.tables.len && mod.tables[ti].limits.is_mem64;
            if is_t64 {
                guard fregs[ins.r0] <= 0xFFFFFFFF && fregs[ins.r2] <= 0xFFFFFFFF else {
                    return TrapCode.TableOutOfBounds;
                }
            }
            let dst = fregs[ins.r0] as! u32;
            let cnt = fregs[ins.r2] as! u32;
            guard (dst as u64) + cnt <= inst_table_size(inst, seg_idx) else { return TrapCode.TableOutOfBounds; }
            guard charge_bulk_fuel(exec, cnt) else { return TrapCode.OutOfFuel; }
            return inst_table_fill(inst, seg_idx, dst, fregs[ins.r1] as! u32, cnt);
        },
        _ => { return TrapCode.UnsupportedOpcode; },
    }
}

fn exec_cold_float(regs: u64[:], fp: i64, ins: IrInstr) -> TrapCode {
    guard fp >= 0 && fp <= regs.len - MAX_FRAME_SLOTS else { return TrapCode.ValueStackExhausted; }
    let fregs = regs[fp..fp + MAX_FRAME_SLOTS];
    match ins.op {
        F32Unary => {
            let x = binary::f32_of_bits(fregs[ins.r1] as! u32);
            let r = match ins.imm {
                FOP_ABS => native_f32_abs(x),
                FOP_NEG => native_f32_neg(x),
                FOP_CEIL => native_f32_ceil(x),
                FOP_FLOOR => native_f32_floor(x),
                FOP_TRUNC => native_f32_trunc(x),
                FOP_NEAREST => native_f32_nearest(x),
                _ => native_f32_sqrt(x),
            };
            fregs[ins.r0] = binary::bits_of_f32(r);
        },
        F32MinMax => {
            let a = binary::f32_of_bits(fregs[ins.r1] as! u32);
            let b = binary::f32_of_bits(fregs[ins.r2] as! u32);
            let r = match ins.imm {
                FMM_MIN => native_f32_min(a, b),
                FMM_MAX => native_f32_max(a, b),
                _ => native_f32_copysign(a, b),
            };
            fregs[ins.r0] = binary::bits_of_f32(r);
        },
        F64Unary => {
            let x = binary::f64_of_bits(fregs[ins.r1]);
            let r = match ins.imm {
                FOP_ABS => native_f64_abs(x),
                FOP_NEG => native_f64_neg(x),
                FOP_CEIL => native_f64_ceil(x),
                FOP_FLOOR => native_f64_floor(x),
                FOP_TRUNC => native_f64_trunc(x),
                FOP_NEAREST => native_f64_nearest(x),
                _ => native_f64_sqrt(x),
            };
            fregs[ins.r0] = binary::bits_of_f64(r);
        },
        F64MinMax => {
            let a = binary::f64_of_bits(fregs[ins.r1]);
            let b = binary::f64_of_bits(fregs[ins.r2]);
            let r = match ins.imm {
                FMM_MIN => native_f64_min(a, b),
                FMM_MAX => native_f64_max(a, b),
                _ => native_f64_copysign(a, b),
            };
            fregs[ins.r0] = binary::bits_of_f64(r);
        },
        _ => { return TrapCode.UnsupportedOpcode; },
    }
    return TrapCode.None;
}

inline fn fail_exec(exec: ExecState&, trap: TrapCode) -> StepEvent {
    exec.active = false;
    return StepEvent { kind: StepKind.Trap, trap: trap, .. };
}

// Reuses the current call frame in place for `return_call` / `return_call_indirect` without growing `csp`.
// Handles internal callees, `ext_locals` callees, and imported host functions cleanly.
fn enter_tail_callee(
    inst:        Instance&,
    mod:         const Module&,
    exec:        ExecState&,
    abs_fp:      i64,
    target_func: u32,
    call_base:   u8,
) -> bool, StepEvent {
    let cb_i: i64 = call_base;
    if target_func < mod.import_func_count {
        let ii: i64 = target_func;
        guard ii >= 0 && ii < mod.import_funcs.len else { return true, fail_exec(exec, TrapCode.InvalidFunctionIndex); }
        let ti: i64 = mod.import_funcs[ii].type_idx;
        guard ti >= 0 && ti < mod.types.len else { return true, fail_exec(exec, TrapCode.InvalidTypeIndex); }
        let ft = mod.types[ti];
        let p_cnt: i64 = ft.param_len;
        let r_cnt: i64 = ft.result_len;
        let need_slots = max(max(p_cnt, r_cnt), 6);

        var target_base: i64 = exec.base_fp;
        var floor:       i64 = target_base + need_slots;
        exec.host_ret_cnt = 0;
        if exec.csp <= 0 {
            exec.active = false;
        } else {
            exec.csp -= 1;
            let abs_csp = exec.base_csp + exec.csp;
            guard abs_csp >= 0 && abs_csp < inst.fast_frames.len else {
                return true, fail_exec(exec, TrapCode.CallStackExhausted);
            }
            let cf = inst.fast_frames[abs_csp];
            let prev_abs_fp = exec.base_fp + cf.prev_fp;
            let caller_slots = find_fn_frame_slots(mod, max((cf.return_pc as i64) - 1, 0));
            let ret_slot_i: i64 = cf.ret_slot;
            if caller_slots > MAX_FRAME_SLOTS && ret_slot_i + need_slots > MAX_FRAME_SLOTS {
                target_base = prev_abs_fp + caller_slots;
                exec.host_ret_src = target_base;
                exec.host_ret_dst = prev_abs_fp + ret_slot_i;
                exec.host_ret_cnt = r_cnt;
            } else {
                target_base = prev_abs_fp + ret_slot_i;
            }
            floor = max(target_base + need_slots, prev_abs_fp + caller_slots);
            exec.fp = cf.prev_fp;
            exec.pc = cf.return_pc;
        }
        exec.reentrant_floor = floor;
        let tr_c = ensure_reg_capacity(inst, mod, target_base + need_slots, target_base);
        guard tr_c == TrapCode.None else { return true, fail_exec(exec, tr_c); }
        let src = abs_fp + cb_i;
        let src_end = src + p_cnt;
        let dst_end = target_base + p_cnt;
        guard src >= 0 && src <= src_end && src_end <= inst.regs.len
            && target_base >= 0 && target_base <= dst_end && dst_end <= inst.regs.len
        else {
            return true, fail_exec(exec, TrapCode.ValueStackExhausted);
        }
        if p_cnt > 0 && src != target_base {
            inst.regs[target_base..dst_end].move_from(inst.regs[src..src_end]);
            if mod.uses_v128 && src_end <= inst.v128_hi.len && dst_end <= inst.v128_hi.len {
                inst.v128_hi[target_base..dst_end].move_from(inst.v128_hi[src..src_end]);
            }
        }
        inst.fuel_remaining = exec.fuel;
        exec.last_inst_fuel = exec.fuel;
        return true, StepEvent {
            kind:       StepKind.HostCall,
            import_idx: target_func,
            args_base:  target_base,
            ..
        };
    }

    let fidx: i64 = target_func - mod.import_func_count;
    guard fidx >= 0 && fidx < mod.funcs.len else { return true, fail_exec(exec, TrapCode.InvalidFunctionIndex); }
    let callee = mod.funcs[fidx];
    let tr_c = ensure_reg_capacity(inst, mod, abs_fp + callee.frame_slots, abs_fp);
    guard tr_c == TrapCode.None else { return true, fail_exec(exec, tr_c); }

    let p_cnt: i64 = callee.param_count;
    let src = abs_fp + cb_i;
    let src_end = src + p_cnt;
    let dst_end = abs_fp + p_cnt;
    guard src >= 0 && src <= src_end && src_end <= inst.regs.len
        && abs_fp >= 0 && abs_fp <= dst_end && dst_end <= inst.regs.len
    else {
        return true, fail_exec(exec, TrapCode.ValueStackExhausted);
    }
    if p_cnt > 0 && cb_i != 0 {
        inst.regs[abs_fp..dst_end].move_from(inst.regs[src..src_end]);
        if mod.uses_v128 && src_end <= inst.v128_hi.len && dst_end <= inst.v128_hi.len {
            inst.v128_hi[abs_fp..dst_end].move_from(inst.v128_hi[src..src_end]);
        }
    }

    exec.pc = callee.ir_start;
    if callee.ext_locals {
        init_ext_frame_for_fn(inst, mod, callee, abs_fp);
    } else if callee.non_param_locals > 0 {
        if callee.has_ref_locals {
            init_ref_locals_for_fn(inst, mod, callee, abs_fp);
        } else {
            let z_start = abs_fp + p_cnt;
            let z_end = z_start + callee.non_param_locals;
            if z_start >= 0 && z_start <= z_end && z_end <= inst.regs.len {
                for &slot in inst.regs[z_start..z_end] { slot = 0; }
                if mod.uses_v128 && z_end <= inst.v128_hi.len {
                    for &slot in inst.v128_hi[z_start..z_end] { slot = 0; }
                }
            }
        }
    }
    return false, StepEvent { .. };
}

// Executes cold multi-memory load/store (`mem_idx` 0..15) for scalar and v128 memory ops.
fn exec_cold_mem_idx(inst: Instance&, fp: i64, ins: IrInstr) -> TrapCode {
    let f_end = fp + MAX_FRAME_SLOTS;
    guard fp >= 0 && fp <= f_end && f_end <= inst.regs.len else { return TrapCode.ValueStackExhausted; }
    let fregs = inst.regs[fp..f_end];
    guard fregs.len == MAX_FRAME_SLOTS else { return TrapCode.ValueStackExhausted; }
    let eff = (fregs[ins.r1] as! u32) as u64 + ins.imm;
    if ins.op == IrOp.MemLoadIdx {
        let mem_idx: u32 = ins.r2 >> 4;
        let kind:    u8  = ins.r2 & 0x0F;
        if kind == MEM_KIND_V128_LOAD {
            guard f_end <= inst.v128_hi.len else { return TrapCode.ValueStackExhausted; }
            let fhi = inst.v128_hi[fp..f_end];
            guard fhi.len == MAX_FRAME_SLOTS else { return TrapCode.ValueStackExhausted; }
            let lo, hi, tr_v = inst_memory_v128_load(inst, mem_idx, eff);
            guard tr_v == TrapCode.None else { return tr_v; }
            fregs[ins.r0] = lo;
            fhi[ins.r0] = hi;
            return TrapCode.None;
        }
        let v, tr_l = inst_memory_load(inst, mem_idx, kind, eff);
        guard tr_l == TrapCode.None else { return tr_l; }
        fregs[ins.r0] = v;
        return TrapCode.None;
    }
    let mem_idx: u32 = ins.r0 >> 4;
    let kind:    u8  = ins.r0 & 0x0F;
    if kind == MEM_KIND_V128_STORE {
        guard f_end <= inst.v128_hi.len else { return TrapCode.ValueStackExhausted; }
        let fhi = inst.v128_hi[fp..f_end];
        guard fhi.len == MAX_FRAME_SLOTS else { return TrapCode.ValueStackExhausted; }
        return inst_memory_v128_store(inst, mem_idx, eff, fregs[ins.r2], fhi[ins.r2]);
    }
    return inst_memory_store(inst, mem_idx, kind, eff, fregs[ins.r2]);
}

// Executes Memory64 (`is_mem64 == true`) load/store with 64-bit base and overflow-checked 64-bit offset.
fn exec_cold_mem64(inst: Instance&, mod: const Module&, fp: i64, ins: IrInstr) -> TrapCode {
    let f_end = fp + MAX_FRAME_SLOTS;
    guard fp >= 0 && fp <= f_end && f_end <= inst.regs.len else { return TrapCode.ValueStackExhausted; }
    let fregs = inst.regs[fp..f_end];
    guard fregs.len == MAX_FRAME_SLOTS else { return TrapCode.ValueStackExhausted; }
    let ci: i64 = ins.imm;
    guard ci >= 0 && ci < mod.const64.len else { return TrapCode.MemoryOutOfBounds; }
    let base64 = fregs[ins.r1];
    let off64 = mod.const64[ci];
    guard base64 <= 0xFFFFFFFFFFFFFFFF - off64 else { return TrapCode.MemoryOutOfBounds; }
    let eff = base64 + off64;
    if ins.op == IrOp.MemLoad64 {
        let mem_idx: u32 = ins.r2 >> 4;
        let kind:    u8  = ins.r2 & 0x0F;
        let v, tr_l = inst_memory_load(inst, mem_idx, kind, eff);
        guard tr_l == TrapCode.None else { return tr_l; }
        fregs[ins.r0] = v;
        return TrapCode.None;
    }
    let mem_idx: u32 = ins.r0 >> 4;
    let kind:    u8  = ins.r0 & 0x0F;
    return inst_memory_store(inst, mem_idx, kind, eff, fregs[ins.r2]);
}
