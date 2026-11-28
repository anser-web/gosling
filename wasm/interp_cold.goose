// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Cold-path IR instruction handlers, WASI Preview 1 register dispatch, and v128 SIMD kernels.
// Separated from `run_ir_loop` so the hot register-machine loop stays compact in instruction cache.
namespace gosling;

import std;
import binary;
import core;
import .types;
import .opcodes;
import .ir;
import .memory;
import .table;
import .module;
import .wasi;
import .state;
import .vfs;

// Dispatches an imported WASI Preview 1 host function directly from/to register slots.
fn dispatch_import_regs(inst: Instance&, mod: const Module&, imp_idx: u32, base: i64) -> TrapCode {
    guard imp_idx < mod.import_funcs.len else { return TrapCode.InvalidFunctionIndex; }
    let imp = mod.import_funcs[imp_idx as i64];
    guard imp.module_name[..] == "wasi_snapshot_preview1" else { return TrapCode.HostTrap; }
    guard base >= 0 && base <= inst.regs.len - 9 else { return TrapCode.ValueStackExhausted; }
    let r = inst.regs[base..base + 9];

    let a0 = (r[0] as! u32) as! i32;
    let a1 = (r[1] as! u32) as! i32;
    let a2 = (r[2] as! u32) as! i32;
    let a3 = (r[3] as! u32) as! i32;
    let a4 = (r[4] as! u32) as! i32;
    let a5 = (r[5] as! u32) as! i32;
    let name = imp.field_name[..];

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
    let l_start = fn_body.local_start as i64;
    let l_len = fn_body.local_decl_len as i64;
    guard l_start >= 0 && l_len >= 0 && l_start <= mod.local_decls.len - l_len else { return; }
    let decls = mod.local_decls[l_start..l_start + l_len];
    for g in l_len {
        let grp = decls[g];
        let def_bits: u64 = if grp.val_type == ValType.FuncRef || grp.val_type == ValType.ExternRef {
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
    guard fp >= 0 && ext_base + p_cnt <= inst.regs.len else { return; }
    for i in p_cnt {
        inst.regs[ext_base + i] = inst.regs[fp + i];
        if mod.uses_v128 && ext_base + i < inst.v128_hi.len && fp + i < inst.v128_hi.len {
            inst.v128_hi[ext_base + i] = inst.v128_hi[fp + i];
        }
    }
    var cur = ext_base + p_cnt;
    let l_start = fn_body.local_start as i64;
    let l_len = fn_body.local_decl_len as i64;
    guard l_start >= 0 && l_len >= 0 && l_start <= mod.local_decls.len - l_len else { return; }
    let decls = mod.local_decls[l_start..l_start + l_len];
    for g in l_len {
        let grp = decls[g];
        let def_bits: u64 = if grp.val_type == ValType.FuncRef || grp.val_type == ValType.ExternRef {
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
        if pc >= st && pc <= st + ln {
            return max(f.frame_slots as i64, MAX_FRAME_SLOTS);
        }
    }
    return MAX_FRAME_SLOTS;
}

fn lane8_eq(a: u64, b: u64) -> u64 {
    var res: u64 = 0;
    for i in 8 {
        let sh = (i as u64) * 8;
        if ((a >> sh) & 0xFF) == ((b >> sh) & 0xFF) { res |= (0xFF as u64) << sh; }
    }
    return res;
}

fn lane8_add_sub(a: u64, b: u64, is_sub: bool) -> u64 {
    var res: u64 = 0;
    for i in 8 {
        let sh = (i as u64) * 8;
        let x = ((a >> sh) & 0xFF) as! u8;
        let y = ((b >> sh) & 0xFF) as! u8;
        let z = if is_sub { x - y } else { x + y };
        res |= (z as u64) << sh;
    }
    return res;
}

fn lane32_add_sub(a: u64, b: u64, is_sub: bool) -> u64 {
    let a0 = a as! u32;
    let b0 = b as! u32;
    let a1 = (a >> 32) as! u32;
    let b1 = (b >> 32) as! u32;
    let w0 = (if is_sub { a0 - b0 } else { a0 + b0 }) as u64;
    let w1 = (if is_sub { a1 - b1 } else { a1 + b1 }) as u64;
    return w0 | (w1 << 32);
}

fn v128_i8x16_bitmask(lo: u64, hi: u64) -> u32 {
    var mask: u32 = 0;
    for i in 8 {
        let sh = (i as u64) * 8;
        if ((lo >> sh) & 0x80) != 0 { mask |= (1 as u32) << (i as! u32); }
        if ((hi >> sh) & 0x80) != 0 { mask |= (1 as u32) << ((i + 8) as! u32); }
    }
    return mask;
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

fn exec_cold_simd(inst: Instance&, mod: const Module&, fp: i64, ins: IrInstr) -> TrapCode {
    guard fp >= 0 && fp <= inst.regs.len - MAX_FRAME_SLOTS else { return TrapCode.ValueStackExhausted; }
    guard fp <= inst.v128_hi.len - MAX_FRAME_SLOTS else { return TrapCode.ValueStackExhausted; }
    let fregs = inst.regs[fp..fp + MAX_FRAME_SLOTS];
    let fhi = inst.v128_hi[fp..fp + MAX_FRAME_SLOTS];

    if ins.op == IrOp.V128Load {
        let eff = (fregs[ins.r1] as! u32) as u64 + ins.imm;
        guard check_bounds(inst.mem, eff, 16) else { return TrapCode.MemoryOutOfBounds; }
        fregs[ins.r0] = core::read_le_u64(inst.mem.bytes[..], eff as! i64);
        fhi[ins.r0] = core::read_le_u64(inst.mem.bytes[..], (eff + 8) as! i64);
        return TrapCode.None;
    }
    if ins.op == IrOp.V128Store {
        let eff = (fregs[ins.r1] as! u32) as u64 + ins.imm;
        guard check_bounds(inst.mem, eff, 16) else { return TrapCode.MemoryOutOfBounds; }
        core::write_le_u64_at(inst.mem.bytes[..], eff as! i64, fregs[ins.r2]);
        core::write_le_u64_at(inst.mem.bytes[..], (eff + 8) as! i64, fhi[ins.r2]);
        return TrapCode.None;
    }
    if ins.op == IrOp.V128Const {
        let ci: i64 = ins.imm;
        guard ci >= 0 && ci <= mod.const64.len - 2 else { return TrapCode.UnsupportedOpcode; }
        fregs[ins.r0] = mod.const64[ci];
        fhi[ins.r0] = mod.const64[ci + 1];
        return TrapCode.None;
    }

    let alo = fregs[ins.r1];
    let ahi = fhi[ins.r1];
    let blo = fregs[ins.r2];
    let bhi = fhi[ins.r2];
    var lo: u64 = 0;
    var hi: u64 = 0;
    match ins.imm {
        OP_SIMD_I8X16_SPLAT => {
            let b = alo & 0xFF;
            let w = b | (b << 8) | (b << 16) | (b << 24) | (b << 32) | (b << 40) | (b << 48) | (b << 56);
            lo = w;
            hi = w;
        },
        OP_SIMD_I16X8_SPLAT => {
            let w16 = alo & 0xFFFF;
            let w = w16 | (w16 << 16) | (w16 << 32) | (w16 << 48);
            lo = w;
            hi = w;
        },
        OP_SIMD_I32X4_SPLAT => {
            let u: u64 = alo as! u32;
            lo = u | (u << 32);
            hi = lo;
        },
        OP_SIMD_I64X2_SPLAT => { lo = alo; hi = alo; },
        OP_SIMD_V128_NOT => { lo = ~alo; hi = ~ahi; },
        OP_SIMD_I8X16_BITMASK => {
            fregs[ins.r0] = v128_i8x16_bitmask(alo, ahi);
            return TrapCode.None;
        },
        OP_SIMD_I8X16_EQ => { lo = lane8_eq(alo, blo); hi = lane8_eq(ahi, bhi); },
        OP_SIMD_I8X16_NE => { lo = ~lane8_eq(alo, blo); hi = ~lane8_eq(ahi, bhi); },
        OP_SIMD_V128_AND => { lo = alo & blo; hi = ahi & bhi; },
        OP_SIMD_V128_ANDNOT => { lo = alo & (~blo); hi = ahi & (~bhi); },
        OP_SIMD_V128_OR => { lo = alo | blo; hi = ahi | bhi; },
        OP_SIMD_V128_XOR => { lo = alo ^ blo; hi = ahi ^ bhi; },
        OP_SIMD_I8X16_ADD => { lo = lane8_add_sub(alo, blo, false); hi = lane8_add_sub(ahi, bhi, false); },
        OP_SIMD_I8X16_SUB => { lo = lane8_add_sub(alo, blo, true); hi = lane8_add_sub(ahi, bhi, true); },
        OP_SIMD_I32X4_ADD => { lo = lane32_add_sub(alo, blo, false); hi = lane32_add_sub(ahi, bhi, false); },
        OP_SIMD_I32X4_SUB => { lo = lane32_add_sub(alo, blo, true); hi = lane32_add_sub(ahi, bhi, true); },
        OP_SIMD_I64X2_ADD => { lo = alo + blo; hi = ahi + bhi; },
        OP_SIMD_I64X2_SUB => { lo = alo - blo; hi = ahi - bhi; },
        _ => { return TrapCode.UnsupportedOpcode; },
    }
    fregs[ins.r0] = lo;
    fhi[ins.r0] = hi;
    return TrapCode.None;
}

fn exec_cold_bulk(inst: Instance&, mod: const Module&, fp: i64, ins: IrInstr) -> TrapCode {
    guard fp >= 0 && fp <= inst.regs.len - MAX_FRAME_SLOTS else { return TrapCode.ValueStackExhausted; }
    let fregs = inst.regs[fp..fp + MAX_FRAME_SLOTS];
    let sub = ins.imm >> 24;
    let seg_idx = ins.imm & 0x00FFFFFF;

    match sub {
        OP_FC_MEMORY_INIT => {
            let dst = fregs[ins.r0] as! u32;
            let src_offset = fregs[ins.r1] as! u32;
            let count = fregs[ins.r2] as! u32;
            guard seg_idx < mod.data_segments.len && seg_idx < inst.data_dropped.len else {
                return TrapCode.MemoryOutOfBounds;
            }
            if inst.data_dropped[seg_idx] {
                guard count == 0 && src_offset == 0 && check_bounds(inst.mem, dst, 0) else {
                    return TrapCode.MemoryOutOfBounds;
                }
                return TrapCode.None;
            }
            let seg_bytes = data_segment_slice(mod, mod.data_segments[seg_idx]);
            let src_end = (src_offset as u64) + count;
            guard src_end <= (seg_bytes.len as! u64) && check_bounds(inst.mem, dst, count) else {
                return TrapCode.MemoryOutOfBounds;
            }
            if count > 0 {
                let so_i: i64 = src_offset;
                let se_i: i64 = src_end as! i64;
                guard so_i >= 0 && so_i <= se_i && se_i <= seg_bytes.len else {
                    return TrapCode.MemoryOutOfBounds;
                }
                gosling_mem_init(inst.mem.bytes[..], dst, seg_bytes[so_i..se_i], count);
            }
            return TrapCode.None;
        },
        OP_FC_DATA_DROP => {
            guard seg_idx < inst.data_dropped.len else { return TrapCode.MemoryOutOfBounds; }
            inst.data_dropped[seg_idx] = true;
            return TrapCode.None;
        },
        OP_FC_MEMORY_COPY => {
            return memory_copy(inst.mem, fregs[ins.r0] as! u32, fregs[ins.r1] as! u32, fregs[ins.r2] as! u32);
        },
        OP_FC_MEMORY_FILL => {
            return memory_fill(inst.mem, fregs[ins.r0] as! u32, (fregs[ins.r1] & 0xFF) as! u8, fregs[ins.r2] as! u32);
        },
        OP_FC_TABLE_INIT => {
            let dst = fregs[ins.r0] as! u32;
            let src_offset = fregs[ins.r1] as! u32;
            let count = fregs[ins.r2] as! u32;
            let tbl_idx = (ins.imm >> 20) & 0xF;
            let elem_idx = ins.imm & 0x000FFFFF;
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
            let base:  i64 = (seg.elem_start as i64) + src_offset;
            let cnt_i: i64 = count;
            guard base >= 0 && cnt_i >= 0 && base <= mod.elem_funcs.len - cnt_i else {
                return TrapCode.TableOutOfBounds;
            }
            let ef_slice = mod.elem_funcs[base..base + cnt_i];
            for i in cnt_i {
                let t_set = inst_table_set(inst, tbl_idx, dst + (i as! u32), ef_slice[i]);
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
            let dst_t = (ins.imm >> 4) & 0xF;
            let src_t = ins.imm & 0xF;
            return inst_table_copy(
                inst, dst_t, src_t, fregs[ins.r0] as! u32, fregs[ins.r1] as! u32, fregs[ins.r2] as! u32,
            );
        },
        OP_FC_TABLE_GROW => {
            fregs[ins.r0] = inst_table_grow(inst, seg_idx, fregs[ins.r2] as! u32, fregs[ins.r1] as! u32) as! u32;
            return TrapCode.None;
        },
        OP_FC_TABLE_SIZE => {
            fregs[ins.r0] = inst_table_size(inst, seg_idx);
            return TrapCode.None;
        },
        OP_FC_TABLE_FILL => {
            return inst_table_fill(inst, seg_idx, fregs[ins.r0] as! u32, fregs[ins.r1] as! u32, fregs[ins.r2] as! u32);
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
