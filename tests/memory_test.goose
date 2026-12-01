// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// Verification suite for WebAssembly Linear Memory Subsystem (wasm/memory.goose).
//
// RUN: goose build -o %t.exe %s
// RUN: %t.exe
import std;
import gosling from "..";
import lit from "github.com/Lemon4ksan/goose-lit@v0.1.0";

fn test_memory_creation_and_bounds(t: lit::T&) {
    t.run("Initial Allocation & Page Capacity") { sub =>
        var mem = gosling::Memory { .. };
        let ok = gosling::init_memory(mem, 1, 2, true);
        sub.assert_true(ok, "init_memory succeeds");
        sub.assert_eq(mem.pages, 1 as u32, "initial page count 1");
        sub.assert_eq(mem.max_pages, 2 as u32, "max pages 2");
        sub.assert_true(gosling::check_bounds(mem, 0, 1), "bounds check offset 0 size 1");
        sub.assert_true(gosling::check_bounds(mem, 65535, 1), "bounds check last byte of page 0");
        sub.assert_false(gosling::check_bounds(mem, 65536, 1), "bounds check byte beyond page 0");
        sub.assert_false(gosling::check_bounds(mem, 65535, 2), "bounds check crossing page 0 boundary");

        var capped = gosling::Memory { .. };
        sub.assert_false(gosling::init_memory(capped, 300, 300, true, 256), "min_pages > hard_max fails closed");
    };

    t.run("Memory Growth & Upper Limits") { sub =>
        var mem = gosling::Memory { .. };
        sub.assert_true(gosling::init_memory(mem, 1, 2, true), "init succeeds");

        let prev = gosling::memory_grow(mem, 1);
        sub.assert_eq(prev, 1 as i32, "previous page count was 1");
        sub.assert_eq(mem.pages, 2 as u32, "new page count is 2");
        sub.assert_true(gosling::check_bounds(mem, 65536, 1), "byte 65536 now accessible");
        sub.assert_true(gosling::check_bounds(mem, 131071, 1), "last byte of page 1 accessible");
        sub.assert_false(gosling::check_bounds(mem, 131072, 1), "byte beyond page 1 rejected");

        let fail_grow = gosling::memory_grow(mem, 1);
        sub.assert_eq(fail_grow, -1 as i32, "growth beyond max_pages returns -1");
        sub.assert_eq(mem.pages, 2 as u32, "page count unchanged");
    };
}

fn test_loads_and_stores(t: lit::T&) {
    t.run("Byte Loads and Stores") { sub =>
        var mem = gosling::Memory { .. };
        sub.assert_true(gosling::init_memory(mem, 1, 1, true), "init succeeds");

        let t1 = gosling::store_u8(mem, 10, 0xFE as u8);
        sub.assert_eq(t1, gosling::TrapCode.None, "store_u8 succeeds");

        let b, t2 = gosling::load_u8(mem, 10);
        sub.assert_eq(t2, gosling::TrapCode.None, "load_u8 succeeds");
        sub.assert_eq(b, 0xFE as u8, "load_u8 matches stored value");

        let s, t3 = gosling::load_i8_s(mem, 10);
        sub.assert_eq(t3, gosling::TrapCode.None, "load_i8_s succeeds");
        sub.assert_eq(s, -2 as i32, "load_i8_s signs 0xFE to -2");

        let t_oob_s = gosling::store_u8(mem, 65536, 1 as u8);
        sub.assert_eq(t_oob_s, gosling::TrapCode.MemoryOutOfBounds, "store_u8 out of bounds trap");

        let _, t_oob_l = gosling::load_u8(mem, 65536);
        sub.assert_eq(t_oob_l, gosling::TrapCode.MemoryOutOfBounds, "load_u8 out of bounds trap");
    };

    t.run("16-Bit Integer Loads and Stores") { sub =>
        var mem = gosling::Memory { .. };
        sub.assert_true(gosling::init_memory(mem, 1, 1, true), "init succeeds");

        let t_st = gosling::store_u16_le(mem, 20, 0xFF80 as u16);
        sub.assert_eq(t_st, gosling::TrapCode.None, "store_u16_le succeeds");

        let u_val, t_lu = gosling::load_u16_le(mem, 20);
        sub.assert_eq(t_lu, gosling::TrapCode.None, "load_u16_le succeeds");
        sub.assert_eq(u_val, 0xFF80 as u16, "load_u16_le matches stored");

        let s_val, t_ls = gosling::load_i16_s(mem, 20);
        sub.assert_eq(t_ls, gosling::TrapCode.None, "load_i16_s succeeds");
        sub.assert_eq(s_val, -128 as i32, "load_i16_s sign extends 0xFF80 to -128");
    };

    t.run("32-Bit and 64-Bit Integer Loads and Stores") { sub =>
        var mem = gosling::Memory { .. };
        sub.assert_true(gosling::init_memory(mem, 1, 1, true), "init succeeds");

        let t_s32 = gosling::store_u32_le(mem, 100, 0x12345678);
        sub.assert_eq(t_s32, gosling::TrapCode.None, "store_u32_le succeeds");

        let u32_val, t_l32 = gosling::load_u32_le(mem, 100);
        sub.assert_eq(t_l32, gosling::TrapCode.None, "load_u32_le succeeds");
        sub.assert_eq(u32_val, 0x12345678 as u32, "load_u32_le matches");

        let t_s64 = gosling::store_u64_le(mem, 200, 0x1122334455667788);
        sub.assert_eq(t_s64, gosling::TrapCode.None, "store_u64_le succeeds");

        let u64_val, t_l64 = gosling::load_u64_le(mem, 200);
        sub.assert_eq(t_l64, gosling::TrapCode.None, "load_u64_le succeeds");
        sub.assert_eq(u64_val, 0x1122334455667788 as u64, "load_u64_le matches");
    };

    t.run("Floating Point Loads and Stores") { sub =>
        var mem = gosling::Memory { .. };
        sub.assert_true(gosling::init_memory(mem, 1, 1, true), "init succeeds");

        let t_sf32 = gosling::store_f32(mem, 300, 42.5);
        sub.assert_eq(t_sf32, gosling::TrapCode.None, "store_f32 succeeds");

        let f32_val, t_lf32 = gosling::load_f32(mem, 300);
        sub.assert_eq(t_lf32, gosling::TrapCode.None, "load_f32 succeeds");
        sub.assert_true(f32_val == 42.5, "load_f32 matches stored 42.5");

        let t_sf64 = gosling::store_f64(mem, 400, 123456.789);
        sub.assert_eq(t_sf64, gosling::TrapCode.None, "store_f64 succeeds");

        let f64_val, t_lf64 = gosling::load_f64(mem, 400);
        sub.assert_eq(t_lf64, gosling::TrapCode.None, "load_f64 succeeds");
        sub.assert_true(f64_val == 123456.789, "load_f64 matches stored double");
    };
}

fn test_bulk_memory_operations(t: lit::T&) {
    t.run("Memory Fill and Copy") { sub =>
        var mem = gosling::Memory { .. };
        sub.assert_true(gosling::init_memory(mem, 1, 1, true), "init succeeds");

        let t_fill = gosling::memory_fill(mem, 100, 0xAA as u8, 64);
        sub.assert_eq(t_fill, gosling::TrapCode.None, "memory_fill succeeds");

        for i in 64 {
            let b, _ = gosling::load_u8(mem, (100 + i) as u64);
            sub.assert_eq(b, 0xAA as u8, "byte matches fill value");
        }

        let t_copy = gosling::memory_copy(mem, 300, 100, 32);
        sub.assert_eq(t_copy, gosling::TrapCode.None, "memory_copy succeeds");

        for i in 32 {
            let b, _ = gosling::load_u8(mem, (300 + i) as u64);
            sub.assert_eq(b, 0xAA as u8, "copied byte matches source");
        }

        let t_oob_copy = gosling::memory_copy(mem, 65530, 100, 32);
        sub.assert_eq(t_oob_copy, gosling::TrapCode.MemoryOutOfBounds, "out of bounds copy traps");

        let t_zero_in = gosling::memory_copy(mem, 100, 200, 0);
        sub.assert_eq(t_zero_in, gosling::TrapCode.None, "zero count in bounds copy succeeds");

        let t_zero_fill_in = gosling::memory_fill(mem, 100, 0, 0);
        sub.assert_eq(t_zero_fill_in, gosling::TrapCode.None, "zero count in bounds fill succeeds");

        let t_zero_oob_dst = gosling::memory_copy(mem, 70000, 100, 0);
        sub.assert_eq(t_zero_oob_dst, gosling::TrapCode.MemoryOutOfBounds, "zero count out of bounds dst copy traps");

        let t_zero_oob_src = gosling::memory_copy(mem, 100, 70000, 0);
        sub.assert_eq(t_zero_oob_src, gosling::TrapCode.MemoryOutOfBounds, "zero count out of bounds src copy traps");

        let t_zero_fill_oob = gosling::memory_fill(mem, 70000, 0, 0);
        sub.assert_eq(t_zero_fill_oob, gosling::TrapCode.MemoryOutOfBounds, "zero count out of bounds fill traps");

        for i in 16 {
            let _ = gosling::store_u8(mem, (500 + i) as u64, (i + 1) as! u8);
        }
        let t_ov_fwd = gosling::memory_copy(mem, 504, 500, 16);
        sub.assert_eq(t_ov_fwd, gosling::TrapCode.None, "overlapping forward copy succeeds");
        let b0, _ = gosling::load_u8(mem, 504);
        let b15, _ = gosling::load_u8(mem, 519);
        sub.assert_eq(b0, 1 as u8, "overlapping byte 0 preserved");
        sub.assert_eq(b15, 16 as u8, "overlapping byte 15 preserved");

        let t_ov_bwd = gosling::memory_copy(mem, 500, 504, 16);
        sub.assert_eq(t_ov_bwd, gosling::TrapCode.None, "overlapping backward copy succeeds");
        let b_bwd0, _ = gosling::load_u8(mem, 500);
        let b_bwd15, _ = gosling::load_u8(mem, 515);
        sub.assert_eq(b_bwd0, 1 as u8, "backward overlapping byte 0 preserved");
        sub.assert_eq(b_bwd15, 16 as u8, "backward overlapping byte 15 preserved");
    };
}

fn main() {
    var runner = lit::new_runner("Gosling WebAssembly Linear Memory Suite", lit::Verbosity.Verbose);
    lit::run_case(runner, "1. Memory Creation, Pages & Growth", test_memory_creation_and_bounds);
    lit::run_case(runner, "2. Primitives Loads and Stores", test_loads_and_stores);
    lit::run_case(runner, "3. Bulk Memory Copy & Fill", test_bulk_memory_operations);
    let ok = lit::finish(runner);
    assert(ok);
}
