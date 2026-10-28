// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Verification suite for WebAssembly Table & Indirect Dispatch Subsystem (wasm/table.goose).
import std;
import core from "..";
import gosling from "..";

fn test_table_operations(t: core::T&) {
    t.run("Table Creation & Growth") { sub =>
        var tbl = gosling::new_table(gosling::ValType.FuncRef, 4, 8, true);
        sub.assert_eq(tbl.size, 4 as u32, "initial table size 4");
        sub.assert_eq(tbl.max_size, 8 as u32, "max table size 8");

        let prev = gosling::table_grow(tbl, 2, 0xFFFFFFFF);
        sub.assert_eq(prev, 4 as i32, "previous size 4");
        sub.assert_eq(tbl.size, 6 as u32, "new size 6");

        // Growing beyond max_size (8)
        let fail_grow = gosling::table_grow(tbl, 3, 0);
        sub.assert_eq(fail_grow, -1 as i32, "grow beyond max_size returns -1");
        sub.assert_eq(tbl.size, 6 as u32, "size remains 6");
    };

    t.run("Table Get and Set with Bounds Checks") { sub =>
        var tbl = gosling::new_table(gosling::ValType.FuncRef, 4, 4, true);

        let t_set = gosling::table_set(tbl, 2, 42);
        sub.assert_eq(t_set, gosling::TrapCode.None, "table_set element 2 succeeds");

        let val, t_get = gosling::table_get(tbl, 2);
        sub.assert_eq(t_get, gosling::TrapCode.None, "table_get element 2 succeeds");
        sub.assert_eq(val, 42 as u32, "retrieved element matches stored");

        // Uninitialized access: element 0 has 0xFFFFFFFF
        let _, t_uninit = gosling::table_get(tbl, 0);
        sub.assert_eq(t_uninit, gosling::TrapCode.UninitializedElement, "uninitialized element traps");

        // Out of bounds get/set
        let _, t_oob_g = gosling::table_get(tbl, 4);
        sub.assert_eq(t_oob_g, gosling::TrapCode.TableOutOfBounds, "get out of bounds traps");

        let t_oob_s = gosling::table_set(tbl, 4, 10);
        sub.assert_eq(t_oob_s, gosling::TrapCode.TableOutOfBounds, "set out of bounds traps");
    };

    t.run("Table Element Segment Bulk Init") { sub =>
        var tbl = gosling::new_table(gosling::ValType.FuncRef, 10, 10, true);
        let funcs: u32[3] = [100, 101, 102];

        let t_init = gosling::table_init(tbl, 3, funcs[..]);
        sub.assert_eq(t_init, gosling::TrapCode.None, "table_init succeeds");

        let v0, _ = gosling::table_get(tbl, 3);
        let v1, _ = gosling::table_get(tbl, 4);
        let v2, _ = gosling::table_get(tbl, 5);
        sub.assert_eq(v0, 100 as u32, "element 3 is 100");
        sub.assert_eq(v1, 101 as u32, "element 4 is 101");
        sub.assert_eq(v2, 102 as u32, "element 5 is 102");

        // Zero-length table_init bounds enforcement (W3C WebAssembly spec compliance)
        let empty_funcs: u32[..1] = [];
        let t_empty_in = gosling::table_init(tbl, 5, empty_funcs[..]);
        sub.assert_eq(t_empty_in, gosling::TrapCode.None, "table_init empty slice in bounds succeeds");

        let t_empty_oob = gosling::table_init(tbl, 20, empty_funcs[..]);
        sub.assert_eq(t_empty_oob, gosling::TrapCode.TableOutOfBounds, "table_init empty slice out of bounds traps");
    };
}

fn main() {
    var runner = core::new_runner("Gosling WebAssembly Table Subsystem Suite", core::Verbosity.Verbose);
    core::run_case(runner, "1. Table Creation, Growth & Element Access", test_table_operations);
    let ok = core::finish(runner);
    assert(ok);
}
