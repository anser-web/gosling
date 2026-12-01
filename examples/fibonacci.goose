// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// Example demonstrating sandboxed WebAssembly execution in Goose:
// Parses an iterative factorial Wasm module, instantiates a Gosling sandbox,
// and computes factorials 1..10.
import std;
import gosling from "..";

fn main() {
    print("=== Gosling WebAssembly Runtime Factorial Example ===\n");

    let wasm_bytes: u8[..128] = [
        // Magic & Version (\0asm, version 1)
        0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00,
        // Type Section: 1 type (i32) -> (i32)
        0x01, 0x06, 0x01, 0x60, 0x01, 0x7F, 0x01, 0x7F,
        // Function Section: 1 func -> type 0
        0x03, 0x02, 0x01, 0x00,
        // Export Section: "factorial" -> func 0
        0x07, 0x0D, 0x01, 0x09,
        'f', 'a', 'c', 't', 'o', 'r', 'i', 'a', 'l',
        0x00, 0x00,
        // Code Section: 1 function body
        0x0A, 0x29, 0x01, 0x27,
        0x01, 0x01, 0x7F, // 1 local variable: i32 (local 1 = accumulator)
        0x41, 0x01,       // i32.const 1
        0x21, 0x01,       // local.set 1
        0x02, 0x40,       // block
        0x03, 0x40,       // loop
        0x20, 0x00,       // local.get 0 (n)
        0x41, 0x01,       // i32.const 1
        0x4C,             // i32.le_s
        0x0D, 0x01,       // br_if 1 (exit loop if n <= 1)
        0x20, 0x01,       // local.get 1 (acc)
        0x20, 0x00,       // local.get 0 (n)
        0x6C,             // i32.mul
        0x21, 0x01,       // local.set 1
        0x20, 0x00,       // local.get 0 (n)
        0x41, 0x01,       // i32.const 1
        0x6B,             // i32.sub
        0x21, 0x00,       // local.set 0
        0x0C, 0x00,       // br 0 (continue loop)
        0x0B,             // end loop
        0x0B,             // end block
        0x20, 0x01,       // local.get 1
        0x0B,             // end function
    ];

    var mod = gosling::Module { .. };
    let err = gosling::parse_module(mod, wasm_bytes[..]);
    guard err == gosling::WasmError.Ok else {
        print("Failed to parse module: ", gosling::wasm_error_name(err), "\n");
        return;
    }

    var inst = gosling::Instance { .. };
    let inst_err = gosling::instantiate(inst, mod);
    guard inst_err == gosling::TrapCode.None else {
        print("Failed to instantiate module: ", gosling::trap_code_name(inst_err), "\n");
        return;
    }

    print("Wasm module instantiated successfully.\n");
    print("Computing factorial(1..10):\n");

    for n in 1..11 {
        let args: gosling::Val[1] = [gosling::val_i32(n as! i32)];
        let results, call_err = gosling::call(inst, mod, "factorial", args[..]);
        guard call_err == gosling::TrapCode.None else {
            print("Execution trapped: ", gosling::trap_code_name(call_err), "\n");
            return;
        }

        let ans = gosling::as_i32(results[0]);
        print(n, "! = ", ans, "\n");
    }
}
