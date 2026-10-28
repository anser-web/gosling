// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Example demonstrating WASI Preview 1 execution in Gosling:
// Loads a WebAssembly module that imports wasi_snapshot_preview1.fd_write,
// executes _start(), and emits output through the host WASI interface.
import std;
import core from "..";
import gosling from "..";

fn main() {
    print("=== Gosling WebAssembly WASI Preview 1 Example ===\n");

    let wasm_bytes: u8[..256] = [
        // Magic & Version (\0asm, version 1)
        0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00,

        // Type Section: 2 types
        // Type 0: (i32, i32, i32, i32) -> (i32) [fd_write signature]
        // Type 1: () -> () [_start signature]
        0x01, 0x0C, 0x02,
        0x60, 0x04, 0x7F, 0x7F, 0x7F, 0x7F, 0x01, 0x7F,
        0x60, 0x00, 0x00,

        // Import Section: 1 import
        // wasi_snapshot_preview1.fd_write -> type 0
        0x02, 0x23, 0x01,
        0x16, 'w', 'a', 's', 'i', '_', 's', 'n', 'a', 'p', 's', 'h', 'o', 't', '_', 'p', 'r', 'e', 'v', 'i', 'e', 'w', '1',
        0x08, 'f', 'd', '_', 'w', 'r', 'i', 't', 'e',
        0x00, 0x00,

        // Function Section: 1 function -> type 1
        0x03, 0x02, 0x01, 0x01,

        // Memory Section: 1 memory (min=1, no max)
        0x05, 0x03, 0x01, 0x00, 0x01,

        // Export Section: 1 export "_start" -> func 1
        0x07, 0x0A, 0x01,
        0x06, '_', 's', 't', 'a', 'r', 't',
        0x00, 0x01,

        // Code Section: 1 function body (_start)
        0x0A, 0x0F, 0x01, 0x0D,
        0x00,             // 0 locals
        0x41, 0x01,       // i32.const 1 (fd = stdout)
        0x41, 0x00,       // i32.const 0 (iovs_ptr = 0)
        0x41, 0x01,       // i32.const 1 (iovs_len = 1)
        0x41, 0x08,       // i32.const 8 (nwritten_ptr = 8)
        0x10, 0x00,       // call 0 (fd_write)
        0x1A,             // drop
        0x0B,             // end

        // Data Section: 2 segments
        // Segment 0: iovec at offset 0 { base: 100, len: 25 }
        // Segment 1: string at offset 100
        0x0B, 0x2D, 0x02,
        0x00, 0x41, 0x00, 0x0B, 0x08, 0x64, 0x00, 0x00, 0x00, 0x19, 0x00, 0x00, 0x00,
        0x00, 0x41, 0xE4, 0x00, 0x0B, 0x19,
        'H', 'e', 'l', 'l', 'o', ' ', 'f', 'r', 'o', 'm', ' ',
        'G', 'o', 's', 'l', 'i', 'n', 'g', ' ', 'W', 'A', 'S', 'I', '!', '\n',
    ];

    let mod, err = gosling::parse_module(wasm_bytes[..]);
    guard err == gosling::WasmError.Ok else {
        print("Failed to parse WASI module: ");
        print(gosling::wasm_error_name(err));
        print("\n");
        return;
    }

    var inst, inst_err = gosling::instantiate(mod);
    guard inst_err == gosling::TrapCode.None else {
        print("Failed to instantiate WASI module: ");
        print(gosling::trap_code_name(inst_err));
        print("\n");
        return;
    }

    let empty_args: gosling::Val[..1] = [];
    let _, call_err = gosling::call(inst, "_start", empty_args[..]);
    guard call_err == gosling::TrapCode.None else {
        print("WASI execution trapped!\n");
        return;
    }

    print("WASI output:\n");
    print(inst.vm.wasi_ctx.captured_stdout[..]);
    print("WASI module executed cleanly.\n");
}
