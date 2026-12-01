// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// Gosling benchmark runner comparing execution throughput and cold-start latency.
import std;
import os;
import gosling from "..";

fn sort_u64(arr: u64[:]) {
    var i: i64 = 1;
    while i < arr.len {
        let key = arr[i];
        var j = i - 1;
        while j >= 0 && arr[j] > key {
            arr[j + 1] = arr[j];
            j -= 1;
        }
        let pos = j + 1;
        if pos >= 0 && pos < arr.len {
            arr[pos] = key;
        }
        i += 1;
    }
}

fn make_limits(enable_fuel: bool) -> gosling::SandboxLimits {
    return gosling::SandboxLimits {
        max_memory_pages: 64,
        initial_fuel:     100000000000,
        enable_fuel:      enable_fuel,
        ..
    };
}

fn dispatch_call(
    inst:        gosling::Instance&,
    mod:         const gosling::Module&,
    jit:         const gosling::JitModule&,
    use_jit:     bool,
    export_name: const u8[:],
    args:        const gosling::Val[:],
) -> gosling::Val[..8], gosling::TrapCode {
    if use_jit {
        return gosling::jit_call(inst, mod, jit, export_name, args);
    }
    return gosling::call(inst, mod, export_name, args);
}

fn bench_call(
    label:       const u8[:],
    rt_name:     const u8[:],
    inst:        gosling::Instance&,
    mod:         const gosling::Module&,
    jit:         const gosling::JitModule&,
    use_jit:     bool,
    export_name: const u8[:],
    args:        const gosling::Val[:],
    warmup:      i64,
    runs:        i64,
    enable_fuel: bool,
) {
    for _ in warmup {
        if enable_fuel { gosling::set_fuel(inst, 100000000000); }
        let _, trap = dispatch_call(inst, mod, jit, use_jit, export_name, args);
        guard trap == gosling::TrapCode.None else {
            print("ERROR ", label, " trap=", gosling::trap_code_name(trap), "\n");
            return;
        }
    }

    var times = default<u64[64]>();
    var times_len: i64 = 0;
    var last_res:  i32 = 0;
    let n = min(runs, 64);
    for _ in n {
        if enable_fuel { gosling::set_fuel(inst, 100000000000); }
        let t0 = clock_ns();
        let res, trap = dispatch_call(inst, mod, jit, use_jit, export_name, args);
        let t1 = clock_ns();
        guard trap == gosling::TrapCode.None else {
            print("ERROR ", label, " trap=", gosling::trap_code_name(trap), "\n");
            return;
        }
        if res.len > 0 { last_res = gosling::as_i32(res[0]); }
        let dt = if t1 > t0 { (t1 - t0) as u64 } else { 0 };
        if times_len >= 0 && times_len < times.len {
            times[times_len] = dt;
            times_len += 1;
        }
    }

    guard times_len > 0 && times_len <= times.len else { return; }
    sort_u64(times[0..times_len]);
    let med_ns = times[times_len / 2];
    let min_ns = times[0];
    print(
        "RESULT|", rt_name, "|", label, "|", last_res, "|",
        med_ns, "|", min_ns, "|", times_len, "\n",
    );
}

fn bench_cold_start(
    rt_name:     const u8[:],
    mod:         gosling::Module&,
    inst:        gosling::Instance&,
    jit:         gosling::JitModule&,
    use_jit:     bool,
    wasm_bytes:  const u8[:],
    iters:       i64,
    enable_fuel: bool,
) {
    let lim = make_limits(enable_fuel);
    let args: gosling::Val[1] = [gosling::val_i32(10)];
    var last_res: i32 = 0;

    for _ in 10 {
        guard gosling::parse_module(mod, wasm_bytes, lim) == gosling::WasmError.Ok else {
            print("ERROR cold_start parse\n");
            return;
        }
        if use_jit {
            guard gosling::jit_compile_module(jit, mod) else { return; }
        }
        guard gosling::instantiate(inst, mod, lim) == gosling::TrapCode.None else {
            print("ERROR cold_start instantiate\n");
            return;
        }
        let res, trap = dispatch_call(inst, mod, jit, use_jit, "fib_rec", args[..]);
        guard trap == gosling::TrapCode.None else { return; }
        if res.len > 0 { last_res = gosling::as_i32(res[0]); }
    }

    let t0 = clock_ns();
    for _ in iters {
        let _ = gosling::parse_module(mod, wasm_bytes, lim);
        if use_jit { let _ = gosling::jit_compile_module(jit, mod); }
        let _ = gosling::instantiate(inst, mod, lim);
        let res, _ = dispatch_call(inst, mod, jit, use_jit, "fib_rec", args[..]);
        if res.len > 0 { last_res = gosling::as_i32(res[0]); }
    }
    let t1 = clock_ns();
    let total_ns = if t1 > t0 { (t1 - t0) as u64 } else { 0 };
    let avg_ns = total_ns / (iters as u64);
    print("RESULT|", rt_name, "|cold_start|", last_res, "|", avg_ns, "|", avg_ns, "|", iters, "\n");
}

fn main() {
    let argv = args();
    var wasm_path: const u8[:] = "bench/build/workloads.wasm";
    var mode:      const u8[:] = "all";
    var fuel_on = false;
    var use_jit = false;

    var i: i64 = 1;
    while i < argv.len {
        let a = argv[i];
        if a == "--fuel" {
            fuel_on = true;
        } else if a == "--jit" {
            use_jit = true;
        } else if a == "--mode" && i + 1 < argv.len {
            i += 1;
            mode = argv[i];
        } else if a == "--wasm" && i + 1 < argv.len {
            i += 1;
            wasm_path = argv[i];
        }
        i += 1;
    }

    var wasm_bytes: u8[>..] = [];
    guard read_file(wasm_path, wasm_bytes) else {
        print("ERROR failed to read wasm: ", wasm_path, "\n");
        return;
    }

    let rt_name: const u8[:] = if use_jit {
        if fuel_on { "gosling-jit-fl" } else { "gosling-jit" }
    } else if fuel_on {
        "gosling-fuel"
    } else {
        "gosling"
    };
    let lim = make_limits(fuel_on);

    var mod = gosling::Module { .. };
    var inst = gosling::Instance { .. };
    var jit = gosling::JitModule { .. };
    defer gosling::jit_free(jit);

    if mode == "cold_start" {
        bench_cold_start(rt_name, mod, inst, jit, use_jit, wasm_bytes[..], 200, fuel_on);
        return;
    }

    let perr = gosling::parse_module(mod, wasm_bytes[..], lim);
    guard perr == gosling::WasmError.Ok else {
        print("ERROR parse_module: ", gosling::wasm_error_name(perr), "\n");
        return;
    }
    if use_jit {
        guard gosling::jit_compile_module(jit, mod) else {
            print("ERROR jit_compile_module failed\n");
            return;
        }
    }
    let ierr = gosling::instantiate(inst, mod, lim);
    guard ierr == gosling::TrapCode.None else {
        print("ERROR instantiate: ", gosling::trap_code_name(ierr), "\n");
        return;
    }

    if mode == "all" || mode == "fib_rec" {
        let a: gosling::Val[1] = [gosling::val_i32(28)];
        bench_call("fib_rec", rt_name, inst, mod, jit, use_jit, "fib_rec", a[..], 1, 5, fuel_on);
    }
    if mode == "all" || mode == "sieve" {
        let a: gosling::Val[1] = [gosling::val_i32(100000)];
        bench_call("sieve", rt_name, inst, mod, jit, use_jit, "sieve", a[..], 2, 9, fuel_on);
    }
    if mode == "all" || mode == "mandelbrot" {
        let a: gosling::Val[2] = [gosling::val_i32(128), gosling::val_i32(100)];
        bench_call("mandelbrot", rt_name, inst, mod, jit, use_jit, "mandelbrot", a[..], 1, 5, fuel_on);
    }
    if mode == "all" || mode == "arx_mem" {
        let a: gosling::Val[2] = [gosling::val_i32(4096), gosling::val_i32(50)];
        bench_call("arx_mem", rt_name, inst, mod, jit, use_jit, "arx_mem", a[..], 2, 9, fuel_on);
    }
    if mode == "all" {
        bench_cold_start(rt_name, mod, inst, jit, use_jit, wasm_bytes[..], 200, fuel_on);
    }
}
