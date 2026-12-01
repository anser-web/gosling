// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

import { readFileSync } from "fs";

const args = process.argv.slice(2);
let wasmPath = "bench/build/workloads.wasm";
let mode = "all";
for (let i = 0; i < args.length; i++) {
  if (args[i] === "--wasm" && i + 1 < args.length) wasmPath = args[++i];
  else if (args[i] === "--mode" && i + 1 < args.length) mode = args[++i];
}

const bytes = readFileSync(wasmPath);
const rtName = "bun-jsc-jit";

function bench(label, fn, callArgs, warmup, runs) {
  let res = 0;
  for (let i = 0; i < warmup; i++) res = fn(...callArgs);
  const times = [];
  for (let i = 0; i < runs; i++) {
    const t0 = Bun.nanoseconds();
    res = fn(...callArgs);
    const t1 = Bun.nanoseconds();
    times.push(t1 - t0);
  }
  times.sort((a, b) => a - b);
  console.log(`RESULT|${rtName}|${label}|${res}|${times[(runs / 2) | 0]}|${times[0]}|${runs}`);
}

function benchCold(iters) {
  let res = 0;
  for (let i = 0; i < 10; i++) {
    const mod = new WebAssembly.Module(bytes);
    const inst = new WebAssembly.Instance(mod);
    res = inst.exports.fib_rec(10);
  }
  const t0 = Bun.nanoseconds();
  for (let i = 0; i < iters; i++) {
    const mod = new WebAssembly.Module(bytes);
    const inst = new WebAssembly.Instance(mod);
    res = inst.exports.fib_rec(10);
  }
  const avg = Math.floor((Bun.nanoseconds() - t0) / iters);
  console.log(`RESULT|${rtName}|cold_start|${res}|${avg}|${avg}|${iters}`);
}

if (mode === "cold_start") {
  benchCold(200);
} else {
  const mod = new WebAssembly.Module(bytes);
  const inst = new WebAssembly.Instance(mod);
  const e = inst.exports;
  if (mode === "all" || mode === "fib_rec") bench("fib_rec", e.fib_rec, [28], 1, 5);
  if (mode === "all" || mode === "sieve") bench("sieve", e.sieve, [100000], 2, 9);
  if (mode === "all" || mode === "mandelbrot") bench("mandelbrot", e.mandelbrot, [128, 100], 1, 5);
  if (mode === "all" || mode === "arx_mem") bench("arx_mem", e.arx_mem, [4096, 50], 2, 9);
  if (mode === "all") benchCold(200);
}
