// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

package main

import (
	"context"
	"flag"
	"fmt"
	"os"
	"sort"
	"time"

	"github.com/tetratelabs/wazero"
	"github.com/tetratelabs/wazero/api"
)

func benchCall(ctx context.Context, label, rtName string, mod api.Module, fnName string, args []uint64, warmup, runs int) {
	fn := mod.ExportedFunction(fnName)
	if fn == nil {
		fmt.Fprintf(os.Stderr, "missing export %s\n", fnName)
		os.Exit(1)
	}
	for i := 0; i < warmup; i++ {
		if _, err := fn.Call(ctx, args...); err != nil {
			fmt.Fprintf(os.Stderr, "call %s: %v\n", fnName, err)
			os.Exit(1)
		}
	}
	times := make([]int64, runs)
	var last int32
	for i := 0; i < runs; i++ {
		t0 := time.Now()
		res, err := fn.Call(ctx, args...)
		dt := time.Since(t0).Nanoseconds()
		if err != nil {
			fmt.Fprintf(os.Stderr, "call %s: %v\n", fnName, err)
			os.Exit(1)
		}
		last = int32(res[0])
		times[i] = dt
	}
	sort.Slice(times, func(i, j int) bool { return times[i] < times[j] })
	fmt.Printf("RESULT|%s|%s|%d|%d|%d|%d\n", rtName, label, last, times[runs/2], times[0], runs)
}

func benchColdStart(ctx context.Context, rtName string, cfg wazero.RuntimeConfig, wasmBytes []byte, iters int) {
	var last int32
	for i := 0; i < 10; i++ {
		r := wazero.NewRuntimeWithConfig(ctx, cfg)
		mod, err := r.Instantiate(ctx, wasmBytes)
		if err != nil {
			fmt.Fprintf(os.Stderr, "cold_start: %v\n", err)
			os.Exit(1)
		}
		res, _ := mod.ExportedFunction("fib_rec").Call(ctx, 10)
		last = int32(res[0])
		_ = r.Close(ctx)
	}
	t0 := time.Now()
	for i := 0; i < iters; i++ {
		r := wazero.NewRuntimeWithConfig(ctx, cfg)
		mod, _ := r.Instantiate(ctx, wasmBytes)
		res, _ := mod.ExportedFunction("fib_rec").Call(ctx, 10)
		last = int32(res[0])
		_ = r.Close(ctx)
	}
	avg := time.Since(t0).Nanoseconds() / int64(iters)
	fmt.Printf("RESULT|%s|cold_start|%d|%d|%d|%d\n", rtName, last, avg, avg, iters)
}

func main() {
	wasmPath := flag.String("wasm", "bench/build/workloads.wasm", "path to wasm file")
	mode := flag.String("mode", "all", "benchmark mode")
	engine := flag.String("engine", "interp", "interp or compiler")
	flag.Parse()

	wasmBytes, err := os.ReadFile(*wasmPath)
	if err != nil {
		fmt.Fprintf(os.Stderr, "read %s: %v\n", *wasmPath, err)
		os.Exit(1)
	}

	ctx := context.Background()
	var cfg wazero.RuntimeConfig
	rtName := "wazero-interp"
	if *engine == "compiler" {
		cfg = wazero.NewRuntimeConfigCompiler()
		rtName = "wazero-jit"
	} else {
		cfg = wazero.NewRuntimeConfigInterpreter()
	}

	if *mode == "cold_start" {
		benchColdStart(ctx, rtName, cfg, wasmBytes, 200)
		return
	}

	r := wazero.NewRuntimeWithConfig(ctx, cfg)
	defer r.Close(ctx)
	mod, err := r.Instantiate(ctx, wasmBytes)
	if err != nil {
		fmt.Fprintf(os.Stderr, "instantiate: %v\n", err)
		os.Exit(1)
	}

	if *mode == "all" || *mode == "fib_rec" {
		benchCall(ctx, "fib_rec", rtName, mod, "fib_rec", []uint64{28}, 1, 5)
	}
	if *mode == "all" || *mode == "sieve" {
		benchCall(ctx, "sieve", rtName, mod, "sieve", []uint64{100000}, 2, 9)
	}
	if *mode == "all" || *mode == "mandelbrot" {
		benchCall(ctx, "mandelbrot", rtName, mod, "mandelbrot", []uint64{128, 100}, 1, 5)
	}
	if *mode == "all" || *mode == "arx_mem" {
		benchCall(ctx, "arx_mem", rtName, mod, "arx_mem", []uint64{4096, 50}, 2, 9)
	}
	if *mode == "all" {
		benchColdStart(ctx, rtName, cfg, wasmBytes, 200)
	}
}
