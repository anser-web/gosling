// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors
//
// WAMR (Bytecode Alliance Fast Interpreter) reference benchmark harness.

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <stdbool.h>
#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
static uint64_t now_ns(void) {
    static LARGE_INTEGER freq = {0};
    if (freq.QuadPart == 0) QueryPerformanceFrequency(&freq);
    LARGE_INTEGER c;
    QueryPerformanceCounter(&c);
    return (uint64_t)((double)c.QuadPart * 1e9 / (double)freq.QuadPart);
}
#else
#include <time.h>
static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}
#endif

#include "wasm_export.h"

static void sort_u64(uint64_t *a, int n) {
    for (int i = 1; i < n; i++) {
        uint64_t k = a[i];
        int j = i - 1;
        while (j >= 0 && a[j] > k) { a[j + 1] = a[j]; j--; }
        a[j + 1] = k;
    }
}

static uint8_t *read_all(const char *path, uint32_t *out_len) {
    FILE *f = fopen(path, "rb");
    if (!f) return NULL;
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    uint8_t *buf = (uint8_t *)malloc((size_t)sz);
    if (!buf) { fclose(f); return NULL; }
    size_t n = fread(buf, 1, (size_t)sz, f);
    fclose(f);
    *out_len = (uint32_t)n;
    return buf;
}

static void bench_call(
    const char *label, wasm_module_inst_t inst, wasm_exec_env_t env,
    const char *fn_name, uint32_t argc, const uint32_t *args_in, int warmup, int runs
) {
    wasm_function_inst_t fn = wasm_runtime_lookup_function(inst, fn_name);
    if (!fn) { fprintf(stderr, "missing export %s\n", fn_name); exit(1); }

    uint32_t argv[4];
    for (int i = 0; i < warmup; i++) {
        memcpy(argv, args_in, argc * sizeof(uint32_t));
        if (!wasm_runtime_call_wasm(env, fn, argc, argv)) {
            fprintf(stderr, "call %s failed: %s\n", fn_name, wasm_runtime_get_exception(inst));
            exit(1);
        }
    }

    uint64_t times[64];
    int32_t res = 0;
    for (int i = 0; i < runs; i++) {
        memcpy(argv, args_in, argc * sizeof(uint32_t));
        uint64_t t0 = now_ns();
        bool ok = wasm_runtime_call_wasm(env, fn, argc, argv);
        uint64_t t1 = now_ns();
        if (!ok) {
            fprintf(stderr, "call %s failed: %s\n", fn_name, wasm_runtime_get_exception(inst));
            exit(1);
        }
        res = (int32_t)argv[0];
        times[i] = t1 - t0;
    }
    sort_u64(times, runs);
    printf("RESULT|wamr-fast|%s|%d|%llu|%llu|%d\n",
           label, res,
           (unsigned long long)times[runs / 2],
           (unsigned long long)times[0], runs);
}

static void bench_cold_start(const uint8_t *bytes, uint32_t len, int iters) {
    char err[128];
    uint8_t *copy = (uint8_t *)malloc(len);
    int32_t res = 0;

    for (int i = 0; i < 10; i++) {
        memcpy(copy, bytes, len);
        wasm_module_t m = wasm_runtime_load(copy, len, err, sizeof(err));
        wasm_module_inst_t inst = wasm_runtime_instantiate(m, 65536, 0, err, sizeof(err));
        wasm_exec_env_t env = wasm_runtime_create_exec_env(inst, 65536);
        wasm_function_inst_t fn = wasm_runtime_lookup_function(inst, "fib_rec");
        uint32_t argv[1] = { 10 };
        wasm_runtime_call_wasm(env, fn, 1, argv);
        res = (int32_t)argv[0];
        wasm_runtime_destroy_exec_env(env);
        wasm_runtime_deinstantiate(inst);
        wasm_runtime_unload(m);
    }

    uint64_t t0 = now_ns();
    for (int i = 0; i < iters; i++) {
        memcpy(copy, bytes, len);
        wasm_module_t m = wasm_runtime_load(copy, len, err, sizeof(err));
        wasm_module_inst_t inst = wasm_runtime_instantiate(m, 65536, 0, err, sizeof(err));
        wasm_exec_env_t env = wasm_runtime_create_exec_env(inst, 65536);
        wasm_function_inst_t fn = wasm_runtime_lookup_function(inst, "fib_rec");
        uint32_t argv[1] = { 10 };
        wasm_runtime_call_wasm(env, fn, 1, argv);
        res = (int32_t)argv[0];
        wasm_runtime_destroy_exec_env(env);
        wasm_runtime_deinstantiate(inst);
        wasm_runtime_unload(m);
    }
    uint64_t t1 = now_ns();
    free(copy);
    uint64_t avg = (t1 - t0) / (uint64_t)iters;
    printf("RESULT|wamr-fast|cold_start|%d|%llu|%llu|%d\n",
           res, (unsigned long long)avg, (unsigned long long)avg, iters);
}

int main(int argc, char **argv) {
    const char *wasm_path = "bench/build/workloads.wasm";
    const char *mode = "all";
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--mode") == 0 && i + 1 < argc) mode = argv[++i];
        else if (strcmp(argv[i], "--wasm") == 0 && i + 1 < argc) wasm_path = argv[++i];
    }

    uint32_t len = 0;
    uint8_t *bytes = read_all(wasm_path, &len);
    if (!bytes) { fprintf(stderr, "Failed to read %s\n", wasm_path); return 1; }

    if (!wasm_runtime_init()) { fprintf(stderr, "wasm_runtime_init failed\n"); return 1; }

    if (strcmp(mode, "cold_start") == 0) {
        bench_cold_start(bytes, len, 200);
        wasm_runtime_destroy();
        free(bytes);
        return 0;
    }

    uint8_t *copy = (uint8_t *)malloc(len);
    memcpy(copy, bytes, len);
    char err[128];
    wasm_module_t m = wasm_runtime_load(copy, len, err, sizeof(err));
    if (!m) { fprintf(stderr, "load failed: %s\n", err); return 1; }
    wasm_module_inst_t inst = wasm_runtime_instantiate(m, 65536, 0, err, sizeof(err));
    if (!inst) { fprintf(stderr, "instantiate failed: %s\n", err); return 1; }
    wasm_exec_env_t env = wasm_runtime_create_exec_env(inst, 65536);

    uint32_t a1[1], a2[2];
    if (strcmp(mode, "all") == 0 || strcmp(mode, "fib_rec") == 0) {
        a1[0] = 28; bench_call("fib_rec", inst, env, "fib_rec", 1, a1, 1, 5);
    }
    if (strcmp(mode, "all") == 0 || strcmp(mode, "sieve") == 0) {
        a1[0] = 100000; bench_call("sieve", inst, env, "sieve", 1, a1, 2, 9);
    }
    if (strcmp(mode, "all") == 0 || strcmp(mode, "mandelbrot") == 0) {
        a2[0] = 128; a2[1] = 100; bench_call("mandelbrot", inst, env, "mandelbrot", 2, a2, 1, 5);
    }
    if (strcmp(mode, "all") == 0 || strcmp(mode, "arx_mem") == 0) {
        a2[0] = 4096; a2[1] = 50; bench_call("arx_mem", inst, env, "arx_mem", 2, a2, 2, 9);
    }
    if (strcmp(mode, "all") == 0) {
        bench_cold_start(bytes, len, 200);
    }

    wasm_runtime_destroy_exec_env(env);
    wasm_runtime_deinstantiate(inst);
    wasm_runtime_unload(m);
    wasm_runtime_destroy();
    free(copy);
    free(bytes);
    return 0;
}
