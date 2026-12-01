// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors
//
// Wasm3 (C99 direct-threaded interpreter) reference benchmark harness.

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

#include "wasm3.h"

static void sort_u64(uint64_t *a, int n) {
    for (int i = 1; i < n; i++) {
        uint64_t k = a[i];
        int j = i - 1;
        while (j >= 0 && a[j] > k) { a[j + 1] = a[j]; j--; }
        a[j + 1] = k;
    }
}

static uint8_t *read_all(const char *path, size_t *out_len) {
    FILE *f = fopen(path, "rb");
    if (!f) return NULL;
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    uint8_t *buf = (uint8_t *)malloc((size_t)sz);
    if (!buf) { fclose(f); return NULL; }
    size_t n = fread(buf, 1, (size_t)sz, f);
    fclose(f);
    *out_len = n;
    return buf;
}

static void bench_1arg(
    const char *label, const char *rt_name, IM3Runtime rt, const char *fn_name,
    int32_t arg0, int warmup, int runs, bool gas_on
) {
    IM3Function fn = NULL;
    M3Result err = m3_FindFunction(&fn, rt, fn_name);
    if (err) { fprintf(stderr, "FindFunction %s: %s\n", fn_name, err); exit(1); }

    const void *argptrs[1] = { &arg0 };
    int32_t res = 0;
    const void *retptrs[1] = { &res };

    for (int i = 0; i < warmup; i++) {
        if (gas_on) m3_SetResourceLimit(rt, c_m3Limit_GasUnits, 100000000000000ULL);
        err = m3_Call(fn, 1, argptrs);
        if (err) { fprintf(stderr, "Call %s: %s\n", fn_name, err); exit(1); }
        m3_GetResults(fn, 1, retptrs);
    }

    uint64_t times[64];
    for (int i = 0; i < runs; i++) {
        if (gas_on) m3_SetResourceLimit(rt, c_m3Limit_GasUnits, 100000000000000ULL);
        uint64_t t0 = now_ns();
        err = m3_Call(fn, 1, argptrs);
        uint64_t t1 = now_ns();
        if (err) { fprintf(stderr, "Call %s: %s\n", fn_name, err); exit(1); }
        m3_GetResults(fn, 1, retptrs);
        times[i] = t1 - t0;
    }
    sort_u64(times, runs);
    printf("RESULT|%s|%s|%d|%llu|%llu|%d\n",
           rt_name, label, res,
           (unsigned long long)times[runs / 2],
           (unsigned long long)times[0], runs);
}

static void bench_2arg(
    const char *label, const char *rt_name, IM3Runtime rt, const char *fn_name,
    int32_t arg0, int32_t arg1, int warmup, int runs, bool gas_on
) {
    IM3Function fn = NULL;
    M3Result err = m3_FindFunction(&fn, rt, fn_name);
    if (err) { fprintf(stderr, "FindFunction %s: %s\n", fn_name, err); exit(1); }

    const void *argptrs[2] = { &arg0, &arg1 };
    int32_t res = 0;
    const void *retptrs[1] = { &res };

    for (int i = 0; i < warmup; i++) {
        if (gas_on) m3_SetResourceLimit(rt, c_m3Limit_GasUnits, 100000000000000ULL);
        err = m3_Call(fn, 2, argptrs);
        if (err) { fprintf(stderr, "Call %s: %s\n", fn_name, err); exit(1); }
        m3_GetResults(fn, 1, retptrs);
    }

    uint64_t times[64];
    for (int i = 0; i < runs; i++) {
        if (gas_on) m3_SetResourceLimit(rt, c_m3Limit_GasUnits, 100000000000000ULL);
        uint64_t t0 = now_ns();
        err = m3_Call(fn, 2, argptrs);
        uint64_t t1 = now_ns();
        if (err) { fprintf(stderr, "Call %s: %s\n", fn_name, err); exit(1); }
        m3_GetResults(fn, 1, retptrs);
        times[i] = t1 - t0;
    }
    sort_u64(times, runs);
    printf("RESULT|%s|%s|%d|%llu|%llu|%d\n",
           rt_name, label, res,
           (unsigned long long)times[runs / 2],
           (unsigned long long)times[0], runs);
}

static void bench_cold_start(
    const char *rt_name, const uint8_t *bytes, size_t len, int iters, bool gas_on
) {
    int32_t arg0 = 10, res = 0;
    const void *argptrs[1] = { &arg0 };
    const void *retptrs[1] = { &res };

    for (int i = 0; i < 10; i++) {
        IM3Environment env = m3_NewEnvironment();
        IM3Runtime rt = m3_NewRuntime(env, 65536, NULL);
        if (gas_on) m3_SetResourceLimit(rt, c_m3Limit_GasUnits, 100000000000000ULL);
        IM3Module mod = NULL;
        m3_ParseModule(env, &mod, bytes, (uint32_t)len);
        m3_LoadModule(rt, mod);
        IM3Function fn = NULL;
        m3_FindFunction(&fn, rt, "fib_rec");
        m3_Call(fn, 1, argptrs);
        m3_GetResults(fn, 1, retptrs);
        m3_FreeRuntime(rt);
        m3_FreeEnvironment(env);
    }

    uint64_t t0 = now_ns();
    for (int i = 0; i < iters; i++) {
        IM3Environment env = m3_NewEnvironment();
        IM3Runtime rt = m3_NewRuntime(env, 65536, NULL);
        if (gas_on) m3_SetResourceLimit(rt, c_m3Limit_GasUnits, 100000000000000ULL);
        IM3Module mod = NULL;
        m3_ParseModule(env, &mod, bytes, (uint32_t)len);
        m3_LoadModule(rt, mod);
        IM3Function fn = NULL;
        m3_FindFunction(&fn, rt, "fib_rec");
        m3_Call(fn, 1, argptrs);
        m3_GetResults(fn, 1, retptrs);
        m3_FreeRuntime(rt);
        m3_FreeEnvironment(env);
    }
    uint64_t t1 = now_ns();
    uint64_t avg = (t1 - t0) / (uint64_t)iters;
    printf("RESULT|%s|cold_start|%d|%llu|%llu|%d\n",
           rt_name, res, (unsigned long long)avg, (unsigned long long)avg, iters);
}

int main(int argc, char **argv) {
    const char *wasm_path = "bench/build/workloads.wasm";
    const char *mode = "all";
    bool gas_on = false;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--gas") == 0) gas_on = true;
        else if (strcmp(argv[i], "--mode") == 0 && i + 1 < argc) mode = argv[++i];
        else if (strcmp(argv[i], "--wasm") == 0 && i + 1 < argc) wasm_path = argv[++i];
    }

    size_t len = 0;
    uint8_t *bytes = read_all(wasm_path, &len);
    if (!bytes) { fprintf(stderr, "Failed to read %s\n", wasm_path); return 1; }

    const char *rt_name = gas_on ? "wasm3-gas" : "wasm3";
    if (strcmp(mode, "cold_start") == 0) {
        bench_cold_start(rt_name, bytes, len, 200, gas_on);
        free(bytes);
        return 0;
    }

    IM3Environment env = m3_NewEnvironment();
    IM3Runtime rt = m3_NewRuntime(env, 65536, NULL);
    if (gas_on) m3_SetResourceLimit(rt, c_m3Limit_GasUnits, 100000000000000ULL);
    IM3Module mod = NULL;
    M3Result err = m3_ParseModule(env, &mod, bytes, (uint32_t)len);
    if (err) { fprintf(stderr, "Parse: %s\n", err); return 1; }
    err = m3_LoadModule(rt, mod);
    if (err) { fprintf(stderr, "Load: %s\n", err); return 1; }

    if (strcmp(mode, "all") == 0 || strcmp(mode, "fib_rec") == 0)
        bench_1arg("fib_rec", rt_name, rt, "fib_rec", 28, 1, 5, gas_on);
    if (strcmp(mode, "all") == 0 || strcmp(mode, "sieve") == 0)
        bench_1arg("sieve", rt_name, rt, "sieve", 100000, 2, 9, gas_on);
    if (strcmp(mode, "all") == 0 || strcmp(mode, "mandelbrot") == 0)
        bench_2arg("mandelbrot", rt_name, rt, "mandelbrot", 128, 100, 1, 5, gas_on);
    if (strcmp(mode, "all") == 0 || strcmp(mode, "arx_mem") == 0)
        bench_2arg("arx_mem", rt_name, rt, "arx_mem", 4096, 50, 2, 9, gas_on);
    if (strcmp(mode, "all") == 0)
        bench_cold_start(rt_name, bytes, len, 200, gas_on);

    m3_FreeRuntime(rt);
    m3_FreeEnvironment(env);
    free(bytes);
    return 0;
}
