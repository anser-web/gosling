// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors
//
// Portable C99 benchmark kernels compiled to WebAssembly (wasm32-freestanding)
// for apples-to-apples benchmarking across gosling, wasm3, WAMR, and wazero.

#include <stdint.h>

static uint8_t scratch_mem[131072]; // 128 KiB in linear memory

// 1. Recursive Fibonacci: stresses call/return, frame allocation, i32 arith, branching.
__attribute__((export_name("fib_rec")))
int32_t fib_rec(int32_t n) {
    if (n <= 1) return n;
    return fib_rec(n - 1) + fib_rec(n - 2);
}

// 2. Sieve of Eratosthenes: stresses byte memory loads/stores and tight integer loops.
__attribute__((export_name("sieve")))
int32_t sieve(int32_t limit) {
    if (limit < 2) return 0;
    if (limit >= (int32_t)sizeof(scratch_mem)) limit = (int32_t)sizeof(scratch_mem) - 1;

    for (int32_t i = 0; i <= limit; i++) {
        scratch_mem[i] = 1;
    }
    scratch_mem[0] = 0;
    scratch_mem[1] = 0;

    for (int32_t p = 2; p * p <= limit; p++) {
        if (scratch_mem[p]) {
            for (int32_t m = p * p; m <= limit; m += p) {
                scratch_mem[m] = 0;
            }
        }
    }

    int32_t count = 0;
    for (int32_t i = 2; i <= limit; i++) {
        count += scratch_mem[i];
    }
    return count;
}

// 3. Mandelbrot escape-time checksum: stresses f64 arithmetic, conversions, nested loops.
__attribute__((export_name("mandelbrot")))
int32_t mandelbrot(int32_t size, int32_t max_iter) {
    int32_t total = 0;
    double inv = 1.0 / (double)size;
    for (int32_t py = 0; py < size; py++) {
        double ci = ((double)py * inv) * 2.5 - 1.25;
        for (int32_t px = 0; px < size; px++) {
            double cr = ((double)px * inv) * 3.0 - 2.0;
            double zr = 0.0;
            double zi = 0.0;
            int32_t iter = 0;
            while (iter < max_iter) {
                double zr2 = zr * zr;
                double zi2 = zi * zi;
                if (zr2 + zi2 > 4.0) break;
                zi = 2.0 * zr * zi + ci;
                zr = zr2 - zi2 + cr;
                iter++;
            }
            total += iter;
        }
    }
    return total;
}

static inline uint32_t rotl32(uint32_t x, uint32_t r) {
    return (x << r) | (x >> (32u - r));
}

// 4. Word memory + ARX mix: stresses i32.load/store, rotl, xor, mul, and 64-bit accumulator.
__attribute__((export_name("arx_mem")))
int32_t arx_mem(int32_t words, int32_t rounds) {
    if (words > 4096) words = 4096;
    uint32_t *buf = (uint32_t *)scratch_mem;

    uint32_t seed = 0x9E3779B9u;
    for (int32_t i = 0; i < words; i++) {
        seed = seed * 1664525u + 1013904223u;
        buf[i] = seed;
    }

    uint64_t acc = 0xCBF29CE484222325ULL;
    for (int32_t r = 0; r < rounds; r++) {
        uint32_t state = (uint32_t)r ^ 0xA5A5A5A5u;
        for (int32_t i = 0; i < words; i++) {
            uint32_t v = buf[i];
            state ^= v;
            state = rotl32(state, 13u) * 0x85EBCA6Bu;
            v = rotl32(v + state, 7u) ^ (state >> 11u);
            buf[i] = v;
            acc = (acc ^ (uint64_t)v) * 0x100000001B3ULL;
        }
    }
    return (int32_t)(acc ^ (acc >> 32));
}
