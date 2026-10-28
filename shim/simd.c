// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// shim/simd.c - SIMD and SWAR acceleration primitives for gosling
// Provides vectorized byte scanning, integer-to-ASCII serializers, and bulk memory operations.

#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>
#include <string.h>
#include <stdio.h>

#if defined(_MSC_VER)
#include <intrin.h>
#elif defined(__x86_64__) || defined(__i386__)
#include <cpuid.h>
#include <immintrin.h>
#elif defined(__ARM_NEON) || defined(__aarch64__)
#include <arm_neon.h>
#endif

typedef struct { uint8_t *data; int64_t len; } gosling_bytes_rw;
typedef struct { const uint8_t *data; int64_t len; } gosling_bytes_ro;

// Fast SIMD check if buffer contains pure ASCII (0x00..0x7F)
// Returns 1 if all bytes < 0x80 (pure ASCII / valid 1-byte UTF-8), 0 otherwise.
int32_t gosling_simd_is_pure_ascii(gosling_bytes_ro slice) {
    const uint8_t* data = slice.data;
    size_t len = (size_t)slice.len;
    if (!data || len == 0) return 1;

    size_t i = 0;

#if (defined(__x86_64__) || defined(_M_AMD64)) && !defined(__ARM_NEON)
    while (i + 16 <= len) {
        __m128i v = _mm_loadu_si128((const __m128i*)(data + i));
        int mask = _mm_movemask_epi8(v);
        if (mask != 0) return 0;
        i += 16;
    }
#endif

    // 64-bit word check for remaining bytes
    while (i + 8 <= len) {
        uint64_t val;
        memcpy(&val, data + i, 8);
        if ((val & 0x8080808080808080ULL) != 0) return 0;
        i += 8;
    }

    while (i < len) {
        if (data[i] >= 0x80) return 0;
        i++;
    }

    return 1;
}

// 64-bit SWAR (SIMD Within A Register) character scanner
// Evaluates 8 bytes in parallel in 1 CPU cycle for characters < n (e.g. n=32 detects control characters)
static inline uint64_t gosling_swar_has_less(uint64_t x, uint64_t n) {
    return (((x) - 0x0101010101010101ULL * (n)) & ~(x) & 0x8080808080808080ULL);
}

// Scans slice 8 bytes at a time for any control character (< 32, including \r, \n, \t, \0)
// Returns offset of first control character, or len if none found.
int64_t gosling_swar_find_ctl(gosling_bytes_ro slice) {
    const uint8_t *data = slice.data;
    size_t len = (size_t)slice.len;
    if (!data || len == 0) return 0;

    size_t i = 0;
    while (i + 8 <= len) {
        uint64_t word;
        memcpy(&word, data + i, 8);
        if (gosling_swar_has_less(word, 32)) {
            while (i < len && data[i] >= 32) i++;
            return (int64_t)i;
        }
        i += 8;
    }

    while (i < len) {
        if (data[i] < 32) return (int64_t)i;
        i++;
    }

    return (int64_t)len;
}

// High-throughput branchless/tableless integer-to-ASCII serializers
int32_t gosling_fast_u64toa(uint64_t value, gosling_bytes_rw dst) {
    if (!dst.data || dst.len < 1) return 0;
    if (value == 0) {
        dst.data[0] = '0';
        return 1;
    }
    char temp[24];
    char *p = temp;
    do {
        *p++ = (char)((value % 10) + '0');
        value /= 10;
    } while (value > 0);

    int32_t ret = (int32_t)(p - temp);
    if ((int64_t)ret > dst.len) return 0;

    uint8_t *out = dst.data;
    do {
        *out++ = (uint8_t)*--p;
    } while (p != temp);

    return ret;
}

int32_t gosling_fast_u32toa_hex(uint32_t value, gosling_bytes_rw dst) {
    if (!dst.data || dst.len < 1) return 0;
    static const char palette[] = "0123456789abcdef";
    char temp[16];
    char *p = temp;
    do {
        *p++ = palette[value & 15];
        value >>= 4;
    } while (value > 0);

    int32_t ret = (int32_t)(p - temp);
    if ((int64_t)ret > dst.len) return 0;

    uint8_t *out = dst.data;
    do {
        *out++ = (uint8_t)*--p;
    } while (p != temp);

    return ret;
}

// High-speed vectorized byte search using platform memchr (AVX2 / SSE2)
int64_t gosling_memchr(gosling_bytes_ro slice, uint8_t b) {
    if (!slice.data || slice.len <= 0) return -1;
    const void *p = memchr(slice.data, b, (size_t)slice.len);
    if (!p) return -1;
    return (int64_t)((const uint8_t *)p - slice.data);
}

// Bitcast primitives between IEEE 754 floating point and unsigned integers
uint32_t gosling_f32_to_bits(float f) {
    uint32_t u;
    memcpy(&u, &f, sizeof(u));
    return u;
}

float gosling_f32_from_bits(uint32_t u) {
    float f;
    memcpy(&f, &u, sizeof(f));
    return f;
}

uint64_t gosling_f64_to_bits(double d) {
    uint64_t u;
    memcpy(&u, &d, sizeof(u));
    return u;
}

double gosling_f64_from_bits(uint64_t u) {
    double d;
    memcpy(&d, &u, sizeof(d));
    return d;
}

// Zero-allocation bulk memory operations for WebAssembly linear memory
void gosling_mem_copy(gosling_bytes_rw mem, int64_t dst_offset, int64_t src_offset, int64_t count) {
    if (!mem.data || count <= 0) return;
    if (dst_offset < 0 || src_offset < 0) return;
    if (dst_offset + count > mem.len || src_offset + count > mem.len) return;
    memmove(mem.data + dst_offset, mem.data + src_offset, (size_t)count);
}

void gosling_mem_fill(gosling_bytes_rw mem, int64_t dst_offset, uint8_t val, int64_t count) {
    if (!mem.data || count <= 0) return;
    if (dst_offset < 0 || dst_offset + count > mem.len) return;
    memset(mem.data + dst_offset, val, (size_t)count);
}

void gosling_mem_init(gosling_bytes_rw mem, int64_t dst_offset, gosling_bytes_ro data, int64_t count) {
    if (!mem.data || !data.data || count <= 0) return;
    if (dst_offset < 0 || dst_offset + count > mem.len || count > data.len) return;
    memcpy(mem.data + dst_offset, data.data, (size_t)count);
}

// Zero-allocation unaligned fast word load / store primitives
uint16_t gosling_read_u16_le(gosling_bytes_ro mem, int64_t offset) {
    uint16_t val;
    memcpy(&val, mem.data + offset, sizeof(val));
    return val;
}

uint32_t gosling_read_u32_le(gosling_bytes_ro mem, int64_t offset) {
    uint32_t val;
    memcpy(&val, mem.data + offset, sizeof(val));
    return val;
}

uint64_t gosling_read_u64_le(gosling_bytes_ro mem, int64_t offset) {
    uint64_t val;
    memcpy(&val, mem.data + offset, sizeof(val));
    return val;
}

void gosling_write_u16_le(gosling_bytes_rw mem, int64_t offset, uint16_t val) {
    memcpy(mem.data + offset, &val, sizeof(val));
}

void gosling_write_u32_le(gosling_bytes_rw mem, int64_t offset, uint32_t val) {
    memcpy(mem.data + offset, &val, sizeof(val));
}

void gosling_write_u64_le(gosling_bytes_rw mem, int64_t offset, uint64_t val) {
    memcpy(mem.data + offset, &val, sizeof(val));
}

// Saturating float-to-int truncations (W3C Non-Trapping Float-to-Int conversions)
int32_t gosling_trunc_sat_f32_s(float val) {
    if (val != val) return 0; // NaN
    if (val <= -2147483648.0f) return (int32_t)0x80000000;
    if (val >= 2147483647.0f) return 0x7FFFFFFF;
    return (int32_t)val;
}

uint32_t gosling_trunc_sat_f32_u(float val) {
    if (val != val || val <= 0.0f) return 0;
    if (val >= 4294967295.0f) return 0xFFFFFFFFU;
    return (uint32_t)val;
}

int32_t gosling_trunc_sat_f64_s(double val) {
    if (val != val) return 0;
    if (val <= -2147483648.0) return (int32_t)0x80000000;
    if (val >= 2147483647.0) return 0x7FFFFFFF;
    return (int32_t)val;
}

uint32_t gosling_trunc_sat_f64_u(double val) {
    if (val != val || val <= 0.0) return 0;
    if (val >= 4294967295.0) return 0xFFFFFFFFU;
    return (uint32_t)val;
}

int64_t gosling_trunc_sat_f32_s64(float val) {
    if (val != val) return 0;
    if (val <= -9223372036854775808.0f) return (int64_t)0x8000000000000000ULL;
    if (val >= 9223372036854775807.0f) return 0x7FFFFFFFFFFFFFFFLL;
    return (int64_t)val;
}

uint64_t gosling_trunc_sat_f32_u64(float val) {
    if (val != val || val <= 0.0f) return 0;
    if (val >= 18446744073709551615.0f) return 0xFFFFFFFFFFFFFFFFULL;
    return (uint64_t)val;
}

int64_t gosling_trunc_sat_f64_s64(double val) {
    if (val != val) return 0;
    if (val <= -9223372036854775808.0) return (int64_t)0x8000000000000000ULL;
    if (val >= 9223372036854775807.0) return 0x7FFFFFFFFFFFFFFFLL;
    return (int64_t)val;
}

uint64_t gosling_trunc_sat_f64_u64(double val) {
    if (val != val || val <= 0.0) return 0;
    if (val >= 18446744073709551615.0) return 0xFFFFFFFFFFFFFFFFULL;
    return (uint64_t)val;
}

// Native JIT execution runner for x86_64 machine code
#if defined(_WIN32)
#include <windows.h>
int64_t gosling_jit_exec(gosling_bytes_ro code, int64_t arg1, int64_t arg2) {
    if (!code.data || code.len <= 0) return -1;
    void *mem = VirtualAlloc(NULL, (size_t)code.len, MEM_COMMIT | MEM_RESERVE, PAGE_EXECUTE_READWRITE);
    if (!mem) return -2;
    memcpy(mem, code.data, (size_t)code.len);
    typedef int64_t (*jit_fn)(int64_t, int64_t);
    jit_fn fn = (jit_fn)mem;
    int64_t res = fn(arg1, arg2);
    VirtualFree(mem, 0, MEM_RELEASE);
    return res;
}
#elif defined(__unix__) || defined(__APPLE__)
#include <sys/mman.h>
#include <unistd.h>
int64_t gosling_jit_exec(gosling_bytes_ro code, int64_t arg1, int64_t arg2) {
    if (!code.data || code.len <= 0) return -1;
    long page_size = sysconf(_SC_PAGESIZE);
    size_t alloc_len = ((size_t)code.len + (size_t)page_size - 1) & ~((size_t)page_size - 1);
    void *mem = mmap(NULL, alloc_len, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (mem == MAP_FAILED) return -2;
    memcpy(mem, code.data, (size_t)code.len);
    typedef int64_t (*jit_fn)(int64_t, int64_t);
    jit_fn fn = (jit_fn)mem;
    int64_t res = fn(arg1, arg2);
    munmap(mem, alloc_len);
    return res;
}
#else
int64_t gosling_jit_exec(gosling_bytes_ro code, int64_t arg1, int64_t arg2) {
    return 0;
}
#endif

// Console I/O primitives for interactive REPL
void gosling_write_stdout(gosling_bytes_ro slice) {
    if (!slice.data || slice.len <= 0) return;
    fwrite(slice.data, 1, (size_t)slice.len, stdout);
    fflush(stdout);
}

int64_t gosling_read_stdin_line(gosling_bytes_rw dst) {
    if (!dst.data || dst.len <= 1) return -1;
    int max_read = (dst.len > 4096) ? 4096 : (int)dst.len;
    if (!fgets((char *)dst.data, max_read, stdin)) {
        return -1;
    }
    int64_t len = (int64_t)strlen((const char *)dst.data);
    while (len > 0 && (dst.data[len - 1] == '\n' || dst.data[len - 1] == '\r')) {
        len--;
    }
    return len;
}
