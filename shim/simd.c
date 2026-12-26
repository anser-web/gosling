// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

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
#include <math.h>
#include <limits.h>
#if !defined(__GNUC__) && !defined(__clang__)
#include <stdatomic.h>
#endif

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
    if (!data || slice.len <= 0) return 1;
    size_t len = (size_t)slice.len;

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
    if (!data || slice.len <= 0) return 0;
    size_t len = (size_t)slice.len;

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

// Zero-allocation bulk memory operations for WebAssembly linear memory
void gosling_mem_copy(gosling_bytes_rw mem, int64_t dst_offset, int64_t src_offset, int64_t count) {
    if (!mem.data || mem.len < 0 || count <= 0) return;
    if (dst_offset < 0 || src_offset < 0 || dst_offset > mem.len || src_offset > mem.len) return;
    if (count > mem.len - dst_offset || count > mem.len - src_offset) return;
    memmove(mem.data + dst_offset, mem.data + src_offset, (size_t)count);
}

void gosling_mem_fill(gosling_bytes_rw mem, int64_t dst_offset, uint8_t val, int64_t count) {
    if (!mem.data || mem.len < 0 || count <= 0) return;
    if (dst_offset < 0 || dst_offset > mem.len || count > mem.len - dst_offset) return;
    memset(mem.data + dst_offset, val, (size_t)count);
}

void gosling_mem_init(gosling_bytes_rw mem, int64_t dst_offset, gosling_bytes_ro data, int64_t count) {
    if (!mem.data || !data.data || mem.len < 0 || data.len < 0 || count <= 0) return;
    if (dst_offset < 0 || dst_offset > mem.len || count > mem.len - dst_offset || count > data.len) return;
    memmove(mem.data + dst_offset, data.data, (size_t)count);
}

// Saturating float-to-int truncations (W3C Non-Trapping Float-to-Int conversions)
int32_t gosling_trunc_sat_f32_s(float val) {
    if (isnan(val)) return 0;
    float t = truncf(val);
    if (t <= -2147483648.0f) return INT32_MIN;
    if (t >= 2147483648.0f) return INT32_MAX;
    return (int32_t)t;
}

uint32_t gosling_trunc_sat_f32_u(float val) {
    if (isnan(val)) return 0;
    float t = truncf(val);
    if (t <= 0.0f) return 0U;
    if (t >= 4294967296.0f) return UINT32_MAX;
    return (uint32_t)t;
}

int32_t gosling_trunc_sat_f64_s(double val) {
    if (isnan(val)) return 0;
    double t = trunc(val);
    if (t <= -2147483648.0) return INT32_MIN;
    if (t >= 2147483648.0) return INT32_MAX;
    return (int32_t)t;
}

uint32_t gosling_trunc_sat_f64_u(double val) {
    if (isnan(val)) return 0;
    double t = trunc(val);
    if (t <= 0.0) return 0U;
    if (t >= 4294967296.0) return UINT32_MAX;
    return (uint32_t)t;
}

int64_t gosling_trunc_sat_f32_s64(float val) {
    if (isnan(val)) return 0;
    float t = truncf(val);
    if (t <= -9223372036854775808.0f) return INT64_MIN;
    if (t >= 9223372036854775808.0f) return INT64_MAX;
    return (int64_t)t;
}

uint64_t gosling_trunc_sat_f32_u64(float val) {
    if (isnan(val)) return 0;
    float t = truncf(val);
    if (t <= 0.0f) return 0ULL;
    if (t >= 18446744073709551616.0f) return UINT64_MAX;
    return (uint64_t)t;
}

int64_t gosling_trunc_sat_f64_s64(double val) {
    if (isnan(val)) return 0;
    double t = trunc(val);
    if (t <= -9223372036854775808.0) return INT64_MIN;
    if (t >= 9223372036854775808.0) return INT64_MAX;
    return (int64_t)t;
}

uint64_t gosling_trunc_sat_f64_u64(double val) {
    if (isnan(val)) return 0;
    double t = trunc(val);
    if (t <= 0.0) return 0ULL;
    if (t >= 18446744073709551616.0) return UINT64_MAX;
    return (uint64_t)t;
}

// Trapping float-to-int truncations (0 = ok, 1 = NaN, 2 = overflow)
int32_t gosling_trunc_f32_s(float val, int32_t *out) {
    if (!out) return 1;
    if (isnan(val)) return 1;
    float t = truncf(val);
    if (t < -2147483648.0f || t >= 2147483648.0f) return 2;
    *out = (int32_t)t;
    return 0;
}

int32_t gosling_trunc_f32_u(float val, uint32_t *out) {
    if (!out) return 1;
    if (isnan(val)) return 1;
    float t = truncf(val);
    if (t < 0.0f || t >= 4294967296.0f) return 2;
    *out = (uint32_t)t;
    return 0;
}

int32_t gosling_trunc_f64_s(double val, int32_t *out) {
    if (!out) return 1;
    if (isnan(val)) return 1;
    double t = trunc(val);
    if (t < -2147483648.0 || t >= 2147483648.0) return 2;
    *out = (int32_t)t;
    return 0;
}

int32_t gosling_trunc_f64_u(double val, uint32_t *out) {
    if (!out) return 1;
    if (isnan(val)) return 1;
    double t = trunc(val);
    if (t < 0.0 || t >= 4294967296.0) return 2;
    *out = (uint32_t)t;
    return 0;
}

int32_t gosling_trunc_f32_s64(float val, int64_t *out) {
    if (!out) return 1;
    if (isnan(val)) return 1;
    float t = truncf(val);
    if (t < -9223372036854775808.0f || t >= 9223372036854775808.0f) return 2;
    *out = (int64_t)t;
    return 0;
}

int32_t gosling_trunc_f32_u64(float val, uint64_t *out) {
    if (!out) return 1;
    if (isnan(val)) return 1;
    float t = truncf(val);
    if (t < 0.0f || t >= 18446744073709551616.0f) return 2;
    *out = (uint64_t)t;
    return 0;
}

int32_t gosling_trunc_f64_s64(double val, int64_t *out) {
    if (!out) return 1;
    if (isnan(val)) return 1;
    double t = trunc(val);
    if (t < -9223372036854775808.0 || t >= 9223372036854775808.0) return 2;
    *out = (int64_t)t;
    return 0;
}

int32_t gosling_trunc_f64_u64(double val, uint64_t *out) {
    if (!out) return 1;
    if (isnan(val)) return 1;
    double t = trunc(val);
    if (t < 0.0 || t >= 18446744073709551616.0) return 2;
    *out = (uint64_t)t;
    return 0;
}

// IEEE-754 floating-point unary and Wasm-compliant min/max helpers
static inline float gosling_canon_nan_f32(void) {
    uint32_t q = 0x7FC00000u;
    float f;
    memcpy(&f, &q, sizeof(f));
    return f;
}

static inline double gosling_canon_nan_f64(void) {
    uint64_t q = 0x7FF8000000000000ULL;
    double d;
    memcpy(&d, &q, sizeof(d));
    return d;
}

static inline float gosling_quiet_nan_f32(float x) {
    uint32_t u;
    memcpy(&u, &x, sizeof(u));
    u |= 0x00400000u;
    float f;
    memcpy(&f, &u, sizeof(f));
    return f;
}

static inline double gosling_quiet_nan_f64(double x) {
    uint64_t u;
    memcpy(&u, &x, sizeof(u));
    u |= 0x0008000000000000ULL;
    double d;
    memcpy(&d, &u, sizeof(d));
    return d;
}

static inline float gosling_sqrt_neg_nan_f32(void) {
#if defined(__x86_64__) || defined(_M_AMD64)
    uint32_t q = 0xFFC00000u;
#else
    uint32_t q = 0x7FC00000u;
#endif
    float f;
    memcpy(&f, &q, sizeof(f));
    return f;
}

static inline double gosling_sqrt_neg_nan_f64(void) {
#if defined(__x86_64__) || defined(_M_AMD64)
    uint64_t q = 0xFFF8000000000000ULL;
#else
    uint64_t q = 0x7FF8000000000000ULL;
#endif
    double d;
    memcpy(&d, &q, sizeof(d));
    return d;
}

float gosling_f32_abs(float x) {
    uint32_t u;
    memcpy(&u, &x, sizeof(u));
    u &= 0x7FFFFFFFu;
    float r;
    memcpy(&r, &u, sizeof(r));
    return r;
}
float gosling_f32_neg(float x) {
    uint32_t u;
    memcpy(&u, &x, sizeof(u));
    u ^= 0x80000000u;
    float r;
    memcpy(&r, &u, sizeof(r));
    return r;
}
float gosling_f32_ceil(float x) { return isnan(x) ? gosling_quiet_nan_f32(x) : ceilf(x); }
float gosling_f32_floor(float x) { return isnan(x) ? gosling_quiet_nan_f32(x) : floorf(x); }
float gosling_f32_trunc(float x) { return isnan(x) ? gosling_quiet_nan_f32(x) : truncf(x); }
float gosling_f32_nearest(float x) { return isnan(x) ? gosling_quiet_nan_f32(x) : nearbyintf(x); }
float gosling_f32_sqrt(float x) {
    if (isnan(x)) return gosling_quiet_nan_f32(x);
    if (x < 0.0f) return gosling_sqrt_neg_nan_f32();
    return sqrtf(x);
}
float gosling_f32_copysign(float x, float y) {
    uint32_t ux, uy;
    memcpy(&ux, &x, sizeof(ux));
    memcpy(&uy, &y, sizeof(uy));
    uint32_t ur = (ux & 0x7FFFFFFFu) | (uy & 0x80000000u);
    float r;
    memcpy(&r, &ur, sizeof(r));
    return r;
}

float gosling_f32_min(float a, float b) {
    if (isnan(a) || isnan(b)) return gosling_canon_nan_f32();
    if (a == 0.0f && b == 0.0f) return (signbit(a) || signbit(b)) ? -0.0f : 0.0f;
    return (a < b) ? a : b;
}

float gosling_f32_max(float a, float b) {
    if (isnan(a) || isnan(b)) return gosling_canon_nan_f32();
    if (a == 0.0f && b == 0.0f) return (signbit(a) && signbit(b)) ? -0.0f : 0.0f;
    return (a > b) ? a : b;
}

double gosling_f64_abs(double x) {
    uint64_t u;
    memcpy(&u, &x, sizeof(u));
    u &= 0x7FFFFFFFFFFFFFFFULL;
    double r;
    memcpy(&r, &u, sizeof(r));
    return r;
}
double gosling_f64_neg(double x) {
    uint64_t u;
    memcpy(&u, &x, sizeof(u));
    u ^= 0x8000000000000000ULL;
    double r;
    memcpy(&r, &u, sizeof(r));
    return r;
}
double gosling_f64_ceil(double x) { return isnan(x) ? gosling_quiet_nan_f64(x) : ceil(x); }
double gosling_f64_floor(double x) { return isnan(x) ? gosling_quiet_nan_f64(x) : floor(x); }
double gosling_f64_trunc(double x) { return isnan(x) ? gosling_quiet_nan_f64(x) : trunc(x); }
double gosling_f64_nearest(double x) { return isnan(x) ? gosling_quiet_nan_f64(x) : nearbyint(x); }
double gosling_f64_sqrt(double x) {
    if (isnan(x)) return gosling_quiet_nan_f64(x);
    if (x < 0.0) return gosling_sqrt_neg_nan_f64();
    return sqrt(x);
}
double gosling_f64_copysign(double x, double y) {
    uint64_t ux, uy;
    memcpy(&ux, &x, sizeof(ux));
    memcpy(&uy, &y, sizeof(uy));
    uint64_t ur = (ux & 0x7FFFFFFFFFFFFFFFULL) | (uy & 0x8000000000000000ULL);
    double r;
    memcpy(&r, &ur, sizeof(r));
    return r;
}

double gosling_f64_min(double a, double b) {
    if (isnan(a) || isnan(b)) return gosling_canon_nan_f64();
    if (a == 0.0 && b == 0.0) return (signbit(a) || signbit(b)) ? -0.0 : 0.0;
    return (a < b) ? a : b;
}

double gosling_f64_max(double a, double b) {
    if (isnan(a) || isnan(b)) return gosling_canon_nan_f64();
    if (a == 0.0 && b == 0.0) return (signbit(a) && signbit(b)) ? -0.0 : 0.0;
    return (a > b) ? a : b;
}

// OS CSPRNG for WASI random_get
#if defined(_WIN32)
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
typedef LONG (WINAPI *gosling_bcrypt_gen_random_fn)(void *alg, uint8_t *buf, ULONG len, ULONG flags);

static void *volatile gosling_cached_bcrypt_fn = NULL;

static gosling_bcrypt_gen_random_fn gosling_get_bcrypt_fn(void) {
    void *cached = InterlockedCompareExchangePointer(&gosling_cached_bcrypt_fn, NULL, NULL);
    if (cached) return (gosling_bcrypt_gen_random_fn)(uintptr_t)cached;
    HMODULE hmod = LoadLibraryExW(L"bcrypt.dll", NULL, 0x00000800u);
    if (!hmod) return NULL;
    void *sym = (void *)(uintptr_t)GetProcAddress(hmod, "BCryptGenRandom");
    if (!sym) {
        FreeLibrary(hmod);
        return NULL;
    }
    void *prev = InterlockedCompareExchangePointer(&gosling_cached_bcrypt_fn, sym, NULL);
    if (prev) {
        FreeLibrary(hmod);
        return (gosling_bcrypt_gen_random_fn)(uintptr_t)prev;
    }
    return (gosling_bcrypt_gen_random_fn)(uintptr_t)sym;
}

int32_t gosling_os_random(gosling_bytes_rw dst) {
    if (dst.len == 0) return 0;
    if (!dst.data || dst.len < 0) return -1;
    gosling_bcrypt_gen_random_fn gen_fn = gosling_get_bcrypt_fn();
    if (!gen_fn) return -1;
    int64_t off = 0;
    while (off < dst.len) {
        int64_t rem = dst.len - off;
        ULONG chunk = (rem > 0x10000000LL) ? 0x10000000u : (ULONG)rem;
        if (gen_fn(NULL, dst.data + off, chunk, 0x00000002u) != 0) {
            return -1;
        }
        off += (int64_t)chunk;
    }
    return 0;
}
#elif defined(__APPLE__)
#include <stdlib.h>
int32_t gosling_os_random(gosling_bytes_rw dst) {
    if (dst.len == 0) return 0;
    if (!dst.data || dst.len < 0) return -1;
    arc4random_buf(dst.data, (size_t)dst.len);
    return 0;
}
#else
#include <errno.h>
#include <fcntl.h>
#include <unistd.h>
#if defined(__linux__)
#include <sys/random.h>
#endif
int32_t gosling_os_random(gosling_bytes_rw dst) {
    if (dst.len == 0) return 0;
    if (!dst.data || dst.len < 0) return -1;
    size_t off = 0;
    size_t total = (size_t)dst.len;
#if defined(__linux__)
    while (off < total) {
        ssize_t n = getrandom(dst.data + off, total - off, 0);
        if (n < 0) {
            if (errno == EINTR) continue;
            break;
        }
        if (n == 0) break;
        off += (size_t)n;
    }
    if (off == total) return 0;
#endif
    int fd = open("/dev/urandom", O_RDONLY | O_CLOEXEC);
    if (fd < 0) return -1;
    while (off < total) {
        ssize_t n = read(fd, dst.data + off, total - off);
        if (n < 0) {
            if (errno == EINTR) continue;
            close(fd);
            return -1;
        }
        if (n == 0) {
            close(fd);
            return -1;
        }
        off += (size_t)n;
    }
    close(fd);
    return 0;
}
#endif

// ---- WebAssembly Threads & Atomics (0xFE) seq_cst primitives ----------------

void gosling_atomic_fence(void) {
#if defined(__GNUC__) || defined(__clang__)
    __atomic_thread_fence(__ATOMIC_SEQ_CST);
#else
    atomic_thread_fence(memory_order_seq_cst);
#endif
}

#if defined(__GNUC__) || defined(__clang__)
#define GOSLING_ATOMIC_EXEC_TYPED(T, PTR, GRP, VAL1, VAL2, OUT)                                    \
    do {                                                                                           \
        T *p_ = (T *)(PTR);                                                                        \
        T v1_ = (T)(VAL1);                                                                         \
        T v2_ = (T)(VAL2);                                                                         \
        switch (GRP) {                                                                             \
            case 0: *(OUT) = (uint64_t)__atomic_load_n(p_, __ATOMIC_SEQ_CST); break;               \
            case 1: __atomic_store_n(p_, v1_, __ATOMIC_SEQ_CST); *(OUT) = 0; break;                \
            case 2: *(OUT) = (uint64_t)__atomic_fetch_add(p_, v1_, __ATOMIC_SEQ_CST); break;       \
            case 3: *(OUT) = (uint64_t)__atomic_fetch_sub(p_, v1_, __ATOMIC_SEQ_CST); break;       \
            case 4: *(OUT) = (uint64_t)__atomic_fetch_and(p_, v1_, __ATOMIC_SEQ_CST); break;       \
            case 5: *(OUT) = (uint64_t)__atomic_fetch_or(p_, v1_, __ATOMIC_SEQ_CST); break;        \
            case 6: *(OUT) = (uint64_t)__atomic_fetch_xor(p_, v1_, __ATOMIC_SEQ_CST); break;       \
            case 7: *(OUT) = (uint64_t)__atomic_exchange_n(p_, v1_, __ATOMIC_SEQ_CST); break;      \
            case 8: {                                                                              \
                T exp_ = v1_;                                                                      \
                (void)__atomic_compare_exchange_n(                                                 \
                    p_, &exp_, v2_, false, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);                    \
                *(OUT) = (uint64_t)exp_;                                                           \
                break;                                                                             \
            }                                                                                      \
            default: return -1;                                                                    \
        }                                                                                          \
    } while (0)
#else
#define GOSLING_ATOMIC_EXEC_TYPED(T, PTR, GRP, VAL1, VAL2, OUT)                                    \
    do {                                                                                           \
        _Atomic T *p_ = (_Atomic T *)(PTR);                                                        \
        T v1_ = (T)(VAL1);                                                                         \
        T v2_ = (T)(VAL2);                                                                         \
        switch (GRP) {                                                                             \
            case 0: *(OUT) = (uint64_t)atomic_load_explicit(p_, memory_order_seq_cst); break;      \
            case 1: atomic_store_explicit(p_, v1_, memory_order_seq_cst); *(OUT) = 0; break;       \
            case 2:                                                                                \
                *(OUT) = (uint64_t)atomic_fetch_add_explicit(p_, v1_, memory_order_seq_cst);       \
                break;                                                                             \
            case 3:                                                                                \
                *(OUT) = (uint64_t)atomic_fetch_sub_explicit(p_, v1_, memory_order_seq_cst);       \
                break;                                                                             \
            case 4:                                                                                \
                *(OUT) = (uint64_t)atomic_fetch_and_explicit(p_, v1_, memory_order_seq_cst);       \
                break;                                                                             \
            case 5:                                                                                \
                *(OUT) = (uint64_t)atomic_fetch_or_explicit(p_, v1_, memory_order_seq_cst);        \
                break;                                                                             \
            case 6:                                                                                \
                *(OUT) = (uint64_t)atomic_fetch_xor_explicit(p_, v1_, memory_order_seq_cst);       \
                break;                                                                             \
            case 7:                                                                                \
                *(OUT) = (uint64_t)atomic_exchange_explicit(p_, v1_, memory_order_seq_cst);        \
                break;                                                                             \
            case 8: {                                                                              \
                T exp_ = v1_;                                                                      \
                (void)atomic_compare_exchange_strong_explicit(                                     \
                    p_, &exp_, v2_, memory_order_seq_cst, memory_order_seq_cst);                   \
                *(OUT) = (uint64_t)exp_;                                                           \
                break;                                                                             \
            }                                                                                      \
            default: return -1;                                                                    \
        }                                                                                          \
    } while (0)
#endif

static int gosling_atomic_dispatch(
    uint8_t *ptr, uint32_t grp, uint64_t width, uint64_t val1, uint64_t val2, uint64_t *out) {
    switch (width) {
        case 1: GOSLING_ATOMIC_EXEC_TYPED(uint8_t, ptr, grp, val1, val2, out); return 0;
        case 2: GOSLING_ATOMIC_EXEC_TYPED(uint16_t, ptr, grp, val1, val2, out); return 0;
        case 4: GOSLING_ATOMIC_EXEC_TYPED(uint32_t, ptr, grp, val1, val2, out); return 0;
        case 8: GOSLING_ATOMIC_EXEC_TYPED(uint64_t, ptr, grp, val1, val2, out); return 0;
        default: return -1;
    }
}

// Executes a Wasm atomic load/store/rmw/cmpxchg (sub_op 0x10..0x4E) with seq_cst ordering.
// out_trap: 0 = ok, 1 = MemoryOutOfBounds, 2 = UnalignedAtomic, 3 = unsupported.
uint64_t gosling_atomic_rmw(
    gosling_bytes_rw mem,
    int64_t byte_off,
    int64_t byte_len,
    uint64_t ea,
    uint32_t sub_op,
    uint64_t val1,
    uint64_t val2,
    int32_t *out_trap) {
    *out_trap = 0;
    if (sub_op < 0x10U || sub_op > 0x4EU) {
        *out_trap = 3;
        return 0;
    }
    if (!mem.data || mem.len < 0 || byte_off < 0 || byte_len < 0
        || byte_off > mem.len || byte_len > mem.len - byte_off) {
        *out_trap = 1;
        return 0;
    }
    uint32_t rel = sub_op - 0x10U;
    uint32_t grp = rel / 7U;
    uint32_t k = rel % 7U;
    uint64_t width = (k == 1U) ? 8ULL : (k == 0U || k == 6U) ? 4ULL : (k == 3U || k == 5U) ? 2ULL : 1ULL;
    if (ea > (uint64_t)byte_len || width > (uint64_t)byte_len - ea) {
        *out_trap = 1;
        return 0;
    }
    if ((ea & (width - 1ULL)) != 0ULL) {
        *out_trap = 2;
        return 0;
    }
    uint8_t *ptr = mem.data + (size_t)byte_off + (size_t)ea;
    if (((uintptr_t)ptr & (uintptr_t)(width - 1ULL)) != 0U) {
        *out_trap = 2;
        return 0;
    }
    uint64_t out = 0;
    if (gosling_atomic_dispatch(ptr, grp, width, val1, val2, &out) != 0) {
        *out_trap = 3;
        return 0;
    }
    return out;
}
