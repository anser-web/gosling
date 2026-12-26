// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// shim/jit.c - Strict W^X executable memory manager and x86-64 ABI trampoline for gosling JIT.
// Allocates RW pages, copies emitted machine code, switches protection to RX (never RWX),
// and marshals Goose slices into a flat 8-byte-aligned GoslingJitCtx struct.

#if !defined(_WIN32)
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#ifndef _DEFAULT_SOURCE
#define _DEFAULT_SOURCE
#endif
#endif

#include <stdint.h>
#include <stddef.h>
#include <string.h>

#if defined(_MSC_VER)
#include <intrin.h>
#endif

#if defined(_WIN32)
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <windows.h>
#else
#include <sys/mman.h>
#include <unistd.h>
#if !defined(MAP_ANONYMOUS) && defined(MAP_ANON)
#define MAP_ANONYMOUS MAP_ANON
#endif
#endif

typedef struct { const uint8_t *data; int64_t len; } gosling_jit_bytes_ro;
typedef struct { uint8_t *data; int64_t len; } gosling_jit_bytes_rw;
typedef struct { uint64_t *data; int64_t len; } gosling_jit_u64_rw;
typedef struct { const uint64_t *data; int64_t len; } gosling_jit_u64_ro;
typedef struct { const uint32_t *data; int64_t len; } gosling_jit_u32_ro;

typedef struct {
    uint32_t return_pc;
    uint32_t prev_fp;
    uint8_t  ret_slot;
} gosling_jit_frame;

typedef struct { gosling_jit_frame *data; int64_t len; } gosling_jit_frames_rw;

// Flat 8-byte-aligned execution context shared with emitted x86-64 code (see CTX_* in wasm/jit.goose).
typedef struct {
    uint64_t *regs;           // +0
    uint64_t *regs_limit;     // +8   (regs + max(0, regs_len - 256))
    uint8_t  *mem;            // +16
    int64_t   mem_len;        // +24
    uint64_t *globals;        // +32
    int64_t   globals_len;    // +40
    const uint64_t *consts;   // +48
    gosling_jit_frame *frames;// +56
    int64_t   frames_len;     // +64
    const uint32_t *br_targets;// +72
    const uint32_t *pc_table; // +80
    uint64_t  code_base;      // +88
    int64_t   pc;             // +96
    int64_t   fp;             // +104
    int64_t   csp;            // +112
    uint64_t  fuel;           // +120
    int64_t   fuel_on;        // +128
    int64_t   out_trap;       // +136
    int64_t   out_status;     // +144
    uint64_t  saved_rsp;      // +152 (host rsp at prologue; unwinds native call frames)
    uint64_t  rsp_limit;      // +160 (saved_rsp - 8192; bounds native call recursion depth)
    uint64_t *v128_hi;        // +168 (NULL unless v128_hi_len >= regs_len)
    int64_t   v128_hi_len;    // +176
} GoslingJitCtx;

typedef void (*gosling_jit_entry_fn)(GoslingJitCtx *ctx);

// Returns 1 on x86-64 hosts where baseline JIT is supported, 0 otherwise.
int32_t gosling_jit_is_supported(void) {
#if defined(__x86_64__) || defined(_M_AMD64)
    return 1;
#else
    return 0;
#endif
}

// Returns 0 for Win64 ABI (arg0 in rcx) and 1 for SysV x86-64 ABI (arg0 in rdi).
int32_t gosling_jit_abi(void) {
#if defined(_WIN32)
    return 0;
#else
    return 1;
#endif
}

// Returns bitmask of verified host x86-64 ISA extensions:
//   bit 0 (1): SSE4.1 (`roundsd`/`roundss`, `pmulld`, `pmin*`/`pmax*`)
//   bit 1 (2): POPCNT (`popcnt`)
//   bit 2 (4): AVX    (3-operand VEX scalar FP, verified via OSXSAVE + XGETBV)
//   bit 3 (8): SSSE3  (`pshufb`, `pabsb`/`pabsw`/`pabsd`)
int32_t gosling_jit_cpu_features(void) {
#if defined(__x86_64__) || defined(_M_AMD64)
    uint32_t eax = 0, ebx = 0, ecx = 0, edx = 0;
#if defined(_MSC_VER)
    int info[4] = {0, 0, 0, 0};
    __cpuid(info, 1);
    ecx = (uint32_t)info[2];
#else
    __asm__ volatile("cpuid" : "=a"(eax), "=b"(ebx), "=c"(ecx), "=d"(edx) : "a"(1), "c"(0));
    (void)eax; (void)ebx; (void)edx;
#endif
    int32_t feats = 0;
    if (ecx & (1U << 9))  { feats |= 8; } // SSSE3
    if (ecx & (1U << 19)) { feats |= 1; } // SSE4.1
    if (ecx & (1U << 23)) { feats |= 2; } // POPCNT
    if ((ecx & (1U << 27)) && (ecx & (1U << 28))) {
        uint32_t xcr0_lo = 0, xcr0_hi = 0;
#if defined(_MSC_VER)
        unsigned long long xcr0 = _xgetbv(0);
        xcr0_lo = (uint32_t)xcr0;
        (void)xcr0_hi;
#else
        __asm__ volatile("xgetbv" : "=a"(xcr0_lo), "=d"(xcr0_hi) : "c"(0));
        (void)xcr0_hi;
#endif
        if ((xcr0_lo & 0x6U) == 0x6U) {
            feats |= 4; // OS-enabled AVX
        }
    }
    return feats;
#else
    return 0;
#endif
}

// Allocates page-aligned RW memory, copies `code`, and transitions it to RX (strict W^X).
uint64_t gosling_jit_alloc_rx(gosling_jit_bytes_ro code) {
#if defined(__x86_64__) || defined(_M_AMD64)
    if (!code.data || code.len <= 0) {
        return 0;
    }
    size_t sz = (size_t)code.len;
#if defined(_WIN32)
    void *mem = VirtualAlloc(NULL, sz, MEM_COMMIT | MEM_RESERVE, PAGE_READWRITE);
    if (!mem) {
        return 0;
    }
    memcpy(mem, code.data, sz);
    DWORD old_prot = 0;
    if (!VirtualProtect(mem, sz, PAGE_EXECUTE_READ, &old_prot)) {
        VirtualFree(mem, 0, MEM_RELEASE);
        return 0;
    }
    FlushInstructionCache(GetCurrentProcess(), mem, sz);
    return (uint64_t)(uintptr_t)mem;
#else
    long ps = sysconf(_SC_PAGESIZE);
    size_t page_sz = (ps > 0) ? (size_t)ps : 4096U;
    size_t alloc_sz = (sz + page_sz - 1U) & ~(page_sz - 1U);
    void *mem = mmap(NULL, alloc_sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (mem == MAP_FAILED) {
        return 0;
    }
    memcpy(mem, code.data, sz);
    if (mprotect(mem, alloc_sz, PROT_READ | PROT_EXEC) != 0) {
        munmap(mem, alloc_sz);
        return 0;
    }
    return (uint64_t)(uintptr_t)mem;
#endif
#else
    (void)code;
    return 0;
#endif
}

// Releases an RX buffer previously allocated by `gosling_jit_alloc_rx`.
void gosling_jit_free_rx(uint64_t addr, int64_t len) {
    if (addr == 0) {
        return;
    }
#if defined(_WIN32)
    (void)len;
    VirtualFree((void *)(uintptr_t)addr, 0, MEM_RELEASE);
#else
    if (len <= 0) {
        return;
    }
    long ps = sysconf(_SC_PAGESIZE);
    size_t page_sz = (ps > 0) ? (size_t)ps : 4096U;
    size_t alloc_sz = ((size_t)len + page_sz - 1U) & ~(page_sz - 1U);
    munmap((void *)(uintptr_t)addr, alloc_sz);
#endif
}

// Enters compiled x86-64 code at `code_base` (common prologue) with Goose runtime slices.
// Updates `*pc`, `*fp`, `*csp`, `*fuel`, `*out_trap` on exit and returns `RUN_*` status.
uint8_t gosling_jit_run(
    uint64_t code_base,
    gosling_jit_u32_ro pc_table,
    gosling_jit_u64_ro consts,
    gosling_jit_u32_ro br_targets,
    gosling_jit_u64_rw regs,
    gosling_jit_u64_rw v128_hi,
    gosling_jit_frames_rw frames,
    gosling_jit_u64_rw globals,
    gosling_jit_bytes_rw mem,
    int64_t *pc,
    int64_t *fp,
    int64_t *csp,
    uint64_t *fuel,
    int32_t fuel_on,
    int32_t *out_trap
) {
#if defined(__x86_64__) || defined(_M_AMD64)
    if (code_base == 0 || !regs.data || regs.len < 256 || !pc_table.data
        || !pc || !fp || !csp || !fuel || !out_trap
        || *pc < 0 || *pc >= pc_table.len
        || *fp < 0 || *fp > regs.len - 256
        || *csp < 0 || *csp > frames.len) {
        if (out_trap) *out_trap = 1;
        return 1;
    }
    GoslingJitCtx ctx;
    ctx.regs = regs.data;
    ctx.regs_limit = regs.data + (regs.len - 256);
    ctx.mem = mem.data;
    ctx.mem_len = mem.len;
    ctx.globals = globals.data;
    ctx.globals_len = globals.len;
    ctx.consts = consts.data;
    ctx.frames = frames.data;
    ctx.frames_len = frames.len;
    ctx.br_targets = br_targets.data;
    ctx.pc_table = pc_table.data;
    ctx.code_base = code_base;
    ctx.pc = *pc;
    ctx.fp = *fp;
    ctx.csp = *csp;
    ctx.fuel = *fuel;
    ctx.fuel_on = fuel_on ? 1 : 0;
    ctx.out_trap = 0;
    ctx.out_status = 0;
    ctx.saved_rsp = 0;
    ctx.rsp_limit = 0;
    // Defense(v128-hi-bounds): Only exposes ctx.v128_hi when v128_hi covers all regs.len slots so JIT frames never read or write past v128_hi.
    // Cost: out-of-bounds native heap access or crash if a caller passes a shorter or empty v128_hi slice on a SIMD module.
    if (v128_hi.data && v128_hi.len >= regs.len) {
        ctx.v128_hi = v128_hi.data;
        ctx.v128_hi_len = v128_hi.len;
    } else {
        ctx.v128_hi = NULL;
        ctx.v128_hi_len = 0;
    }

    gosling_jit_entry_fn entry;
    uintptr_t addr = (uintptr_t)code_base;
    memcpy(&entry, &addr, sizeof(entry));
    entry(&ctx);

    *pc = ctx.pc;
    *fp = ctx.fp;
    *csp = ctx.csp;
    *fuel = ctx.fuel;
    *out_trap = (int32_t)ctx.out_trap;
    return (uint8_t)ctx.out_status;
#else
    (void)code_base; (void)pc_table; (void)consts; (void)br_targets;
    (void)regs; (void)v128_hi; (void)frames; (void)globals; (void)mem;
    (void)pc; (void)fp; (void)csp; (void)fuel; (void)fuel_on;
    *out_trap = 1;
    return 1;
#endif
}
