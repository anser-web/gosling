// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors
//
// Workload C: Proxy-Wasm-style HTTP Edge Filter.
// Imports host functions from module "env" (get_header, set_header, log, deny_request)
// and enforces path ACLs, Bearer auth, header size limits, and hostile DoS/memory.grow tests.
// Compiled with: clang --target=wasm32 -O2 -nostdlib -Wl,--no-entry -Wl,--export-all -Wl,--allow-undefined

#include <stddef.h>
#include <stdint.h>

__attribute__((import_module("env"), import_name("get_header")))
extern int host_get_header(const char *name_ptr, int name_len, char *val_ptr, int val_cap);

__attribute__((import_module("env"), import_name("set_header")))
extern int host_set_header(const char *name_ptr, int name_len, const char *val_ptr, int val_len);

__attribute__((import_module("env"), import_name("log")))
extern void host_log(int level, const char *msg_ptr, int msg_len);

__attribute__((import_module("env"), import_name("deny_request")))
extern void host_deny_request(int status_code, const char *reason_ptr, int reason_len);

#define MAX_HDR_VAL 256
#define HDR_ERR_TOO_LARGE (-2)

static volatile uint32_t g_dos_sink = 0;

static int starts_with(const char *s, int s_len, const char *prefix, int p_len) {
    if (s_len < p_len) return 0;
    for (int i = 0; i < p_len; i++) {
        if (s[i] != prefix[i]) return 0;
    }
    return 1;
}

static int str_eq(const char *a, int a_len, const char *b, int b_len) {
    if (a_len != b_len) return 0;
    for (int i = 0; i < a_len; i++) {
        if (a[i] != b[i]) return 0;
    }
    return 1;
}

static uint32_t fnv1a_update(uint32_t h, const char *data, int len) {
    for (int i = 0; i < len; i++) {
        h ^= (uint32_t)(uint8_t)data[i];
        h *= 16777619u;
        h = (h << 5) | (h >> 27);
    }
    return h;
}

static void format_hex32(uint32_t val, char out[8]) {
    static const char HEX[] = "0123456789abcdef";
    for (int i = 7; i >= 0; i--) {
        out[i] = HEX[val & 0xFu];
        val >>= 4;
    }
}

// Evaluates incoming HTTP request headers and returns the HTTP decision status code:
//   200: allowed (injects X-Wasm-Filter and X-Request-Hash)
//   401: missing or malformed Authorization Bearer token
//   403: forbidden path (/admin*)
//   413: oversized header (> 256 bytes)
//   507: unauthorized memory.grow denied by host
// Hostile `/spin` requests intentionally spin until cut off by host per-request fuel (`OutOfFuel`).
int on_request_headers(void) {
    char method[32];
    char path[MAX_HDR_VAL];
    char auth[MAX_HDR_VAL];
    char custom[MAX_HDR_VAL];
    char flag[16];

    int m_len = host_get_header(":method", 7, method, (int)sizeof(method));
    if (m_len == HDR_ERR_TOO_LARGE) {
        host_log(2, "method header too large", 23);
        host_deny_request(413, "header too large", 16);
        return 413;
    }
    if (m_len < 0) m_len = 0;

    int p_len = host_get_header(":path", 5, path, (int)sizeof(path));
    if (p_len == HDR_ERR_TOO_LARGE) {
        host_log(2, "path header too large", 21);
        host_deny_request(413, "header too large", 16);
        return 413;
    }
    if (p_len <= 0) {
        host_log(2, "missing :path header", 20);
        host_deny_request(400, "missing path", 12);
        return 400;
    }

    // Hostile scenario 1: CPU DoS / infinite loop cut off deterministically by host fuel budget
    int dos_len = host_get_header("x-trigger-dos", 13, flag, (int)sizeof(flag));
    if (starts_with(path, p_len, "/spin", 5) || (dos_len == 1 && flag[0] == '1')) {
        host_log(2, "entering hostile spin loop", 26);
        uint32_t x = 0x12345678u;
        while (1) {
            x = (x * 1664525u) + 1013904223u;
            g_dos_sink = x;
        }
    }

    // Hostile scenario 2: unauthorized linear memory growth intercepted by host policy
    int grow_len = host_get_header("x-trigger-grow", 14, flag, (int)sizeof(flag));
    if (starts_with(path, p_len, "/grow", 5) || (grow_len == 1 && flag[0] == '1')) {
        host_log(2, "attempting memory.grow(4)", 25);
        size_t prev = __builtin_wasm_memory_grow(0, 4);
        if (prev == (size_t)-1) {
            host_log(2, "memory.grow denied by host", 26);
            host_deny_request(507, "memory quota exceeded", 21);
            return 507;
        }
    }

    // Check optional custom header for oversized payload
    int c_len = host_get_header("x-custom-payload", 16, custom, (int)sizeof(custom));
    if (c_len == HDR_ERR_TOO_LARGE) {
        host_log(2, "x-custom-payload too large", 26);
        host_deny_request(413, "header too large", 16);
        return 413;
    }
    if (c_len < 0) c_len = 0;

    // Forbidden admin path check
    if (starts_with(path, p_len, "/admin", 6)) {
        host_log(2, "blocked forbidden /admin path", 29);
        host_deny_request(403, "forbidden path", 14);
        return 403;
    }

    // Read Authorization header (required for all routes except /health)
    int a_len = host_get_header("authorization", 13, auth, (int)sizeof(auth));
    if (a_len == HDR_ERR_TOO_LARGE) {
        host_log(2, "authorization header too large", 30);
        host_deny_request(413, "header too large", 16);
        return 413;
    }
    if (!str_eq(path, p_len, "/health", 7)) {
        if (a_len < 11 || !starts_with(auth, a_len, "Bearer ", 7)) {
            host_log(2, "missing or invalid bearer token", 31);
            host_deny_request(401, "missing bearer token", 20);
            return 401;
        }
    }
    if (a_len < 0) a_len = 0;

    // Compute deterministic request fingerprint and inject response/upstream headers
    uint32_t h = 2166136261u;
    h = fnv1a_update(h, method, m_len);
    h = fnv1a_update(h, " ", 1);
    h = fnv1a_update(h, path, p_len);
    h = fnv1a_update(h, " ", 1);
    h = fnv1a_update(h, auth, a_len);
    h = fnv1a_update(h, custom, c_len);

    char hex[8];
    format_hex32(h, hex);

    host_set_header("X-Wasm-Filter", 13, "gosling", 7);
    host_set_header("X-Request-Hash", 14, hex, 8);
    host_log(1, "request allowed", 15);
    return 200;
}
