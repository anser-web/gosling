// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// Chunked/streaming WebAssembly binary framer and compiler.
// Validates the 8-byte header, section IDs, section ordering, LEB128 section lengths, custom-section
// UTF-8 names, and total buffered byte ceilings incrementally before compiling on `stream_finish`.
namespace gosling;

import std;
import core.math;
import .types;
import .module;
import .decode;
import .validate;
import .jit;

const DEFAULT_MAX_STREAM_BYTES: i64 = 64 * 1024 * 1024; // 64 MiB default streaming buffer ceiling

const STREAM_HEADER:   u8 = 0;
const STREAM_SEC_ID:   u8 = 1;
const STREAM_SEC_SIZE: u8 = 2;
const STREAM_SEC_BODY: u8 = 3;
const STREAM_DONE:     u8 = 4;
const STREAM_FAILED:   u8 = 5;

// Caller-owned incremental Wasm binary framing and compilation buffer (zero extra data stacks).
root struct StreamingCompiler {
    limits:       SandboxLimits = SandboxLimits { .. },
    max_bytes:    i64           = DEFAULT_MAX_STREAM_BYTES,
    total_bytes:  i64           = 0,
    cursor:       i64           = 0,
    sec_body_off: i64           = 0,
    sec_size:     u32           = 0,
    leb_val:      u32           = 0,
    leb_shift:    u32           = 0,
    leb_bytes:    u8            = 0,
    sec_id:       u8            = 0,
    last_rank:    i32           = 0,
    saw_code:     bool          = false,
    state:        u8            = STREAM_HEADER,
    last_err:     WasmError     = WasmError.Ok,
    buf:          u8[>..]       = [],
}

inline fn stream_fail(sc: StreamingCompiler&, err: WasmError) -> WasmError {
    sc.state = STREAM_FAILED;
    sc.last_err = err;
    return err;
}

// Initializes or resets `sc` for a new streaming compilation under `limits`.
// When `max_module_bytes <= 0`, defaults to `DEFAULT_MAX_STREAM_BYTES` (64 MiB).
fn stream_begin(
    sc:               StreamingCompiler&,
    limits:           SandboxLimits = SandboxLimits { .. },
    max_module_bytes: i64           = 0,
) {
    sc.limits = limits;
    sc.max_bytes = if max_module_bytes > 0 { max_module_bytes } else { DEFAULT_MAX_STREAM_BYTES };
    sc.total_bytes = 0;
    sc.cursor = 0;
    sc.sec_body_off = 0;
    sc.sec_size = 0;
    sc.leb_val = 0;
    sc.leb_shift = 0;
    sc.leb_bytes = 0;
    sc.sec_id = 0;
    sc.last_rank = 0;
    sc.saw_code = false;
    sc.state = STREAM_HEADER;
    sc.last_err = WasmError.Ok;
    if sc.buf.len > 0 { sc.buf.clear(); }
}

// Feeds an arbitrary byte chunk into `sc`, enforcing byte ceilings, header magic/version,
// section IDs, section ordering, LEB128 section lengths, and custom-section names incrementally.
//
// Example:
//   chunk = [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00] -> returns WasmError.Ok
//   chunk = [0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00] -> returns WasmError.InvalidMagic
fn stream_feed(sc: StreamingCompiler&, chunk: const u8[:]) -> WasmError {
    if sc.state == STREAM_FAILED { return sc.last_err; }
    if sc.state == STREAM_DONE { return stream_fail(sc, WasmError.InvalidCodeBody); }
    guard chunk.len >= 0 && chunk.len <= sc.max_bytes - sc.total_bytes else {
        return stream_fail(sc, WasmError.MemoryLimitExceeded);
    }
    if chunk.len == 0 { return WasmError.Ok; }

    sc.buf.append(chunk);
    sc.total_bytes += chunk.len;

    while sc.state != STREAM_FAILED && sc.state != STREAM_DONE {
        if sc.state == STREAM_HEADER {
            if sc.buf.len < 8 { break; }
            if read_le_u32(sc.buf[..], 0) != WASM_MAGIC {
                return stream_fail(sc, WasmError.InvalidMagic);
            }
            if read_le_u32(sc.buf[..], 4) != WASM_VERSION {
                return stream_fail(sc, WasmError.InvalidVersion);
            }
            sc.cursor = 8;
            sc.state = STREAM_SEC_ID;
            continue;
        }
        if sc.state == STREAM_SEC_ID {
            let p = sc.cursor;
            if p < 0 || p >= sc.buf.len { break; }
            let sid = sc.buf[p];
            sc.cursor = p + 1;
            if sid != 0 {
                guard sid <= 13 else { return stream_fail(sc, WasmError.MalformedSectionId); }
                let rank = section_order_rank(sid);
                guard rank > sc.last_rank else { return stream_fail(sc, WasmError.InvalidSectionOrder); }
                sc.last_rank = rank;
            }
            sc.sec_id = sid;
            sc.leb_val = 0;
            sc.leb_shift = 0;
            sc.leb_bytes = 0;
            sc.state = STREAM_SEC_SIZE;
            continue;
        }
        if sc.state == STREAM_SEC_SIZE {
            let p = sc.cursor;
            if p < 0 || p >= sc.buf.len { break; }
            let byte = sc.buf[p];
            sc.cursor = p + 1;
            sc.leb_bytes += 1;
            if sc.leb_shift == 28 && (byte & 0xF0) != 0 {
                return stream_fail(sc, WasmError.InvalidLeb128);
            }
            sc.leb_val |= ((byte & 0x7F) as u32) << sc.leb_shift;
            if (byte & 0x80) == 0 {
                sc.sec_size = sc.leb_val;
                sc.sec_body_off = sc.cursor;
                // Defense(stream-sec-len): Checks declared section size against remaining max_bytes budget before buffering body bytes.
                // Cost: forged 32-bit section sizes exhausting host memory or overflowing sec_body_off + sec_size.
                guard sc.sec_size <= sc.max_bytes - sc.sec_body_off else {
                    return stream_fail(sc, WasmError.MemoryLimitExceeded);
                }
                sc.state = STREAM_SEC_BODY;
            } else if sc.leb_bytes >= 5 {
                return stream_fail(sc, WasmError.InvalidLeb128);
            } else {
                sc.leb_shift += 7;
            }
            continue;
        }
        // STREAM_SEC_BODY: wait until full section payload is buffered, then validate framing.
        let avail = sc.buf.len - sc.sec_body_off;
        if sc.sec_size > avail { break; }
        let s_off = sc.sec_body_off;
        let s_end = s_off + sc.sec_size;
        guard s_off >= 0 && s_off <= s_end && s_end <= sc.buf.len else {
            return stream_fail(sc, WasmError.UnexpectedEof);
        }
        if sc.sec_id == 0 {
            let err_c = parse_custom_section(sc.buf[s_off..s_end]);
            guard err_c == WasmError.Ok else { return stream_fail(sc, err_c); }
        } else if sc.sec_id == 10 {
            sc.saw_code = true;
        }
        sc.cursor = s_end;
        sc.state = STREAM_SEC_ID;
    }
    return WasmError.Ok;
}

// Finalizes streaming input, decodes/validates into `mod`, and compiles W^X RX native code into `jit`.
//
// Example:
//   after feeding a complete module -> returns WasmError.Ok with `mod.validated == true`
//   after feeding truncated bytes   -> returns WasmError.UnexpectedEof
fn stream_finish(sc: StreamingCompiler&, mod: Module&, jit: JitModule&) -> WasmError {
    if sc.state == STREAM_FAILED { return sc.last_err; }
    if sc.state != STREAM_SEC_ID || sc.cursor != sc.buf.len {
        return stream_fail(sc, WasmError.UnexpectedEof);
    }
    let err_p = parse_module(mod, sc.buf[..], sc.limits);
    guard err_p == WasmError.Ok else { return stream_fail(sc, err_p); }
    if native_jit_is_supported() != 0 && !jit_compile_module(jit, mod) {
        return stream_fail(sc, WasmError.ValidationFailed);
    }
    sc.state = STREAM_DONE;
    return WasmError.Ok;
}
