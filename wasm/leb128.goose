// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// Zero-allocation LEB128 (Little-Endian Base 128) variable-length integer codecs.
// Strictly conforms to W3C WebAssembly Core Specification Section 5.2.2.
namespace gosling;

import std;

fn decode_uleb(data: const u8[:], cursor: i64&, max_bytes: i64, last_forbid: u8) -> u64, bool {
    let p = cursor;
    guard p >= 0 && p < data.len else { return 0, false; }
    let first = data[p];
    if (first & 0x80) == 0 {
        cursor = p + 1;
        return first, true;
    }
    var result: u64 = first & 0x7F;
    var shift:  u32 = 7;
    let base = p + 1;
    let end = min(base + max_bytes - 1, data.len);
    guard base >= 0 && base <= end && end <= data.len else { return 0, false; }
    for b, i in data[base..end] {
        let payload = b & 0x7F;
        if i + 2 == max_bytes && ((payload & last_forbid) != 0 || (b & 0x80) != 0) {
            return 0, false;
        }
        result |= (payload as u64) << shift;
        shift += 7;
        if (b & 0x80) == 0 {
            cursor = base + i + 1;
            return result, true;
        }
    }
    return 0, false;
}

fn decode_sleb(
    data:      const u8[:],
    cursor:    i64&,
    max_bytes: i64,
    bits:      u32,
    sign_mask: u8,
    ext_mask:  u8,
) -> i64, bool {
    let p = cursor;
    guard p >= 0 && p < data.len else { return 0, false; }
    let first = data[p];
    if (first & 0x80) == 0 {
        cursor = p + 1;
        let v = if (first & 0x40) != 0 {
            ((first as u64) | 0xFFFFFFFFFFFFFF80) as! i64
        } else {
            first as! i64
        };
        return v, true;
    }
    var result: u64 = first & 0x7F;
    var shift:  u32 = 7;
    let base = p + 1;
    let end = min(base + max_bytes - 1, data.len);
    guard base >= 0 && base <= end && end <= data.len else { return 0, false; }
    for b, i in data[base..end] {
        let payload = b & 0x7F;
        if i + 2 == max_bytes {
            guard (b & 0x80) == 0 else { return 0, false; }
            let want: u8 = if (b & sign_mask) != 0 { ext_mask } else { 0 };
            guard (payload & ext_mask) == want else { return 0, false; }
        }
        result |= (payload as u64) << shift;
        shift += 7;
        if (b & 0x80) == 0 {
            if shift < bits && (b & 0x40) != 0 {
                result |= (~0 as u64) << shift;
            }
            cursor = base + i + 1;
            return result as! i64, true;
        }
    }
    return 0, false;
}

// Decodes an unsigned 32-bit LEB128 integer, advancing `cursor`.
fn decode_u32_leb(data: const u8[:], cursor: i64&) -> u32, bool {
    let v, ok = decode_uleb(data, cursor, 5, 0xF0);
    return v as! u32, ok;
}

// Decodes a signed 32-bit LEB128 integer, advancing `cursor`.
fn decode_i32_leb(data: const u8[:], cursor: i64&) -> i32, bool {
    let v, ok = decode_sleb(data, cursor, 5, 32, 0x08, 0x70);
    return v as! i32, ok;
}

// Decodes an unsigned 64-bit LEB128 integer, advancing `cursor`.
fn decode_u64_leb(data: const u8[:], cursor: i64&) -> u64, bool {
    return decode_uleb(data, cursor, 10, 0xFE);
}

// Decodes a signed 64-bit LEB128 integer, advancing `cursor`.
fn decode_i64_leb(data: const u8[:], cursor: i64&) -> i64, bool {
    return decode_sleb(data, cursor, 10, 64, 0x01, 0x7E);
}

// Encodes an unsigned 64-bit integer in LEB128 into an appendable buffer.
fn encode_u64_leb<B>(val: u64, out: B&) {
    var v = val;
    for _ in 10 {
        var b = (v & 0x7F) as u8;
        v >>= 7;
        if v != 0 {
            out.push(b | 0x80);
        } else {
            out.push(b);
            break;
        }
    }
}

// Encodes an unsigned 32-bit integer in LEB128 into an appendable buffer.
fn encode_u32_leb<B>(val: u32, out: B&) {
    encode_u64_leb(val, out);
}

// Encodes a signed 64-bit integer in LEB128 into an appendable buffer.
fn encode_i64_leb<B>(val: i64, out: B&) {
    var v = val;
    for _ in 10 {
        var b = (v & 0x7F) as u8;
        v >>= 7;
        let sign = (b & 0x40) != 0;
        if (v == 0 && !sign) || (v == -1 && sign) {
            out.push(b);
            break;
        }
        out.push(b | 0x80);
    }
}

// Encodes a signed 32-bit integer in LEB128 into an appendable buffer.
fn encode_i32_leb<B>(val: i32, out: B&) {
    encode_i64_leb(val, out);
}
