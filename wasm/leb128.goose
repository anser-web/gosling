// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Zero-allocation LEB128 (Little-Endian Base 128) variable-length integer codecs.
// Strictly conforms to W3C WebAssembly Core Specification Section 5.2.2.
namespace gosling;

import std;

// Decodes an unsigned 32-bit integer in LEB128 format from data starting at cursor.
// Advances cursor by the number of bytes consumed.
// Rejects overlong encodings exceeding 5 bytes or overflow beyond 32 bits.
fn decode_u32_leb(data: const u8[:], cursor: i64&) -> u32, bool {
    guard cursor < data.len else { return 0, false; }

    // Fast-path: 1-byte unsigned LEB128 (0..127 accounts for majority of Wasm immediates)
    let first_byte = data[cursor];
    if (first_byte & 0x80) == 0 {
        cursor += 1;
        return first_byte, true;
    }

    var result:     u32 = first_byte & 0x7F;
    var shift:      u32 = 7;
    var bytes_read: i64 = 1;
    cursor += 1;

    while cursor < data.len {
        let byte_val = data[cursor];
        cursor += 1;
        bytes_read += 1;

        let payload = (byte_val & 0x7F) as u32;

        if bytes_read == 5 {
            // In a 5-byte u32 LEB128, shift is 28; bits above bit 31 (i.e. payload & 0xF0) must be 0,
            // and continuation bit cannot be set on byte 5.
            if (payload & 0xF0) != 0 || (byte_val & 0x80) != 0 {
                return 0, false;
            }
        } else if bytes_read > 5 {
            return 0, false;
        }

        result |= payload << shift;
        shift += 7;

        if (byte_val & 0x80) == 0 {
            return result, true;
        }
    }

    return 0, false;
}

// Decodes a signed 32-bit integer in LEB128 format from data starting at cursor.
// Advances cursor by the number of bytes consumed.
fn decode_i32_leb(data: const u8[:], cursor: i64&) -> i32, bool {
    guard cursor < data.len else { return 0, false; }

    // Fast-path: 1-byte signed LEB128 (-64..63)
    let first_byte = data[cursor];
    if (first_byte & 0x80) == 0 {
        cursor += 1;
        let s = if (first_byte & 0x40) != 0 {
            ((first_byte as u32) | 0xFFFFFF80) as! i32
        } else {
            first_byte as! i32
        };
        return s, true;
    }

    var result:     u32 = first_byte & 0x7F;
    var shift:      u32 = 7;
    var bytes_read: i64 = 1;
    cursor += 1;

    while cursor < data.len {
        let byte_val = data[cursor];
        cursor += 1;
        bytes_read += 1;

        let payload = (byte_val & 0x7F) as u32;

        if bytes_read == 5 {
            if (byte_val & 0x80) != 0 {
                return 0, false;
            }
            let sign_extend_check = payload & 0x70;
            // In a 5-byte signed i32 LEB128, bit 3 (0x08) of byte 5 corresponds to bit 31 (sign bit).
            let sign_bit = (byte_val & 0x08) != 0;
            if sign_bit {
                if sign_extend_check != 0x70 { return 0, false; }
            } else {
                if sign_extend_check != 0 { return 0, false; }
            }
        } else if bytes_read > 5 {
            return 0, false;
        }

        result |= payload << shift;
        shift += 7;

        if (byte_val & 0x80) == 0 {
            if shift < 32 && (byte_val & 0x40) != 0 {
                result |= (~0 as u32) << shift;
            }
            return result as! i32, true;
        }
    }

    return 0, false;
}

// Decodes an unsigned 64-bit integer in LEB128 format from data starting at cursor.
fn decode_u64_leb(data: const u8[:], cursor: i64&) -> u64, bool {
    guard cursor < data.len else { return 0, false; }

    // Fast-path: 1-byte unsigned LEB128 (0..127)
    let first_byte = data[cursor];
    if (first_byte & 0x80) == 0 {
        cursor += 1;
        return first_byte, true;
    }

    var result:     u64 = first_byte & 0x7F;
    var shift:      u32 = 7;
    var bytes_read: i64 = 1;
    cursor += 1;

    while cursor < data.len {
        let byte_val = data[cursor];
        cursor += 1;
        bytes_read += 1;

        let payload = (byte_val & 0x7F) as u64;

        if bytes_read == 10 {
            // In a 10-byte u64 LEB128, shift is 63; only bit 0 of payload can be set,
            // and continuation bit cannot be set on byte 10.
            if (payload & 0xFE) != 0 || (byte_val & 0x80) != 0 {
                return 0, false;
            }
        } else if bytes_read > 10 {
            return 0, false;
        }

        result |= payload << shift;
        shift += 7;

        if (byte_val & 0x80) == 0 {
            return result, true;
        }
    }

    return 0, false;
}

// Decodes a signed 64-bit integer in LEB128 format from data starting at cursor.
fn decode_i64_leb(data: const u8[:], cursor: i64&) -> i64, bool {
    guard cursor < data.len else { return 0, false; }

    // Fast-path: 1-byte signed LEB128 (-64..63)
    let first_byte = data[cursor];
    if (first_byte & 0x80) == 0 {
        cursor += 1;
        let s = if (first_byte & 0x40) != 0 {
            ((first_byte as u64) | 0xFFFFFFFFFFFFFF80) as! i64
        } else {
            first_byte as! i64
        };
        return s, true;
    }

    var result:     u64 = first_byte & 0x7F;
    var shift:      u32 = 7;
    var bytes_read: i64 = 1;
    cursor += 1;

    while cursor < data.len {
        let byte_val = data[cursor];
        cursor += 1;
        bytes_read += 1;

        let payload = (byte_val & 0x7F) as u64;

        if bytes_read == 10 {
            if (byte_val & 0x80) != 0 {
                return 0, false;
            }
            // In a 10-byte signed i64 LEB128, bit 0 (0x01) of byte 10 is bit 63 (the sign bit).
            let sign_bit = (byte_val & 0x01) != 0;
            let check_bits = payload & 0x7E;
            if sign_bit {
                if check_bits != 0x7E { return 0, false; }
            } else {
                if check_bits != 0 { return 0, false; }
            }
        } else if bytes_read > 10 {
            return 0, false;
        }

        result |= payload << shift;
        shift += 7;

        if (byte_val & 0x80) == 0 {
            if shift < 64 && (byte_val & 0x40) != 0 {
                result |= (~0 as u64) << shift;
            }
            return result as! i64, true;
        }
    }

    return 0, false;
}

// Encodes an unsigned 32-bit integer in LEB128 into an appendable buffer.
fn encode_u32_leb<B>(val: u32, out: B&) {
    var v = val;
    while true {
        var byte_val = (v & 0x7F) as u8;
        v >>= 7;
        if v != 0 {
            byte_val |= 0x80;
            out.push(byte_val);
        } else {
            out.push(byte_val);
            break;
        }
    }
}

// Encodes a signed 32-bit integer in LEB128 into an appendable buffer.
fn encode_i32_leb<B>(val: i32, out: B&) {
    var v = val;
    var more = true;
    while more {
        var byte_val = (v & 0x7F) as u8;
        v >>= 7;
        let sign_bit = (byte_val & 0x40) != 0;
        if (v == 0 && !sign_bit) || (v == -1 && sign_bit) {
            more = false;
        } else {
            byte_val |= 0x80;
        }
        out.push(byte_val);
    }
}

// Encodes an unsigned 64-bit integer in LEB128 into an appendable buffer.
fn encode_u64_leb<B>(val: u64, out: B&) {
    var v = val;
    while true {
        var byte_val = (v & 0x7F) as u8;
        v >>= 7;
        if v != 0 {
            byte_val |= 0x80;
            out.push(byte_val);
        } else {
            out.push(byte_val);
            break;
        }
    }
}

// Encodes a signed 64-bit integer in LEB128 into an appendable buffer.
fn encode_i64_leb<B>(val: i64, out: B&) {
    var v = val;
    var more = true;
    while more {
        var byte_val = (v & 0x7F) as u8;
        v >>= 7;
        let sign_bit = (byte_val & 0x40) != 0;
        if (v == 0 && !sign_bit) || (v == -1 && sign_bit) {
            more = false;
        } else {
            byte_val |= 0x80;
        }
        out.push(byte_val);
    }
}
