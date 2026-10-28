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
    var result: u32 = 0;
    var shift: u32 = 0;
    var bytes_read: i64 = 0;

    while cursor < data.len {
        let byte_val = data[cursor];
        cursor += 1;
        bytes_read += 1;

        let payload = (byte_val & 0x7F) as u32;

        if bytes_read == 5 {
            // In a 5-byte u32 LEB128, shift is 28; bits above bit 31 (i.e. payload & 0xF0) must be 0
            if (payload & 0xF0) != 0 {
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
    var result: u32 = 0;
    var shift: u32 = 0;
    var bytes_read: i64 = 0;
    var byte_val: u8 = 0;

    while cursor < data.len {
        byte_val = data[cursor];
        cursor += 1;
        bytes_read += 1;

        let payload = (byte_val & 0x7F) as u32;

        if bytes_read == 5 {
            let sign_extend_check = payload & 0x70;
            let sign_bit = (byte_val & 0x40) != 0;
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
    var result: u64 = 0;
    var shift: u32 = 0;
    var bytes_read: i64 = 0;

    while cursor < data.len {
        let byte_val = data[cursor];
        cursor += 1;
        bytes_read += 1;

        let payload = (byte_val & 0x7F) as u64;

        if bytes_read == 10 {
            // In a 10-byte u64 LEB128, shift is 63; only bit 0 of payload can be set
            if (payload & 0xFE) != 0 {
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
    var result: u64 = 0;
    var shift: u32 = 0;
    var bytes_read: i64 = 0;
    var byte_val: u8 = 0;

    while cursor < data.len {
        byte_val = data[cursor];
        cursor += 1;
        bytes_read += 1;

        let payload = (byte_val & 0x7F) as u64;

        if bytes_read == 10 {
            let sign_bit = (byte_val & 0x40) != 0;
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
