// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// Verification suite for WebAssembly LEB128 Variable-Length Integer Codec (wasm/leb128.goose).
//
// RUN: goose build -o %t.exe %s
// RUN: %t.exe
import std;
import gosling from "..";
import lit from "github.com/Lemon4ksan/goose-lit@v0.1.0";

fn test_unsigned_leb32(t: lit::T&) {
    t.run("Single-Byte Values") { sub =>
        var buf: u8[..16] = [];
        gosling::encode_u32_leb(0, buf);
        sub.assert_eq(buf.len, 1, "0 takes 1 byte");
        sub.assert_eq(buf[0], 0x00 as u8, "0 byte value");

        var cur: i64 = 0;
        let v0, ok0 = gosling::decode_u32_leb(buf[..], cur);
        sub.assert_true(ok0, "decode 0 ok");
        sub.assert_eq(v0, 0 as u32, "decode 0 val");
        sub.assert_eq(cur, 1, "cursor moved 1");

        buf.clear();
        gosling::encode_u32_leb(1, buf);
        sub.assert_eq(buf.len, 1, "1 takes 1 byte");
        sub.assert_eq(buf[0], 0x01 as u8, "1 byte value");

        cur = 0;
        let v1, ok1 = gosling::decode_u32_leb(buf[..], cur);
        sub.assert_true(ok1, "decode 1 ok");
        sub.assert_eq(v1, 1 as u32, "decode 1 val");

        buf.clear();
        gosling::encode_u32_leb(127, buf);
        sub.assert_eq(buf.len, 1, "127 takes 1 byte");
        sub.assert_eq(buf[0], 0x7F as u8, "127 byte value");

        cur = 0;
        let v127, ok127 = gosling::decode_u32_leb(buf[..], cur);
        sub.assert_true(ok127, "decode 127 ok");
        sub.assert_eq(v127, 127 as u32, "decode 127 val");
    };

    t.run("Multi-Byte Boundaries") { sub =>
        // 128 = 0x80, 0x01
        var buf: u8[..16] = [];
        gosling::encode_u32_leb(128, buf);
        sub.assert_eq(buf.len, 2, "128 takes 2 bytes");
        sub.assert_eq(buf[0], 0x80 as u8, "128 byte 0");
        sub.assert_eq(buf[1], 0x01 as u8, "128 byte 1");

        var cur: i64 = 0;
        let v128, ok128 = gosling::decode_u32_leb(buf[..], cur);
        sub.assert_true(ok128, "decode 128 ok");
        sub.assert_eq(v128, 128 as u32, "decode 128 val");
        sub.assert_eq(cur, 2, "cursor moved 2");

        // 624485 = 0xE5, 0x8E, 0x26 (standard W3C LEB128 example)
        buf.clear();
        gosling::encode_u32_leb(624485, buf);
        sub.assert_eq(buf.len, 3, "624485 takes 3 bytes");
        sub.assert_eq(buf[0], 0xE5 as u8, "624485 byte 0");
        sub.assert_eq(buf[1], 0x8E as u8, "624485 byte 1");
        sub.assert_eq(buf[2], 0x26 as u8, "624485 byte 2");

        cur = 0;
        let v624485, ok624485 = gosling::decode_u32_leb(buf[..], cur);
        sub.assert_true(ok624485, "decode 624485 ok");
        sub.assert_eq(v624485, 624485 as u32, "decode 624485 val");

        // 0xFFFFFFFF (max u32)
        buf.clear();
        gosling::encode_u32_leb(0xFFFFFFFF, buf);
        sub.assert_eq(buf.len, 5, "u32::MAX takes 5 bytes");

        cur = 0;
        let v_max, ok_max = gosling::decode_u32_leb(buf[..], cur);
        sub.assert_true(ok_max, "decode u32::MAX ok");
        sub.assert_eq(v_max, 0xFFFFFFFF as u32, "decode u32::MAX val");
    };

    t.run("Decoding Edge Cases & Buffer Truncation") { sub =>
        var cur: i64 = 0;
        let empty_buf: u8[..1] = [];
        let _, ok_empty = gosling::decode_u32_leb(empty_buf[..], cur);
        sub.assert_false(ok_empty, "empty buffer reports false");

        // Incomplete sequence with continuation bit set
        let incomplete: u8[..2] = [0x80 as u8, 0x80 as u8];
        cur = 0;
        let _, ok_inc = gosling::decode_u32_leb(incomplete[..], cur);
        sub.assert_false(ok_inc, "incomplete sequence reports false");
        sub.assert_eq(cur, 0, "failed u32 decode leaves cursor unchanged");

        cur = 0;
        let _, ok_inc_s = gosling::decode_i32_leb(incomplete[..], cur);
        sub.assert_false(ok_inc_s, "incomplete signed sequence reports false");
        sub.assert_eq(cur, 0, "failed i32 decode leaves cursor unchanged");
    };
}

fn test_signed_leb32(t: lit::T&) {
    t.run("Standard Positive & Negative Values") { sub =>
        var buf: u8[..16] = [];

        // 0
        gosling::encode_i32_leb(0, buf);
        sub.assert_eq(buf.len, 1, "0 takes 1 byte");
        sub.assert_eq(buf[0], 0x00 as u8, "0 byte");
        var cur: i64 = 0;
        let v0, ok0 = gosling::decode_i32_leb(buf[..], cur);
        sub.assert_true(ok0, "decode i32 0 ok");
        sub.assert_eq(v0, 0 as i32, "decode i32 0 val");

        // -1 (0x7F)
        buf.clear();
        gosling::encode_i32_leb(-1, buf);
        sub.assert_eq(buf.len, 1, "-1 takes 1 byte");
        sub.assert_eq(buf[0], 0x7F as u8, "-1 byte");
        cur = 0;
        let vm1, okm1 = gosling::decode_i32_leb(buf[..], cur);
        sub.assert_true(okm1, "decode i32 -1 ok");
        sub.assert_eq(vm1, -1 as i32, "decode i32 -1 val");

        // -64 (0x40)
        buf.clear();
        gosling::encode_i32_leb(-64, buf);
        sub.assert_eq(buf.len, 1, "-64 takes 1 byte");
        sub.assert_eq(buf[0], 0x40 as u8, "-64 byte");
        cur = 0;
        let vm64, okm64 = gosling::decode_i32_leb(buf[..], cur);
        sub.assert_true(okm64, "decode i32 -64 ok");
        sub.assert_eq(vm64, -64 as i32, "decode i32 -64 val");

        // -65 (0x7F, 0x7F)
        buf.clear();
        gosling::encode_i32_leb(-65, buf);
        sub.assert_eq(buf.len, 2, "-65 takes 2 bytes");
        cur = 0;
        let vm65, okm65 = gosling::decode_i32_leb(buf[..], cur);
        sub.assert_true(okm65, "decode i32 -65 ok");
        sub.assert_eq(vm65, -65 as i32, "decode i32 -65 val");

        // -123456
        buf.clear();
        gosling::encode_i32_leb(-123456, buf);
        cur = 0;
        let v_neg, ok_neg = gosling::decode_i32_leb(buf[..], cur);
        sub.assert_true(ok_neg, "decode i32 -123456 ok");
        sub.assert_eq(v_neg, -123456 as i32, "decode i32 -123456 val");

        // 123456
        buf.clear();
        gosling::encode_i32_leb(123456, buf);
        cur = 0;
        let v_pos, ok_pos = gosling::decode_i32_leb(buf[..], cur);
        sub.assert_true(ok_pos, "decode i32 123456 ok");
        sub.assert_eq(v_pos, 123456 as i32, "decode i32 123456 val");

        // 5-byte signed i32 sign-extension invariant tests (W3C section 5.2.2)
        // Bit 3 of byte 5 is the sign bit; bits 4..6 must match it.
        // Valid negative: 0x78 has bit 3=1, bits 4..6=0x70
        let valid_5b_neg: u8[5] = [0x80 as u8, 0x80 as u8, 0x80 as u8, 0x80 as u8, 0x78 as u8];
        cur = 0;
        let v_5n, ok_5n = gosling::decode_i32_leb(valid_5b_neg[..], cur);
        sub.assert_true(ok_5n, "decode valid 5-byte negative ok");
        sub.assert_eq(v_5n, (-2147483647 - 1) as i32, "decode valid 5-byte negative i32::MIN");

        // Malformed negative: 0x08 has bit 3=1, but bits 4..6=0 (must be rejected!)
        let malformed_5b_neg: u8[5] = [0x80 as u8, 0x80 as u8, 0x80 as u8, 0x80 as u8, 0x08 as u8];
        cur = 0;
        let _, ok_m5n = gosling::decode_i32_leb(malformed_5b_neg[..], cur);
        sub.assert_false(ok_m5n, "reject malformed 5-byte negative with mismatched sign bits");

        // Continuation bit set on byte 5 (must be rejected)
        let cont_5b: u8[5] = [0x80 as u8, 0x80 as u8, 0x80 as u8, 0x80 as u8, 0x80 as u8];
        cur = 0;
        let _, ok_c5 = gosling::decode_i32_leb(cont_5b[..], cur);
        sub.assert_false(ok_c5, "reject 5-byte signed LEB128 with continuation bit set");
    };
}

fn test_leb64_codec(t: lit::T&) {
    t.run("Unsigned 64-bit LEB128") { sub =>
        var buf: u8[..16] = [];
        let val: u64 = 0x123456789ABCDEF0;
        gosling::encode_u64_leb(val, buf);
        sub.assert_true(buf.len > 0, "encode u64 produces bytes");

        var cur: i64 = 0;
        let dec, ok = gosling::decode_u64_leb(buf[..], cur);
        sub.assert_true(ok, "decode u64 ok");
        sub.assert_eq(dec, val, "decoded u64 matches original");
    };

    t.run("Signed 64-bit LEB128") { sub =>
        var buf: u8[..16] = [];
        let val_neg: i64 = -987654321098765;
        gosling::encode_i64_leb(val_neg, buf);
        sub.assert_true(buf.len > 0, "encode i64 produces bytes");

        var cur: i64 = 0;
        let dec_neg, ok_neg = gosling::decode_i64_leb(buf[..], cur);
        sub.assert_true(ok_neg, "decode i64 ok");
        sub.assert_eq(dec_neg, val_neg, "decoded i64 matches original");

        // 10-byte signed i64 sign-extension invariant tests (W3C section 5.2.2)
        // Bit 0 of byte 10 is the sign bit; bits 1..6 must match it.
        // Valid negative: 0x7F has bit 0=1, bits 1..6=0x7E
        let valid_10b_neg: u8[10] = [0x80 as u8, 0x80 as u8, 0x80 as u8, 0x80 as u8, 0x80 as u8, 0x80 as u8, 0x80 as u8, 0x80 as u8, 0x80 as u8, 0x7F as u8];
        cur = 0;
        let v_10n, ok_10n = gosling::decode_i64_leb(valid_10b_neg[..], cur);
        sub.assert_true(ok_10n, "decode valid 10-byte negative ok");
        sub.assert_eq(v_10n, (-9223372036854775807 - 1) as i64, "decode valid 10-byte negative i64::MIN");

        // Malformed negative: 0x01 has bit 0=1, but bits 1..6=0 (must be rejected!)
        let malformed_10b_neg: u8[10] = [0x80 as u8, 0x80 as u8, 0x80 as u8, 0x80 as u8, 0x80 as u8, 0x80 as u8, 0x80 as u8, 0x80 as u8, 0x80 as u8, 0x01 as u8];
        cur = 0;
        let _, ok_m10n = gosling::decode_i64_leb(malformed_10b_neg[..], cur);
        sub.assert_false(ok_m10n, "reject malformed 10-byte negative with mismatched sign bits");

        // Continuation bit set on byte 10 (must be rejected)
        let cont_10b: u8[10] = [0x80 as u8, 0x80 as u8, 0x80 as u8, 0x80 as u8, 0x80 as u8, 0x80 as u8, 0x80 as u8, 0x80 as u8, 0x80 as u8, 0x80 as u8];
        cur = 0;
        let _, ok_c10 = gosling::decode_i64_leb(cont_10b[..], cur);
        sub.assert_false(ok_c10, "reject 10-byte signed LEB128 with continuation bit set");
    };
}

fn main() {
    var runner = lit::new_runner("Gosling LEB128 Codec Verification Suite", lit::Verbosity.Verbose);
    lit::run_case(runner, "1. Unsigned LEB128 32-bit Codec", test_unsigned_leb32);
    lit::run_case(runner, "2. Signed LEB128 32-bit Codec", test_signed_leb32);
    lit::run_case(runner, "3. 64-bit LEB128 Codecs", test_leb64_codec);
    let ok = lit::finish(runner);
    assert(ok);
}
