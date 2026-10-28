// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Test fixture file for gosling REPL :load and analysis verification.
namespace test_fixture;

import std;

fn sample_algo(x: i64) -> i64 {
    if x <= 0 {
        return 0;
    }
    return x * 2;
}

fn sample_edge_guard(x: i64, tag: i64) -> i64 {
    guard tag == 100 else {
        return -1;
    }
    let mixed = (x ^ tag) * 31;
    return mixed + 7;
}
