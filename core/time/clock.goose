// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// High-resolution wall clock and monotonic clock primitives.
namespace gosling;

import std;
import os;

struct MonotonicInstant {
    nanos: u64 = 0,
}

fn monotonic_now() -> MonotonicInstant {
    let raw_ns = clock_ns();
    return MonotonicInstant { nanos: if raw_ns > 0 { raw_ns as u64 } else { 0 } };
}

fn wall_now_ns() -> u64 {
    let raw_ns = time_ns();
    return if raw_ns > 0 { raw_ns as u64 } else { 0 };
}
