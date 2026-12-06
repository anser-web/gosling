#!/usr/bin/env sh
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 The Anser Contributors

set -eu

if [ "${CLUTCH_DISABLE:-0}" != "1" ]; then
    if command -v clutch >/dev/null 2>&1; then
        exec clutch "$@"
    fi
    SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
    if [ -x "$SCRIPT_DIR/../../clutch/bin/clutch" ]; then
        exec "$SCRIPT_DIR/../../clutch/bin/clutch" "$@"
    fi
fi

exec "${CC:-gcc}" "$@"
