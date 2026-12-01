:: SPDX-License-Identifier: Apache-2.0
:: Copyright (c) 2026 The Anser Contributors

@echo off
gcc %* -mno-avx -Wl,--stack,4194304
