:: SPDX-License-Identifier: Apache-2.0
:: Copyright (c) 2026 The Anser Contributors

@echo off
setlocal enabledelayedexpansion
if not "%CLUTCH_DISABLE%"=="1" (
    set "CLUTCH_EXE="
    for %%I in (clutch.exe) do if not "%%~$PATH:I"=="" set "CLUTCH_EXE=%%~$PATH:I"
    if not defined CLUTCH_EXE if exist "%~dp0..\..\clutch\bin\clutch.exe" set "CLUTCH_EXE=%~dp0..\..\clutch\bin\clutch.exe"
    if defined CLUTCH_EXE (
        "!CLUTCH_EXE!" %*
        exit /b !ERRORLEVEL!
    )
)
gcc %* -mno-avx -Wl,--stack,4194304
