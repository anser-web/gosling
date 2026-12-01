// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors

// Optional external WebAssembly reference oracle for tools/audit_bench.py (Bun / JavaScriptCore).
import { readFileSync } from "fs";

const argv = process.argv.slice(2);
if (argv.length < 2) {
  console.log("usage: bun bun_oracle.mjs <validate|run> <wasm_path> [export] [args...] [--ret types]");
  process.exit(0);
}

const mode = argv[0];
const wasmPath = argv[1];
const bytes = readFileSync(wasmPath);

if (mode === "validate") {
  try {
    const ok = WebAssembly.validate(bytes);
    if (ok) {
      console.log("BUN_VALID_OK");
    } else {
      try {
        new WebAssembly.Module(bytes);
        console.log("BUN_VALID_OK");
      } catch (e) {
        console.log("BUN_INVALID " + String(e).replace(/\s+/g, " "));
      }
    }
  } catch (e) {
    console.log("BUN_INVALID " + String(e).replace(/\s+/g, " "));
  }
  process.exit(0);
}

const exportName = argv[2];
let retTypes = [];
const rawArgs = [];
for (let i = 3; i < argv.length; i++) {
  if (argv[i] === "--ret" && i + 1 < argv.length) {
    i++;
    retTypes = argv[i] === "void" || argv[i] === "" ? [] : argv[i].split(",");
  } else {
    rawArgs.push(argv[i]);
  }
}

const u32Buf = new Uint32Array(1);
const i32Buf = new Int32Array(u32Buf.buffer);
const f32Buf = new Float32Array(u32Buf.buffer);

const u64Buf = new BigUint64Array(1);
const i64Buf = new BigInt64Array(u64Buf.buffer);
const f64Buf = new Float64Array(u64Buf.buffer);

function parseU64(s) {
  if (s.startsWith("0x") || s.startsWith("0X")) return BigInt(s);
  const v = BigInt(s);
  return BigInt.asUintN(64, v);
}

function parseArg(tok) {
  if (tok.startsWith("i32:")) {
    u32Buf[0] = Number(parseU64(tok.slice(4)) & 0xffffffffn);
    return i32Buf[0];
  }
  if (tok.startsWith("i64:")) {
    return BigInt.asIntN(64, parseU64(tok.slice(4)));
  }
  if (tok.startsWith("f32:")) {
    u32Buf[0] = Number(parseU64(tok.slice(4)) & 0xffffffffn);
    return f32Buf[0];
  }
  if (tok.startsWith("f64:")) {
    u64Buf[0] = parseU64(tok.slice(4));
    return f64Buf[0];
  }
  if (tok === "refnull") {
    return null;
  }
  throw new Error("Bad arg: " + tok);
}

function formatRet(val, ty) {
  if (ty === "i32") {
    i32Buf[0] = val | 0;
    return "i32:" + u32Buf[0].toString(16).padStart(8, "0");
  }
  if (ty === "i64") {
    i64Buf[0] = BigInt(val);
    return "i64:" + u64Buf[0].toString(16).padStart(16, "0");
  }
  if (ty === "f32") {
    f32Buf[0] = val;
    return "f32:" + u32Buf[0].toString(16).padStart(8, "0");
  }
  if (ty === "f64") {
    f64Buf[0] = val;
    return "f64:" + u64Buf[0].toString(16).padStart(16, "0");
  }
  if (ty === "funcref" || ty === "externref" || ty === "exnref") {
    return ty + ":" + (val === null ? "ffffffff" : "nonnull");
  }
  return ty + ":" + String(val);
}

let mod;
try {
  mod = new WebAssembly.Module(bytes);
} catch (e) {
  console.log("BUN_COMPILE_ERR " + String(e).replace(/\s+/g, " "));
  process.exit(0);
}

let inst;
try {
  inst = new WebAssembly.Instance(mod, {});
} catch (e) {
  console.log("BUN_INST_TRAP " + String(e).replace(/\s+/g, " "));
  process.exit(0);
}

const fn = inst.exports[exportName];
if (typeof fn !== "function") {
  console.log("BUN_NO_EXPORT " + exportName);
  process.exit(0);
}

try {
  const jsArgs = rawArgs.map(parseArg);
  const res = fn(...jsArgs);
  if (retTypes.length === 0) {
    console.log("BUN OK void");
  } else if (retTypes.length === 1) {
    console.log("BUN OK " + formatRet(res, retTypes[0]));
  } else {
    const arr = Array.isArray(res) ? res : [res];
    const parts = retTypes.map((ty, i) => formatRet(arr[i], ty));
    console.log("BUN OK " + parts.join(","));
  }
} catch (e) {
  console.log("BUN TRAP " + String(e).replace(/\s+/g, " "));
}
