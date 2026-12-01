// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors
//
// Workload D: Real Rust wasm32-wasip1 CLI workload exercising WASI Preview 1
// syscalls (args_sizes_get, args_get, environ_sizes_get, environ_get, fd_write, proc_exit).
// Compiled with:
//   rustc --target wasm32-wasip1 --crate-type=cdylib -C opt-level=z -C panic=abort \
//         -C strip=symbols -C link-arg=-z -C link-arg=stack-size=16384

#![no_std]

use core::panic::PanicInfo;

#[panic_handler]
fn panic(_info: &PanicInfo) -> ! {
    unsafe { proc_exit(101) }
}

#[link(wasm_import_module = "wasi_snapshot_preview1")]
extern "C" {
    fn fd_write(fd: i32, iovs: *const [u32; 2], iovs_len: i32, nwritten: *mut u32) -> i32;
    fn args_sizes_get(argc: *mut u32, argv_buf_size: *mut u32) -> i32;
    fn args_get(argv: *mut u32, argv_buf: *mut u8) -> i32;
    fn environ_sizes_get(count: *mut u32, buf_size: *mut u32) -> i32;
    fn environ_get(env: *mut u32, env_buf: *mut u8) -> i32;
    fn proc_exit(rval: i32) -> !;
}

struct Buf {
    data: [u8; 512],
    len: usize,
}

impl Buf {
    fn new() -> Self {
        Self {
            data: [0; 512],
            len: 0,
        }
    }

    fn push_byte(&mut self, b: u8) {
        if self.len < self.data.len() {
            self.data[self.len] = b;
            self.len += 1;
        }
    }

    fn push_bytes(&mut self, s: &[u8]) {
        for &b in s {
            self.push_byte(b);
        }
    }

    fn push_u32_dec(&mut self, mut n: u32) {
        let mut tmp = [0u8; 10];
        let mut i = 0usize;
        if n == 0 {
            self.push_byte(b'0');
            return;
        }
        while n > 0 {
            tmp[i] = b'0' + (n % 10) as u8;
            n /= 10;
            i += 1;
        }
        while i > 0 {
            i -= 1;
            self.push_byte(tmp[i]);
        }
    }

    fn push_hex32(&mut self, v: u32) {
        const HEX: &[u8; 16] = b"0123456789abcdef";
        let mut shift = 28u32;
        loop {
            let nibble = ((v >> shift) & 0xF) as usize;
            self.push_byte(HEX[nibble]);
            if shift == 0 {
                break;
            }
            shift -= 4;
        }
    }
}

fn fnv1a(mut h: u32, bytes: &[u8]) -> u32 {
    for &b in bytes {
        h ^= b as u32;
        h = h.wrapping_mul(16777619);
    }
    h
}

fn append_cstr_list(out: &mut Buf, ptrs: &[u32], count: usize, hash: &mut u32) {
    out.push_byte(b'[');
    for i in 0..count {
        if i > 0 {
            out.push_byte(b',');
        }
        let mut p = ptrs[i] as *const u8;
        loop {
            let b = unsafe { *p };
            if b == 0 {
                break;
            }
            out.push_byte(b);
            *hash = fnv1a(*hash, &[b]);
            p = unsafe { p.add(1) };
        }
        *hash = fnv1a(*hash, &[0]);
    }
    out.push_byte(b']');
}

#[no_mangle]
pub extern "C" fn _start() {
    let mut argc: u32 = 0;
    let mut argv_size: u32 = 0;
    let mut envc: u32 = 0;
    let mut env_size: u32 = 0;

    let mut arg_ptrs = [0u32; 16];
    let mut arg_buf = [0u8; 256];
    let mut env_ptrs = [0u32; 16];
    let mut env_buf = [0u8; 256];

    unsafe {
        args_sizes_get(&mut argc, &mut argv_size);
        if argc <= 16 && argv_size <= 256 {
            args_get(arg_ptrs.as_mut_ptr(), arg_buf.as_mut_ptr());
        } else {
            argc = 0;
        }

        environ_sizes_get(&mut envc, &mut env_size);
        if envc <= 16 && env_size <= 256 {
            environ_get(env_ptrs.as_mut_ptr(), env_buf.as_mut_ptr());
        } else {
            envc = 0;
        }
    }

    let mut hash: u32 = 2166136261;
    let mut out = Buf::new();
    out.push_bytes(b"rust-wasi args=");
    out.push_u32_dec(argc);
    out.push_byte(b' ');
    append_cstr_list(&mut out, &arg_ptrs, argc as usize, &mut hash);
    out.push_bytes(b" env=");
    out.push_u32_dec(envc);
    out.push_byte(b' ');
    append_cstr_list(&mut out, &env_ptrs, envc as usize, &mut hash);
    out.push_bytes(b" fnv32=");
    out.push_hex32(hash);
    out.push_byte(b'\n');

    let iov = [out.data.as_ptr() as u32, out.len as u32];
    let mut nwritten: u32 = 0;
    unsafe {
        fd_write(1, &iov, 1, &mut nwritten);
        proc_exit(0);
    }
}
