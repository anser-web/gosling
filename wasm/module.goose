// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// WebAssembly binary module parser and structural representation.
// Strictly adheres to W3C WebAssembly Core Specification Section 5 (Binary Format).
namespace gosling;

import std;
import core from "..";
import wasm.types;
import wasm.leb128;

const WASM_MAGIC: u32 = 0x6D736100; // \0asm in little-endian
const WASM_VERSION: u32 = 0x00000001;

enum ExternalKind {
    Function,
    Table,
    Memory,
    Global,
}

struct ExportItem {
    name: u8[..64] = [],
    kind: ExternalKind = ExternalKind.Function,
    index: u32 = 0,
}

struct ImportItem {
    module_name: u8[..64] = [],
    field_name: u8[..64] = [],
    kind: ExternalKind = ExternalKind.Function,
    type_idx: u32 = 0,
    limits: Limits = Limits { .. },
    global_type: GlobalType = GlobalType { .. },
}

struct GlobalItem {
    global_type: GlobalType = GlobalType { .. },
    init_val: Val = Val { .. },
}

struct LocalDecl {
    count: u32 = 0,
    val_type: ValType = ValType.I32,
}

struct FunctionBody {
    type_idx: u32 = 0,
    locals: LocalDecl[..8] = [],
    total_locals: u32 = 0,
    code: const u8[:] = "",
}

struct DataSegment {
    mem_idx: u32 = 0,
    offset: u32 = 0,
    bytes: const u8[:] = "",
    is_passive: bool = false,
    is_dropped: bool = false,
}

struct ElementSegment {
    table_idx: u32 = 0,
    offset: u32 = 0,
    func_indices: u32[..64] = [],
    is_passive: bool = false,
    is_dropped: bool = false,
}

struct Module {
    types: FuncType[..64] = [],
    import_funcs: ImportItem[..32] = [],
    import_func_count: u32 = 0,
    funcs: FunctionBody[..64] = [],
    tables: TableType[..4] = [],
    memories: MemoryType[..4] = [],
    globals: GlobalItem[..32] = [],
    exports: ExportItem[..64] = [],
    data_segments: DataSegment[..32] = [],
    elem_segments: ElementSegment[..32] = [],
    start_func_idx: i64 = -1,
}

fn new_module() -> Module {
    return Module {
        types: [],
        import_funcs: [],
        import_func_count: 0,
        funcs: [],
        tables: [],
        memories: [],
        globals: [],
        exports: [],
        data_segments: [],
        elem_segments: [],
        start_func_idx: -1,
    };
}

// Looks up export by ASCII name
fn find_export(mod: const Module&, name: const u8[:]) -> ExportItem, bool {
    for i in mod.exports.len {
        if mod.exports[i].name[..] == name {
            return mod.exports[i], true;
        }
    }
    return ExportItem { .. }, false;
}

// Section parsers
fn parse_type_section(mod: Module&, data: const u8[:]) -> WasmError {
    var cursor: i64 = 0;
    let count, ok_cnt = decode_u32_leb(data, cursor);
    guard ok_cnt else { return WasmError.InvalidLeb128; }

    for _ in count {
        guard cursor < data.len else { return WasmError.UnexpectedEof; }
        let form = data[cursor];
        cursor += 1;
        guard form == 0x60 else { return WasmError.TypeValidationFailed; } // 0x60 is func type

        var ft = FuncType { params: [], results: [] };

        let param_count, ok_p = decode_u32_leb(data, cursor);
        guard ok_p else { return WasmError.InvalidLeb128; }
        for _ in param_count {
            guard cursor < data.len else { return WasmError.UnexpectedEof; }
            let vt, ok_vt = parse_val_type(data[cursor]);
            cursor += 1;
            guard ok_vt else { return WasmError.InvalidValType; }
            guard ft.params.len < ft.params.cap else { return WasmError.TooManyTypes; }
            ft.params.push(vt);
        }

        let result_count, ok_r = decode_u32_leb(data, cursor);
        guard ok_r else { return WasmError.InvalidLeb128; }
        for _ in result_count {
            guard cursor < data.len else { return WasmError.UnexpectedEof; }
            let vt, ok_vt = parse_val_type(data[cursor]);
            cursor += 1;
            guard ok_vt else { return WasmError.InvalidValType; }
            guard ft.results.len < ft.results.cap else { return WasmError.TooManyTypes; }
            ft.results.push(vt);
        }

        guard mod.types.len < mod.types.cap else { return WasmError.TooManyTypes; }
        mod.types.push(ft);
    }
    return WasmError.Ok;
}

fn parse_limits(data: const u8[:], cursor: i64&) -> Limits, bool {
    let saved_cursor = cursor;
    var ok = false;
    defer if !ok {
        cursor = saved_cursor;
    }

    guard cursor < data.len else { return Limits { .. }, false; }
    let flag = data[cursor];
    cursor += 1;
    let min_val, ok_min = decode_u32_leb(data, cursor);
    guard ok_min else { return Limits { .. }, false; }

    if flag == 0x01 {
        let max_val, ok_max = decode_u32_leb(data, cursor);
        guard ok_max else { return Limits { .. }, false; }
        ok = true;
        return Limits { min: min_val, max: max_val, has_max: true }, true;
    } else if flag == 0x00 {
        ok = true;
        return Limits { min: min_val, max: 0, has_max: false }, true;
    }
    return Limits { .. }, false;
}

fn parse_import_section(mod: Module&, data: const u8[:]) -> WasmError {
    var cursor: i64 = 0;
    let count, ok_cnt = decode_u32_leb(data, cursor);
    guard ok_cnt else { return WasmError.InvalidLeb128; }

    for _ in count {
        let mod_len, ok_ml = decode_u32_leb(data, cursor);
        guard ok_ml && cursor + mod_len <= data.len else { return WasmError.UnexpectedEof; }
        let mod_name = data[cursor..cursor + mod_len];
        cursor += mod_len;

        let field_len, ok_fl = decode_u32_leb(data, cursor);
        guard ok_fl && cursor + field_len <= data.len else { return WasmError.UnexpectedEof; }
        let field_name = data[cursor..cursor + field_len];
        cursor += field_len;

        guard cursor < data.len else { return WasmError.UnexpectedEof; }
        let kind_byte = data[cursor];
        cursor += 1;

        var item = ImportItem {
            module_name: [],
            field_name: [],
            kind: ExternalKind.Function,
            type_idx: 0,
            limits: Limits { .. },
            global_type: GlobalType { .. },
        };
        let m_len = if mod_name.len > item.module_name.cap { item.module_name.cap } else { mod_name.len };
        item.module_name.append(mod_name[..m_len]);
        let f_len = if field_name.len > item.field_name.cap { item.field_name.cap } else { field_name.len };
        item.field_name.append(field_name[..f_len]);

        if kind_byte == 0x00 { // Function
            let type_idx, ok_ti = decode_u32_leb(data, cursor);
            guard ok_ti else { return WasmError.InvalidLeb128; }
            item.kind = ExternalKind.Function;
            item.type_idx = type_idx;
            guard mod.import_funcs.len < mod.import_funcs.cap else { return WasmError.TooManyImports; }
            mod.import_funcs.push(item);
            mod.import_func_count += 1;
        } else if kind_byte == 0x01 { // Table
            guard cursor < data.len else { return WasmError.UnexpectedEof; }
            let elem_vt, ok_vt = parse_val_type(data[cursor]);
            cursor += 1;
            guard ok_vt else { return WasmError.InvalidValType; }
            let limits, ok_lim = parse_limits(data, cursor);
            guard ok_lim else { return WasmError.InvalidCodeBody; }
            item.kind = ExternalKind.Table;
            item.limits = limits;
            guard mod.tables.len < mod.tables.cap else { return WasmError.TooManyTables; }
            mod.tables.push(TableType { elem_type: elem_vt, limits: limits });
        } else if kind_byte == 0x02 { // Memory
            let limits, ok_lim = parse_limits(data, cursor);
            guard ok_lim else { return WasmError.InvalidCodeBody; }
            item.kind = ExternalKind.Memory;
            item.limits = limits;
            guard mod.memories.len < mod.memories.cap else { return WasmError.TooManyMemories; }
            mod.memories.push(MemoryType { limits: limits });
        } else if kind_byte == 0x03 { // Global
            guard cursor + 1 < data.len else { return WasmError.UnexpectedEof; }
            let vt, ok_vt = parse_val_type(data[cursor]);
            cursor += 1;
            guard ok_vt else { return WasmError.InvalidValType; }
            let is_mut = data[cursor] == 0x01;
            cursor += 1;
            item.kind = ExternalKind.Global;
            item.global_type = GlobalType { val_type: vt, is_mut: is_mut };
            guard mod.globals.len < mod.globals.cap else { return WasmError.TooManyGlobals; }
            mod.globals.push(GlobalItem { global_type: item.global_type, init_val: Val { .. } });
        } else {
            return WasmError.InvalidCodeBody;
        }
    }
    return WasmError.Ok;
}

fn parse_func_section(mod: Module&, data: const u8[:]) -> WasmError {
    var cursor: i64 = 0;
    let count, ok_cnt = decode_u32_leb(data, cursor);
    guard ok_cnt else { return WasmError.InvalidLeb128; }

    for _ in count {
        let type_idx, ok_ti = decode_u32_leb(data, cursor);
        guard ok_ti else { return WasmError.InvalidLeb128; }
        guard type_idx < mod.types.len else { return WasmError.TypeValidationFailed; }

        var fn_body = FunctionBody {
            type_idx: type_idx,
            locals: [],
            total_locals: 0,
            code: "",
        };
        guard mod.funcs.len < mod.funcs.cap else { return WasmError.TooManyFunctions; }
        mod.funcs.push(fn_body);
    }
    return WasmError.Ok;
}

fn parse_table_section(mod: Module&, data: const u8[:]) -> WasmError {
    var cursor: i64 = 0;
    let count, ok_cnt = decode_u32_leb(data, cursor);
    guard ok_cnt else { return WasmError.InvalidLeb128; }

    for _ in count {
        guard cursor < data.len else { return WasmError.UnexpectedEof; }
        let elem_vt, ok_vt = parse_val_type(data[cursor]);
        cursor += 1;
        guard ok_vt else { return WasmError.InvalidValType; }
        let limits, ok_lim = parse_limits(data, cursor);
        guard ok_lim else { return WasmError.InvalidCodeBody; }
        guard mod.tables.len < mod.tables.cap else { return WasmError.TooManyTables; }
        mod.tables.push(TableType { elem_type: elem_vt, limits: limits });
    }
    return WasmError.Ok;
}

fn parse_memory_section(mod: Module&, data: const u8[:]) -> WasmError {
    var cursor: i64 = 0;
    let count, ok_cnt = decode_u32_leb(data, cursor);
    guard ok_cnt else { return WasmError.InvalidLeb128; }

    for _ in count {
        let limits, ok_lim = parse_limits(data, cursor);
        guard ok_lim else { return WasmError.InvalidCodeBody; }
        guard mod.memories.len < mod.memories.cap else { return WasmError.TooManyMemories; }
        mod.memories.push(MemoryType { limits: limits });
    }
    return WasmError.Ok;
}

fn evaluate_constant_expr(data: const u8[:], cursor: i64&) -> Val, bool {
    let saved_cursor = cursor;
    var ok = false;
    defer if !ok {
        cursor = saved_cursor;
    }

    guard cursor < data.len else { return Val { .. }, false; }
    let op = data[cursor];
    cursor += 1;
    var result = Val { .. };

    if op == 0x41 { // i32.const
        let v, ok_v = decode_i32_leb(data, cursor);
        guard ok_v else { return Val { .. }, false; }
        result = val_i32(v);
    } else if op == 0x42 { // i64.const
        let v, ok_v = decode_i64_leb(data, cursor);
        guard ok_v else { return Val { .. }, false; }
        result = val_i64(v);
    } else if op == 0x43 { // f32.const
        guard cursor + 4 <= data.len else { return Val { .. }, false; }
        let u = core::read_le_u32(data, cursor);
        cursor += 4;
        result = Val { kind: ValType.F32, bits: u };
    } else if op == 0x44 { // f64.const
        guard cursor + 8 <= data.len else { return Val { .. }, false; }
        let u = core::read_le_u64(data, cursor);
        cursor += 8;
        result = Val { kind: ValType.F64, bits: u };
    } else {
        return Val { .. }, false;
    }

    guard cursor < data.len && data[cursor] == 0x0B else { return Val { .. }, false; } // OP_END
    cursor += 1;
    ok = true;
    return result, true;
}

fn parse_global_section(mod: Module&, data: const u8[:]) -> WasmError {
    var cursor: i64 = 0;
    let count, ok_cnt = decode_u32_leb(data, cursor);
    guard ok_cnt else { return WasmError.InvalidLeb128; }

    for _ in count {
        guard cursor + 1 < data.len else { return WasmError.UnexpectedEof; }
        let vt, ok_vt = parse_val_type(data[cursor]);
        cursor += 1;
        guard ok_vt else { return WasmError.InvalidValType; }
        let is_mut = data[cursor] == 0x01;
        cursor += 1;

        let init_val, ok_expr = evaluate_constant_expr(data, cursor);
        guard ok_expr else { return WasmError.InvalidCodeBody; }

        guard mod.globals.len < mod.globals.cap else { return WasmError.TooManyGlobals; }
        mod.globals.push(GlobalItem {
            global_type: GlobalType { val_type: vt, is_mut: is_mut },
            init_val: init_val,
        });
    }
    return WasmError.Ok;
}

fn parse_export_section(mod: Module&, data: const u8[:]) -> WasmError {
    var cursor: i64 = 0;
    let count, ok_cnt = decode_u32_leb(data, cursor);
    guard ok_cnt else { return WasmError.InvalidLeb128; }

    for _ in count {
        let name_len, ok_nl = decode_u32_leb(data, cursor);
        guard ok_nl && cursor + name_len <= data.len else { return WasmError.UnexpectedEof; }
        let name = data[cursor..cursor + name_len];
        cursor += name_len;

        guard cursor < data.len else { return WasmError.UnexpectedEof; }
        let kind_byte = data[cursor];
        cursor += 1;

        let idx, ok_idx = decode_u32_leb(data, cursor);
        guard ok_idx else { return WasmError.InvalidLeb128; }

        let kind = match kind_byte {
            0x00 => ExternalKind.Function,
            0x01 => ExternalKind.Table,
            0x02 => ExternalKind.Memory,
            0x03 => ExternalKind.Global,
            _ => ExternalKind.Function,
        };

        var exp = ExportItem { name: [], kind: kind, index: idx };
        let copy_len = if name.len > exp.name.cap { exp.name.cap } else { name.len };
        exp.name.append(name[..copy_len]);

        guard mod.exports.len < mod.exports.cap else { return WasmError.TooManyExports; }
        mod.exports.push(exp);
    }
    return WasmError.Ok;
}

fn parse_start_section(mod: Module&, data: const u8[:]) -> WasmError {
    var cursor: i64 = 0;
    let idx, ok_idx = decode_u32_leb(data, cursor);
    guard ok_idx else { return WasmError.InvalidLeb128; }
    mod.start_func_idx = idx;
    return WasmError.Ok;
}

fn parse_element_section(mod: Module&, data: const u8[:]) -> WasmError {
    var cursor: i64 = 0;
    let count, ok_cnt = decode_u32_leb(data, cursor);
    guard ok_cnt else { return WasmError.InvalidLeb128; }

    for _ in count {
        let table_idx, ok_ti = decode_u32_leb(data, cursor);
        guard ok_ti else { return WasmError.InvalidLeb128; }

        let offset_val, ok_expr = evaluate_constant_expr(data, cursor);
        guard ok_expr else { return WasmError.InvalidCodeBody; }

        let num_elem, ok_ne = decode_u32_leb(data, cursor);
        guard ok_ne else { return WasmError.InvalidLeb128; }

        var seg = ElementSegment {
            table_idx: table_idx,
            offset: as_u32(offset_val),
            func_indices: [],
            is_passive: false,
        };

        for _ in num_elem {
            let f_idx, ok_fi = decode_u32_leb(data, cursor);
            guard ok_fi else { return WasmError.InvalidLeb128; }
            guard seg.func_indices.len < seg.func_indices.cap else { return WasmError.TooManyElementSegments; }
            seg.func_indices.push(f_idx);
        }

        guard mod.elem_segments.len < mod.elem_segments.cap else { return WasmError.TooManyElementSegments; }
        mod.elem_segments.push(seg);
    }
    return WasmError.Ok;
}

fn parse_code_section(mod: Module&, data: const u8[:]) -> WasmError {
    var cursor: i64 = 0;
    let count, ok_cnt = decode_u32_leb(data, cursor);
    guard ok_cnt else { return WasmError.InvalidLeb128; }
    guard count == mod.funcs.len else { return WasmError.SectionSizeMismatch; }

    for f_idx in count {
        let body_size, ok_bs = decode_u32_leb(data, cursor);
        guard ok_bs && cursor + body_size <= data.len else { return WasmError.UnexpectedEof; }
        let body_end = cursor + body_size;

        let local_vec_count, ok_lvc = decode_u32_leb(data, cursor);
        guard ok_lvc else { return WasmError.InvalidLeb128; }

        var total_l: u32 = 0;
        for _ in local_vec_count {
            let l_count, ok_lc = decode_u32_leb(data, cursor);
            guard ok_lc && cursor < data.len else { return WasmError.UnexpectedEof; }
            let vt, ok_vt = parse_val_type(data[cursor]);
            cursor += 1;
            guard ok_vt else { return WasmError.InvalidValType; }

            guard mod.funcs[f_idx as! i64].locals.len < mod.funcs[f_idx as! i64].locals.cap else {
                return WasmError.InvalidCodeBody;
            }
            mod.funcs[f_idx as! i64].locals.push(LocalDecl { count: l_count, val_type: vt });
            total_l += l_count;
        }

        mod.funcs[f_idx as! i64].total_locals = total_l;
        mod.funcs[f_idx as! i64].code = data[cursor..body_end];
        cursor = body_end;
    }
    return WasmError.Ok;
}

fn parse_data_section(mod: Module&, data: const u8[:]) -> WasmError {
    var cursor: i64 = 0;
    let count, ok_cnt = decode_u32_leb(data, cursor);
    guard ok_cnt else { return WasmError.InvalidLeb128; }

    for _ in count {
        let mem_idx, ok_mi = decode_u32_leb(data, cursor);
        guard ok_mi else { return WasmError.InvalidLeb128; }

        let offset_val, ok_expr = evaluate_constant_expr(data, cursor);
        guard ok_expr else { return WasmError.InvalidCodeBody; }

        let data_len, ok_dl = decode_u32_leb(data, cursor);
        guard ok_dl && cursor + data_len <= data.len else { return WasmError.UnexpectedEof; }
        let segment_bytes = data[cursor..cursor + data_len];
        cursor += data_len;

        guard mod.data_segments.len < mod.data_segments.cap else { return WasmError.TooManyDataSegments; }
        mod.data_segments.push(DataSegment {
            mem_idx: mem_idx,
            offset: as_u32(offset_val),
            bytes: segment_bytes,
            is_passive: false,
        });
    }
    return WasmError.Ok;
}

// Zero-allocation WebAssembly binary module parser.
// Validates binary header and ingests all standard sections.
fn parse_module(raw_bytes: const u8[:]) -> Module, WasmError {
    guard raw_bytes.len >= 8 else { return new_module(), WasmError.UnexpectedEof; }

    let magic = core::read_le_u32(raw_bytes, 0);
    guard magic == WASM_MAGIC else { return new_module(), WasmError.InvalidMagic; }

    let version = core::read_le_u32(raw_bytes, 4);
    guard version == WASM_VERSION else { return new_module(), WasmError.InvalidVersion; }

    var mod = new_module();
    var cursor: i64 = 8;

    while cursor < raw_bytes.len {
        let sec_start = cursor;
        var sec_ok = false;
        defer if !sec_ok {
            cursor = sec_start;
        }

        let sec_id = raw_bytes[cursor];
        cursor += 1;

        let sec_size, ok_sz = decode_u32_leb(raw_bytes, cursor);
        guard ok_sz else { return new_module(), WasmError.InvalidLeb128; }
        guard cursor + sec_size <= raw_bytes.len else { return new_module(), WasmError.UnexpectedEof; }

        let sec_data = raw_bytes[cursor..cursor + sec_size];
        cursor += sec_size;

        let err = match sec_id {
            0 => WasmError.Ok, // Custom section (ignored)
            1 => parse_type_section(mod, sec_data),
            2 => parse_import_section(mod, sec_data),
            3 => parse_func_section(mod, sec_data),
            4 => parse_table_section(mod, sec_data),
            5 => parse_memory_section(mod, sec_data),
            6 => parse_global_section(mod, sec_data),
            7 => parse_export_section(mod, sec_data),
            8 => parse_start_section(mod, sec_data),
            9 => parse_element_section(mod, sec_data),
            10 => parse_code_section(mod, sec_data),
            11 => parse_data_section(mod, sec_data),
            _ => WasmError.MalformedSectionId,
        };
        guard err == WasmError.Ok else { return new_module(), err; }
        sec_ok = true;
    }

    return mod, WasmError.Ok;
}
