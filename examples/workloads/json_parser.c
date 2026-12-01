// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 The Anser Contributors
//
// Workload A: RFC 8259 JSON validator and top-level field extractor.
// Compiled with: clang --target=wasm32 -O2 -nostdlib -Wl,--no-entry -Wl,--export-all

#include <stddef.h>
#include <stdint.h>

#define JSON_MAX_DEPTH 32
#define JSON_OK 1
#define JSON_ERR_INPUT (-1)
#define JSON_ERR_SYNTAX (-2)
#define JSON_ERR_STRING (-3)
#define JSON_ERR_NUMBER (-4)
#define JSON_ERR_DEPTH (-5)
#define JSON_ERR_TRAILING (-6)

typedef struct {
    const uint8_t *buf;
    int len;
    int pos;
    int depth;
} JsonParser;

static void skip_ws(JsonParser *p) {
    while (p->pos < p->len) {
        uint8_t c = p->buf[p->pos];
        if (c == ' ' || c == '\t' || c == '\r' || c == '\n') {
            p->pos++;
        } else {
            break;
        }
    }
}

static int hex_val(uint8_t c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return (c - 'a') + 10;
    if (c >= 'A' && c <= 'F') return (c - 'A') + 10;
    return -1;
}

static int parse_value(JsonParser *p);

static int parse_string(JsonParser *p) {
    if (p->pos >= p->len || p->buf[p->pos] != '"') return JSON_ERR_STRING;
    p->pos++;
    while (p->pos < p->len) {
        uint8_t c = p->buf[p->pos++];
        if (c == '"') return JSON_OK;
        if (c < 0x20) return JSON_ERR_STRING;
        if (c == '\\') {
            if (p->pos >= p->len) return JSON_ERR_STRING;
            uint8_t esc = p->buf[p->pos++];
            switch (esc) {
                case '"':
                case '\\':
                case '/':
                case 'b':
                case 'f':
                case 'n':
                case 'r':
                case 't':
                    break;
                case 'u': {
                    if (p->pos + 4 > p->len) return JSON_ERR_STRING;
                    for (int i = 0; i < 4; i++) {
                        if (hex_val(p->buf[p->pos + i]) < 0) return JSON_ERR_STRING;
                    }
                    p->pos += 4;
                    break;
                }
                default:
                    return JSON_ERR_STRING;
            }
        }
    }
    return JSON_ERR_STRING;
}

static int parse_number(JsonParser *p) {
    if (p->pos < p->len && p->buf[p->pos] == '-') p->pos++;
    if (p->pos >= p->len) return JSON_ERR_NUMBER;
    if (p->buf[p->pos] == '0') {
        p->pos++;
        if (p->pos < p->len && p->buf[p->pos] >= '0' && p->buf[p->pos] <= '9') {
            return JSON_ERR_NUMBER;
        }
    } else if (p->buf[p->pos] >= '1' && p->buf[p->pos] <= '9') {
        p->pos++;
        while (p->pos < p->len && p->buf[p->pos] >= '0' && p->buf[p->pos] <= '9') {
            p->pos++;
        }
    } else {
        return JSON_ERR_NUMBER;
    }

    if (p->pos < p->len && p->buf[p->pos] == '.') {
        p->pos++;
        if (p->pos >= p->len || p->buf[p->pos] < '0' || p->buf[p->pos] > '9') {
            return JSON_ERR_NUMBER;
        }
        while (p->pos < p->len && p->buf[p->pos] >= '0' && p->buf[p->pos] <= '9') {
            p->pos++;
        }
    }

    if (p->pos < p->len && (p->buf[p->pos] == 'e' || p->buf[p->pos] == 'E')) {
        p->pos++;
        if (p->pos < p->len && (p->buf[p->pos] == '+' || p->buf[p->pos] == '-')) {
            p->pos++;
        }
        if (p->pos >= p->len || p->buf[p->pos] < '0' || p->buf[p->pos] > '9') {
            return JSON_ERR_NUMBER;
        }
        while (p->pos < p->len && p->buf[p->pos] >= '0' && p->buf[p->pos] <= '9') {
            p->pos++;
        }
    }
    return JSON_OK;
}

static int match_lit(JsonParser *p, const char *lit, int lit_len) {
    if (p->pos + lit_len > p->len) return JSON_ERR_SYNTAX;
    for (int i = 0; i < lit_len; i++) {
        if (p->buf[p->pos + i] != (uint8_t)lit[i]) return JSON_ERR_SYNTAX;
    }
    p->pos += lit_len;
    return JSON_OK;
}

static int parse_array(JsonParser *p) {
    if (p->depth >= JSON_MAX_DEPTH) return JSON_ERR_DEPTH;
    p->depth++;
    p->pos++;
    skip_ws(p);
    if (p->pos < p->len && p->buf[p->pos] == ']') {
        p->pos++;
        p->depth--;
        return JSON_OK;
    }
    while (1) {
        skip_ws(p);
        int rc = parse_value(p);
        if (rc != JSON_OK) return rc;
        skip_ws(p);
        if (p->pos >= p->len) return JSON_ERR_SYNTAX;
        uint8_t c = p->buf[p->pos++];
        if (c == ']') {
            p->depth--;
            return JSON_OK;
        }
        if (c != ',') return JSON_ERR_SYNTAX;
    }
}

static int parse_object(JsonParser *p) {
    if (p->depth >= JSON_MAX_DEPTH) return JSON_ERR_DEPTH;
    p->depth++;
    p->pos++;
    skip_ws(p);
    if (p->pos < p->len && p->buf[p->pos] == '}') {
        p->pos++;
        p->depth--;
        return JSON_OK;
    }
    while (1) {
        skip_ws(p);
        int rc = parse_string(p);
        if (rc != JSON_OK) return rc;
        skip_ws(p);
        if (p->pos >= p->len || p->buf[p->pos] != ':') return JSON_ERR_SYNTAX;
        p->pos++;
        skip_ws(p);
        rc = parse_value(p);
        if (rc != JSON_OK) return rc;
        skip_ws(p);
        if (p->pos >= p->len) return JSON_ERR_SYNTAX;
        uint8_t c = p->buf[p->pos++];
        if (c == '}') {
            p->depth--;
            return JSON_OK;
        }
        if (c != ',') return JSON_ERR_SYNTAX;
    }
}

static int parse_value(JsonParser *p) {
    skip_ws(p);
    if (p->pos >= p->len) return JSON_ERR_SYNTAX;
    uint8_t c = p->buf[p->pos];
    switch (c) {
        case '{': return parse_object(p);
        case '[': return parse_array(p);
        case '"': return parse_string(p);
        case 't': return match_lit(p, "true", 4);
        case 'f': return match_lit(p, "false", 5);
        case 'n': return match_lit(p, "null", 4);
        case '-':
        case '0':
        case '1':
        case '2':
        case '3':
        case '4':
        case '5':
        case '6':
        case '7':
        case '8':
        case '9':
            return parse_number(p);
        default:
            return JSON_ERR_SYNTAX;
    }
}

// Validates RFC 8259 JSON text. Returns 1 on success, negative error code otherwise.
int json_validate(const uint8_t *ptr, int len) {
    if (!ptr || len <= 0) return JSON_ERR_INPUT;
    JsonParser p = { ptr, len, 0, 0 };
    int rc = parse_value(&p);
    if (rc != JSON_OK) return rc;
    skip_ws(&p);
    if (p.pos != p.len) return JSON_ERR_TRAILING;
    return JSON_OK;
}

// Counts top-level keys in a validated JSON object. Returns >= 0, or negative on error.
int json_count_keys(const uint8_t *ptr, int len) {
    if (!ptr || len <= 0) return JSON_ERR_INPUT;
    JsonParser p = { ptr, len, 0, 0 };
    skip_ws(&p);
    if (p.pos >= p.len || p.buf[p.pos] != '{') return JSON_ERR_SYNTAX;
    p.pos++;
    skip_ws(&p);
    if (p.pos < p.len && p.buf[p.pos] == '}') {
        p.pos++;
        skip_ws(&p);
        return (p.pos == p.len) ? 0 : JSON_ERR_TRAILING;
    }
    int count = 0;
    while (1) {
        skip_ws(&p);
        int rc = parse_string(&p);
        if (rc != JSON_OK) return rc;
        skip_ws(&p);
        if (p.pos >= p.len || p.buf[p.pos] != ':') return JSON_ERR_SYNTAX;
        p.pos++;
        skip_ws(&p);
        rc = parse_value(&p);
        if (rc != JSON_OK) return rc;
        count++;
        skip_ws(&p);
        if (p.pos >= p.len) return JSON_ERR_SYNTAX;
        uint8_t c = p.buf[p.pos++];
        if (c == '}') break;
        if (c != ',') return JSON_ERR_SYNTAX;
    }
    skip_ws(&p);
    return (p.pos == p.len) ? count : JSON_ERR_TRAILING;
}

static int unescape_string(const uint8_t *raw, int raw_len, uint8_t *out, int out_cap) {
    if (raw_len < 2 || raw[0] != '"' || raw[raw_len - 1] != '"') return -3;
    int w = 0;
    int i = 1;
    int end = raw_len - 1;
    while (i < end) {
        uint8_t c = raw[i++];
        if (c == '\\') {
            if (i >= end) return -3;
            uint8_t esc = raw[i++];
            switch (esc) {
                case '"': c = '"'; break;
                case '\\': c = '\\'; break;
                case '/': c = '/'; break;
                case 'b': c = '\b'; break;
                case 'f': c = '\f'; break;
                case 'n': c = '\n'; break;
                case 'r': c = '\r'; break;
                case 't': c = '\t'; break;
                case 'u': {
                    if (i + 4 > end) return -3;
                    int h0 = hex_val(raw[i]);
                    int h1 = hex_val(raw[i + 1]);
                    int h2 = hex_val(raw[i + 2]);
                    int h3 = hex_val(raw[i + 3]);
                    if ((h0 | h1 | h2 | h3) < 0) return -3;
                    uint32_t cp = (uint32_t)((h0 << 12) | (h1 << 8) | (h2 << 4) | h3);
                    i += 4;
                    if (cp < 0x80) {
                        c = (uint8_t)cp;
                    } else if (cp < 0x800) {
                        if (w + 2 > out_cap) return -2;
                        out[w++] = (uint8_t)(0xC0 | (cp >> 6));
                        out[w++] = (uint8_t)(0x80 | (cp & 0x3F));
                        continue;
                    } else {
                        if (w + 3 > out_cap) return -2;
                        out[w++] = (uint8_t)(0xE0 | (cp >> 12));
                        out[w++] = (uint8_t)(0x80 | ((cp >> 6) & 0x3F));
                        out[w++] = (uint8_t)(0x80 | (cp & 0x3F));
                        continue;
                    }
                    break;
                }
                default:
                    return -3;
            }
        }
        if (w >= out_cap) return -2;
        out[w++] = c;
    }
    return w;
}

// Extracts a top-level field value from a JSON object into `out`.
// String values are unescaped; numbers/booleans/nested values are copied raw.
// Returns written byte length (>= 0), -1 if not found, -2 if buffer too small, -3 if invalid JSON.
int json_extract_field(
    const uint8_t *json,
    int json_len,
    const uint8_t *key,
    int key_len,
    uint8_t *out,
    int out_cap
) {
    if (!json || json_len <= 0 || !key || key_len < 0 || !out || out_cap < 0) return -3;
    JsonParser p = { json, json_len, 0, 0 };
    skip_ws(&p);
    if (p.pos >= p.len || p.buf[p.pos] != '{') return -3;
    p.pos++;
    skip_ws(&p);
    if (p.pos < p.len && p.buf[p.pos] == '}') return -1;

    int found_start = -1;
    int found_len = 0;
    uint8_t key_tmp[128];

    while (1) {
        skip_ws(&p);
        int k_start = p.pos;
        if (parse_string(&p) != JSON_OK) return -3;
        int k_raw_len = p.pos - k_start;

        skip_ws(&p);
        if (p.pos >= p.len || p.buf[p.pos] != ':') return -3;
        p.pos++;
        skip_ws(&p);

        int v_start = p.pos;
        if (parse_value(&p) != JSON_OK) return -3;
        int v_len = p.pos - v_start;

        if (found_start < 0 && key_len <= (int)sizeof(key_tmp)) {
            int uk_len = unescape_string(json + k_start, k_raw_len, key_tmp, (int)sizeof(key_tmp));
            if (uk_len == key_len) {
                int eq = 1;
                for (int i = 0; i < key_len; i++) {
                    if (key_tmp[i] != key[i]) {
                        eq = 0;
                        break;
                    }
                }
                if (eq) {
                    found_start = v_start;
                    found_len = v_len;
                }
            }
        }

        skip_ws(&p);
        if (p.pos >= p.len) return -3;
        uint8_t c = p.buf[p.pos++];
        if (c == '}') break;
        if (c != ',') return -3;
    }

    skip_ws(&p);
    if (p.pos != p.len) return -3;
    if (found_start < 0) return -1;

    if (json[found_start] == '"') {
        return unescape_string(json + found_start, found_len, out, out_cap);
    }
    if (found_len > out_cap) return -2;
    for (int i = 0; i < found_len; i++) {
        out[i] = json[found_start + i];
    }
    return found_len;
}
