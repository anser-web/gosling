// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Universal Function Call Syntax (UFCS) method bridges for core types.
namespace core;

import std;
import core.math;
import core.time;
import core.bytes;
import core.io;

// ---- time & duration ufcs bridges ------------------------------------------

fn ::as_nanos(dur: core::Duration) -> i64 { return core::as_nanos(dur); }
fn ::as_micros(dur: core::Duration) -> i64 { return core::as_micros(dur); }
fn ::as_millis(dur: core::Duration) -> i64 { return core::as_millis(dur); }
fn ::as_secs(dur: core::Duration) -> i64 { return core::as_secs(dur); }
fn ::as_mins(dur: core::Duration) -> i64 { return core::as_mins(dur); }
fn ::as_hours(dur: core::Duration) -> i64 { return core::as_hours(dur); }
fn ::as_days(dur: core::Duration) -> i64 { return core::as_days(dur); }
fn ::as_secs_f64(dur: core::Duration) -> f64 { return core::as_secs_f64(dur); }
fn ::as_mins_f64(dur: core::Duration) -> f64 { return core::as_mins_f64(dur); }
fn ::as_hours_f64(dur: core::Duration) -> f64 { return core::as_hours_f64(dur); }

fn ::nanoseconds(dur: core::Duration) -> i64 { return core::nanoseconds(dur); }
fn ::microseconds(dur: core::Duration) -> i64 { return core::microseconds(dur); }
fn ::milliseconds(dur: core::Duration) -> i64 { return core::milliseconds(dur); }
fn ::seconds(dur: core::Duration) -> f64 { return core::seconds(dur); }
fn ::minutes(dur: core::Duration) -> f64 { return core::minutes(dur); }
fn ::hours(dur: core::Duration) -> f64 { return core::hours(dur); }

fn ::add(dur1: core::Duration, dur2: core::Duration) -> core::Duration { return core::add(dur1, dur2); }
fn ::sub(dur1: core::Duration, dur2: core::Duration) -> core::Duration { return core::sub(dur1, dur2); }
fn ::mul(dur: core::Duration, factor: i64) -> core::Duration { return core::mul(dur, factor); }
fn ::div(dur: core::Duration, factor: i64) -> core::Duration { return core::div(dur, factor); }
fn ::abs(dur: core::Duration) -> core::Duration { return core::abs(dur); }

// Duration predicates

fn ::is_zero(dur: core::Duration) -> bool { return core::is_zero(dur); }
fn ::is_negative(dur: core::Duration) -> bool { return core::is_negative(dur); }
fn ::is_positive(dur: core::Duration) -> bool { return core::is_positive(dur); }

fn ::truncate(dur: core::Duration, step_dur: core::Duration) -> core::Duration { return core::truncate(dur, step_dur); }
fn ::round(dur: core::Duration, step_dur: core::Duration) -> core::Duration { return core::round(dur, step_dur); }

// Time inspectors

fn ::year(time_val: core::Time) -> i64 { return core::year(time_val); }
fn ::month(time_val: core::Time) -> core::Month { return core::month(time_val); }
fn ::month_number(time_val: core::Time) -> i64 { return core::month_number(time_val); }
fn ::day(time_val: core::Time) -> i64 { return core::day(time_val); }
fn ::weekday(time_val: core::Time) -> core::Weekday { return core::weekday(time_val); }
fn ::clock(time_val: core::Time) -> i64, i64, i64 { return core::clock(time_val); }
fn ::hour(time_val: core::Time) -> i64 { return core::hour(time_val); }
fn ::minute(time_val: core::Time) -> i64 { return core::minute(time_val); }
fn ::second(time_val: core::Time) -> i64 { return core::second(time_val); }
fn ::nanosecond(time_val: core::Time) -> i64 { return core::nanosecond(time_val); }
fn ::unix(time_val: core::Time) -> i64 { return core::unix(time_val); }
fn ::unix_milli(time_val: core::Time) -> i64 { return core::unix_milli(time_val); }
fn ::unix_micro(time_val: core::Time) -> i64 { return core::unix_micro(time_val); }
fn ::unix_nano(time_val: core::Time) -> i64 { return core::unix_nano(time_val); }
fn ::is_zero(time_val: core::Time) -> bool { return core::is_zero(time_val); }

// Time arithmetic

fn ::add(time_val: core::Time, dur: core::Duration) -> core::Time { return core::add(time_val, dur); }
fn ::sub(time_val: core::Time, other_time: core::Time) -> core::Duration { return core::sub(time_val, other_time); }
fn ::sub(time_val: core::Time, dur: core::Duration) -> core::Time { return core::sub(time_val, dur); }
fn ::sub_duration(time_val: core::Time, dur: core::Duration) -> core::Time { return core::sub_duration(time_val, dur); }
fn ::since(time_val: core::Time) -> core::Duration { return core::since(time_val); }
fn ::until(time_val: core::Time) -> core::Duration { return core::until(time_val); }
fn ::equal(time_val: core::Time, other_time: core::Time) -> bool { return core::equal(time_val, other_time); }
fn ::before(time_val: core::Time, other_time: core::Time) -> bool { return core::before(time_val, other_time); }
fn ::after(time_val: core::Time, other_time: core::Time) -> bool { return core::after(time_val, other_time); }
fn ::compare(time_val: core::Time, other_time: core::Time) -> i64 { return core::compare(time_val, other_time); }
fn ::truncate(time_val: core::Time, dur: core::Duration) -> core::Time { return core::truncate(time_val, dur); }
fn ::round(time_val: core::Time, dur: core::Duration) -> core::Time { return core::round(time_val, dur); }

// Timezones

fn ::utc(time_val: core::Time) -> core::Time { return core::utc(time_val); }
fn ::in_offset(time_val: core::Time, tz_offset_seconds: i32) -> core::Time { return core::in_offset(time_val, tz_offset_seconds); }
fn ::in_tz(time_val: core::Time, hours_offset: i64, minutes_offset: i64 = 0) -> core::Time { return core::in_tz(time_val, hours_offset, minutes_offset); }
fn ::tz_offset(time_val: core::Time) -> i32 { return core::tz_offset(time_val); }

// Calendar Math & Navigation

fn ::add_months_clamped(time_val: core::Time, months_count: i64) -> core::Time { return core::add_months_clamped(time_val, months_count); }
fn ::add_years_clamped(time_val: core::Time, years_count: i64) -> core::Time { return core::add_years_clamped(time_val, years_count); }
fn ::days_in_month(time_val: core::Time) -> i64 { return core::days_in_month(time_val); }
fn ::days_in_month(year_val: i64, month_val: i64) -> i64 { return core::days_in_month(year_val, month_val); }
fn ::days_in_year(time_val: core::Time) -> i64 { return core::days_in_year(time_val); }
fn ::is_leap_year(time_val: core::Time) -> bool { return core::is_leap_year(time_val); }
fn ::is_leap_year(year_val: i64) -> bool { return core::is_leap_year(year_val); }

fn ::start_of_day(time_val: core::Time) -> core::Time { return core::start_of_day(time_val); }
fn ::end_of_day(time_val: core::Time) -> core::Time { return core::end_of_day(time_val); }
fn ::start_of_month(time_val: core::Time) -> core::Time { return core::start_of_month(time_val); }
fn ::end_of_month(time_val: core::Time) -> core::Time { return core::end_of_month(time_val); }
fn ::start_of_year(time_val: core::Time) -> core::Time { return core::start_of_year(time_val); }
fn ::end_of_year(time_val: core::Time) -> core::Time { return core::end_of_year(time_val); }

// Formatting

fn ::format_rfc3339<B>(out: B&, time_val: core::Time) { core::format_rfc3339(out, time_val); }
fn ::format_rfc3339_nano<B>(out: B&, time_val: core::Time) { core::format_rfc3339_nano(out, time_val); }
fn ::format_http<B>(out: B&, time_val: core::Time) { core::format_http(out, time_val); }

// Stopwatch

fn ::elapsed(watch: const core::Stopwatch&) -> core::Duration { return core::elapsed(watch); }
fn ::restart(watch: core::Stopwatch&) -> core::Duration { return core::restart(watch); }

// Deadline Primitives

fn ::is_expired(deadline_val: const core::Deadline&) -> bool { return core::is_expired(deadline_val); }
fn ::remaining(deadline_val: const core::Deadline&) -> core::Duration { return core::remaining(deadline_val); }

// ---- random ufcs bridges ---------------------------------------------------

fn ::next_u64(rng: core::WyRand&) -> u64 { return core::next_u64(rng); }
fn ::next_u32(rng: core::WyRand&) -> u32 { return core::next_u32(rng); }
fn ::next_u32(rng: core::Xoroshiro64StarStar&) -> u32 { return core::next_u32(rng); }

// ---- io stream ufcs bridges ------------------------------------------------

fn ::remaining(r: const core::SliceReader&) -> i64 { return core::remaining(r); }
fn ::is_eof(r: const core::SliceReader&) -> bool { return core::is_eof(r); }
fn ::read(r: core::SliceReader&, dst: u8[:]) -> i64, core::IoError { return core::read(r, dst); }
fn ::read_exact(r: core::SliceReader&, dst: u8[:]) -> core::IoError { return core::read_exact(r, dst); }
fn ::read_slice(r: core::SliceReader&, count: i64) -> const u8[:], core::IoError { return core::read_slice(r, count); }
fn ::read_u8(r: core::SliceReader&) -> u8, core::IoError { return core::read_u8(r); }
fn ::read_u16_be(r: core::SliceReader&) -> u16, core::IoError { return core::read_u16_be(r); }
fn ::read_u16_le(r: core::SliceReader&) -> u16, core::IoError { return core::read_u16_le(r); }
fn ::read_u24_be(r: core::SliceReader&) -> u32, core::IoError { return core::read_u24_be(r); }
fn ::read_u24_le(r: core::SliceReader&) -> u32, core::IoError { return core::read_u24_le(r); }
fn ::read_u32_be(r: core::SliceReader&) -> u32, core::IoError { return core::read_u32_be(r); }
fn ::read_u32_le(r: core::SliceReader&) -> u32, core::IoError { return core::read_u32_le(r); }
fn ::read_u64_be(r: core::SliceReader&) -> u64, core::IoError { return core::read_u64_be(r); }
fn ::read_u64_le(r: core::SliceReader&) -> u64, core::IoError { return core::read_u64_le(r); }
fn ::skip(r: core::SliceReader&, count: i64) -> core::IoError { return core::skip(r, count); }
fn ::peek(r: const core::SliceReader&) -> u8, bool { return core::peek(r); }

fn ::available(w: const core::SliceWriter&) -> i64 { return core::available(w); }
fn ::written(w: const core::SliceWriter&) -> i64 { return core::written(w); }
fn ::write(w: core::SliceWriter&, src: const u8[:]) -> i64, core::IoError { return core::write(w, src); }
fn ::write_exact(w: core::SliceWriter&, src: const u8[:]) -> core::IoError { return core::write_exact(w, src); }
fn ::write_u8(w: core::SliceWriter&, b: u8) -> core::IoError { return core::write_u8(w, b); }
fn ::write_u16_be(w: core::SliceWriter&, v: u16) -> core::IoError { return core::write_u16_be(w, v); }
fn ::write_u24_be(w: core::SliceWriter&, v: u32) -> core::IoError { return core::write_u24_be(w, v); }
fn ::write_u24_le(w: core::SliceWriter&, v: u32) -> core::IoError { return core::write_u24_le(w, v); }
fn ::write_u32_be(w: core::SliceWriter&, v: u32) -> core::IoError { return core::write_u32_be(w, v); }
fn ::write_u64_be(w: core::SliceWriter&, v: u64) -> core::IoError { return core::write_u64_be(w, v); }
fn ::as_written_slice(w: const core::SliceWriter&) -> const u8[:] { return core::as_written_slice(w); }

fn ::append_u16_be<B>(out: B&, v: u16) { core::append_u16_be(out, v); }
fn ::append_u24_be<B>(out: B&, v: u32) { core::append_u24_be(out, v); }
fn ::append_u32_be<B>(out: B&, v: u32) { core::append_u32_be(out, v); }
fn ::append_u64_be<B>(out: B&, v: u64) { core::append_u64_be(out, v); }

fn ::remaining(lr: const core::LimitReader&) -> i64 { return core::remaining(lr); }
fn ::is_eof(lr: const core::LimitReader&) -> bool { return core::is_eof(lr); }
fn ::is_exhausted(lr: const core::LimitReader&) -> bool { return core::is_exhausted(lr); }
fn ::read(lr: core::LimitReader&, dst: u8[:]) -> i64, core::IoError { return core::read(lr, dst); }
fn ::read_slice(lr: core::LimitReader&, count: i64) -> const u8[:], core::IoError { return core::read_slice(lr, count); }

fn ::len(rb: const core::RingBuffer&) -> i64 { return core::len(rb); }
fn ::cap(rb: const core::RingBuffer&) -> i64 { return core::cap(rb); }
fn ::available(rb: const core::RingBuffer&) -> i64 { return core::available(rb); }
fn ::is_empty(rb: const core::RingBuffer&) -> bool { return core::is_empty(rb); }
fn ::is_full(rb: const core::RingBuffer&) -> bool { return core::is_full(rb); }
fn ::write(rb: core::RingBuffer&, src: const u8[:]) -> i64, core::IoError { return core::write(rb, src); }
fn ::read(rb: core::RingBuffer&, dst: u8[:]) -> i64, core::IoError { return core::read(rb, dst); }
fn ::peek(rb: const core::RingBuffer&, dst: u8[:]) -> i64 { return core::peek(rb, dst); }
fn ::discard(rb: core::RingBuffer&, count: i64) -> i64 { return core::discard(rb, count); }
fn ::clear(rb: core::RingBuffer&) { core::clear(rb); }

// ---- bytes & stringview ufcs bridges ----------------------------------------

fn ::eq_ascii_fold(a: const u8[:], b: const u8[:]) -> bool { return core::eq_ascii_fold(a, b); }
fn ::starts_with_fold(s: const u8[:], prefix: const u8[:]) -> bool { return core::starts_with_fold(s, prefix); }
fn ::ends_with_fold(s: const u8[:], suffix: const u8[:]) -> bool { return core::ends_with_fold(s, suffix); }
fn ::contains_fold(haystack: const u8[:], needle: const u8[:]) -> bool { return core::contains_fold(haystack, needle); }
fn ::index_of_fold(haystack: const u8[:], needle: const u8[:]) -> i64 { return core::index_of_fold(haystack, needle); }

fn ::trim_lws(s: const u8[:]) -> const u8[:] { return core::trim_lws(s); }
fn ::trim_lws_start(s: const u8[:]) -> const u8[:] { return core::trim_lws_start(s); }
fn ::trim_lws_end(s: const u8[:]) -> const u8[:] { return core::trim_lws_end(s); }
fn ::trim_ascii_space(s: const u8[:]) -> const u8[:] { return core::trim_ascii_space(s); }
fn ::trim_ascii_space_start(s: const u8[:]) -> const u8[:] { return core::trim_ascii_space_start(s); }
fn ::trim_ascii_space_end(s: const u8[:]) -> const u8[:] { return core::trim_ascii_space_end(s); }
fn ::trim_byte(s: const u8[:], b: u8) -> const u8[:] { return core::trim_byte(s, b); }
fn ::trim_start_byte(s: const u8[:], b: u8) -> const u8[:] { return core::trim_start_byte(s, b); }
fn ::trim_end_byte(s: const u8[:], b: u8) -> const u8[:] { return core::trim_end_byte(s, b); }
fn ::trim_bytes(s: const u8[:], set: const u8[:]) -> const u8[:] { return core::trim_bytes(s, set); }
fn ::trim_start_bytes(s: const u8[:], set: const u8[:]) -> const u8[:] { return core::trim_start_bytes(s, set); }
fn ::trim_end_bytes(s: const u8[:], set: const u8[:]) -> const u8[:] { return core::trim_end_bytes(s, set); }

fn ::contains_byte(s: const u8[:], b: u8) -> bool { return core::contains_byte(s, b); }
fn ::index_of_byte(s: const u8[:], b: u8) -> i64 { return core::index_of_byte(s, b); }
fn ::last_index_of_byte(s: const u8[:], b: u8) -> i64 { return core::last_index_of_byte(s, b); }
fn ::index_of_slice(haystack: const u8[:], needle: const u8[:]) -> i64 { return core::index_of_slice(haystack, needle); }
fn ::count_byte(s: const u8[:], b: u8) -> i64 { return core::count_byte(s, b); }

fn ::split_once_byte(s: const u8[:], delim: u8) -> const u8[:], const u8[:], bool { return core::split_once_byte(s, delim); }
fn ::rsplit_once_byte(s: const u8[:], delim: u8) -> const u8[:], const u8[:], bool { return core::rsplit_once_byte(s, delim); }
fn ::split_once(s: const u8[:], delim: const u8[:]) -> const u8[:], const u8[:], bool { return core::split_once(s, delim); }
fn ::split_once_fold(s: const u8[:], delim: const u8[:]) -> const u8[:], const u8[:], bool { return core::split_once_fold(s, delim); }
fn ::make_byte_tokenizer(src: const u8[:], delim: u8) -> core::ByteTokenizer { return core::make_byte_tokenizer(src, delim); }
fn ::token_next(tok: core::ByteTokenizer&) -> const u8[:], bool { return core::token_next(tok); }

fn ::parse_u64_dec(s: const u8[:]) -> u64, bool { return core::parse_u64_dec(s); }
fn ::parse_i64_dec(s: const u8[:]) -> i64, bool { return core::parse_i64_dec(s); }
fn ::parse_u32_dec(s: const u8[:]) -> u32, bool { return core::parse_u32_dec(s); }
fn ::parse_i32_dec(s: const u8[:]) -> i32, bool { return core::parse_i32_dec(s); }
fn ::parse_u64_hex(s: const u8[:]) -> u64, bool { return core::parse_u64_hex(s); }
fn ::parse_u32_hex(s: const u8[:]) -> u32, bool { return core::parse_u32_hex(s); }
fn ::parse_u8_hex(s: const u8[:]) -> u8, bool { return core::parse_u8_hex(s); }

fn ::to_lower_ascii<B>(src: const u8[:], out: B&) { core::to_lower_ascii(src, out); }
fn ::to_upper_ascii<B>(src: const u8[:], out: B&) { core::to_upper_ascii(src, out); }
fn ::format_u64_dec<B>(val: u64, out: B&) { core::format_u64_dec(val, out); }
fn ::format_i64_dec<B>(val: i64, out: B&) { core::format_i64_dec(val, out); }
fn ::format_u64_hex<B>(val: u64, out: B&, uppercase: bool = false) { core::format_u64_hex(val, out, uppercase); }
fn ::format_u32_hex<B>(val: u32, out: B&, uppercase: bool = false) { core::format_u32_hex(val, out, uppercase); }
fn ::format_u8_hex<B>(val: u8, out: B&, uppercase: bool = false) { core::format_u8_hex(val, out, uppercase); }

// ---- utf-8 validation bridge -----------------------------------------------

fn ::is_valid_utf8(data: const u8[:]) -> bool { return core::validate_utf8(data); }
fn ::validate_utf8(data: const u8[:]) -> bool { return core::validate_utf8(data); }

// ---- fast primitives -------------------------------------------------------

fn ::fast_u64toa(val: u64, dst: u8[:]) -> i64 { return core::fast_u64toa(val, dst); }
fn ::fast_u32toa_hex(val: u32, dst: u8[:]) -> i64 { return core::fast_u32toa_hex(val, dst); }
fn ::swar_find_ctl(s: const u8[:]) -> i64 { return core::swar_find_ctl(s); }

// ---- safe fixed-capacity buffer operations ---------------------------------

fn ::try_push<A, T>(arr: A&, item: T) -> bool {
    guard arr.len < arr.cap else { return false; }
    arr.push(item);
    return true;
}

fn ::try_append<A, S>(arr: A&, slice: S) -> bool {
    guard arr.len + slice.len <= arr.cap else { return false; }
    arr.append(slice);
    return true;
}
