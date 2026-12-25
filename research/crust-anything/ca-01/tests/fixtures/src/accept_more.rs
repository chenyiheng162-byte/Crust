//! Second batch: 128-bit forms, compile-time folding inside the lowerer, rarer std calls.
use std::cmp::Ordering;

/// Same name as `accept_geo::Spot`, other fields: must never be taken for it.
pub struct Spot {
    pub y: u8,
    pub x: i32,
}
pub struct Point3(pub i16, pub i16, pub u8);

#[derive(Clone, Copy)]
pub enum Level {
    Low,
    Mid,
    High,
}

const fn square_sum(n: u32) -> u32 {
    let mut i = 0;
    let mut s = 0;
    while i < n {
        s += i * i;
        i += 1;
    }
    s
}
pub const TABLE_SIZE: u32 = square_sum(6);
pub const GRID: [[u16; 3]; 2] = [[1, 2, 3], [40, 50, 60]];

pub fn folded_ints() -> (i32, i32, i64, u8, bool, u32) {
    let a = -17i32;
    let b = 5i32;
    let c = 200u8;
    (a / b, a % b, (a as i64) << 3, c.wrapping_add(100) & 0x3c | 1 ^ 2, a < b, !7u32 >> 4)
}
pub fn folded_floats() -> (f64, f64, f64, bool, bool, i32, u8, f64) {
    let a = 0.1f64;
    let b = 0.2f64;
    let z = 0.0f64;
    (a + b, a * b - b, -a / b, a < b, a >= b, (b * 1e10) as i32, (-a) as u8, a / z)
}
pub fn folded_pow() -> (u32, i64, u128) {
    let a = 3u32;
    let b = -2i64;
    (a.pow(4), b.pow(5), 7u128.pow(20))
}
pub fn folded_overflow(a: u8) -> u8 {
    let x = 250u8;
    if a > 100 { x + a } else { x - a }
}
pub fn folded_branch(a: u8) -> u8 {
    let on = 3u8;
    match on {
        3 => a / 2,
        _ => a,
    }
}
pub fn consts(i: usize, j: usize) -> u16 {
    GRID[i][j] + TABLE_SIZE as u16
}
pub fn float_consts(a: f64) -> bool {
    a < f64::MAX && a > f64::MIN && a.abs() > f64::EPSILON && a != f64::INFINITY && a > f64::NEG_INFINITY && !(a == f64::NAN)
        && a * std::f64::consts::PI > f64::MIN_POSITIVE
}
pub fn int_consts(a: i64) -> bool {
    a == i64::MIN || a == i64::MAX || a as u32 == u32::BITS
}
pub fn shl_wide(a: u128, k: u32) -> u128 {
    let x = (a << 1) ^ (a << 64) ^ (a << 77) ^ (a >> 1) ^ (a >> 64) ^ (a >> 100);
    if k % 2 == 0 { x } else { !x }
}
pub fn shl_wide_signed(a: i128) -> i128 {
    (a << 3) ^ (a << 70)
}
pub fn bits_wide(a: u128, b: u128) -> u128 {
    (a & b) | (a ^ 0xFFFF_0000_FFFF)
}
pub fn casts_wide(a: i32, b: u64, c: i128) -> (i128, u128, i64, u8, i128) {
    (a as i128, b as u128, c as i64, c as u8, b as i128 - 1)
}
pub fn compare_wide(a: i128, b: i128, c: u128, d: u128) -> (bool, bool, bool, bool) {
    (a < b, a >= b, c > d, c == d)
}
pub fn pow_wide(a: i128, b: u128, k: u32) -> (i128, u128) {
    (a.pow(k % 40), b.pow(k % 9))
}
pub fn checked_wide(a: u128, b: u128) -> Option<u128> {
    match a.checked_mul(b) {
        Some(v) => v.checked_add(1),
        None => None,
    }
}
pub fn count_wide(a: u128) -> (u32, u32, u32) {
    (a.count_ones(), a.leading_zeros(), a.trailing_zeros())
}
pub fn folds_wide(a: i128, n: u128) -> (i128, u128) {
    ((a..=a + 6).sum::<i128>(), (1..n % 40).product::<u128>())
}
pub fn sum_empty(a: i16, b: i16) -> i16 {
    (a..b).sum::<i16>()
}
pub fn checked_more(a: i16, b: i16, k: u32) -> (Option<i16>, Option<i16>, Option<i16>) {
    (a.checked_neg(), a.checked_rem(b), a.checked_shl(k))
}
pub fn checked_unsigned(a: u16, b: u16) -> (Option<u16>, Option<u16>, Option<u16>) {
    (a.checked_neg(), a.checked_div(b), a.checked_rem(b))
}
pub fn wrapping_more(a: i8, b: i8) -> (i8, i8, i8) {
    (a.wrapping_abs(), a.wrapping_neg(), a.wrapping_div(b))
}
pub fn abs_and_sign(a: i32) -> (i32, bool, bool) {
    (a.abs(), a.is_positive(), a.is_negative())
}
pub fn trailing(a: u32) -> (u32, u32, u32) {
    (a.trailing_ones(), a.count_zeros(), a.isolate_lowest_one())
}
pub fn from_bytes(a: [u8; 4], b: [u8; 8]) -> (u32, i64) {
    (u32::from_be_bytes(a), i64::from_le_bytes(b))
}
pub fn char_case(a: char, b: u8) -> (char, char, u8, bool, bool) {
    (a.to_ascii_uppercase(), a.to_ascii_lowercase(), b.to_ascii_uppercase(), a.is_ascii_digit(), b.is_ascii_alphabetic())
}
pub fn float_class(a: f64) -> (bool, bool, bool) {
    (a.is_nan(), a.is_infinite(), a.is_finite())
}
pub fn float_eq(a: f64, b: f64) -> (bool, bool, bool) {
    (a == b, a != b, a >= b)
}
pub fn float_from(a: i32, b: u8) -> f64 {
    f64::from(a) / f64::from(b)
}
pub fn float_trunc(a: f64) -> f64 {
    a.trunc() - a.ceil()
}
pub fn option_more(a: Option<u16>, b: u16) -> (u16, Result<u16, u16>, Option<u16>) {
    let r: Result<u16, u16> = a.ok_or(b);
    (a.unwrap_or_default(), r, r.ok())
}
pub fn euclid_signs(a: i8, b: i8) -> (i8, i8) {
    (a.div_euclid(b), a.rem_euclid(b))
}
pub fn reinterpret(a: u32, b: i16) -> (i32, u16) {
    (a.cast_signed(), b.cast_unsigned())
}
pub fn folded_cmp() -> Ordering {
    let a = -4i8;
    let b = 3i8;
    a.cmp(&b)
}
pub fn const_none(a: u8) -> Option<u8> {
    let n: Option<u8> = None;
    if a > 9 { n } else { Some(a) }
}
pub fn less_by_ref(a: &u16, b: &u16) -> (bool, bool) {
    (PartialOrd::lt(a, b), PartialEq::ne(a, b))
}
pub fn float_by_ref(a: &f64, b: &f64) -> (bool, bool) {
    (PartialOrd::ge(a, b), PartialEq::eq(a, b))
}
pub fn compare_refs(a: &i64, b: &i64) -> (Ordering, Option<Ordering>) {
    (a.cmp(b), a.partial_cmp(b))
}
pub fn rev_exclusive(n: u8) -> u64 {
    let mut s = 0u64;
    for i in (0..n).rev() {
        s = s * 2 % 509 + i as u64;
    }
    s
}
pub fn rev_inclusive(a: i8) -> i32 {
    let mut s = 0i32;
    for i in (-128..=a).rev() {
        s = s * 2 % 509 + i as i32;
    }
    s
}
pub fn tuple_struct(p: Point3, k: i16) -> Point3 {
    let mut q = Point3(p.1, p.0, 3);
    q.0 += k;
    q
}
pub fn level(n: u8) -> (Level, i32) {
    let l = if n > 100 { Level::High } else if n > 50 { Level::Mid } else { Level::Low };
    (l, l as i32 * 7)
}
pub fn payload_update(a: Option<(u8, u8)>, k: u8) -> Option<(u8, u8)> {
    let mut t = a;
    if let Some((x, _)) = &mut t {
        *x ^= k;
    }
    t
}
pub fn repeated(k: usize, v: u32) -> u32 {
    let mut t = [v; 5];
    t[k % 5] = 1;
    let mut s = 0u32;
    for i in 0..5 {
        s = s.wrapping_mul(3).wrapping_add(t[i]);
    }
    s
}
pub fn grid_write(i: usize, j: usize, v: u8) -> [[u8; 2]; 3] {
    let mut g = [[1, 2], [3, 4], [5, 6]];
    g[i % 4][j % 2] = v;
    g[2][1] += 1;
    g
}
pub fn unicode(k: bool) -> char {
    if k { '\u{1F600}' } else { '\n' }
}
pub fn midpoint(a: u32, b: u32) -> u32 {
    a.midpoint(b)
}
pub fn never_called() -> u8 {
    let v = 0u8;
    v - 1
}
pub fn masks(a: u32, b: u128, c: i16) -> (u32, u32, u128, i16, i16) {
    (0xF0F0 & a, a | 0xFFFF_0000, b & 0xFF00_0000_0000_0000_0000_0000, c ^ -1, c & 0x7ff)
}
pub fn shr_signed_const(a: i32, b: i64) -> (i32, i64) {
    (a >> 3, b >> 63)
}
pub fn folded_cast(a: f64) -> f64 {
    let n = -7i32;
    let m = 3u8;
    a * n as f64 + m as f64
}
pub fn folded_wide() -> (u128, bool, i128, u128) {
    let a = 1u128 << 100;
    let b = -5i128;
    (a ^ 0xFF, b < 3, b * 7, a & (a - 1) | 6)
}
pub fn wide_to_wide(a: u128, b: i128) -> (i128, u128, u128) {
    (a as i128, b as u128, a ^ 1 << 90)
}
pub fn enum_number(n: u8) -> u64 {
    let l = level(n).0;
    l as u64 + 1
}
impl Level {
    pub fn in_unit(a: f64) -> bool {
        (0.25..=0.75).contains(&a)
    }
}
pub fn promoted_in_method(a: f64) -> bool {
    Level::in_unit(a)
}
