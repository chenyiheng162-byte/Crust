//! One function per lowering rule. Each is compared with rustc's own code.
use std::cmp::Ordering;
use std::num::Wrapping;

pub const LIMIT: u32 = 3 * 7 + 1;
pub const TABLE: [u8; 5] = [9, 7, 5, 3, 1];
pub static STEP: usize = 3;

#[derive(Clone, Copy)]
pub struct Pair {
    a: i32,
    b: u8,
}

pub enum Dir {
    Up,
    Down,
    Left,
}

pub enum Fail {
    Zero,
    Big(u32),
    Both { x: u8, y: i16 },
}

pub fn mutation(a: u32, b: u32) -> u32 {
    let mut x = a;
    x += b;
    let y = x;
    x *= 3;
    x -= y;
    x
}
pub fn narrow_u8(a: u8, b: u8) -> u8 {
    a * b + 1
}
pub fn narrow_u16(a: u16, b: u16) -> u16 {
    (a + b) * 2
}
pub fn signed(a: i32, b: i32) -> i32 {
    (a - b) * 3 + a / b - a % b
}
pub fn signed8(a: i8, b: i8) -> i8 {
    if a < b { -a } else { a * b }
}
pub fn signed64(a: i64, b: i64) -> i64 {
    a / b * b + a % b
}
pub fn wide(a: u128, b: u64) -> u128 {
    a * b as u128 + (a >> 7) - (a % (b as u128))
}
pub fn wide_signed(a: i128, b: i128) -> i128 {
    if a < b { a / b } else { a - b }
}
pub fn while_loop(mut n: u64) -> u32 {
    let mut steps = 0;
    while n > 1 {
        n = if n % 2 == 0 { n / 2 } else { 3 * n + 1 };
        steps += 1;
    }
    steps
}
pub fn loop_break(n: u16) -> u16 {
    let mut i = 0;
    let r = loop {
        i += 3;
        if i > n {
            break i - n;
        }
        if i % 7 == 6 {
            continue;
        }
        i += 1;
    };
    r * 2
}
pub fn early_return(n: u32) -> u32 {
    for i in 2..n {
        if n % i == 0 {
            return i;
        }
    }
    0
}
pub fn nested_loops(n: u8, m: u8) -> u64 {
    let mut s = 0u64;
    'outer: for i in 0..n % 9 {
        for j in (0..=m % 9).rev() {
            if i == j && i % 3 == 2 {
                continue 'outer;
            }
            if s > 200 {
                break 'outer;
            }
            s += (i * j) as u64 + 1;
        }
    }
    s
}
pub fn inclusive(a: u8) -> u64 {
    let mut s = 0u64;
    for i in a..=255 {
        s = s * 3 % 1000 + i as u64;
    }
    s
}
pub fn inclusive_signed(a: i8, b: i8) -> i32 {
    let mut s = 0i32;
    for i in a..=b {
        s = s * 2 % 1001 + i as i32;
    }
    s
}
pub fn step(n: usize, k: usize) -> usize {
    let mut s = 0;
    for i in (1..n % 50).step_by(k % 6) {
        s = s * 5 % 997 + i;
    }
    for i in (0..=n % 50).step_by(STEP) {
        s = s * 5 % 997 + i;
    }
    s
}
pub fn short_circuit(a: u32, b: u32) -> bool {
    (b != 0 && a / b > 2) || (a > 5 && 10 / (a - 5) == 1)
}
pub fn casts(a: i32, b: u8) -> u64 {
    ((a as u8) as u64) ^ ((a as i64 as u64) >> 3) ^ ((b as i8 as i32 as u32) as u64) ^ (a as i16 as u16 as u64)
}
pub fn bit_ops(a: u32, b: u32) -> u32 {
    ((a & b) | (a ^ !b)) & 0xFFFF_00FF
}
pub fn shifts(a: u32, k: u32) -> u32 {
    (a << k) ^ (a >> (k / 2))
}
pub fn shift_signed(a: i32, k: u32) -> i32 {
    (a >> k) + (a << 3)
}
pub fn wrapping(a: u32, b: i16, c: u64) -> u64 {
    (a.wrapping_mul(a).wrapping_add(7) as u64).wrapping_sub(c) ^ (b.wrapping_mul(b).wrapping_neg() as u64) ^ c.wrapping_mul(c)
}
pub fn wrapping_shift(a: u32, k: u32) -> u32 {
    a.wrapping_shl(k) ^ a.rotate_left(k) ^ a.rotate_right(5)
}
pub fn checked(a: i32, b: i32) -> Option<i32> {
    match a.checked_mul(b) {
        Some(v) if v > 10 => v.checked_sub(b),
        Some(_) => a.checked_div(b),
        None => None,
    }
}
pub fn saturating(a: i8, b: i8, c: u8) -> (i8, i8, i8, u8) {
    (a.saturating_add(b), a.saturating_sub(b), a.saturating_mul(b), c.saturating_sub(100).saturating_mul(3))
}
pub fn overflowing(a: u8, b: u8) -> (u8, bool) {
    let (x, o) = a.overflowing_add(b);
    (x, !o)
}
pub fn powers(a: i32, k: u32) -> i64 {
    (a.pow(k % 12) as i64) - 2i64.pow(k % 70)
}
pub fn std_ints(a: i32, b: u32) -> u32 {
    a.unsigned_abs() ^ a.rem_euclid(17) as u32 ^ b.count_ones() ^ b.leading_zeros() ^ b.trailing_zeros() ^ b.abs_diff(77) ^ a.signum() as u32
}
pub fn euclid(a: i64, b: i64) -> i64 {
    a.div_euclid(b) ^ a.rem_euclid(b)
}
pub fn logs(a: u64) -> u32 {
    a.ilog2() + a.is_power_of_two() as u32
}
pub fn multiple(a: usize, b: usize) -> bool {
    a.is_multiple_of(b)
}
pub fn asserts(a: u32) -> u32 {
    assert!(a < 1000, "too big: {a}");
    if a == 13 {
        panic!("unlucky");
    }
    assert_ne!(a, 14);
    if a > 900 { unreachable!() } else { LIMIT - a }
}
pub fn helper(a: u32, b: &mut u32) -> bool {
    *b += a;
    *b > 20
}
pub fn local_calls(a: u32) -> (u32, u32) {
    let mut t = 5;
    let mut n = 0;
    while !helper(a % 7, &mut t) {
        n += 1;
        assert!(n < 30);
    }
    (t, n)
}
pub fn recursion(n: u32) -> u64 {
    if n < 2 { n as u64 } else { recursion(n - 1) + recursion(n - 2) }
}
pub fn mut_param(p: &mut Pair, k: u8) {
    if k % 2 == 0 {
        p.a -= 1;
    } else {
        p.b += k;
    }
    std::mem::swap(&mut p.a, &mut 7);
}
pub fn swap_two(a: &mut u32, b: &mut u32) -> u32 {
    std::mem::swap(a, b);
    let old = std::mem::replace(a, 9);
    old ^ *b
}
pub fn structs(p: &Pair, q: Pair) -> Pair {
    Pair { b: p.b.max(q.b), a: p.a.min(q.a) }
}
pub fn dirs(d: Dir, n: u8) -> Dir {
    match (d, n % 3) {
        (Dir::Up, 0) => Dir::Down,
        (Dir::Down, _) => Dir::Left,
        (x, _) => x,
    }
}
pub fn data_enum(n: u32, y: i16) -> Result<u32, Fail> {
    if n == 0 {
        return Err(Fail::Zero);
    }
    if y < 0 {
        return Err(Fail::Both { x: n as u8, y });
    }
    if n > 100 { Err(Fail::Big(n)) } else { Ok(n + 1) }
}
pub fn options(a: Option<u8>, b: Option<u8>) -> u8 {
    let x = a.unwrap_or(3);
    if b.is_none() { x } else { x + b.unwrap() }
}
pub fn order(a: i16, b: i16) -> Ordering {
    match a.cmp(&b) {
        Ordering::Less => Ordering::Greater,
        x => x,
    }
}
pub fn chars(c: char, n: u8) -> char {
    if c.is_ascii_lowercase() { (((c as u8 - b'a' + n % 26) % 26) + b'a') as char } else { c }
}
pub fn array_read(i: usize) -> u8 {
    TABLE[i]
}
pub fn array_write(i: usize, v: u16) -> [u16; 4] {
    let mut t = [1, 2, 3, 4];
    t[i % 4] = v;
    for k in 1..4 {
        t[k] ^= t[k - 1];
    }
    t
}
pub fn wrapping_type(a: u32, b: u32) -> u32 {
    let mut s = Wrapping(a);
    s += Wrapping(b);
    s = (s << 4) ^ (s >> 5) ^ (s - Wrapping(9));
    s.0
}
pub fn folds(n: u8, m: i32) -> (u64, i32) {
    ((1..=n as u64 % 24).product::<u64>(), (m..m + 5).sum::<i32>())
}
pub fn closures(n: u64, k: i32) -> (u64, Option<i32>) {
    let half = |v: u64| v / 2 + 1;
    let s = (1..=half(n % 60)).filter(|d| (n % 60) % *d == 0).sum::<u64>();
    (s, (0..30).find(|&x| x * k % 31 == 1))
}
pub fn convert(a: usize) -> u32 {
    let n: u32 = a.try_into().unwrap();
    n + u32::from(a > 3)
}
pub fn bytes(a: u32) -> [u8; 4] {
    a.swap_bytes_like()
}
trait Swap {
    fn swap_bytes_like(self) -> [u8; 4];
}
impl Swap for u32 {
    fn swap_bytes_like(self) -> [u8; 4] {
        let mut b = self.to_be_bytes();
        b[1] = b[1].wrapping_add(1);
        b
    }
}
pub fn text(k: u8) -> &'static str {
    match k % 3 {
        0 => "zero",
        1 => "a \"b\"\n",
        _ => "",
    }
}
pub fn floats(a: f64, b: f64) -> f64 {
    if a < b { (a + b) * 0.1 - a / b } else { -(a - b).sqrt() }
}
pub fn float_loop(x: f64, n: u8) -> f64 {
    let mut s = x;
    for i in 0..n % 8 {
        s = s * 0.5 + (i as f64).floor();
    }
    s.round() + s.ceil().abs()
}
pub fn float_casts(a: f64, b: i32) -> (i32, u8, u64, f64) {
    (a as i32, a as u8, a as u64, b as f64 * 1.5)
}
pub fn float_order(a: f64, b: f64) -> Option<Ordering> {
    a.partial_cmp(&b)
}
pub fn float_range(a: f64) -> bool {
    (-1.0..=1.0).contains(&a)
}
