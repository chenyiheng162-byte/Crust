//! Third batch, written by a reviewer against the finished translator: edges of ranges, shifts,
//! casts and signed division, evaluation order, shadowing, labelled loops, mutual recursion.
use std::cmp::Ordering;
use std::num::Wrapping;
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Kind {
    A,
    B(u8),
    C { x: i16, y: bool },
}

pub fn stateful_call(a: u32) -> (u32, u32, u32) {
    let mut c = a % 9;
    let mut f = move |k: u32| {
        c += k;
        c
    };
    let x = f(1);
    let y = f(2);
    (x, y, c)
}
pub fn shift_neg(a: u32, k: i32) -> u32 {
    a << k
}
pub fn shift_i8(a: i8, k: i8) -> i8 {
    a >> k
}
pub fn shift_u64_by_u8(a: u64, k: u8) -> u64 {
    (a >> k) ^ (a << (k ^ 1))
}
pub fn shift_i16(a: i16, k: u16) -> i16 {
    (a << k) | (a >> k)
}
pub fn shift_amt_wide(a: u32, k: u128) -> u32 {
    a << k
}
pub fn shift_amt_i128(a: i64, k: i128) -> i64 {
    a >> k
}
pub fn shift_usize(a: usize, k: usize) -> usize {
    a.wrapping_shr(k as u32) ^ (a << (k & 63))
}
pub fn shl_assign(mut a: u8, k: u8) -> u8 {
    a <<= k;
    a >>= k / 2;
    a
}
pub fn trunc_all(a: i64) -> (i8, u8, i16, u16, i32, u32, u64, usize) {
    (
        a as i8, a as u8, a as i16, a as u16, a as i32, a as u32, a as u64, a as usize,
    )
}
pub fn chain_cast(a: i8, b: u16) -> (u64, i64, i32, u128, i128, u32) {
    (
        a as u8 as u64,
        a as u32 as i64,
        b as i8 as i32,
        a as u128,
        a as i128,
        (b as i16 as i64 as u32),
    )
}
pub fn trunc_wide(a: i128, b: u128) -> (i8, u16, i64, i32, u8, i128) {
    (a as i8, a as u16, b as i64, b as i32, b as u8, b as i128)
}
pub fn char_casts(c: char, b: u8, x: u32) -> (u8, u16, i8, char, u64) {
    (
        c as u8,
        c as u16,
        c as i8,
        b as char,
        c as u64 + (x as u8 as char) as u64,
    )
}
pub fn div_neg(a: i8, b: i8) -> (i8, i8) {
    (a / b, a % b)
}
pub fn rem_min(a: i64, b: i64) -> i64 {
    a % b
}
pub fn div_wide(a: i128, b: i128) -> (i128, i128) {
    (a / b, a % b)
}
pub fn udiv_wide(a: u128, b: u128) -> (u128, u128) {
    (a / b, a % b)
}
pub fn div_assign(mut a: i16, b: i16) -> i16 {
    a /= b;
    a %= 7;
    a -= b;
    a
}
pub fn const_div(a: i32) -> (i32, i32, i32, i32) {
    (a / -3, a % -3, -17 / (a | 1), a / i32::MIN)
}
pub fn shorts(a: u8, b: u8) -> bool {
    a > 10 && 200 + a > b || b < 3 && a - b > 1
}
pub fn short_effect(a: u8) -> (bool, u8) {
    let mut n = 0u8;
    let mut f = |x: bool| x;
    let r = (a > 5 && {
        n += 1;
        f(a % 2 == 0)
    }) || {
        n += 10;
        a == 3
    };
    (r, n)
}
pub fn shadow(a: i32) -> i32 {
    let x = a;
    let x = {
        let x = x + 1;
        x * 2
    };
    {
        let x = x - 5;
        if x > 100 {
            return x;
        }
    }
    let a = x ^ a;
    a - x
}
pub fn shadow_loop(n: u8) -> u32 {
    let mut i = 7u32;
    for i in 0..n % 9 {
        let i = i as u32 * 2;
        if i == 6 {
            continue;
        }
        let _i = i;
    }
    i += 1;
    i
}
pub fn nest3(a: u8, b: u8) -> u32 {
    let mut s = 0u32;
    'a: for i in 0..=a % 6 {
        let mut j = b % 7;
        'b: while j > 0 {
            j -= 1;
            for k in (i..j).rev() {
                if k == 3 {
                    continue 'a;
                }
                if s % 11 == 10 {
                    break 'b;
                }
                s += (i as u32) * 5 + j as u32 + k as u32;
            }
            s += 1;
        }
        s ^= 1;
    }
    s
}
pub fn max_range(a: u64) -> (u64, u32) {
    let mut s = 0u64;
    let mut c = 0;
    for i in (u64::MAX - a % 5)..=u64::MAX {
        s ^= i;
        c += 1;
    }
    (s, c)
}
pub fn max_range_ex(a: u64) -> u64 {
    let mut s = 0u64;
    for i in (u64::MAX - a % 5)..u64::MAX {
        s ^= i;
    }
    s
}
pub fn min_range_rev(a: i64) -> i64 {
    let mut s = 0i64;
    for i in (i64::MIN..=i64::MIN + (a & 7)).rev() {
        s = s.wrapping_mul(31) ^ i;
    }
    s
}
pub fn wide_range(a: u128) -> u128 {
    let mut s = 0u128;
    for i in a..=a.saturating_add(4) {
        s = s.rotate_left(9) ^ i;
    }
    s
}
pub fn wide_range_rev(a: i128) -> i128 {
    let mut s = 0i128;
    for i in (a..a.saturating_add(4)).rev() {
        s = s.wrapping_mul(31) ^ i;
    }
    s
}
pub fn empty_ranges(a: i8, b: i8) -> u32 {
    let mut n = 0;
    for _ in a..b {
        n += 1;
    }
    for _ in (a..=b).rev() {
        n += 1000;
    }
    n
}
pub fn step_max(a: usize, k: usize) -> usize {
    let mut c = 0usize;
    for i in ((usize::MAX - a % 9)..=usize::MAX).step_by(k % 5) {
        c = c * 7 % 1009 + i % 13;
    }
    c
}
pub fn step_max_ex(a: usize, k: usize) -> usize {
    let mut c = 0usize;
    for i in ((usize::MAX - a % 9)..usize::MAX).step_by(k) {
        c = c * 7 % 1009 + i % 13;
    }
    c
}
pub fn under(a: usize, b: usize) -> usize {
    let n = a - b;
    n - 1
}
pub fn under_loop(n: usize) -> usize {
    let mut i = n % 20 - 1;
    let mut s = 0;
    while i >= 1 {
        s += i;
        i -= 2;
    }
    s
}
pub fn is_even(n: u32) -> bool {
    if n == 0 {
        true
    } else {
        is_odd(n - 1)
    }
}
pub fn is_odd(n: u32) -> bool {
    if n == 0 {
        false
    } else {
        is_even(n - 1)
    }
}
pub fn mutual(n: u32, acc: &mut u32) -> u32 {
    if n % 60 == 0 {
        *acc
    } else {
        *acc += n;
        mutual2(n % 60 - 1, acc)
    }
}
pub fn mutual2(n: u32, acc: &mut u32) -> u32 {
    *acc ^= 5;
    if n > 3 {
        mutual(n - 2, acc) + 1
    } else {
        *acc * 2
    }
}
pub fn bump(x: &mut u32) -> u32 {
    *x += 1;
    *x
}
pub fn order_eval(a: u32) -> u32 {
    let mut x = a;
    let r = bump(&mut x) * 100 + bump(&mut x) * 10 + x;
    r - x
}
pub fn order_args(a: u32) -> (u32, u32, u32) {
    let mut x = a;
    (
        x,
        {
            x += 1;
            x
        },
        bump(&mut x),
    )
}
pub fn order_assign(i: usize) -> [usize; 4] {
    let mut t = [0, 1, 2, 3];
    let mut k = i % 4;
    t[k] = {
        k = (k + 1) % 4;
        k + 10
    };
    t[k] += t[(k + 1) % 4];
    t
}
pub fn order_compound(a: u8) -> u8 {
    let mut x = a;
    x += {
        x = 3;
        4
    };
    x
}
pub fn early(a: i32, b: i32) -> i32 {
    let mut r = 0;
    for i in 0..10 {
        for j in 0..10 {
            if i * a + j == b {
                return i * 10 + j;
            }
            if i > a {
                break;
            }
            r += 1;
        }
    }
    -r
}
pub fn loop_val(a: u16) -> (u16, bool) {
    let mut k = a;
    let v = loop {
        if k < 10 {
            break (k, true);
        }
        if k % 10 == 7 {
            break (k, false);
        }
        k = k / 2 + 1;
        if k == 11 {
            k = 2;
        }
    };
    v
}
pub fn whilelet(a: Option<u8>) -> u8 {
    let mut o = a;
    let mut n = 0;
    while let Some(v) = o {
        n += 1;
        o = if v > 9 { Some(v / 3) } else { None };
    }
    n
}
pub fn kinds(k: Kind, d: u8) -> Kind {
    match k {
        Kind::A if d > 3 => Kind::B(d),
        Kind::A => k,
        Kind::B(v @ 5..=9) => Kind::C {
            x: v as i16 - 7,
            y: v % 2 == 0,
        },
        Kind::B(v) => Kind::B(v + d),
        Kind::C { x, y: true } => Kind::C { x: -x, y: false },
        Kind::C { x, .. } if x < 0 => Kind::A,
        c => c,
    }
}
pub fn alias2(a: u32) -> (u32, u32) {
    let mut x = (a, 1u32);
    {
        let r = &mut x;
        let q = &mut r.1;
        *q += 2;
        r.0 ^= r.1;
    }
    x
}
pub fn arr2(i: usize, j: usize, v: i8) -> [[i8; 3]; 2] {
    let mut g = [[1i8, -2, 3], [-4, 5, -6]];
    let (i, j) = (i % 3, j % 3);
    let r = g[i];
    g[i][j] = r[2 - j] - v;
    g[1 - i] = r;
    g
}
pub fn arr_opt(i: usize) -> Option<i16> {
    let t = [Some(3i16), None, Some(-7)];
    let x = t[i];
    match x {
        Some(v) if v < 0 => Some(v - 1),
        o => o,
    }
}
pub fn arr_copy(a: [u8; 4], i: usize) -> ([u8; 4], u8) {
    let mut b = a;
    b[i] = 9;
    let c = b;
    b[3 - i] ^= 1;
    (c, b[0] ^ a[i])
}
pub fn sat(a: i64, b: i64, c: u64, d: u64) -> (i64, i64, i64, u64, u64) {
    (
        a.saturating_add(b),
        a.saturating_sub(b),
        a.saturating_mul(b),
        c.saturating_mul(d),
        c.saturating_sub(d),
    )
}
pub fn sat_wide(a: i128, b: i128) -> (i128, i128, i128) {
    (
        a.saturating_add(b),
        a.saturating_sub(b),
        a.saturating_mul(b),
    )
}
pub fn over(a: i32, b: i32) -> ((i32, bool), (i32, bool), (i32, bool)) {
    (
        a.overflowing_add(b),
        a.overflowing_sub(b),
        a.overflowing_mul(b),
    )
}
pub fn chk(a: i8, b: i8) -> (Option<i8>, Option<i8>, Option<i8>, Option<i8>, Option<i8>) {
    (
        a.checked_add(b),
        a.checked_sub(b),
        a.checked_mul(b),
        a.checked_div(b),
        a.checked_rem(b),
    )
}
pub fn pows(a: i8, b: u16, k: u32) -> (i8, u16) {
    (a.pow(k % 9), b.pow(k % 7))
}
pub fn pow_big(a: u64, k: u32) -> u64 {
    a.pow(k)
}
pub fn rems(a: i32, b: i32) -> (i32, i32) {
    (a.rem_euclid(b), a.wrapping_rem(b))
}
pub fn rems2(a: i32, b: i32) -> i32 {
    a.div_euclid(b)
}
pub fn bits8(a: i8, b: u8, k: u32) -> (u32, u32, u32, u32, i8, u8, bool) {
    (
        a.leading_zeros(),
        a.trailing_zeros(),
        a.count_ones(),
        a.count_zeros(),
        a.rotate_left(k),
        b.rotate_right(k),
        b.is_power_of_two(),
    )
}
pub fn signs(a: i8) -> (i8, u8, i8) {
    (a.signum(), a.unsigned_abs(), a.wrapping_abs())
}
pub fn absd(a: i32, b: i32, c: u8, d: u8) -> (u32, u8) {
    (a.abs_diff(b), c.abs_diff(d))
}
pub fn mids(a: i8, b: i8, c: i32, d: i32) -> (i8, i32) {
    (a.midpoint(b), c.midpoint(d))
}
pub fn tryc(a: u64, b: usize) -> (Result<u8, bool>, bool) {
    let x: Result<u8, _> = a.try_into();
    (
        match x {
            Ok(v) => Ok(v),
            Err(_) => Err(true),
        },
        u16::try_from(b).is_ok(),
    )
}
pub fn wrap_ops(a: i8, b: i8, k: usize) -> (i8, i8, i8) {
    let x = Wrapping(a);
    let y = Wrapping(b);
    ((x * y - x).0, (x << k).0, (x >> k).0)
}
pub fn wrap_neg(a: i16) -> i16 {
    (-Wrapping(a)).0
}
pub fn wrap_not(a: u16) -> u16 {
    (!Wrapping(a)).0
}
pub fn minmax(a: i64, b: i64, c: char, d: char) -> (i64, i64, char, char) {
    (a.min(b), std::cmp::max(a, b), c.min(d), std::cmp::max(c, d))
}
pub fn matchi(a: i8, u: u8) -> i32 {
    match a {
        -128 => 1,
        -127..=-3 => 2,
        -1 => 3,
        0 | 5 | 9 => 4,
        10..=126 => 5,
        i8::MAX => 6,
        _ => match u {
            0..=9 => 7,
            255 => 8,
            _ => 9,
        },
    }
}
pub fn matchw(a: i128, b: char) -> u8 {
    match (a, b) {
        (i128::MIN, _) => 1,
        (-1, 'a'..='f') => 2,
        (-1, _) => 3,
        (170141183460469231731687303715884105727, '"') => 4,
        (_, '\'') => 5,
        _ => 6,
    }
}
pub fn sums(a: i32, b: i32) -> (i32, i64) {
    (
        (a..=b.min(a.saturating_add(20))).sum::<i32>(),
        (a as i64..a as i64 + 3).product::<i64>(),
    )
}
pub fn sum_max(a: u8) -> u8 {
    ((250 | a)..=255).sum()
}
pub fn prod_zero(a: u64) -> u64 {
    (a % 5..30).product()
}
pub fn cond_expr(a: u32) -> u32 {
    (if a > 3 { a - 3 } else { 3 - a })
        * (match a % 3 {
            0 => 1,
            1 => a,
            _ => return 77,
        })
}
pub fn not_ops(a: i8, b: bool, c: u128) -> (i8, bool, u128) {
    (!a, !b, !c)
}
pub fn neg_ops(a: i8, b: i128) -> (i8, i128) {
    (-a, -b)
}
pub fn cmp_wide(a: i128, b: i128) -> (Ordering, bool, bool) {
    (a.cmp(&b), a <= b, a > b)
}
pub fn bitw(a: i16, b: i16, c: i128, d: i128) -> (i16, i16, i16, i128) {
    (a & b, a | b, a ^ b, (c & d) ^ (c | d))
}
pub fn dead_overflow(a: u8) -> u8 {
    let _ = a + 200;
    let _x = 100 / a;
    1
}
pub fn dead_call(a: u32) -> u8 {
    let mut q = a;
    let _ = bump(&mut q);
    1
}
pub fn unit_panics(a: u8) {
    assert!(a % 3 != 1);
    let _ = a * 2;
}
pub fn gcdish(mut a: i32, mut b: i32) -> i32 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a.abs()
}
pub fn infinite_ok(a: u8) -> u8 {
    let mut i = a;
    loop {
        i = i.wrapping_mul(3).wrapping_add(1);
        if i % 16 == a % 16 {
            return i;
        }
    }
}
pub fn opt_nested(a: Option<Option<u8>>) -> (u8, Option<Option<u8>>) {
    match a {
        None => (0, Some(None)),
        Some(None) => (1, None),
        Some(Some(v)) => (2, Some(Some(v / 2))),
    }
}
pub fn flt_cast(a: f64) -> (i8, u16, i64, usize, i32) {
    (a as i8, a as u16, a as i64, a as usize, a as i32)
}
pub fn int_flt(a: i64, b: u64, c: usize) -> (f64, f64, f64) {
    (a as f64, b as f64, c as f64 / 3.0)
}
pub fn flt_ops(a: f64, b: f64) -> (f64, f64, f64, f64, f64) {
    (a + b, a - b, a * b, a / b, -a)
}
pub fn flt_un(a: f64) -> (f64, f64, f64, f64, f64, f64) {
    (a.sqrt(), a.floor(), a.ceil(), a.round(), a.trunc(), a.abs())
}
pub fn flt_cmp(a: f64, b: f64) -> (bool, bool, bool, bool, bool, bool) {
    (a < b, a <= b, a > b, a >= b, a == b, a != b)
}
pub fn flt_neg_zero(a: f64) -> f64 {
    let z = -0.0f64;
    if a > z {
        z
    } else {
        -(a * 0.0)
    }
}
pub fn flt_not_lt(a: f64, b: f64) -> u8 {
    if !(a < b) {
        1
    } else if a <= b {
        2
    } else {
        3
    }
}
pub fn closure_ref(a: u32) -> u32 {
    let k = a % 11;
    let f = |x: u32| if x > k { x - k } else { k };
    let g = |y| f(y) + f(y / 2);
    g(a)
}
pub fn closure_ret(a: i32) -> i32 {
    let f = |x: i32| {
        if x < 0 {
            return -x;
        }
        x * 2
    };
    f(a) + f(a / 2 - 3)
}
pub fn stateful_once(a: u32) -> u32 {
    let mut c = a % 9;
    fn go(x: u32) -> u32 {
        x + 1
    }
    let mut f = move |k: u32| {
        c += k;
        go(c)
    };
    f(3) * f(4)
}
pub fn inner1(a: u32) -> u32 {
    fn h(x: u32) -> u32 {
        x + 1
    }
    h(a)
}
pub fn inner2(a: u32) -> u32 {
    fn h(x: u32) -> u32 {
        x + 2
    }
    h(a)
}
pub mod sub {
    pub const Q: i16 = super::Q * 2;
    pub fn q(a: i16) -> i16 {
        const Q: i16 = 5;
        a * Q + self::Q
    }
}
pub const Q: i16 = -300;
pub static ST: [i16; 3] = [Q, sub::Q, 1];
pub fn consts(i: usize) -> i16 {
    ST[i] + sub::q(i as i16)
}
pub fn payload_res(a: Result<u8, i16>) -> i16 {
    match a {
        Ok(v) => v as i16 * 3,
        Err(e) => e - 1,
    }
}
pub fn by_ref(n: u8) -> (u32, u8) {
    let mut r = 0..n;
    let mut s = 0u32;
    while let Some(i) = r.next() {
        s += i as u32;
        if i % 6 == 5 {
            break;
        }
        if let Some(j) = r.next_back() {
            s += j as u32 * 2;
        }
    }
    (s, r.end - r.start)
}
pub fn incl_ends(n: u8) -> u32 {
    let mut r = 250..=n;
    let mut s = 0u32;
    loop {
        match (r.next(), r.next_back()) {
            (Some(a), Some(b)) => s += a as u32 * 3 + b as u32,
            (Some(a), None) => return s + a as u32,
            _ => return s,
        }
    }
}
pub fn try_block(a: u32, b: u32) -> Result<u32, bool> {
    let r: Result<u32, bool> = if b == 0 { Err(true) } else { Ok(a / b) };
    match r {
        Ok(v) if v > 7 => Err(false),
        x => x,
    }
}
pub fn neg_lit(a: i8) -> bool {
    a == -128 || a > -(5 as i8) && a != 0x7f
}
pub fn big_switch(a: u64) -> u8 {
    match a {
        0 => 1,
        0xFFFF_FFFF_FFFF_FFFF => 2,
        0x8000_0000_0000_0000..=0x8000_0000_0000_0007 => 3,
        10 | 100 => 4,
        _ => 5,
    }
}
