//! Every function here must be blocked; the reason code is in its name's table entry.
use std::cell::Cell;
use std::collections::HashMap;

static mut COUNTER: u32 = 0;

pub enum Coded {
    A = 5,
    B = 9,
}
pub union Raw {
    a: u32,
    b: f32,
}

pub fn slice(a: &[u32]) -> u32 {
    a[0]
}
pub fn vector(n: usize) -> usize {
    vec![0u8; n].len()
}
pub fn string(n: u32) -> String {
    n.to_string()
}
pub fn str_len(s: &str) -> usize {
    s.len()
}
pub fn generic<T: Copy + PartialOrd>(a: T, b: T) -> T {
    if a < b { a } else { b }
}
pub fn const_generic<const N: usize>() -> usize {
    N + 1
}
pub fn float32(a: f32) -> f32 {
    a + 1.0
}
pub fn powi(a: f64) -> f64 {
    a.powi(3)
}
pub fn sine(a: f64) -> f64 {
    a.sin()
}
pub fn float_max(a: f64, b: f64) -> f64 {
    a.max(b)
}
pub fn float_rem(a: f64, b: f64) -> f64 {
    a % b
}
pub fn nan_bits(a: f64) -> u64 {
    a.to_bits()
}
pub fn static_mut(a: u32) -> u32 {
    unsafe {
        COUNTER += a;
        COUNTER
    }
}
pub fn interior(c: &Cell<u32>) -> u32 {
    c.set(c.get() + 1);
    c.get()
}
pub fn raw_pointer(a: u32) -> u32 {
    let p = &raw const a;
    unsafe { *p }
}
pub fn transmute(a: f64) -> u64 {
    unsafe { std::mem::transmute(a) }
}
pub fn union_read(a: u32) -> f32 {
    let r = Raw { a };
    unsafe { r.b }
}
pub fn boxed(a: u32) -> Box<u32> {
    Box::new(a)
}
pub fn map(a: u32) -> usize {
    HashMap::from([(a, a)]).len()
}
pub fn dynamic(f: &dyn Fn(u32) -> u32) -> u32 {
    f(1)
}
pub fn fn_pointer(f: fn(u32) -> u32) -> u32 {
    f(1)
}
pub fn io(a: u32) -> u32 {
    println!("{a}");
    a
}
pub fn clock() -> bool {
    std::time::Instant::now().elapsed().as_secs() > 1
}
pub fn coded(c: Coded) -> u32 {
    c as u32
}
pub fn mut_closure(n: u32) -> u32 {
    let mut s = 0;
    let mut add = |x: u32| s += x;
    add(n);
    add(2);
    s
}
pub fn caller_of_blocked(a: u32) -> usize {
    vector(a as usize) + 1
}
pub fn large_array(i: usize) -> u8 {
    [7u8; 4096][i]
}
pub fn returns_mut(a: &mut u32) -> &mut u32 {
    a
}
pub fn shr_wide_signed(a: i128) -> i128 {
    a >> 1
}
pub fn question_mark(a: Option<i32>) -> Option<i32> {
    Some(a? - 1)
}
