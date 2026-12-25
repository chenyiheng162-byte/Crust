// Small crate for the inventory tests: what must and must not be counted.
#![allow(dead_code)]

pub fn plain(x: u64) -> u64 {
    let double = |v: u64| v * 2;
    fn nested(v: u64) -> u64 {
        v + 1
    }
    nested(double(x))
}

#[cfg(any())]
pub fn disabled_by_empty_any() {}

#[cfg(feature = "off")]
pub fn disabled_by_feature() {}

#[cfg(test)]
pub fn disabled_without_test() {}

#[cfg(not(any()))]
pub fn enabled_by_cfg() {}

#[derive(Clone, Debug, PartialEq)]
pub struct Point {
    pub x: u64,
}

impl Point {
    pub fn get(&self) -> u64 {
        plain(self.x)
    }
    pub const fn origin() -> Self {
        Point { x: 0 }
    }
}

impl Default for Point {
    fn default() -> Self {
        Self::origin()
    }
}

pub trait Shape {
    fn sides(&self) -> u64;
    fn doubled(&self) -> u64 {
        self.sides() * 2
    }
}

impl Shape for Point {
    fn sides(&self) -> u64 {
        self.get()
    }
}

macro_rules! constant {
    ($name:ident, $value:expr) => {
        pub fn $name() -> u64 {
            $value
        }
    };
}
constant!(one, 1);
constant!(two, 2);
