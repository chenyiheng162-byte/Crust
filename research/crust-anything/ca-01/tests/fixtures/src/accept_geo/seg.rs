use super::Spot;
use crate::accept_more::{Level, Point3};
type Width = u16;

pub struct Seg {
    pub a: Spot,
    pub b: Spot,
    pub w: Width,
}
pub struct Mark {
    pub level: Level,
    pub at: Point3,
}

pub fn seg_new(x: i32, y: u8, w: u16) -> Seg {
    Seg { a: Spot { x, y }, b: Spot { x: y as i32, y: x as u8 }, w }
}
pub fn seg_reach(s: &Seg) -> i32 {
    (s.b.x - s.a.x) * s.w as i32 + s.b.y as i32
}
pub fn mark_height(m: &Mark) -> i16 {
    if matches!(m.level, Level::Mid) { m.at.1 - m.at.0 } else { m.at.2 as i16 }
}
