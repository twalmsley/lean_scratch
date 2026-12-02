import Mathlib

structure Rectangle where
  width : ℚ
  height : ℚ

def area (r : Rectangle) : ℚ :=
  r.width * r.height

structure Cuboid where
  depth : ℚ
  rectangle : Rectangle

def volume (d : ℚ)(r : Rectangle) : ℚ :=
  d * area r

structure Mass where
  mass : ℚ
  cuboid : Cuboid

def density (m : Mass) : ℚ :=
  m.mass / volume m.cuboid.depth m.cuboid.rectangle

theorem area_positive
(r : Rectangle)
(h1 : r.width > 0)
(h2 : r.height > 0)
: area r > 0 :=
  by
    unfold area
    apply mul_pos h1 h2

theorem volume_positive
(d : ℚ)(r : Rectangle)
(h1 : d > 0)
(h2 : r.width > 0)
(h3 : r.height > 0)
: volume d r > 0 :=
  by
    unfold volume
    apply mul_pos h1 (area_positive r h2 h3)

theorem density_positive
(m : Mass)
(h : m.mass > 0)
(h2 : m.cuboid.depth > 0)
(h3 : m.cuboid.rectangle.width > 0)
(h4 : m.cuboid.rectangle.height > 0)
: density m > 0 :=
  by
    unfold density
    apply div_pos h (volume_positive m.cuboid.depth m.cuboid.rectangle h2 h3 h4)
