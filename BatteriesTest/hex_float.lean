import Batteries.Util.HexFloat

/-! Tests of the `hexf!` and `hexf32!` literals. -/

#guard hexf!"0x1p0" == 1 && hexf!"0x1.8p1" == 3 && hexf!"-0x1p-1" == -0.5
#guard hexf!"0x1.62e42fefa39efp-1".toBits == 0x3fe62e42fefa39ef
#guard hexf!"0X1.FFFFFFFFFFFFFP+1023".toBits == 0x7fefffffffffffff
#guard hexf!"0x0.0000000000001p-1022".toBits == 1
#guard hexf!"0x1p-1074".toBits == 1
#guard hexf!"-0x0p0".toBits == 0x8000000000000000
#guard hexf!"0x10p-4" == 1 && hexf!"0x.8p1" == 1
#guard hexf32!"0x1.fffffep127".toBits == 0x7f7fffff
#guard hexf32!"0x1p-149".toBits == 1
#guard hexf32!"0x1.921fb6p1".toBits == 0x40490fdb

/-- error: hexf!: not exactly representable -/
#guard_msgs in #check hexf!"0x1.00000000000008p0"

/-- error: hexf32!: not exactly representable -/
#guard_msgs in #check hexf32!"0x1.000001p0"

/-- error: hexf!: overflow -/
#guard_msgs in #check hexf!"0x1p1024"

/-- error: hexf!: not exactly representable (subnormal) -/
#guard_msgs in #check hexf!"0x1p-1075"

/-- error: hexf!: missing 0x prefix: 1.5 -/
#guard_msgs in #check hexf!"1.5"

/-- error: hexf!: missing hex digits: 0x -/
#guard_msgs in #check hexf!"0x"

/-- error: hexf!: missing hex digits: -0x.p5 -/
#guard_msgs in #check hexf!"-0x.p5"

/-- error: hexf32!: missing hex digits: 0xp3 -/
#guard_msgs in #check hexf32!"0xp3"

/-- error: hexf!: bad exponent: 1_0 -/
#guard_msgs in #check hexf!"0x1p1_0"

/-- error: hexf!: bad exponent: +-3 -/
#guard_msgs in #check hexf!"0x1p+-3"
