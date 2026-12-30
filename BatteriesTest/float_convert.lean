import Batteries.Data.Float.Convert

/-! Checks of `Float32.toFloatExact` and `Float.toFloat32RN` against core's conversions. -/

/-- Whether two `Float`s have the same bits, or are both `NaN`. -/
def sameF (a b : Float) : Bool := a.toBits == b.toBits || (a.isNaN && b.isNaN)

/-- Whether two `Float32`s have the same bits, or are both `NaN`. -/
def sameF32 (a b : Float32) : Bool := a.toBits == b.toBits || (a.isNaN && b.isNaN)

/-- `n` pseudo-random 64-bit patterns (splitmix64). -/
def randomBits (n : Nat) (seed : UInt64) : Array UInt64 := Id.run do
  let mut s := seed
  let mut r := #[]
  for _ in [0:n] do
    s := s + 0x9e3779b97f4a7c15
    let z := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
    let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
    r := r.push (z ^^^ (z >>> 31))
  return r

-- `Float32` → `Float`: special values, subnormals, and random bit patterns
def edges32 : Array UInt32 :=
  #[0, 0x80000000, 1, 0x80000001, 0x007fffff, 0x00800000, 0x3f800000, 0x7f7fffff, 0xff7fffff,
    0x7f800000, 0xff800000, 0x7fc00000, 0xffc00001, 0x7f800001, 0x00400000, 0x00000003]

#guard edges32.all fun b => sameF (Float32.ofBits b).toFloatExact (Float32.ofBits b).toFloat
#guard (randomBits 20000 1).all fun b =>
  let x := Float32.ofBits b.toUInt32
  sameF x.toFloatExact x.toFloat

-- `Float` → `Float32`: ties, overflow and underflow thresholds, subnormal results
def edges64 : Array UInt64 :=
  #[0, 0x8000000000000000, 1, 0x3ff0000000000000, 0xbff0000000000000,
    0x3ff0000010000000, -- tie, rounds down to even
    0x3ff0000030000000, -- tie, rounds up to even
    0x3ff0000010000001, 0x3ff000000fffffff,
    0x47efffffe0000000, -- `2 ^ 128 - 2 ^ 104`, the largest finite `Float32`
    0x47efffffefffffff, 0x47effffff0000000, -- just below and at the overflow threshold
    0x47f0000000000000, 0x7fefffffffffffff, 0xffefffffffffffff,
    0x3810000000000000, -- `2 ^ -126`, the smallest normal `Float32`
    0x380fffffffffffff, 0x380ffffff0000000, -- rounding up to the smallest normal
    0x36a0000000000000, -- `2 ^ -149`, the smallest subnormal `Float32`
    0x3690000000000000, -- `2 ^ -150`, a tie that rounds to zero
    0x3690000000000001, 0xb690000000000001, 0x368fffffffffffff, 0x36b8000000000000,
    0x0000000000000001, 0x000fffffffffffff,
    0x7ff0000000000000, 0xfff0000000000000, 0x7ff8000000000000, 0xfff0000000000001]

#guard edges64.all fun b => sameF32 (Float.ofBits b).toFloat32RN (Float.ofBits b).toFloat32
#guard (randomBits 20000 2).all fun b =>
  let x := Float.ofBits b
  sameF32 x.toFloat32RN x.toFloat32
-- random values in the `Float32` range, and in its subnormal range
#guard (randomBits 20000 3).all fun b =>
  let e : UInt64 := ((0x360 : UInt64) + (b >>> 52) % 0x120) <<< 52
  let x := Float.ofBits (b &&& 0x800fffffffffffff ||| e)
  sameF32 x.toFloat32RN x.toFloat32
#guard (randomBits 20000 4).all fun b =>
  let e : UInt64 := ((0x368 : UInt64) + (b >>> 52) % 0x18) <<< 52
  let x := Float.ofBits (b &&& 0x800fffffffffffff ||| e)
  sameF32 x.toFloat32RN x.toFloat32
-- round trips
#guard (randomBits 20000 5).all fun b =>
  let x := Float32.ofBits b.toUInt32
  sameF32 x.toFloatExact.toFloat32RN x

-- the conversions reduce in the kernel
example : (Float.ofBits 0x3fb999999999999a).toFloat32RN.toBits = 0x3dcccccd := by decide +kernel
example : (Float.ofBits 0x3690000000000001).toFloat32RN.toBits = 1 := by decide +kernel
example : (Float32.ofBits 0x3dcccccd).toFloatExact.toBits = 0x3fb99999a0000000 := by
  decide +kernel
example : (Float32.ofBits 1).toFloatExact.toBits = 0x36a0000000000000 := by decide +kernel
