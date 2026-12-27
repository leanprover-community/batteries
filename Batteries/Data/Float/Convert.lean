/-
 Copyright (c) 2026 François G. Dorais. All rights reserved.
 Released under Apache 2.0 license as described in the file LICENSE.
 Authors: François G. Dorais
-/
module

/-!
# Conversions between `Float32` and `Float`

Core's `Float32.toFloat` and `Float.toFloat32` are opaque external functions, so they have no
logical model and don't reduce in the kernel. The conversions here work on the bit patterns with
`toBits`, `ofBits` and unsigned integer arithmetic only, so they have a logical model:

* `Float32.toFloatExact` is the exact conversion from binary32 to binary64;
* `Float.toFloat32RN` converts from binary64 to binary32, rounding to nearest with ties to even,
  including results in the subnormal range and overflow to infinity.

Both agree with the IEEE 754-2019 §5.4.2 `convertFormat` operations, and so with the C casts.
Since the logical model of Lean's floats has a single canonical `NaN`, every `NaN` input is
mapped to the canonical quiet `NaN` of the target format, and its sign and payload are not kept.
-/

namespace Float32

/--
Converts a `Float32` to a `Float`. The conversion is exact: every binary32 value is a binary64
value. `NaN` is mapped to the canonical `NaN`.

Unlike core's `Float32.toFloat`, this function has a logical model.
-/
@[expose] public def toFloatExact (x : Float32) : Float :=
  let b := x.toBits.toUInt64
  let s := (b >>> 31) <<< 63
  let e := (b >>> 23) &&& 0xff
  let m := b &&& 0x7fffff
  if e == 0xff then
    Float.ofBits (if m == 0 then s ||| 0x7ff0000000000000 else 0x7ff8000000000000)
  else if e == 0 then
    -- zero or subnormal: `m * 2 ^ -149` is exact in binary64, and so is the product
    let r := m.toFloat * Float.ofBits 0x36a0000000000000 -- 2 ^ -149
    Float.ofBits (s ||| r.toBits)
  else
    Float.ofBits (s ||| ((e + 896) <<< 52) ||| (m <<< 29))

end Float32

namespace Float

/--
Converts a `Float` to a `Float32`, rounding to nearest with ties to even. Values of magnitude at
least `2 ^ 128 - 2 ^ 103` overflow to infinity, and results below the normal range are rounded
once to a subnormal or zero. `NaN` is mapped to the canonical `NaN`.

Unlike core's `Float.toFloat32`, this function has a logical model.
-/
@[expose] public def toFloat32RN (x : Float) : Float32 :=
  let b := x.toBits
  let s := ((b >>> 63) <<< 31).toUInt32
  let e := (b >>> 52) &&& 0x7ff
  let m := b &&& 0xfffffffffffff
  if e == 0x7ff then
    Float32.ofBits (if m == 0 then s ||| 0x7f800000 else 0x7fc00000)
  else if e < 873 then -- `|x| < 2 ^ -150`: rounds to zero
    Float32.ofBits s
  else if e > 1150 then -- `|x| ≥ 2 ^ 128`: overflows
    Float32.ofBits (s ||| 0x7f800000)
  else
    let M := m ||| 0x10000000000000 -- 53-bit significand
    -- `shift` bits are dropped: 29 for normal results, more for subnormal ones
    let (shift, base) : UInt64 × UInt64 :=
      if e ≥ 897 then (29, (e - 897) <<< 23) else (29 + (897 - e), 0)
    let q := M >>> shift
    let r := M &&& ((1 <<< shift) - 1)
    let half := 1 <<< (shift - 1)
    let q := if r > half || (r == half && q &&& 1 == 1) then q + 1 else q
    -- a carry out of the significand correctly bumps the exponent, possibly to infinity
    Float32.ofBits (s ||| (base + q).toUInt32)

end Float
