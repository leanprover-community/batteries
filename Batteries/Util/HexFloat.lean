/-
 Copyright (c) 2026 François G. Dorais. All rights reserved.
 Released under Apache 2.0 license as described in the file LICENSE.
 Authors: François G. Dorais
-/
module

public meta import Lean.Elab.Term

/-!
# Hexadecimal float literals

`hexf!"0x1.62e42ffp-13"` elaborates to `Float.ofBits n` for the exact binary64 value written in
C99 hexadecimal notation, and `hexf32!"..."` to `Float32.ofBits n`. A literal that is not exactly
representable is an error. This keeps the constants of ported C code readable and checkable
against the original.

Underscores are not allowed, and the exponent is decimal, as in C. A literal without a `p`
exponent has exponent `0`.
-/

public meta section

namespace Batteries.HexFloat

/-- Parses C99 hexadecimal float notation into `(negative, mantissa, exponent)` such that the
value is `± mantissa * 2 ^ exponent`. -/
def parse (s : String) : Except String (Bool × Nat × Int) := do
  let cs := s.toList.filter (!·.isWhitespace) |>.map fun c => if c == 'P' then 'p' else c
  let (neg, cs) := match cs with
    | '-' :: cs => (true, cs)
    | '+' :: cs => (false, cs)
    | cs => (false, cs)
  if cs == ['0'] then return (neg, 0, 0)
  let cs ← match cs with
    | '0' :: 'x' :: cs | '0' :: 'X' :: cs => pure cs
    | _ => throw s!"missing 0x prefix: {s}"
  let (body, expStr) := match cs.splitOn 'p' with
    | [b, e] => (b, e)
    | _ => (cs, ['0'])
  -- `String.toInt?` alone would accept `_` separators, and a second sign after a leading `+`
  let expDigits := if expStr.head?.any (· ∈ ['+', '-']) then expStr.tail else expStr
  if expDigits.isEmpty || expDigits.any (!·.isDigit) then
    throw s!"bad exponent: {String.ofList expStr}"
  let expStr := if expStr.head? == some '+' then expStr.tail else expStr
  let exp : Int ← match (String.ofList expStr).toInt? with
    | some e => pure e
    | none => throw s!"bad exponent: {String.ofList expStr}"
  let (ip, fp) := match body.splitOn '.' with
    | [i, f] => (i, f)
    | _ => (body, [])
  if ip.isEmpty && fp.isEmpty then throw s!"missing hex digits: {s}"
  let digit (c : Char) : Except String Nat :=
    if '0' ≤ c ∧ c ≤ '9' then pure (c.toNat - '0'.toNat)
    else if 'a' ≤ c ∧ c ≤ 'f' then pure (c.toNat - 'a'.toNat + 10)
    else if 'A' ≤ c ∧ c ≤ 'F' then pure (c.toNat - 'A'.toNat + 10)
    else throw s!"bad hex digit: {c}"
  let mut m := 0
  for c in ip ++ fp do
    m := 16 * m + (← digit c)
  return (neg, m, exp - 4 * fp.length)

/-- The bits of the IEEE value `± m * 2 ^ e` in a format with `p` significand bits (including the
hidden bit) and minimum normal exponent `emin`, provided it is exactly representable. -/
def toBits (p : Nat) (emin emax : Int) (neg : Bool) (m : Nat) (e : Int) : Except String Nat := do
  let sign := if neg then 1 else 0
  let ebits := (emax - emin + 2).toNat.log2 + 1 -- exponent field width
  let signBit := sign <<< (p - 1 + ebits)
  if m = 0 then return signBit
  -- normalize so that `m` is odd
  let mut m := m
  let mut e := e
  while m % 2 = 0 do
    m := m / 2
    e := e + 1
  let n := m.log2 -- leading bit of `m` has weight `2 ^ (e + n)`
  let lead : Int := e + n
  if lead > emax then throw "overflow"
  if lead ≥ emin then
    if n ≥ p then throw "not exactly representable"
    let frac := (m <<< (p - 1 - n)) - (1 <<< (p - 1))
    let biased := (lead - emin + 1).toNat
    return signBit ||| (biased <<< (p - 1)) ||| frac
  else
    -- subnormal: value = frac * 2 ^ (emin - p + 1)
    let sh := e - (emin - (p - 1 : Nat))
    if sh < 0 then throw "not exactly representable (subnormal)"
    return signBit ||| (m <<< sh.toNat)

/-- The bits of the binary64 value written in C99 hexadecimal notation, if it is exact. -/
def bits64 (s : String) : Except String UInt64 := do
  let (neg, m, e) ← parse s
  return .ofNat (← toBits 53 (-1022) 1023 neg m e)

/-- The bits of the binary32 value written in C99 hexadecimal notation, if it is exact. -/
def bits32 (s : String) : Except String UInt32 := do
  let (neg, m, e) ← parse s
  return .ofNat (← toBits 24 (-126) 127 neg m e)

open Lean Elab Term in
/-- `hexf!"0x1.8p-3"` is the binary64 value written in C99 hexadecimal notation. -/
elab:max "hexf!" s:str : term => do
  match bits64 s.getString with
  | .ok b => return mkApp (mkConst ``Float.ofBits) (toExpr b)
  | .error msg => throwErrorAt s "hexf!: {msg}"

open Lean Elab Term in
/-- `hexf32!"0x1.8p-3"` is the binary32 value written in C99 hexadecimal notation. -/
elab:max "hexf32!" s:str : term => do
  match bits32 s.getString with
  | .ok b => return mkApp (mkConst ``Float32.ofBits) (toExpr b)
  | .error msg => throwErrorAt s "hexf32!: {msg}"

end Batteries.HexFloat

end
