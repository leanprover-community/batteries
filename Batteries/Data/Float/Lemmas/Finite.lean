/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Batteries.Data.Float.Lemmas.Order
public import Batteries.Data.Float.Lemmas.Pack

/-!
# Finite floats

Which operations of `Float.Model` give finite results, and how finiteness of `Float` and
`Float32` reads off their models and bits.
-/

public section

namespace Float.Model.UnpackedFloat

/-- Negation keeps finiteness. -/
theorem isFinite_neg (a : UnpackedFloat) : a.neg.isFinite = a.isFinite := by
  cases a <;> rfl

/-- The absolute value keeps finiteness. -/
theorem isFinite_abs (a : UnpackedFloat) : a.abs.isFinite = a.isFinite := by
  cases a <;> rfl

/-- Rounding gives a finite float before packing (packing may still overflow). -/
theorem isFinite_roundWithAccuracy (spec : Format) (s : Sign) (m : Nat) (e : Int)
    (acc : Accuracy) : (roundWithAccuracy spec s m e acc).isFinite := by
  simp only [roundWithAccuracy]
  split <;> rfl

/-- Normalizing gives a finite float before packing (packing may still overflow). -/
theorem isFinite_normalize (spec : Format) (m e : Int) (z : Sign) :
    (normalize spec m e z).isFinite := by
  unfold normalize round
  split <;> first | exact isFinite_roundWithAccuracy .. | rfl

/-- The sum of finite floats is finite before packing (packing may still overflow). -/
theorem isFinite_add {spec : Format} {a b : UnpackedFloat} (ha : a.isFinite) (hb : b.isFinite) :
    (add spec a b).isFinite := by
  cases a <;> cases b <;>
    first
    | exact isFinite_normalize ..
    | (simp only [add]; split <;> rfl)
    | simp_all [isFinite, add]

/-- The product of finite floats is finite before packing (packing may still overflow). -/
theorem isFinite_mul {spec : Format} {a b : UnpackedFloat} (ha : a.isFinite) (hb : b.isFinite) :
    (mul spec a b).isFinite := by
  cases a <;> cases b <;> first | exact isFinite_roundWithAccuracy .. | simp_all [isFinite, mul]

end Float.Model.UnpackedFloat

namespace Float

open Float.Model Float.Model.UnpackedFloat

/-- The unpacked model of a float is in canonical form. -/
theorem canonical_toModel_unpack (x : Float) : Canonical .binary64 x.toModel.unpack :=
  canonical_unpack _ _

/-- Unpacking a packed model is `UnpackedFloat.unpack` of `UnpackedFloat.pack`. -/
theorem toModel_unpack_pack (f : UnpackedFloat) :
    (Float.Model.pack f).unpack =
      UnpackedFloat.unpack .binary64 (UnpackedFloat.pack .binary64 f) := by
  simp [Float.Model.pack, Float.Model.unpack]

/-- The unpacked model of `ofBits a` is the unpacked bit pattern. -/
theorem toModel_unpack_ofBits (a : UInt64) :
    (ofBits a).toModel.unpack = UnpackedFloat.unpack .binary64 a.toBitVec := by
  show (Float.Model.ofBits a).unpack = _
  rw [Float.Model.ofBits, toModel_unpack_pack, UnpackedFloat.unpack_pack_unpack]

/-- The unpacked model of `x.abs` is the absolute value of the unpacked model of `x`. -/
theorem toModel_unpack_abs (x : Float) : x.abs.toModel.unpack = x.toModel.unpack.abs := by
  show (Float.Model.pack x.toModel.unpack.abs).unpack = _
  have h1 := Float.Model.unpack_pack_unpack x.toModel
  have h2 := Float.Model.unpack_pack_neg_unpack x.toModel
  generalize x.toModel.unpack = u at h1 h2
  cases u with
  | notANumber => exact h1
  | infinity s => cases s with | negative => exact h2 | positive => exact h1
  | zero s => cases s with | negative => exact h2 | positive => exact h1
  | finite s m e hm => cases s with | negative => exact h2 | positive => exact h1

/-- Negation keeps finiteness. -/
theorem isFinite_neg (x : Float) : (-x).isFinite = x.isFinite := by
  show (-x.toModel).unpack.isFinite = _
  rw [Float.Model.unpack_neg, UnpackedFloat.isFinite_neg]; rfl

/-- The absolute value keeps finiteness. -/
theorem isFinite_abs (x : Float) : x.abs.isFinite = x.isFinite := by
  show x.abs.toModel.unpack.isFinite = x.toModel.unpack.isFinite
  rw [toModel_unpack_abs, UnpackedFloat.isFinite_abs]

/-- `0` is finite. -/
theorem isFinite_zero : (0 : Float).isFinite = true := rfl

/-- A float is finite exactly when it is neither `NaN` nor infinite. -/
theorem isFinite_iff (x : Float) : x.isFinite = true ↔ x.isNaN = false ∧ x.isInf = false := by
  show x.toModel.unpack.isFinite = true ↔
    x.toModel.unpack.isNaN = false ∧ x.toModel.unpack.isInf = false
  cases x.toModel.unpack <;>
    simp [UnpackedFloat.isFinite, UnpackedFloat.isNaN, UnpackedFloat.isInf]

/-- The biased exponent field of a bit pattern. -/
theorem toNat_exponentField (b : UInt64) :
    ((b >>> 52) &&& 0x7FF).toNat = (unpackExponent (spec := .binary64) b.toBitVec).toNat := by
  simp only [UInt64.toNat_and, UInt64.toNat_shiftRight, unpackExponent, BitVec.extractLsb'_toNat]
  exact Nat.and_two_pow_sub_one_eq_mod _ 11

/-- The exponent field is all ones exactly when the unpacked exponent bits are. -/
theorem exponentField_eq_allOnes_iff (x : Float) :
    ((x.toBits >>> 52) &&& 0x7FF) = 0x7FF ↔
      unpackExponent (spec := .binary64) x.toModel.toBits.toBitVec = -1#_ := by
  rw [← UInt64.toNat_inj, toNat_exponentField, ← BitVec.toNat_inj]; rfl

/-- The exponent field is `0` exactly when the unpacked exponent bits are. -/
theorem exponentField_eq_zero_iff (x : Float) :
    ((x.toBits >>> 52) &&& 0x7FF) = 0 ↔
      unpackExponent (spec := .binary64) x.toModel.toBits.toBitVec = 0#_ := by
  rw [← UInt64.toNat_inj, toNat_exponentField, ← BitVec.toNat_inj]; rfl

/-- A float is finite exactly when its exponent field is not all ones. -/
theorem isFinite_iff_exponentField_ne (x : Float) :
    x.isFinite ↔ ((x.toBits >>> 52) &&& 0x7FF) ≠ 0x7FF := by
  have hu : x.toModel.unpack = UnpackedFloat.unpack .binary64 x.toModel.toBits.toBitVec := rfl
  change x.toModel.unpack.isFinite ↔ _
  rw [hu, ne_eq, exponentField_eq_allOnes_iff]
  by_cases h : unpackExponent (spec := .binary64) x.toModel.toBits.toBitVec = -1#_
  · simp only [UnpackedFloat.unpack, h, ↓reduceIte]
    split <;> simp [UnpackedFloat.isFinite]
  · simp only [UnpackedFloat.unpack, h, ↓reduceIte, not_false_eq_true, iff_true]
    split
    · split <;> rfl
    · rfl

end Float

namespace Float32

open Float.Model Float.Model.UnpackedFloat

/-- The unpacked model of a float is in canonical form. -/
theorem canonical_toModel_unpack (x : Float32) : Canonical .binary32 x.toModel.unpack :=
  canonical_unpack _ _

/-- Unpacking a packed model is `UnpackedFloat.unpack` of `UnpackedFloat.pack`. -/
theorem toModel_unpack_pack (f : UnpackedFloat) :
    (Float32.Model.pack f).unpack =
      UnpackedFloat.unpack .binary32 (UnpackedFloat.pack .binary32 f) := by
  simp [Float32.Model.pack, Float32.Model.unpack]

/-- The unpacked model of `ofBits a` is the unpacked bit pattern. -/
theorem toModel_unpack_ofBits (a : UInt32) :
    (ofBits a).toModel.unpack = UnpackedFloat.unpack .binary32 a.toBitVec := by
  show (Float32.Model.ofBits a).unpack = _
  rw [Float32.Model.ofBits, toModel_unpack_pack, UnpackedFloat.unpack_pack_unpack]

/-- The unpacked model of `x.abs` is the absolute value of the unpacked model of `x`. -/
theorem toModel_unpack_abs (x : Float32) : x.abs.toModel.unpack = x.toModel.unpack.abs := by
  show (Float32.Model.pack x.toModel.unpack.abs).unpack = _
  have h1 := Float32.Model.unpack_pack_unpack x.toModel
  have h2 := Float32.Model.unpack_pack_neg_unpack x.toModel
  generalize x.toModel.unpack = u at h1 h2
  cases u with
  | notANumber => exact h1
  | infinity s => cases s with | negative => exact h2 | positive => exact h1
  | zero s => cases s with | negative => exact h2 | positive => exact h1
  | finite s m e hm => cases s with | negative => exact h2 | positive => exact h1

/-- Negation keeps finiteness. -/
theorem isFinite_neg (x : Float32) : (-x).isFinite = x.isFinite := by
  show (-x.toModel).unpack.isFinite = _
  rw [Float32.Model.unpack_neg, UnpackedFloat.isFinite_neg]; rfl

/-- The absolute value keeps finiteness. -/
theorem isFinite_abs (x : Float32) : x.abs.isFinite = x.isFinite := by
  show x.abs.toModel.unpack.isFinite = x.toModel.unpack.isFinite
  rw [toModel_unpack_abs, UnpackedFloat.isFinite_abs]

/-- `0` is finite. -/
theorem isFinite_zero : (0 : Float32).isFinite = true := rfl

/-- A float is finite exactly when it is neither `NaN` nor infinite. -/
theorem isFinite_iff (x : Float32) : x.isFinite = true ↔ x.isNaN = false ∧ x.isInf = false := by
  show x.toModel.unpack.isFinite = true ↔
    x.toModel.unpack.isNaN = false ∧ x.toModel.unpack.isInf = false
  cases x.toModel.unpack <;>
    simp [UnpackedFloat.isFinite, UnpackedFloat.isNaN, UnpackedFloat.isInf]

/-- The biased exponent field of a bit pattern. -/
theorem toNat_exponentField (b : UInt32) :
    ((b >>> 23) &&& 0xFF).toNat = (unpackExponent (spec := .binary32) b.toBitVec).toNat := by
  simp only [UInt32.toNat_and, UInt32.toNat_shiftRight, unpackExponent, BitVec.extractLsb'_toNat]
  exact Nat.and_two_pow_sub_one_eq_mod _ 8

/-- The exponent field is all ones exactly when the unpacked exponent bits are. -/
theorem exponentField_eq_allOnes_iff (x : Float32) :
    ((x.toBits >>> 23) &&& 0xFF) = 0xFF ↔
      unpackExponent (spec := .binary32) x.toModel.toBits.toBitVec = -1#_ := by
  rw [← UInt32.toNat_inj, toNat_exponentField, ← BitVec.toNat_inj]; rfl

/-- The exponent field is `0` exactly when the unpacked exponent bits are. -/
theorem exponentField_eq_zero_iff (x : Float32) :
    ((x.toBits >>> 23) &&& 0xFF) = 0 ↔
      unpackExponent (spec := .binary32) x.toModel.toBits.toBitVec = 0#_ := by
  rw [← UInt32.toNat_inj, toNat_exponentField, ← BitVec.toNat_inj]; rfl

/-- A float is finite exactly when its exponent field is not all ones. -/
theorem isFinite_iff_exponentField_ne (x : Float32) :
    x.isFinite ↔ ((x.toBits >>> 23) &&& 0xFF) ≠ 0xFF := by
  have hu : x.toModel.unpack = UnpackedFloat.unpack .binary32 x.toModel.toBits.toBitVec := rfl
  change x.toModel.unpack.isFinite ↔ _
  rw [hu, ne_eq, exponentField_eq_allOnes_iff]
  by_cases h : unpackExponent (spec := .binary32) x.toModel.toBits.toBitVec = -1#_
  · simp only [UnpackedFloat.unpack, h, ↓reduceIte]
    split <;> simp [UnpackedFloat.isFinite]
  · simp only [UnpackedFloat.unpack, h, ↓reduceIte, not_false_eq_true, iff_true]
    split
    · split <;> rfl
    · rfl

end Float32
