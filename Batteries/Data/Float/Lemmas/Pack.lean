/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Batteries.Data.Float.Lemmas.Basic

/-!
# Packing and unpacking

`UnpackedFloat.pack` assumes that a finite float is in canonical form: its exponent is the target
exponent of its value. Under that assumption, unpacking a packed float gives it back, unless the
exponent is too large, in which case it gives the infinity of the same sign. Unpacking always gives
a float in canonical form.
-/

public section

namespace Float.Model.UnpackedFloat

/-- A float in canonical form: a finite float's exponent is the target exponent of its value. -/
@[expose] def Canonical (spec : Format) : UnpackedFloat → Prop
  | .finite _ m e _ => e = spec.targetExponent (totalExponent m e)
  | _ => True

/-- A canonical finite float that does not overflow survives packing and unpacking. -/
theorem unpack_pack_finite (spec : Format) (s : Sign) (m : Nat) (e : Int) (hm : 0 < m)
    (hc : e = spec.targetExponent (totalExponent m e))
    (hno : ¬ 2 ^ spec.exponentBits ≤
      (e + spec.exponentBias + spec.mantissaBitsWithoutImplicit).toNat + 1) :
    unpack spec (pack spec (.finite s m e hm)) = .finite s m e hm := by
  have hB : 2 ^ spec.exponentBits = 2 * 2 ^ (spec.exponentBits - 1) := by
    rw [← Nat.pow_succ']; congr 1; have := spec.he; lia
  have hB2 : 2 ≤ 2 ^ (spec.exponentBits - 1) := by
    have := spec.he
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by lia)
  have hbias : (spec.exponentBias : Int) = 2 ^ (spec.exponentBits - 1) - 1 := by
    simp only [Format.exponentBias]; lia
  have hmin : spec.minExponent = 3 - 2 ^ (spec.exponentBits - 1) - spec.mantissaBits := rfl
  have hmb : spec.mantissaBits = 1 + spec.mantissaBitsWithoutImplicit := rfl
  simp only [Format.targetExponent, totalExponent] at hc
  simp only [pack, hno, ↓reduceIte]
  split
  · rename_i hn
    have hm1 : 2 ^ spec.mantissaBitsWithoutImplicit ≤ m :=
      (Nat.le_log2 (Nat.ne_of_gt hm)).1 (by lia)
    have hm2 : m < 2 ^ (spec.mantissaBitsWithoutImplicit + 1) :=
      (Nat.log2_lt (Nat.ne_of_gt hm)).1 (by lia)
    have he : spec.minExponent ≤ e := by rw [hc]; exact Int.le_max_right ..
    have hb : ((e + spec.exponentBias + spec.mantissaBitsWithoutImplicit).toNat : Int) =
        e + spec.exponentBias + spec.mantissaBitsWithoutImplicit := Int.toNat_of_nonneg (by lia)
    generalize hbd : (e + spec.exponentBias + spec.mantissaBitsWithoutImplicit).toNat = b at hb hno
    have h1 : BitVec.ofNat spec.exponentBits b ≠ -1#spec.exponentBits := by
      rw [BitVec.neg_one_eq_allOnes, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
        BitVec.toNat_allOnes, Nat.mod_eq_of_lt (by lia)]; lia
    have h2 : BitVec.ofNat spec.exponentBits b ≠ 0#spec.exponentBits := by
      rw [ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by lia)]; lia
    simp only [unpack, unpackSign_packComponents, Sign.ofBitVec_toBitVec,
      unpackMantissa_packComponents, unpackExponent_packComponents, h1, h2, ↓reduceIte]
    congr 1
    · simp only [BitVec.toNat_append, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      have : m % 2 ^ spec.mantissaBitsWithoutImplicit + 2 ^ spec.mantissaBitsWithoutImplicit =
          m := by
        rw [Nat.mod_eq_sub_mod hm1, Nat.mod_eq_of_lt (by rw [Nat.pow_succ] at hm2; lia)]; lia
      rw [show 1 % 2 ^ 1 * 2 ^ spec.mantissaBitsWithoutImplicit =
        2 ^ spec.mantissaBitsWithoutImplicit by simp]
      rw [Nat.or_comm, Nat.or_two_pow_eq_add_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)), this]
    · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show b < 2 ^ spec.exponentBits by lia)]
      lia
  · rename_i hn
    have hm2 : m < 2 ^ spec.mantissaBitsWithoutImplicit :=
      (Nat.log2_lt (Nat.ne_of_gt hm)).1 (by grind)
    have he : e = spec.minExponent := by grind
    have h0 : (0#spec.exponentBits) ≠ -1#spec.exponentBits := by
      rw [BitVec.neg_one_eq_allOnes, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_allOnes]
      have := Nat.pow_le_pow_right (n := 2) (by decide) spec.he
      simp; lia
    have h1 : BitVec.ofNat spec.mantissaBitsWithoutImplicit m ≠ 0#_ := by
      rw [ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hm2]; lia
    simp only [unpack, unpackSign_packComponents, Sign.ofBitVec_toBitVec,
      unpackMantissa_packComponents, unpackExponent_packComponents]
    simp only [h1, ↓reduceIte, ↓reduceDIte, h0]
    congr 1
    · simp [Nat.mod_eq_of_lt hm2]
    · simp only [BitVec.toNat_zero, he, Format.minExponent, Format.exponentBias,
        Format.mantissaBits]
      have := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.sub_le_sub_right spec.he 1)
      lia


/-- Unpacking always gives a float in canonical form. -/
theorem canonical_unpack (spec : Format) (b : BitVec spec.numBits) :
    Canonical spec (unpack spec b) := by
  have hB : 2 ≤ 2 ^ (spec.exponentBits - 1) := by
    have := spec.he
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by lia)
  simp only [unpack]
  split
  · split <;> trivial
  · split
    · split
      · trivial
      · rename_i h0 hm
        simp only [Canonical, Format.targetExponent, totalExponent, Format.minExponent,
          Format.exponentBias, Format.mantissaBits, h0, BitVec.toNat_zero]
        have := (Nat.log2_lt (n := (unpackMantissa b).toNat)
          (by simpa [BitVec.toNat_eq] using hm)).2 (BitVec.isLt _)
        lia
    · rename_i h1 h0
      have hx := (unpackMantissa b).isLt
      have hv : (1#1 ++ unpackMantissa b).toNat =
          (unpackMantissa b).toNat + 2 ^ spec.mantissaBitsWithoutImplicit := by
        rw [BitVec.toNat_append, Nat.shiftLeft_eq, show (1#1).toNat = 1 from rfl, Nat.one_mul,
          Nat.or_comm, Nat.or_two_pow_eq_add_of_lt hx]
      have hm : (1#1 ++ unpackMantissa b).toNat.log2 = spec.mantissaBitsWithoutImplicit := by
        have hne : (1#1 ++ unpackMantissa b).toNat ≠ 0 := by
          rw [hv]; have := Nat.two_pow_pos spec.mantissaBitsWithoutImplicit; lia
        apply Nat.le_antisymm
        · apply Nat.le_of_lt_succ
          rw [Nat.log2_lt hne, hv, Nat.pow_succ]; lia
        · rw [Nat.le_log2 hne, hv]; lia
      have he1 : 1 ≤ (unpackExponent b).toNat := by
        rw [← BitVec.toNat_inj, BitVec.toNat_zero] at h0; lia
      simp only [Canonical, Format.targetExponent, totalExponent, Format.minExponent,
        Format.exponentBias, Format.mantissaBits, hm]
      lia


/-- Zeros survive packing and unpacking. -/
theorem unpack_pack_zero (spec : Format) (s : Sign) :
    unpack spec (pack spec (.zero s)) = .zero s := by
  have h0 : (0#spec.exponentBits) ≠ -1#spec.exponentBits := by
    rw [BitVec.neg_one_eq_allOnes, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_allOnes]
    have := Nat.pow_le_pow_right (n := 2) (by decide) spec.he
    simp; lia
  simp [pack, packedZero, unpack, unpackSign_packComponents, Sign.ofBitVec_toBitVec, h0]

/-- Infinities survive packing and unpacking. -/
theorem unpack_pack_infinity (spec : Format) (s : Sign) :
    unpack spec (pack spec (.infinity s)) = .infinity s := by
  simp [pack, packedInfinity, unpack, unpackSign_packComponents, Sign.ofBitVec_toBitVec]

/-- `NaN` survives packing and unpacking. -/
theorem unpack_pack_notANumber (spec : Format) :
    unpack spec (pack spec .notANumber) = .notANumber := by
  have : (1#spec.mantissaBitsWithoutImplicit <<< (spec.mantissaBitsWithoutImplicit - 1)) ≠ 0#_ := by
    rw [ne_eq, ← BitVec.toNat_inj, BitVec.toNat_shiftLeft, BitVec.toNat_zero]
    have := spec.hm
    rw [show (1#spec.mantissaBitsWithoutImplicit).toNat = 1 from
      Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by lia)), Nat.shiftLeft_eq, Nat.one_mul,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by lia))]
    exact Nat.ne_of_gt (Nat.two_pow_pos _)
  simp [pack, packedNaN, unpack, this]

/-- A finite float whose exponent is too large packs to the infinity of its sign. -/
theorem unpack_pack_overflow (spec : Format) (s : Sign) (m : Nat) (e : Int) (hm : 0 < m)
    (ho : 2 ^ spec.exponentBits ≤
      (e + spec.exponentBias + spec.mantissaBitsWithoutImplicit).toNat + 1) :
    unpack spec (pack spec (.finite s m e hm)) = .infinity s := by
  simp [pack, ho, packedInfinity, unpack, unpackSign_packComponents, Sign.ofBitVec_toBitVec]

/-- The exponent of a finite float unpacked from a bit pattern is at most
`2 ^ (exponentBits - 1) - mantissaBits`. -/
theorem exponent_le_of_unpack {spec : Format} {b : BitVec spec.numBits} {s : Sign} {m : Nat}
    {e : Int} {hm : 0 < m} (h : unpack spec b = .finite s m e hm) :
    e + spec.mantissaBits ≤ 2 ^ (spec.exponentBits - 1) := by
  have hB : 2 ^ spec.exponentBits = 2 * 2 ^ (spec.exponentBits - 1) := by
    rw [← Nat.pow_succ']; congr 1; have := spec.he; lia
  have hB2 : 2 ≤ 2 ^ (spec.exponentBits - 1) := by
    have := spec.he
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by lia)
  have hlt := (unpackExponent b).isLt
  simp only [unpack] at h
  split at h
  · split at h <;> cases h
  · rename_i hne
    have hne' : (unpackExponent b).toNat ≠ 2 ^ spec.exponentBits - 1 := by
      intro h'; apply hne; apply BitVec.eq_of_toNat_eq
      rw [h', BitVec.neg_one_eq_allOnes, BitVec.toNat_allOnes]
    split at h
    · split at h
      · cases h
      · cases h
        simp only [Format.exponentBias, Format.mantissaBits]
        lia
    · cases h
      simp only [Format.exponentBias, Format.mantissaBits]
      lia

/-- A canonical float whose packing unpacks to a finite float survives packing and unpacking. -/
theorem unpack_pack_of_isFinite (spec : Format) (r : UnpackedFloat) (hc : Canonical spec r)
    (hf : (unpack spec (pack spec r)).isFinite) : unpack spec (pack spec r) = r := by
  cases r with
  | notANumber => simp [unpack_pack_notANumber, isFinite] at hf
  | infinity s => simp [unpack_pack_infinity, isFinite] at hf
  | zero s => exact unpack_pack_zero spec s
  | finite s m e hm =>
    by_cases ho : 2 ^ spec.exponentBits ≤
        (e + spec.exponentBias + spec.mantissaBitsWithoutImplicit).toNat + 1
    · simp [unpack_pack_overflow spec s m e hm ho, isFinite] at hf
    · exact unpack_pack_finite spec s m e hm hc ho

/-- Packing and unpacking keep infinities and `NaN`, so a finite result comes from a finite
float. -/
theorem isFinite_of_unpack_pack (spec : Format) (r : UnpackedFloat)
    (hf : (unpack spec (pack spec r)).isFinite) : r.isFinite := by
  cases r with
  | notANumber => simp [unpack_pack_notANumber, isFinite] at hf
  | infinity s => simp [unpack_pack_infinity, isFinite] at hf
  | zero s => rfl
  | finite s m e hm => rfl

end Float.Model.UnpackedFloat
