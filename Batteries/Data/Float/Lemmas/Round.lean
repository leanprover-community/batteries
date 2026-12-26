/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

/-!
# Rounding in `Float.Model`

## Shifting extended mantissas

Core's `Float.Model` rounds by shifting an `ExtendedMantissa` right one bit at a time, keeping a
round bit and a sticky bit. Starting from an exact mantissa `M`, after `k` shifts the mantissa is
`M / 2 ^ k`, the round bit is bit `k - 1` of `M`, and the sticky bit says whether a lower bit is
set. The rounded mantissa `R` is then within half a unit of `M / 2 ^ k`:
`R * 2 ^ k ≤ M + 2 ^ k / 2` and `M ≤ R * 2 ^ k + 2 ^ k / 2`.

## Rounding an exact mantissa

`roundWithAccuracy spec s M e .exact` rounds `M * 2 ^ e` to the format `spec`. With `t` the target
exponent of `M * 2 ^ e` and `R` the mantissa rounded at `t`, the result has the value `R * 2 ^ t`
and is in canonical form, provided `e ≤ t` (the rounding only drops bits). `round` first shifts the
mantissa left so that `e ≤ t` always holds.
-/

public section

namespace Float.Model.UnpackedFloat.ExtendedMantissa

/-- Shifting by zero bits does nothing. -/
theorem shiftRight_zero (em : ExtendedMantissa) : em >>> 0 = em := rfl

/-- Shifting by `n + 1` bits shifts by `n` bits, then by one more. -/
theorem shiftRight_succ (em : ExtendedMantissa) (n : Nat) :
    em >>> (n + 1) = shiftRightOne (em >>> n) := rfl

/-- After `n` shifts the mantissa is the old one divided by `2 ^ n`. -/
theorem mantissa_shiftRight (em : ExtendedMantissa) (n : Nat) :
    (em >>> n).mantissa = em.mantissa / 2 ^ n := by
  induction n with
  | zero => simp [shiftRight_zero]
  | succ n ih =>
    rw [shiftRight_succ]
    simp only [shiftRightOne, ih, Nat.pow_succ, Nat.div_div_eq_div_mul]

/-- After `n + 1` shifts the round bit is bit `n` of the old mantissa. -/
theorem roundBit_shiftRight_succ (em : ExtendedMantissa) (n : Nat) :
    (em >>> (n + 1)).roundBit = (em.mantissa / 2 ^ n % 2 != 0) := by
  rw [shiftRight_succ]; simp only [shiftRightOne, mantissa_shiftRight]

/-- Starting from an exact mantissa `M`, after `n + 1` shifts the sticky bit says whether
`M % 2 ^ n ≠ 0`. -/
theorem stickyBit_shiftRight_succ_exact (M n : Nat) :
    (ofMantissaAndAccuracy M .exact >>> (n + 1)).stickyBit = (M % 2 ^ n != 0) := by
  induction n with
  | zero =>
    simp [shiftRight_succ, shiftRight_zero, shiftRightOne, ofMantissaAndAccuracy, Nat.mod_one]
  | succ n ih =>
    rw [shiftRight_succ]
    simp only [shiftRightOne, ih, roundBit_shiftRight_succ]
    have := Nat.mod_pow_succ (b := 2) (x := M) (k := n)
    simp only [ofMantissaAndAccuracy] at *
    cases h : M / 2 ^ n % 2 == 0 <;> simp_all <;> grind

/-- Starting from an exact mantissa `M`, after `k` shifts the rounded mantissa `R` is within half
a unit of `M / 2 ^ k`. -/
theorem roundedMantissa_shiftRight_exact (M k : Nat) :
    ((ofMantissaAndAccuracy M .exact) >>> k).roundedMantissa * 2 ^ k ≤ M + 2 ^ k / 2 ∧
    M ≤ ((ofMantissaAndAccuracy M .exact) >>> k).roundedMantissa * 2 ^ k + 2 ^ k / 2 := by
  cases k with
  | zero =>
    simp [shiftRight_zero, roundedMantissa, accuracy, ofMantissaAndAccuracy,
      Accuracy.roundToNearestEven]
  | succ k =>
    have hm := mantissa_shiftRight (ofMantissaAndAccuracy M .exact) (k + 1)
    have hr := roundBit_shiftRight_succ (ofMantissaAndAccuracy M .exact) k
    have hs := stickyBit_shiftRight_succ_exact M k
    generalize ofMantissaAndAccuracy M .exact >>> (k + 1) = em at hm hr hs ⊢
    obtain ⟨q, b, s⟩ := em
    simp only [ofMantissaAndAccuracy] at hm hr hs
    have h1 := Nat.mod_pow_succ (b := 2) (x := M) (k := k)
    have h2 := Nat.div_add_mod M (2 ^ (k + 1))
    have h3 : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
    have h4 : M / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by decide)
    have h5 : M % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    rw [h3]
    subst hm
    have h6 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ ..
    cases b <;> cases s <;>
      simp only [roundedMantissa, accuracy, Accuracy.roundToNearestEven] at * <;>
      (rw [h6] at h2 ⊢; rw [h6] at h3
       have h7 := Nat.mod_two_eq_zero_or_one (M / (2 ^ k * 2))
       generalize M / (2 ^ k * 2) = q at *
       generalize M / 2 ^ k % 2 = b at *
       generalize M % 2 ^ k = s at *
       generalize 2 ^ k = P at *
       rcases h7 with h7 | h7 <;> rw [h7] at * <;> grind)

/-- Rounding after `k` shifts gives `M / 2 ^ k` or one more. -/
theorem div_le_roundedMantissa_shiftRight_exact (M k : Nat) :
    M / 2 ^ k ≤ ((ofMantissaAndAccuracy M .exact) >>> k).roundedMantissa ∧
    ((ofMantissaAndAccuracy M .exact) >>> k).roundedMantissa ≤ M / 2 ^ k + 1 := by
  have ⟨h1, h2⟩ := roundedMantissa_shiftRight_exact M k
  generalize ((ofMantissaAndAccuracy M .exact) >>> k).roundedMantissa = R at *
  have hP := Nat.two_pow_pos k
  have h3 := Nat.div_add_mod M (2 ^ k)
  have h4 := Nat.mod_lt M hP
  have h5 : 2 ^ k / 2 < 2 ^ k := Nat.div_lt_self hP (by decide)
  generalize M / 2 ^ k = q at *
  generalize M % 2 ^ k = r at *
  generalize 2 ^ k = P at *
  constructor
  · apply Nat.le_of_lt_succ
    apply Nat.lt_of_mul_lt_mul_right (a := P)
    grind
  · apply Nat.le_of_lt_succ
    apply Nat.lt_of_mul_lt_mul_right (a := P)
    grind

/-- Shifting by `n + 1` bits shifts by one bit, then by `n` more. -/
theorem shiftRight_succ' (em : ExtendedMantissa) (n : Nat) :
    em >>> (n + 1) = shiftRightOne em >>> n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [shiftRight_succ, ih]; rfl

/-- Shifting by `n + 2` bits shifts by two bits, then by `n` more. -/
theorem shiftRight_add_two (em : ExtendedMantissa) (n : Nat) :
    em >>> (n + 2) = (em >>> 2) >>> n := by
  rw [shiftRight_succ', shiftRight_succ']; rfl

/-- The offset that encodes an accuracy in two extra exact bits: an approximation `M` with
accuracy `acc` has the same residual bits as the exact mantissa `4 * M + acc.offset` shifted right
by two. -/
@[expose] def _root_.Float.Model.UnpackedFloat.Accuracy.offset : Accuracy → Nat
  | .exact => 0
  | .inexact .lt => 1
  | .inexact .eq => 2
  | .inexact .gt => 3

/-- The offset is less than `4`. -/
theorem _root_.Float.Model.UnpackedFloat.Accuracy.offset_lt (acc : Accuracy) : acc.offset < 4 := by
  rcases acc with _ | (_ | _ | _) <;> simp [Accuracy.offset]

/-- An inexact accuracy is two more exact bits: `M` with accuracy `acc` is the exact mantissa
`4 * M + acc.offset` shifted right by two. -/
theorem ofMantissaAndAccuracy_eq_shiftRight_two (M : Nat) (acc : Accuracy) :
    ofMantissaAndAccuracy M acc = ofMantissaAndAccuracy (4 * M + acc.offset) .exact >>> 2 := by
  rcases acc with _ | (_ | _ | _) <;>
    simp only [ofMantissaAndAccuracy, Accuracy.offset, shiftRight_succ, shiftRight_zero,
      shiftRightOne, mk.injEq] <;> refine ⟨by lia, ?_, ?_⟩ <;> grind

/-- After `k` shifts of `M` with accuracy `acc`, the rounded mantissa is that of the exact
mantissa `4 * M + acc.offset` after `k + 2` shifts. -/
theorem roundedMantissa_shiftRight_eq (M : Nat) (acc : Accuracy) (k : Nat) :
    (ofMantissaAndAccuracy M acc >>> k).roundedMantissa =
      (ofMantissaAndAccuracy (4 * M + acc.offset) .exact >>> (k + 2)).roundedMantissa := by
  rw [shiftRight_add_two, ← ofMantissaAndAccuracy_eq_shiftRight_two]

end Float.Model.UnpackedFloat.ExtendedMantissa

namespace Float.Model

/-- A format has at least two mantissa bits, counting the implicit one. -/
theorem Format.two_le_mantissaBits (spec : Format) : 2 ≤ spec.mantissaBits := by
  have := spec.hm; simp only [Format.mantissaBits]; lia

/-- The target exponent is never below the minimum exponent. -/
theorem Format.minExponent_le_targetExponent (spec : Format) (T : Int) :
    spec.minExponent ≤ spec.targetExponent T := Int.le_max_right ..

namespace UnpackedFloat
open ExtendedMantissa

/-- Rounding `M * 2 ^ e` with `e ≤ t`, where `t` is the target exponent: with `R` the mantissa
rounded after `k = t - e` shifts, the result is the zero of sign `s` when `R = 0`, and otherwise a
canonical finite float of sign `s` whose value `F * 2 ^ E` is `R * 2 ^ t`. -/
theorem roundWithAccuracy_exact (spec : Format) (s : Sign) (M : Nat) (e : Int) (hM : 0 < M)
    (t : Int) (ht : spec.targetExponent (totalExponent M e) = t) (he : e ≤ t)
    (k : Nat) (hk : (t - e).toNat = k)
    (R : Nat) (hR : (ofMantissaAndAccuracy M .exact >>> k).roundedMantissa = R) :
    match roundWithAccuracy spec s M e .exact with
    | .zero s' => s' = s ∧ R = 0
    | .finite s' F E _ => s' = s ∧ t ≤ E ∧ F * 2 ^ (E - t).toNat = R ∧
        E = spec.targetExponent (totalExponent F E)
    | _ => False := by
  have hp := spec.two_le_mantissaBits
  have ht' : t = max ((M.log2 : Int) + 1 + e - spec.mantissaBits) spec.minExponent := ht.symm
  have hL1 := Nat.lt_log2_self (n := M)
  have hL2 := Nat.log2_self_le (Nat.ne_of_gt hM)
  have hk' : (k : Int) = t - e := by rw [← hk]; exact Int.toNat_of_nonneg (by lia)
  have ⟨hR1, hR2⟩ := div_le_roundedMantissa_shiftRight_exact M k
  rw [hR] at hR1 hR2
  have hRp : R ≤ 2 ^ spec.mantissaBits := by
    have : M / 2 ^ k < 2 ^ spec.mantissaBits := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← Nat.pow_add]
      exact Nat.lt_of_lt_of_le hL1 (Nat.pow_le_pow_right (by decide) (by lia))
    lia
  have hRn : (M.log2 : Int) + 1 + e - spec.mantissaBits ≥ spec.minExponent →
      2 ^ (spec.mantissaBits - 1) ≤ R := by
    intro hn
    have : 2 ^ (spec.mantissaBits - 1) ≤ M / 2 ^ k := by
      rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos k), ← Nat.pow_add]
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by lia)) hL2
    lia
  simp only [roundWithAccuracy, shiftToTargetExponent, shiftToExponent, mantissa_shiftRight]
  have he' : e + (k : Int) = t := by lia
  simp only [ofMantissaAndAccuracy] at hR
  simp only [ht, hk, he', ofMantissaAndAccuracy, hR]
  have hmin := spec.minExponent_le_targetExponent (totalExponent M e)
  rw [ht] at hmin
  by_cases hRe : R = 2 ^ spec.mantissaBits
  · -- the rounded mantissa overflowed to `2 ^ p`: one more exact shift
    have hk2 : (spec.targetExponent (totalExponent R t) - t).toNat = 1 := by
      simp only [Format.targetExponent, totalExponent, hRe, Nat.log2_two_pow]; lia
    have hF : R / 2 ^ 1 = 2 ^ (spec.mantissaBits - 1) := by
      have : 2 ^ spec.mantissaBits = 2 ^ (spec.mantissaBits - 1) * 2 := by
        rw [← Nat.pow_succ]; congr 1; lia
      rw [hRe, Nat.pow_one, this, Nat.mul_div_cancel _ (by decide)]
    have hF0 : 2 ^ (spec.mantissaBits - 1) ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos _)
    simp only [hk2, hF, hF0, ↓reduceDIte]
    refine ⟨trivial, by lia, ?_, ?_⟩
    · have : ((t + ((1 : Nat) : Int)) - t).toNat = 1 := by lia
      rw [this, hRe, Nat.pow_one, ← Nat.pow_succ]; congr 1; lia
    · simp only [Format.targetExponent, totalExponent, Nat.log2_two_pow]; lia
  · have hk2 : (spec.targetExponent (totalExponent R t) - t).toNat = 0 := by
      simp only [Format.targetExponent, totalExponent]
      by_cases h0 : R = 0
      · simp only [h0, Nat.log2_zero]; grind
      · have := (Nat.log2_lt h0).2 (Nat.lt_of_le_of_ne hRp hRe); grind
    simp only [hk2, Nat.pow_zero, Nat.div_one]
    by_cases h0 : R = 0
    · simp [h0]
    · simp only [h0, ↓reduceDIte]
      refine ⟨trivial, by lia, by simp, ?_⟩
      simp only [Format.targetExponent, totalExponent]
      by_cases hn : (M.log2 : Int) + 1 + e - spec.mantissaBits ≥ spec.minExponent
      · have h1 := hRn hn
        have h2 : R.log2 = spec.mantissaBits - 1 :=
          Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.log2_lt h0).2 (by
            have : spec.mantissaBits - 1 + 1 = spec.mantissaBits := by lia
            rw [Nat.succ_eq_add_one, this]; lia))) ((Nat.le_log2 h0).2 h1)
        rw [h2]; grind
      · have := (Nat.log2_lt h0).2 (Nat.lt_of_le_of_ne hRp hRe); grind

/-- The left shift in `round` keeps the total exponent, so the target exponent is unchanged. -/
theorem totalExponent_shiftLeft (M d : Nat) (e : Int) (hM : 0 < M) :
    totalExponent (M <<< d) (e - d) = totalExponent M e := by
  simp only [totalExponent, Nat.shiftLeft_eq]
  have : (M * 2 ^ d).log2 = M.log2 + d := by
    have h0 : M * 2 ^ d ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hM (Nat.two_pow_pos d))
    apply Nat.le_antisymm
    · apply Nat.le_of_lt_succ
      rw [Nat.log2_lt h0]
      calc M * 2 ^ d < 2 ^ (M.log2 + 1) * 2 ^ d :=
            Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (Nat.two_pow_pos d)
        _ = 2 ^ (M.log2 + d).succ := by rw [← Nat.pow_add]; congr 1; lia
    · rw [Nat.le_log2 h0, Nat.pow_add]
      exact Nat.mul_le_mul_right _ (Nat.log2_self_le (Nat.ne_of_gt hM))
  rw [this]; lia

/-- `round` is `roundWithAccuracy` after a left shift that brings the exponent down to the target
exponent, when it is above it. -/
theorem round_eq (spec : Format) (s : Sign) (M : Nat) (e : Int) :
    round spec s M e = roundWithAccuracy spec s (M <<< (e - spec.targetExponent
      (totalExponent M e)).toNat) (e - (e - spec.targetExponent (totalExponent M e)).toNat)
      .exact := rfl

/-- `4 * M + c` with `c < 4` has two more bits than a positive `M`. -/
theorem log2_four_mul_add (M c : Nat) (hM : 0 < M) (hc : c < 4) :
    (4 * M + c).log2 = M.log2 + 2 := by
  have h0 : 4 * M + c ≠ 0 := by lia
  have hL1 := Nat.lt_log2_self (n := M)
  have hL2 := Nat.log2_self_le (Nat.ne_of_gt hM)
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.log2_lt h0, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
    rw [Nat.pow_succ] at hL1; lia
  · rw [Nat.le_log2 h0, Nat.pow_succ, Nat.pow_succ]; lia

/-- Two extra exact bits leave the target exponent unchanged, as long as rounding only drops
bits. -/
theorem targetExponent_four_mul_add (spec : Format) (M c : Nat) (e : Int) (hc : c < 4)
    (hN : 0 < 4 * M + c) (he : e ≤ spec.targetExponent (totalExponent M e)) :
    spec.targetExponent (totalExponent (4 * M + c) (e - 2)) =
      spec.targetExponent (totalExponent M e) := by
  have hp := spec.two_le_mantissaBits
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    have hc' : c.log2 ≤ 1 := by
      apply Nat.le_of_lt_succ; rw [Nat.log2_lt (by lia)]; lia
    simp only [Format.targetExponent, totalExponent, Nat.mul_zero, Nat.zero_add,
      Nat.log2_zero] at he ⊢
    lia
  · simp only [Format.targetExponent, totalExponent, log2_four_mul_add M c hM hc]
    lia

/-- Rounding `M` with accuracy `acc` is rounding the exact mantissa `4 * M + acc.offset` two bits
further down, as long as rounding only drops bits. -/
theorem roundWithAccuracy_eq_exact (spec : Format) (s : Sign) (M : Nat) (e : Int) (acc : Accuracy)
    (hN : 0 < 4 * M + acc.offset) (he : e ≤ spec.targetExponent (totalExponent M e)) :
    roundWithAccuracy spec s M e acc =
      roundWithAccuracy spec s (4 * M + acc.offset) (e - 2) .exact := by
  have ht := targetExponent_four_mul_add spec M acc.offset e acc.offset_lt hN he
  have hs : shiftToTargetExponent spec M e acc =
      shiftToTargetExponent spec (4 * M + acc.offset) (e - 2) .exact := by
    simp only [shiftToTargetExponent, shiftToExponent, ht]
    generalize spec.targetExponent (totalExponent M e) = t at he
    have hk : (t - (e - 2)).toNat = (t - e).toNat + 2 := by lia
    rw [hk, ExtendedMantissa.shiftRight_add_two,
      ← ExtendedMantissa.ofMantissaAndAccuracy_eq_shiftRight_two]
    congr 1; lia
  simp only [roundWithAccuracy]; rw [hs]

end UnpackedFloat
end Float.Model
