/-
Copyright (c) 2024 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Batteries.Data.BitVec.Basic
public import Batteries.Data.Fin.OfBits
public import Batteries.Data.Int

/-!
# Lemmas about `BitVec`
-/

public section

namespace BitVec

@[simp]
theorem ofNat_pow (w x n : Nat) : BitVec.ofNat w (x ^ n) = BitVec.ofNat w x ^ n := by
  rw [← toNat_inj, toNat_ofNat, toNat_pow, toNat_ofNat, Nat.pow_mod]

@[simp] theorem append_inj_iff {a c : BitVec w} {b d : BitVec v} :
    a ++ b = c ++ d ↔ a = c ∧ b = d := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨rfl, rfl⟩ => rfl⟩
  · simpa [extractLsb'_append_eq_left] using congrArg (extractLsb' v w) h
  · simpa [setWidth_append_eq_right] using congrArg (setWidth v) h

@[simp] theorem toNat_ofFnLEAux (m : Nat) (f : Fin n → Bool) :
    (ofFnLEAux m f).toNat = Nat.ofBits f % 2 ^ m := by
  simp only [ofFnLEAux]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Fin.foldr_succ, toNat_shiftConcat, Nat.shiftLeft_eq, Nat.pow_one, Nat.ofBits_succ, ih,
      ← Nat.mod_add_div (Nat.ofBits (f ∘ Fin.succ)) (2 ^ m), Nat.mul_add 2, Nat.add_right_comm,
      Nat.mul_left_comm, Nat.add_mul_mod_self_left, Nat.mul_comm 2]
    rfl

@[simp] theorem toFin_ofFnLEAux (m : Nat) (f : Fin n → Bool) :
    (ofFnLEAux m f).toFin = Fin.ofNat (2 ^ m) (Nat.ofBits f) := by
  ext; simp

@[simp, grind =] theorem toNat_ofFnLE (f : Fin n → Bool) : (ofFnLE f).toNat = Nat.ofBits f := by
  rw [ofFnLE, toNat_ofFnLEAux, Nat.mod_eq_of_lt (Nat.ofBits_lt_two_pow f)]

@[simp, grind =] theorem toFin_ofFnLE (f : Fin n → Bool) : (ofFnLE f).toFin = Fin.ofBits f := by
  ext; simp

@[simp, grind =] theorem toInt_ofFnLE (f : Fin n → Bool) : (ofFnLE f).toInt = Int.ofBits f := by
  simp only [BitVec.toInt, Int.ofBits, toNat_ofFnLE, Int.subNatNat_eq_coe]; rfl

-- TODO: consider these for global `grind` attributes.
attribute [local grind =] Fin.succ Fin.rev Fin.last Fin.zero_eta

theorem getElem_ofFnLEAux (f : Fin n → Bool) (i) (h : i < n) (h' : i < m) :
    (ofFnLEAux m f)[i] = f ⟨i, h⟩ := by
  simp only [ofFnLEAux]
  induction n generalizing i m with
  | zero => contradiction
  | succ n ih =>
    simp only [Fin.foldr_succ, getElem_shiftConcat]
    cases i with
    | zero => grind
    | succ i => rw [ih] <;> grind

@[simp, grind =] theorem getElem_ofFnLE (f : Fin n → Bool) (i) (h : i < n) :
    (ofFnLE f)[i] = f ⟨i, h⟩ :=
  getElem_ofFnLEAux ..

@[grind =]
theorem getLsb_ofFnLE (f : Fin n → Bool) (i) : (ofFnLE f).getLsb i = f i := by simp

theorem getLsbD_ofFnLE (f : Fin n → Bool) (i) :
    (ofFnLE f).getLsbD i = if h : i < n then f ⟨i, h⟩ else false := by
  grind

@[simp, grind =] theorem getMsb_ofFnLE (f : Fin n → Bool) (i) : (ofFnLE f).getMsb i = f i.rev := by
  grind

@[grind =]
theorem getMsbD_ofFnLE (f : Fin n → Bool) (i) :
    (ofFnLE f).getMsbD i = if h : i < n then f (Fin.rev ⟨i, h⟩) else false := by
  grind

theorem msb_ofFnLE (f : Fin n → Bool) :
    (ofFnLE f).msb = if h : n ≠ 0 then f ⟨n-1, Nat.sub_one_lt h⟩ else false := by
  grind

@[simp, grind =] theorem toNat_ofFnBE (f : Fin n → Bool) :
    (ofFnBE f).toNat = Nat.ofBits (f ∘ Fin.rev) := by
  simp [ofFnBE]; rfl

@[simp, grind =] theorem toFin_ofFnBE (f : Fin n → Bool) :
    (ofFnBE f).toFin = Fin.ofBits (f ∘ Fin.rev) := by
  ext; simp

@[simp, grind =] theorem toInt_ofFnBE (f : Fin n → Bool) :
    (ofFnBE f).toInt = Int.ofBits (f ∘ Fin.rev) := by
  simp [ofFnBE]; rfl

@[simp, grind =] theorem getElem_ofFnBE (f : Fin n → Bool) (i) (h : i < n) :
    (ofFnBE f)[i] = f (Fin.rev ⟨i, h⟩) := by simp [ofFnBE]

@[grind =]
theorem getLsb_ofFnBE (f : Fin n → Bool) (i) : (ofFnBE f).getLsb i = f i.rev := by
  simp

theorem getLsbD_ofFnBE (f : Fin n → Bool) (i) :
    (ofFnBE f).getLsbD i = if h : i < n then f (Fin.rev ⟨i, h⟩) else false := by
  grind

@[simp, grind =] theorem getMsb_ofFnBE (f : Fin n → Bool) (i) : (ofFnBE f).getMsb i = f i := by
  simp [ofFnBE]

@[grind =]
theorem getMsbD_ofFnBE (f : Fin n → Bool) (i) :
    (ofFnBE f).getMsbD i = if h : i < n then f ⟨i, h⟩ else false := by
  grind

@[grind =]
theorem msb_ofFnBE (f : Fin n → Bool) :
    (ofFnBE f).msb = if h : n ≠ 0 then f ⟨0, Nat.zero_lt_of_ne_zero h⟩ else false := by
  grind

/-! ## rotateLeft, rotateRight -/

@[simp] theorem rotateRight_rotateLeft (x : BitVec w) (n : Nat) :
    (x.rotateLeft n).rotateRight n = x := by
  ext i hi
  simp only [getElem_rotateRight, getElem_rotateLeft]
  grind

@[simp] theorem rotateLeft_rotateRight (x : BitVec w) (n : Nat) :
    (x.rotateRight n).rotateLeft n = x := by
  ext i hi
  simp only [getElem_rotateRight, getElem_rotateLeft]
  grind

@[simp] theorem rotateLeft_zero (x : BitVec w) : x.rotateLeft 0 = x := by
  rw [← rotateLeft_mod_eq_rotateLeft, Nat.zero_mod]
  ext i hi
  simp [getElem_rotateLeft]

@[simp] theorem rotateRight_zero (x : BitVec w) : x.rotateRight 0 = x := by
  rw [← rotateRight_mod_eq_rotateRight, Nat.zero_mod]
  ext i hi
  simp [getElem_rotateRight, hi]

private theorem mod_sub_mod_add_mod_sub (w m n : Nat) :
    (w - m % w + (w - n % w)) % w = (w - (m + n) % w) % w := by
  by_cases hw : w = 0
  · subst hw; simp
  · have hw' : 0 < w := Nat.pos_of_ne_zero hw
    have hm : m % w < w := Nat.mod_lt m hw'
    have hn : n % w < w := Nat.mod_lt n hw'
    by_cases hm0 : m % w = 0
    · have hadd : w - m % w + (w - n % w) = w + (w - n % w) := by omega
      have hmn : (m + n) % w = n % w := by rw [Nat.add_mod, hm0, Nat.zero_add, Nat.mod_mod]
      rw [hadd, Nat.add_mod_left, hmn]
    · by_cases hn0 : n % w = 0
      · have hadd : w - m % w + (w - n % w) = (w - m % w) + w := by omega
        have hmn : (m + n) % w = m % w := by rw [Nat.add_mod, hn0, Nat.add_zero, Nat.mod_mod]
        rw [hadd, Nat.add_mod_right, hmn]
      · have hm' : w - m % w < w := by omega
        have hn' : w - n % w < w := by omega
        rw [Nat.add_mod, Nat.mod_eq_of_lt hm', Nat.mod_eq_of_lt hn']
        by_cases hlt : m % w + n % w < w
        · have h1a := Nat.sub_add_cancel (Nat.le_of_lt hm)
          have h1b := Nat.sub_add_cancel (Nat.le_of_lt hn)
          have h2 := Nat.sub_add_cancel (by omega : m % w + n % w ≤ w)
          have hsum : w - m % w + (w - n % w) = w + (w - (m % w + n % w)) := by omega
          have hsum' : (m + n) % w = m % w + n % w := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt hlt]
          rw [hsum, Nat.add_mod_left, hsum']
        · have h1a := Nat.sub_add_cancel (Nat.le_of_lt hm)
          have h1b := Nat.sub_add_cancel (Nat.le_of_lt hn)
          have h2 := Nat.sub_add_cancel (by omega : m % w + n % w - w ≤ w)
          have h3 := Nat.sub_add_cancel (by omega : w ≤ m % w + n % w)
          have hsum : w - m % w + (w - n % w) = w - (m % w + n % w - w) := by omega
          have hsum' : (m + n) % w = m % w + n % w - w := by
            rw [Nat.add_mod, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hsum, hsum']

theorem rotateLeft_rotateLeft (x : BitVec w) (m n : Nat) :
    (x.rotateLeft m).rotateLeft n = x.rotateLeft (m + n) := by
  ext i hi
  have hw' : 0 < w := Nat.zero_lt_of_lt hi
  have hm : m % w < w := Nat.mod_lt m hw'
  have hn : n % w < w := Nat.mod_lt n hw'
  rw [getElem_rotateLeft]
  by_cases hlt : m % w + n % w < w
  · have hsum : (m + n) % w = m % w + n % w := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt hlt]
    by_cases h1 : i < n % w
    · have h2 : ¬ w - n % w + i < m % w := by omega
      have h3 : i < (m + n) % w := by omega
      simp only [getElem_rotateLeft, h1, h2, h3, ↓reduceDIte]
      congr 1; omega
    · have h4 : i < (m + n) % w ↔ i - n % w < m % w := by omega
      by_cases h3 : i - n % w < m % w
      · have h4' : i < (m + n) % w := h4.mpr h3
        simp only [getElem_rotateLeft, h1, h3, h4', ↓reduceDIte]
        congr 1; omega
      · have h4' : ¬ i < (m + n) % w := fun h => h3 (h4.mp h)
        simp only [getElem_rotateLeft, h1, h3, h4', ↓reduceDIte]
        congr 1; omega
  · have hsum : (m + n) % w = m % w + n % w - w := by
      rw [Nat.add_mod, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    by_cases h1 : i < n % w
    · have h3 : i < (m + n) % w ↔ w - n % w + i < m % w := by omega
      by_cases h2 : w - n % w + i < m % w
      · have h3' : i < (m + n) % w := h3.mpr h2
        simp only [getElem_rotateLeft, h1, h2, h3', ↓reduceDIte]
        congr 1; omega
      · have h3' : ¬ i < (m + n) % w := fun h => h2 (h3.mp h)
        simp only [getElem_rotateLeft, h1, h2, h3', ↓reduceDIte]
        congr 1; omega
    · have h4 : ¬ i < (m + n) % w := by omega
      by_cases h2 : i - n % w < m % w
      · simp only [getElem_rotateLeft, h1, h2, h4, ↓reduceDIte]
        congr 1; omega
      · simp only [getElem_rotateLeft, h1, h2, h4, ↓reduceDIte]
        congr 1; omega

theorem rotateRight_eq_rotateLeft (x : BitVec w) (n : Nat) :
    x.rotateRight n = x.rotateLeft (w - n % w) := by
  by_cases h0 : n % w = 0
  · rw [← rotateRight_mod_eq_rotateRight, h0, rotateRight_zero, Nat.sub_zero,
      ← rotateLeft_mod_eq_rotateLeft, Nat.mod_self, rotateLeft_zero]
  · ext i hi
    rw [getElem_rotateRight, getElem_rotateLeft]
    have hw' : 0 < w := Nat.zero_lt_of_lt hi
    have hn : n % w < w := Nat.mod_lt n hw'
    have hlt : w - n % w < w := by omega
    simp only [Nat.mod_eq_of_lt hlt]
    by_cases h1 : i < w - n % w
    · simp only [h1, ↓reduceDIte]
      congr 1; omega
    · simp only [h1, ↓reduceDIte]

theorem rotateLeft_eq_rotateRight (x : BitVec w) (n : Nat) :
    x.rotateLeft n = x.rotateRight (w - n % w) := by
  by_cases hw : w = 0
  · subst hw; ext i hi; omega
  · have hw' : 0 < w := Nat.pos_of_ne_zero hw
    have hn : n % w < w := Nat.mod_lt n hw'
    rw [rotateRight_eq_rotateLeft]
    have hmod : n % w = (w - (w - n % w) % w) % w := by
      by_cases h0 : n % w = 0
      · simp [h0, Nat.mod_self]
      · have hlt : w - n % w < w := by omega
        rw [Nat.mod_eq_of_lt hlt, Nat.sub_sub_self (Nat.le_of_lt hn), Nat.mod_mod]
    rw [← rotateLeft_mod_eq_rotateLeft (r := w - (w - n % w) % w), ← hmod]
    exact rotateLeft_mod_eq_rotateLeft.symm

theorem rotateRight_rotateRight (x : BitVec w) (m n : Nat) :
    (x.rotateRight m).rotateRight n = x.rotateRight (m + n) := by
  rw [rotateRight_eq_rotateLeft, rotateRight_eq_rotateLeft, rotateRight_eq_rotateLeft,
    rotateLeft_rotateLeft, ← rotateLeft_mod_eq_rotateLeft, mod_sub_mod_add_mod_sub,
    rotateLeft_mod_eq_rotateLeft]

theorem rotateLeft_add (x : BitVec w) (m n : Nat) :
    x.rotateLeft (m + n) = (x.rotateLeft m).rotateLeft n :=
  (rotateLeft_rotateLeft x m n).symm

theorem rotateRight_add (x : BitVec w) (m n : Nat) :
    x.rotateRight (m + n) = (x.rotateRight m).rotateRight n :=
  (rotateRight_rotateRight x m n).symm

@[simp] theorem rotateLeft_mul (x : BitVec w) (k : Nat) : x.rotateLeft (w * k) = x := by
  rw [← rotateLeft_mod_eq_rotateLeft, Nat.mul_mod_right]
  exact rotateLeft_zero x

@[simp] theorem rotateRight_mul (x : BitVec w) (k : Nat) : x.rotateRight (w * k) = x := by
  rw [← rotateRight_mod_eq_rotateRight, Nat.mul_mod_right]
  exact rotateRight_zero x

@[simp] theorem rotateLeft_allOnes (n : Nat) : (allOnes w).rotateLeft n = allOnes w := by
  ext i hi
  simp [getElem_rotateLeft]

@[simp] theorem rotateRight_allOnes (n : Nat) : (allOnes w).rotateRight n = allOnes w := by
  ext i hi
  simp [getElem_rotateRight]

private theorem mod_mul_add_decomp (w k n : Nat) :
    n % (w * k) = w * ((n / w) % k) + n % w := by
  have hA : w * k * ((n / w) / k) + n % (w * k) = n := by
    have h1 : w * k * (n / (w * k)) + n % (w * k) = n := Nat.div_add_mod n (w * k)
    have h2 : n / (w * k) = (n / w) / k := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
    rw [h2] at h1
    exact h1
  have hB : w * (k * ((n / w) / k)) = w * k * ((n / w) / k) := by
    rw [← Nat.mul_assoc, Nat.mul_comm w k]
  have hC : w * (k * ((n / w) / k)) + w * ((n / w) % k) = w * (n / w) := by
    rw [← Nat.mul_add, Nat.div_add_mod]
  have hD : w * (n / w) + n % w = n := Nat.div_add_mod n w
  omega

theorem rotateLeft_replicate (k : Nat) (x : BitVec w) (n : Nat) :
    (replicate k x).rotateLeft n = replicate k (x.rotateLeft n) := by
  by_cases hwk : w * k = 0
  · ext i hi; omega
  · ext i hi
    rw [getElem_rotateLeft]
    by_cases hw : w = 0
    · subst hw; simp at hwk
    · have hw' : 0 < w := Nat.pos_of_ne_zero hw
      have hk : 0 < k := Nat.pos_of_ne_zero (fun h0 => hwk (by simp [h0]))
      have hiw : i % w < w := Nat.mod_lt i hw'
      have hnw : n % w < w := Nat.mod_lt n hw'
      have hdecomp_n : n % (w * k) = w * ((n / w) % k) + n % w := mod_mul_add_decomp w k n
      have hi_eq : w * (i / w) + i % w = i := Nat.div_add_mod i w
      have hiq_lt : i / w < k := Nat.div_lt_of_lt_mul (Nat.mul_comm w k ▸ hi)
      have hnq_lt : (n / w) % k < k := Nat.mod_lt (n / w) hk
      simp only [hw, ↓reduceDIte, getElem_replicate, getElem_rotateLeft]
      split
      · next hlt =>
        have hq_le : i / w ≤ (n / w) % k := Nat.le_of_not_lt fun hlt_q => by
          have hmul : w * ((n / w) % k) + w ≤ w * (i / w) := by
            have := Nat.mul_le_mul_left w (by omega : (n / w) % k + 1 ≤ i / w)
            rw [Nat.mul_add, Nat.mul_one] at this
            exact this
          have h1 : n % (w * k) < w * (i / w) := by
            rw [hdecomp_n]
            exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hnw _) hmul
          have h2 : w * (i / w) ≤ i :=
            calc w * (i / w) ≤ w * (i / w) + i % w := Nat.le_add_right _ _
              _ = i := hi_eq
          exact Nat.not_lt.mpr (Nat.le_trans (Nat.le_of_lt h1) h2) hlt
        by_cases hn0 : n % w = 0
        · have hlin : w * k - n % (w * k) + i = w * (k - (n / w) % k + i / w) + i % w := by
            have h1 : w * k - n % (w * k) = w * (k - (n / w) % k) := by
              rw [hdecomp_n, hn0, Nat.add_zero, Nat.mul_sub_left_distrib]
            calc w * k - n % (w * k) + i
                = w * (k - (n / w) % k) + (w * (i / w) + i % w) := by rw [h1, hi_eq]
              _ = w * (k - (n / w) % k + i / w) + i % w := by rw [Nat.mul_add, Nat.add_assoc]
          simp only [hlin, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hiw]
          simp [hn0]
        · have hlin : w * k - n % (w * k) + i =
              w * (k - 1 - (n / w) % k + i / w) + (w - n % w + i % w) := by
            have h1 : w * k - n % (w * k) = w * (k - 1 - (n / w) % k) + (w - n % w) := by
              rw [hdecomp_n]
              have hwk' : w * (k - 1) + w = w * k := by
                rw [← Nat.mul_add_one, Nat.sub_add_cancel hk]
              have hdist : w * (k - 1 - (n / w) % k) =
                  w * (k - 1) - w * ((n / w) % k) := Nat.mul_sub_left_distrib _ _ _
              have hle2 : w * ((n / w) % k) ≤ w * (k - 1) :=
                Nat.mul_le_mul_left w (by omega)
              omega
            calc w * k - n % (w * k) + i
                = w * (k - 1 - (n / w) % k) + (w - n % w) + (w * (i / w) + i % w) := by
                  rw [h1, hi_eq]
              _ = (w * (k - 1 - (n / w) % k) + w * (i / w)) + (w - n % w + i % w) := by omega
              _ = w * (k - 1 - (n / w) % k + i / w) + (w - n % w + i % w) := by rw [Nat.mul_add]
          simp only [hlin, Nat.mul_add_mod_self_left]
          by_cases hlt_r : w - n % w + i % w < w
          · have h1 : i % w < n % w := by omega
            simp [h1, Nat.mod_eq_of_lt hlt_r]
          · have h1 : ¬ i % w < n % w := by omega
            have h2 : w - n % w + i % w = w + (i % w - n % w) := by omega
            simp [h1, h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : i % w - n % w < w)]
      · next hge =>
        have hq_ge : (n / w) % k ≤ i / w := Nat.le_of_not_lt fun hlt_q => by
          have hmul : w * (i / w) + w ≤ w * ((n / w) % k) := by
            have := Nat.mul_le_mul_left w (by omega : i / w + 1 ≤ (n / w) % k)
            rw [Nat.mul_add, Nat.mul_one] at this
            exact this
          have h1 : i < w * ((n / w) % k) :=
            calc i = w * (i / w) + i % w := hi_eq.symm
              _ < w * (i / w) + w := Nat.add_lt_add_left hiw _
              _ ≤ w * ((n / w) % k) := hmul
          exact hge (Nat.lt_of_lt_of_le h1 (by rw [hdecomp_n]; exact Nat.le_add_right _ _))
        by_cases hn0 : n % w = 0
        · have hlin : i - n % (w * k) = w * (i / w - (n / w) % k) + i % w := by
            calc i - n % (w * k)
                = (w * (i / w) + i % w) - w * ((n / w) % k) := by
                  rw [hi_eq, hdecomp_n, hn0, Nat.add_zero]
              _ = (w * (i / w) - w * ((n / w) % k)) + i % w := by
                  have := Nat.mul_le_mul_left w hq_ge; omega
              _ = w * (i / w - (n / w) % k) + i % w := by rw [Nat.mul_sub_left_distrib]
          simp only [hlin, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hiw]
          simp [hn0]
        · by_cases heq_q : i / w = (n / w) % k
          · have hmul : w * ((n / w) % k) + n % w ≤ w * (i / w) + i % w :=
              calc w * ((n / w) % k) + n % w
                  = n % (w * k) := hdecomp_n.symm
                _ ≤ i := Nat.le_of_not_lt hge
                _ = w * (i / w) + i % w := hi_eq.symm
            have h1 : ¬ i % w < n % w := by
              rw [heq_q] at hmul
              omega
            have hlin : i - n % (w * k) = i % w - n % w := by
              calc i - n % (w * k)
                  = (w * (i / w) + i % w) - (w * ((n / w) % k) + n % w) := by
                    rw [hi_eq, hdecomp_n]
                _ = i % w - n % w := by rw [heq_q]; omega
            simp [h1, hlin, Nat.mod_eq_of_lt (by omega : i % w - n % w < w)]
          · have hlt_q : (n / w) % k < i / w := Nat.lt_of_le_of_ne hq_ge (Ne.symm heq_q)
            have hlin : i - n % (w * k) =
                w * (i / w - (n / w) % k - 1) + (w - n % w + i % w) := by
              have h1 : w * (i / w - (n / w) % k - 1) + w =
                  w * (i / w) - w * ((n / w) % k) := by
                rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega), Nat.mul_sub_left_distrib]
              omega
            simp only [hlin, Nat.mul_add_mod_self_left]
            by_cases hlt_r : w - n % w + i % w < w
            · have h1 : i % w < n % w := by omega
              simp [h1, Nat.mod_eq_of_lt hlt_r]
            · have h1 : ¬ i % w < n % w := by omega
              have h2 : w - n % w + i % w = w + (i % w - n % w) := by omega
              simp [h1, h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : i % w - n % w < w)]

theorem rotateRight_replicate (k : Nat) (x : BitVec w) (n : Nat) :
    (replicate k x).rotateRight n = replicate k (x.rotateRight n) := by
  by_cases hwk : w * k = 0
  · ext i hi; omega
  · rw [rotateRight_eq_rotateLeft, rotateRight_eq_rotateLeft, rotateLeft_replicate]
    congr 1
    by_cases hw : w = 0
    · subst hw; simp at hwk
    · have hw' : 0 < w := Nat.pos_of_ne_zero hw
      have hk : 0 < k := Nat.pos_of_ne_zero (fun h0 => hwk (by simp [h0]))
      have hnw : n % w < w := Nat.mod_lt n hw'
      have hdecomp_n : n % (w * k) = w * ((n / w) % k) + n % w := mod_mul_add_decomp w k n
      have hq_lt : (n / w) % k < k := Nat.mod_lt _ hk
      have hmod : (w * k - n % (w * k)) % w = (w - n % w) % w := by
        by_cases hn0 : n % w = 0
        · have hlin : w * k - n % (w * k) = w * (k - (n / w) % k) := by
            rw [hdecomp_n, hn0, Nat.add_zero, Nat.mul_sub_left_distrib]
          rw [hlin, Nat.mul_mod_right, hn0, Nat.sub_zero, Nat.mod_self]
        · have hlin : w * k - n % (w * k) = w * (k - 1 - (n / w) % k) + (w - n % w) := by
            rw [hdecomp_n]
            have hwk' : w * (k - 1) + w = w * k := by
              rw [← Nat.mul_add_one, Nat.sub_add_cancel hk]
            have hdist : w * (k - 1 - (n / w) % k) =
                w * (k - 1) - w * ((n / w) % k) := Nat.mul_sub_left_distrib _ _ _
            have hle2 : w * ((n / w) % k) ≤ w * (k - 1) :=
              Nat.mul_le_mul_left w (by omega)
            omega
          have hlt : w - n % w < w := by omega
          rw [hlin, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]
      calc x.rotateLeft (w * k - n % (w * k))
          = x.rotateLeft ((w * k - n % (w * k)) % w) := rotateLeft_mod_eq_rotateLeft.symm
        _ = x.rotateLeft ((w - n % w) % w) := by rw [hmod]
        _ = x.rotateLeft (w - n % w) := rotateLeft_mod_eq_rotateLeft
