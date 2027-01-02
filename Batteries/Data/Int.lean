/-
Copyright (c) 2025 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Batteries.Data.Nat.Basic
import Batteries.Data.Nat.Lemmas

public section

namespace Int

/--
`testBit m n` returns whether the `(n+1)` least significant bit is `1` or `0`, using the two's
complement convention for negative `m`.
-/
@[expose] def testBit : Int → Nat → Bool
  | ofNat m, n => Nat.testBit m n
  | negSucc m, n => !(Nat.testBit m n)

/--
Construct an integer from a sequence of bits using little endian convention.

The sign is determined using the two's complement convention: the result is negative if and only if
`n > 0` and `f (n-1) = true`.
-/
@[expose] def ofBits (f : Fin n → Bool) :=
  if 2 * Nat.ofBits f < 2 ^ n then
    ofNat (Nat.ofBits f)
  else
    subNatNat (Nat.ofBits f) (2 ^ n)

@[simp] theorem ofBits_zero (f : Fin 0 → Bool) : ofBits f = 0 := by
  simp [ofBits]

@[simp] theorem testBit_ofBits_lt {f : Fin n → Bool} (h : i < n) :
    (ofBits f).testBit i = f ⟨i, h⟩ := by
  simp only [ofBits]
  split
  · simp only [testBit, Nat.testBit_ofBits_lt, h]
  · have hlt := Nat.ofBits_lt_two_pow f
    simp [subNatNat_of_lt hlt, testBit, Nat.sub_sub, Nat.testBit_two_pow_sub_succ hlt, h]

@[simp] theorem testBit_ofBits_ge {f : Fin n → Bool} (h : i ≥ n) :
    (ofBits f).testBit i = decide (ofBits f < 0) := by
  simp only [ofBits]
  split
  · have hge : ¬ ofNat (Nat.ofBits f) < 0 := by rw [Int.not_lt]; exact natCast_nonneg ..
    simp only [testBit, Nat.testBit_ofBits_ge _ _ h, hge, decide_false]
  · have hlt := Nat.ofBits_lt_two_pow f
    have h : 2 ^ n - Nat.ofBits f - 1 < 2 ^ i :=
      Nat.lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right Nat.zero_lt_two h)
    simp [testBit, subNatNat_of_lt hlt, Nat.testBit_lt_two_pow h, negSucc_lt_zero]

theorem testBit_ofBits (f : Fin n → Bool) :
    (ofBits f).testBit i = if h : i < n then f ⟨i, h⟩ else decide (ofBits f < 0) := by
  split <;> simp_all

private theorem testBit_eq_false_of_lt_two_pow {x : Int} (hx : 0 ≤ x) {i : Nat}
    (hi : x < (2 ^ i : Nat)) : x.testBit i = false := by
  cases x with
  | ofNat m => exact Nat.testBit_lt_two_pow (ofNat_lt.mp hi)
  | negSucc m => exact absurd hx (Int.not_le.mpr (negSucc_lt_zero m))

theorem eq_of_testBit_eq {x y : Int} (h : ∀ i, x.testBit i = y.testBit i) : x = y := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => exact congrArg ofNat (Nat.eq_of_testBit_eq h)
    | negSucc b =>
      have ha : a < 2 ^ max a b :=
        Nat.lt_of_le_of_lt (Nat.le_max_left a b) Nat.lt_two_pow_self
      have hb : b < 2 ^ max a b :=
        Nat.lt_of_le_of_lt (Nat.le_max_right a b) Nat.lt_two_pow_self
      have h1 := h (max a b)
      have h2 : (ofNat a).testBit (max a b) = false :=
        testBit_eq_false_of_lt_two_pow (natCast_nonneg a) (ofNat_lt.mpr ha)
      have h3 : (negSucc b).testBit (max a b) = true := by
        change !(b.testBit (max a b)) = true
        rw [Nat.testBit_lt_two_pow hb]; rfl
      rw [h2, h3] at h1
      exact absurd h1 (by decide)
  | negSucc a =>
    cases y with
    | ofNat b =>
      have ha : a < 2 ^ max a b :=
        Nat.lt_of_le_of_lt (Nat.le_max_left a b) Nat.lt_two_pow_self
      have hb : b < 2 ^ max a b :=
        Nat.lt_of_le_of_lt (Nat.le_max_right a b) Nat.lt_two_pow_self
      have h1 := h (max a b)
      have h2 : (negSucc a).testBit (max a b) = true := by
        change !(a.testBit (max a b)) = true
        rw [Nat.testBit_lt_two_pow ha]; rfl
      have h3 : (ofNat b).testBit (max a b) = false :=
        testBit_eq_false_of_lt_two_pow (natCast_nonneg b) (ofNat_lt.mpr hb)
      rw [h2, h3] at h1
      exact absurd h1 (by decide)
    | negSucc b =>
      exact congrArg negSucc (Nat.eq_of_testBit_eq fun i => by
        have hi := h i
        simp only [testBit] at hi
        cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all)

private theorem nat_ofBits_ge_two_pow_of_true {n k : Nat} {f : Fin n → Bool} (hk : k < n)
    (hfk : f ⟨k, hk⟩ = true) : 2 ^ k ≤ Nat.ofBits f := by
  revert hk hfk f k
  induction n with
  | zero =>
    intro k f hk
    exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    intro k f hk hfk
    cases k with
    | zero =>
      have h0 : f 0 = true := hfk
      rw [Nat.ofBits_succ, h0]
      simp
    | succ k =>
      have hk' : k < n := Nat.lt_of_succ_lt_succ hk
      have ih' := ih (f := f ∘ Fin.succ) hk' hfk
      rw [Nat.ofBits_succ]
      change 2 ^ (k + 1) ≤ 2 * Nat.ofBits (f ∘ Fin.succ) + (f 0).toNat
      rw [Nat.pow_succ']
      exact Nat.le_trans (Nat.mul_le_mul_left 2 ih') (Nat.le_add_right _ _)

private theorem nat_ofBits_eq_of_msb_false {m : Nat} {f : Fin (m + 1) → Bool}
    (hmsb : f ⟨m, Nat.lt_succ_self m⟩ = false) :
    Nat.ofBits f = Nat.ofBits (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < m + 1
  · rw [Nat.testBit_ofBits_lt f i hi]
    by_cases him : i < m
    · rw [Nat.testBit_ofBits_lt (n := m)
        (fun j : Fin m => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) i him]
    · have hieq : i = m := by omega
      subst i
      rw [Nat.testBit_ofBits_ge (n := m)
        (fun j : Fin m => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) m (Nat.le_refl m), hmsb]
  · rw [Nat.testBit_ofBits_ge f i (by omega),
      Nat.testBit_ofBits_ge (n := m)
        (fun j : Fin m => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) i (by omega)]

theorem ofBits_nonneg_of_msb_false {m : Nat} {f : Fin (m + 1) → Bool}
    (hmsb : f ⟨m, Nat.lt_succ_self m⟩ = false) : 0 ≤ ofBits f := by
  unfold ofBits
  have hlt : Nat.ofBits f < 2 ^ m := by
    rw [nat_ofBits_eq_of_msb_false hmsb]
    exact Nat.ofBits_lt_two_pow _
  have h2 : 2 * Nat.ofBits f < 2 ^ (m + 1) := by
    rw [Nat.pow_succ']
    omega
  rw [ite_eq_left h2]
  exact natCast_nonneg _

theorem ofBits_neg_of_msb_true {m : Nat} {f : Fin (m + 1) → Bool}
    (hmsb : f ⟨m, Nat.lt_succ_self m⟩ = true) : ofBits f < 0 := by
  unfold ofBits
  have hge : 2 ^ m ≤ Nat.ofBits f :=
    nat_ofBits_ge_two_pow_of_true (Nat.lt_succ_self m) hmsb
  have hnot : ¬ 2 * Nat.ofBits f < 2 ^ (m + 1) := by
    rw [Nat.pow_succ']
    omega
  rw [ite_eq_right hnot]
  have hlt := Nat.ofBits_lt_two_pow f
  rw [subNatNat_of_lt hlt]
  exact negSucc_lt_zero _

theorem ofBits_nonneg_iff {f : Fin n → Bool} :
    0 ≤ ofBits f ↔ ∀ h : 0 < n, f ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩ = false := by
  cases n with
  | zero => simp [ofBits_zero]
  | succ m =>
    have hpos : 0 < m + 1 := Nat.succ_pos m
    constructor
    · intro h _
      cases hmsb : f ⟨m, Nat.lt_succ_self m⟩ with
      | false => simpa using hmsb
      | true => exact absurd h (Int.not_le.mpr (ofBits_neg_of_msb_true hmsb))
    · intro h
      exact ofBits_nonneg_of_msb_false (by simpa using h hpos)

theorem ofBits_neg_iff {f : Fin n → Bool} :
    ofBits f < 0 ↔ ∃ h : 0 < n, f ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩ = true := by
  cases n with
  | zero => simp [ofBits_zero]
  | succ m =>
    have hpos : 0 < m + 1 := Nat.succ_pos m
    constructor
    · intro h
      refine ⟨hpos, ?_⟩
      cases hmsb : f ⟨m, Nat.lt_succ_self m⟩ with
      | true => simpa using hmsb
      | false => exact absurd h (Int.not_lt.mpr (ofBits_nonneg_of_msb_false hmsb))
    · intro ⟨_, hmsb⟩
      exact ofBits_neg_of_msb_true (by simpa using hmsb)

theorem ofBits_eq_ofNat {f : Fin n → Bool} (h : 0 ≤ ofBits f) :
    ofBits f = ofNat (Nat.ofBits f) := by
  unfold ofBits at h ⊢
  split at h
  · next hlt => exact ite_eq_left hlt
  · next hnot =>
    have hlt := Nat.ofBits_lt_two_pow f
    rw [subNatNat_of_lt hlt] at h
    exact absurd h (Int.not_le.mpr (negSucc_lt_zero _))

theorem ofBits_eq_subNatNat {f : Fin n → Bool} (h : ofBits f < 0) :
    ofBits f = subNatNat (Nat.ofBits f) (2 ^ n) := by
  unfold ofBits at h ⊢
  split at h
  · exact absurd h (Int.not_lt.mpr (natCast_nonneg _))
  · next hnot => exact ite_eq_right hnot

theorem ofBits_lt_two_pow (f : Fin n → Bool) : ofBits f < ((2 ^ n : Nat) : Int) := by
  cases n with
  | zero =>
    rw [ofBits_zero]
    decide
  | succ m =>
    by_cases h : 0 ≤ ofBits f
    · rw [ofBits_eq_ofNat h]
      exact ofNat_lt.mpr (Nat.ofBits_lt_two_pow f)
    · exact Int.lt_trans (Int.not_le.mp h) (natCast_pos.mpr (Nat.two_pow_pos (m + 1)))

theorem neg_two_pow_le_ofBits (f : Fin n → Bool) :
    - ((2 ^ (n - 1) : Nat) : Int) ≤ ofBits f := by
  cases n with
  | zero =>
    rw [ofBits_zero]
    decide
  | succ m =>
    by_cases h : 0 ≤ ofBits f
    · have hneg : - ((2 ^ m : Nat) : Int) ≤ 0 := by
        have hpos : (0 : Int) ≤ ((2 ^ m : Nat) : Int) := natCast_nonneg _
        omega
      exact Int.le_trans (by simpa using hneg) h
    · have hlt : ofBits f < 0 := Int.not_le.mp h
      rw [ofBits_eq_subNatNat hlt]
      have hge : 2 ^ m ≤ Nat.ofBits f := by
        rcases (ofBits_neg_iff.mp hlt) with ⟨_, hmsb⟩
        exact nat_ofBits_ge_two_pow_of_true (Nat.lt_succ_self m) (by simpa using hmsb)
      have hlt2 : Nat.ofBits f < 2 ^ (m + 1) := Nat.ofBits_lt_two_pow f
      rw [subNatNat_of_lt hlt2, Int.negSucc_eq, Nat.pred_eq_sub_one]
      have hle1 : 2 ^ (m + 1) - Nat.ofBits f - 1 + 1 ≤ 2 ^ m := by
        rw [Nat.pow_succ']
        have : 0 < 2 ^ (m + 1) - Nat.ofBits f := by omega
        omega
      have hneg : - ((2 ^ m : Nat) : Int) ≤
          - ((2 ^ (m + 1) - Nat.ofBits f - 1 + 1 : Nat) : Int) := by
        rw [Int.neg_le_neg_iff]
        exact ofNat_le.mpr hle1
      exact hneg

theorem neg_two_pow_lt_ofBits (f : Fin n → Bool) : - ((2 ^ n : Nat) : Int) < ofBits f := by
  cases n with
  | zero =>
    rw [ofBits_zero]
    decide
  | succ m =>
    have h1 : - ((2 ^ (m + 1) : Nat) : Int) < - ((2 ^ m : Nat) : Int) := by
      rw [Int.neg_lt_neg_iff]
      exact ofNat_lt.mpr (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self m))
    exact Int.lt_of_lt_of_le h1 (neg_two_pow_le_ofBits f)

theorem ofBits_congr {f g : Fin n → Bool} (h : ∀ i : Fin n, f i = g i) :
    ofBits f = ofBits g := by
  have hfg : f = g := funext h
  subst hfg
  rfl

theorem ofBits_eq_iff {f g : Fin n → Bool} :
    ofBits f = ofBits g ↔ ∀ i : Fin n, f i = g i := by
  constructor
  · intro heq i
    have h := congrArg (fun x => x.testBit i.val) heq
    simpa [testBit_ofBits_lt i.isLt] using h
  · exact ofBits_congr

@[simp] theorem ofBits_all_false (n : Nat) : ofBits (fun _ : Fin n => false) = 0 := by
  cases n with
  | zero => exact ofBits_zero _
  | succ m =>
    apply eq_of_testBit_eq
    intro i
    rw [testBit_ofBits]
    by_cases hi : i < m + 1
    · simp [hi, testBit]
    · have hge : 0 ≤ ofBits (fun _ : Fin (m + 1) => false) :=
        ofBits_nonneg_of_msb_false rfl
      have hnot : ¬ ofBits (fun _ : Fin (m + 1) => false) < 0 := Int.not_lt.mpr hge
      simp [hi, hnot, testBit]

@[simp] theorem ofBits_all_true (n : Nat) :
    ofBits (fun _ : Fin n => true) = if n = 0 then 0 else -1 := by
  cases n with
  | zero => simp
  | succ m =>
    have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
    rw [ite_eq_right hne]
    apply eq_of_testBit_eq
    intro i
    rw [testBit_ofBits]
    have hneg : ofBits (fun _ : Fin (m + 1) => true) < 0 :=
      ofBits_neg_of_msb_true rfl
    have h1 : (-1 : Int).testBit i = true := by
      change !(Nat.zero.testBit i) = true
      simp
    by_cases hi : i < m + 1
    · simp only [dite_eq_left hi]
      rw [h1]
    · simp only [dite_eq_right hi, hneg, decide_true]
      exact h1.symm

theorem ofBits_eq_zero_iff {f : Fin n → Bool} :
    ofBits f = 0 ↔ ∀ i : Fin n, f i = false := by
  rw [← ofBits_all_false n, ofBits_eq_iff]

theorem ofBits_testBit (x : Int) (m : Nat)
    (hlo : - ((2 ^ m : Nat) : Int) ≤ x) (hhi : x < ((2 ^ m : Nat) : Int)) :
    ofBits (fun i : Fin (m + 1) => x.testBit i) = x := by
  by_cases hx : 0 ≤ x
  · have hmsb : x.testBit m = false :=
      testBit_eq_false_of_lt_two_pow hx hhi
    have hnonneg : 0 ≤ ofBits (fun i : Fin (m + 1) => x.testBit i) :=
      ofBits_nonneg_of_msb_false hmsb
    rw [ofBits_eq_ofNat hnonneg]
    cases x with
    | ofNat a =>
      congr 1
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_ofBits]
      by_cases hi : i < m + 1
      · rw [dite_eq_left hi]
        rfl
      · rw [dite_eq_right hi]
        have ha_lt : a < 2 ^ i := Nat.lt_of_lt_of_le (ofNat_lt.mp hhi)
          (Nat.pow_le_pow_right Nat.zero_lt_two (by omega : m ≤ i))
        rw [Nat.testBit_lt_two_pow ha_lt]
    | negSucc a => exact absurd hx (Int.not_le.mpr (negSucc_lt_zero a))
  · have hxneg : x < 0 := Int.not_le.mp hx
    cases x with
    | ofNat a => exact absurd hxneg (Int.not_lt.mpr (natCast_nonneg a))
    | negSucc a =>
      have ha : a < 2 ^ m := by
        have : - (negSucc a) = ((a + 1 : Nat) : Int) := rfl
        omega
      have hmsb : (negSucc a).testBit m = true := by
        change !(a.testBit m) = true
        rw [Nat.testBit_lt_two_pow ha]; rfl
      rw [ofBits_eq_subNatNat (ofBits_neg_of_msb_true hmsb)]
      have ha_pow : a < 2 ^ (m + 1) :=
        Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_succ m))
      have hnat_eq : Nat.ofBits (fun i : Fin (m + 1) => (negSucc a).testBit i) =
          2 ^ (m + 1) - (a + 1) := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_ofBits]
        by_cases hi : i < m + 1
        · rw [dite_eq_left hi, Nat.testBit_two_pow_sub_succ (x := a) ha_pow i]
          simp [hi, testBit]
        · rw [dite_eq_right hi, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
            (Nat.sub_lt (Nat.two_pow_pos (m + 1)) (Nat.succ_pos a))
            (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_of_not_lt hi)))]
      rw [hnat_eq]
      have hsub_eq : subNatNat (2 ^ (m + 1) - (a + 1)) (2 ^ (m + 1)) = negSucc a := by
        have hlt : 2 ^ (m + 1) - (a + 1) < 2 ^ (m + 1) := by
          have := Nat.two_pow_pos (m + 1)
          omega
        rw [subNatNat_of_lt hlt, Int.negSucc_eq, Nat.pred_eq_sub_one]
        have h1 : 2 ^ (m + 1) - (2 ^ (m + 1) - (a + 1)) - 1 = a := by omega
        rw [h1]
        rfl
      exact hsub_eq
