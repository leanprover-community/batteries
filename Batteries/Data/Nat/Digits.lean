/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

import Batteries.Tactic.Init

/-!
# Digits

Conversions between natural numbers and big-endian or little-endian lists of digits in a given
base. The digits are represented as elements of `Fin base`.

The definitions are simple specifications. They are replaced at runtime, using `csimp`, by
divide-and-conquer implementations, which are subquadratic when combined with the subquadratic
multiplication and division of `Nat`.
-/

namespace Nat

/--
Construct a natural number from a big-endian list of digits in the given base:
```
ofFinDigits (base := 10) [2,3,4] = 234 -- 2*10^2 + 3*10^1 + 4*10^0
ofFinDigits (base := 2) [0,1,0,0] = 4 -- 0*2^3 + 1*2^2 + 0*2^1 + 0*2^0
ofFinDigits (base := b) [] = 0 -- any base, including "base 0" and "base 1"
```
There are no valid inputs other than `[]` in "base 0". In "base 1", the only valid digit is `0`
and therefore `ofFinDigits (base := 1) l = 0`.
-/
@[expose] public def ofFinDigits (l : List (Fin base)) : Nat :=
  l.foldl (fun n d => n * base + d.val) 0

/--
Construct a natural number from a little-endian list of digits in the given base:
```
ofFinDigitsRev (base := 10) [4,3,2] = 234 -- 2*10^2 + 3*10^1 + 4*10^0
ofFinDigitsRev (base := 2) [0,0,1,0] = 4 -- 0*2^3 + 1*2^2 + 0*2^1 + 0*2^0
ofFinDigitsRev (base := b) [] = 0 -- any base, including "base 0" and "base 1"
```
There are no valid inputs other than `[]` in "base 0". In "base 1", the only valid digit is `0`
and therefore `ofFinDigitsRev (base := 1) l = 0`.
-/
@[expose] public def ofFinDigitsRev (l : List (Fin base)) : Nat :=
  l.foldr (fun d n => n * base + d.val) 0

/--
The `prec` least significant digits of `n` in the given `base`, listed in big-endian order.

Only "base 0" is invalid, this is ensured by a `NeZero base` instance. In "base 1" the result is
always a list of `0`s with length `prec`.
```
toFinDigitsFixed 123 10 3 = ([1,2,3] : List (Fin 10))
toFinDigitsFixed 123 10 2 = ([2,3] : List (Fin 10))
toFinDigitsFixed 4 2 4 = ([0,1,0,0] : List (Fin 2))
toFinDigitsFixed 12345 1 5 = ([0,0,0,0,0] : List (Fin 1))
```
-/
@[expose] public def toFinDigitsFixed (n base prec : Nat) [NeZero base] : List (Fin base) :=
  match prec with
  | 0 => []
  | prec+1 => toFinDigitsFixed (n / base) base prec ++ [Fin.ofNat base n]

/--
The `prec` least significant digits of `n` in the given `base`, listed in little-endian order.

Only "base 0" is invalid, this is ensured by a `NeZero base` instance. In "base 1" the result is
always a list of `0`s with length `prec`.
```
toFinDigitsFixedRev 123 10 3 = ([3,2,1] : List (Fin 10))
toFinDigitsFixedRev 123 10 2 = ([3,2] : List (Fin 10))
toFinDigitsFixedRev 4 2 4 = ([0,0,1,0] : List (Fin 2))
toFinDigitsFixedRev 12345 1 5 = ([0,0,0,0,0] : List (Fin 1))
```
-/
@[expose] public def toFinDigitsFixedRev (n base prec : Nat) [NeZero base] : List (Fin base) :=
  match prec with
  | 0 => []
  | prec+1 => Fin.ofNat base n :: toFinDigitsFixedRev (n / base) base prec

/--
Big-endian list of digits of a natural number `n` in a given `base`.

When `n` is zero, the result is the empty list. Otherwise, the most significant digit is nonzero.
The base should be at least 2, the result is always the empty list in "base 0" and "base 1".
```
toFinDigits 123 10 = ([1,2,3] : List (Fin 10))
toFinDigits 4 2 = ([1,0,0] : List (Fin 2))
toFinDigits 0 12345 = ([] : List (Fin 12345))
```
-/
public def toFinDigits (n base : Nat) : List (Fin base) :=
  if h : n = 0 ∨ base < 2 then [] else
    have : NeZero base := ⟨by omega⟩
    toFinDigits (n / base) base ++ [Fin.ofNat base n]
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

/--
Little-endian list of digits of a natural number `n` in a given `base`.

When `n` is zero, the result is the empty list. Otherwise, the most significant digit is nonzero.
The base should be at least 2, the result is always the empty list in "base 0" and "base 1".
```
toFinDigitsRev 123 10 = ([3,2,1] : List (Fin 10))
toFinDigitsRev 4 2 = ([0,0,1] : List (Fin 2))
toFinDigitsRev 0 12345 = ([] : List (Fin 12345))
```
-/
public def toFinDigitsRev (n base : Nat) : List (Fin base) :=
  if h : n = 0 ∨ base < 2 then [] else
    have : NeZero base := ⟨by omega⟩
    Fin.ofNat base n :: toFinDigitsRev (n / base) base
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

/-! ## Lemmas -/

public theorem toFinDigitsRev_eq_reverse_toFinDigits (n : Nat) :
    n.toFinDigitsRev base = (n.toFinDigits base).reverse := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [toFinDigitsRev, toFinDigits]
    if h : n = 0 ∨ base < 2 then
      rw [dite_eq_left h, dite_eq_left h, List.reverse_nil]
    else
      rw [dite_eq_right h, dite_eq_right h, List.reverse_append,
        ih _ (Nat.div_lt_self (by omega) (by omega))]
      rfl

public theorem toFinDigitsFixedRev_eq_reverse_toFinDigitsFixed [NeZero base] (n : Nat) :
    n.toFinDigitsFixedRev base prec = (n.toFinDigitsFixed base prec).reverse := by
  induction prec generalizing n with
  | zero => rfl
  | succ prec ih => simp [toFinDigitsFixedRev, toFinDigitsFixed, ih]

public theorem ofFinDigitsRev_eq_ofFinDigits_reverse (l : List (Fin base)) :
    ofFinDigitsRev l = ofFinDigits l.reverse := by
  simp [ofFinDigitsRev, ofFinDigits, List.foldl_reverse]

@[simp] public theorem ofFinDigits_nil : ofFinDigits (base := base) [] = 0 := rfl

public theorem ofFinDigits_append {l₁ l₂ : List (Fin base)} :
    ofFinDigits (l₁ ++ l₂) = ofFinDigits l₁ * base ^ l₂.length + ofFinDigits l₂ := by
  suffices ∀ n, l₂.foldl (fun n d => n * base + d.val) n
      = n * base ^ l₂.length + l₂.foldl (fun n d => n * base + d.val) 0 by
    rw [ofFinDigits, List.foldl_append, this]; rfl
  induction l₂ with
  | nil => simp
  | cons d l ih =>
    intro n
    simp only [List.foldl_cons, List.length_cons, Nat.zero_mul, Nat.zero_add]
    rw [ih, ih d, Nat.pow_succ', Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

@[simp] public theorem ofFinDigits_cons {l : List (Fin base)} :
    ofFinDigits (d :: l) = d * base ^ l.length + ofFinDigits l := by
  rw [← List.singleton_append, ofFinDigits_append]; simp [ofFinDigits]

@[simp] public theorem toFinDigitsFixed_zero [NeZero base] :
    toFinDigitsFixed n base 0 = [] := rfl

@[simp] public theorem toFinDigitsFixed_succ [NeZero base] :
    toFinDigitsFixed n base (prec+1) =
      toFinDigitsFixed (n / base) base prec ++ [Fin.ofNat base n] := rfl

@[simp] public theorem length_toFinDigitsFixed [NeZero base] :
    (toFinDigitsFixed n base prec).length = prec := by
  induction prec generalizing n with simp [*]

@[simp] public theorem ofFinDigits_toFinDigitsFixed [NeZero base] :
    ofFinDigits (toFinDigitsFixed n base prec) = n % base ^ prec := by
  induction prec generalizing n with
  | zero => simp [Nat.mod_one, ofFinDigits]
  | succ prec ih =>
    simp only [toFinDigitsFixed_succ, ofFinDigits_append, ih, List.length_singleton,
      ofFinDigits_cons, List.length_nil, Nat.pow_zero, Nat.mul_one, ofFinDigits_nil, Nat.add_zero,
      Fin.val_ofNat, Nat.pow_succ']
    rw [Nat.mod_mul, Nat.add_comm, Nat.mul_comm]

public theorem toFinDigitsFixed_add [NeZero base] : toFinDigitsFixed n base (prec + k) =
    toFinDigitsFixed (n / base ^ k) base prec ++ toFinDigitsFixed (n % base ^ k) base k := by
  induction k generalizing n with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [← Nat.add_assoc, toFinDigitsFixed_succ, ih, toFinDigitsFixed_succ, List.append_assoc,
      Nat.pow_succ', Nat.div_div_eq_div_mul, Nat.mod_mul_right_div_self]
    congr 3
    ext; simp [Nat.mod_mul_right_mod]

public theorem toFinDigits_zero : toFinDigits 0 base = [] := by
  rw [toFinDigits, dite_eq_left (.inl rfl)]

public theorem toFinDigits_of_ne_zero (h : 2 ≤ base) [NeZero base] (hn : n ≠ 0) :
    toFinDigits n base = toFinDigits (n / base) base ++ [Fin.ofNat base n] := by
  rw [toFinDigits, dite_eq_right (by omega)]

@[simp] public theorem ofFinDigits_toFinDigits (h : 2 ≤ base) :
    ofFinDigits (toFinDigits n base) = n := by
  have : NeZero base := ⟨by omega⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    if hn : n = 0 then
      rw [hn, toFinDigits_zero, ofFinDigits_nil]
    else
      rw [toFinDigits_of_ne_zero h hn, ofFinDigits_append, ih _ (Nat.div_lt_self (by omega) h)]
      simp [Nat.div_add_mod']

public theorem toFinDigits_eq_append (h : 2 ≤ base) [NeZero base] (hk : base ^ k ≤ n) :
    toFinDigits n base =
      toFinDigits (n / base ^ k) base ++ toFinDigitsFixed (n % base ^ k) base k := by
  induction k generalizing n with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    have hn : n ≠ 0 := Nat.ne_of_gt <| Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) hk
    have hk : base ^ k ≤ n / base := by
      rw [Nat.le_div_iff_mul_le (by omega), ← Nat.pow_succ]; exact hk
    rw [toFinDigits_of_ne_zero h hn, ih hk, toFinDigitsFixed_succ, List.append_assoc,
      Nat.pow_succ', Nat.div_div_eq_div_mul, Nat.mod_mul_right_div_self]
    congr 3
    ext; simp [Nat.mod_mul_right_mod]

/-- In "base 0" and "base 1", the only valid digits are zeros and `ofFinDigits` is always `0`. -/
public theorem ofFinDigits_of_le_one (h : base ≤ 1) {l : List (Fin base)} :
    ofFinDigits l = 0 := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    have : d.val = 0 := by have := d.isLt; omega
    simp [ih, this]

/-- In "base 1", `toFinDigitsFixed` is a list of zeros. -/
public theorem toFinDigitsFixed_one : toFinDigitsFixed n 1 prec = List.replicate prec 0 := by
  induction prec generalizing n with
  | zero => rfl
  | succ prec ih =>
    rw [toFinDigitsFixed_succ, ih, List.replicate_succ']
    congr 2; exact Fin.ext (Nat.mod_one _)

public theorem ofFinDigits_lt_pow {l : List (Fin base)} : ofFinDigits l < base ^ l.length := by
  induction l with
  | nil => simp
  | cons d l ih =>
    rw [ofFinDigits_cons, List.length_cons, Nat.pow_succ']
    calc d * base ^ l.length + ofFinDigits l
      _ < d * base ^ l.length + base ^ l.length := Nat.add_lt_add_left ih _
      _ = (d + 1) * base ^ l.length := by rw [Nat.succ_mul]
      _ ≤ base * base ^ l.length := Nat.mul_le_mul_right _ d.isLt

@[simp] public theorem toFinDigitsFixed_ofFinDigits [NeZero base] {l : List (Fin base)} :
    toFinDigitsFixed (ofFinDigits l) base l.length = l := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    have hlt := ofFinDigits_lt_pow (l := l)
    have hpos : 0 < base ^ l.length := Nat.pow_pos (Nat.pos_of_ne_zero (NeZero.ne base))
    have hdiv : (d * base ^ l.length + ofFinDigits l) / base ^ l.length = d := by
      rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, Nat.add_zero]
    have hmod : (d * base ^ l.length + ofFinDigits l) % base ^ l.length = ofFinDigits l := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [ofFinDigits_cons, List.length_cons, Nat.add_comm l.length 1, toFinDigitsFixed_add, hdiv,
      hmod, ih]
    simp [Nat.div_eq_of_lt d.isLt]

/-- In "base 0" and "base 1", `toFinDigits` is always the empty list. -/
public theorem toFinDigits_of_lt_two (h : base < 2) : toFinDigits n base = [] := by
  rw [toFinDigits, dite_eq_left (.inr h)]

@[simp] public theorem toFinDigits_eq_nil_iff : toFinDigits n base = [] ↔ n = 0 ∨ base < 2 := by
  constructor
  · intro h
    rw [toFinDigits] at h
    split at h
    · assumption
    · simp at h
  · intro h
    rw [toFinDigits, dite_eq_left h]

/-- The most significant digit of `toFinDigits n base` is nonzero. -/
public theorem toFinDigits_head?_ne_zero : ∀ d ∈ (toFinDigits n base).head?, d.val ≠ 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    if hn : n = 0 ∨ base < 2 then
      simp [toFinDigits_eq_nil_iff.2 hn]
    else
      have h : 2 ≤ base := by omega
      have : NeZero base := ⟨by omega⟩
      have hn : n ≠ 0 := by omega
      rw [toFinDigits_of_ne_zero h hn]
      intro d hd
      rw [List.head?_append] at hd
      cases hq : (toFinDigits (n / base) base).head? with
      | some a =>
        rw [hq, Option.some_or, Option.mem_def, Option.some_inj] at hd
        exact hd ▸ ih _ (Nat.div_lt_self (by omega) h) a hq
      | none =>
        rw [List.head?_eq_none_iff, toFinDigits_eq_nil_iff] at hq
        have : n < base := by
          rw [← Nat.div_eq_zero_iff_lt (by omega)]; omega
        rw [List.head?_eq_none_iff.2 (toFinDigits_eq_nil_iff.2 hq)] at hd
        simp only [Option.none_or, List.head?_cons, Option.mem_def, Option.some_inj] at hd
        rw [← hd, Fin.val_ofNat, Nat.mod_eq_of_lt this]; exact hn

public theorem toFinDigits_ofFinDigits (h : 2 ≤ base) {l : List (Fin base)}
    (hl : ∀ d ∈ l.head?, d.val ≠ 0) : toFinDigits (ofFinDigits l) base = l := by
  have : NeZero base := ⟨by omega⟩
  match l with
  | [] => simp [toFinDigits_zero]
  | d :: l =>
    have hd : d.val ≠ 0 := hl d rfl
    have hlt := ofFinDigits_lt_pow (l := l)
    have hpos : 0 < base ^ l.length := Nat.pow_pos (by omega)
    have hdiv : (d * base ^ l.length + ofFinDigits l) / base ^ l.length = d := by
      rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, Nat.add_zero]
    have hmod : (d * base ^ l.length + ofFinDigits l) % base ^ l.length = ofFinDigits l := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    have hle : base ^ l.length ≤ d * base ^ l.length + ofFinDigits l :=
      Nat.le_add_right_of_le (Nat.le_mul_of_pos_left _ (by omega))
    rw [ofFinDigits_cons, toFinDigits_eq_append h hle, hdiv, hmod, toFinDigitsFixed_ofFinDigits,
      toFinDigits_of_ne_zero h hd, Nat.div_eq_of_lt d.isLt, toFinDigits_zero]
    simp

/-! ## Subquadratic implementations

The definitions and theorems in the `Nat.Internal` namespace implement the functions above at
runtime via `csimp`. They are public only because `csimp` requires it. They are not intended as part
of the public API and they may change without warning.

Each implementation splits its input roughly in half, uses `n - (n / p) * p` instead of a second
division for remainder computation, uses bit-shifts for base `2`, and falls back to a tight
tail-recursive loop on small inputs (cutoffs: 16 digits for list inputs and general bases in
`toFinDigitsFixed`, 32 digits for `Array` slices and base-`2` splits, and a split size of at least
8 bits/digits for `toFinDigits`/`toFinDigitsRev`). Correctness does not depend on these cutoffs.
-/

namespace Internal

private theorem sub_mul_div_eq_mod (n p : Nat) : n - n / p * p = n % p := by
  have h := Nat.div_add_mod n p
  rw [Nat.mul_comm] at h
  omega

private theorem shiftRight_lt_self {n k : Nat} (hn : n ≠ 0) (hk : 0 < k) : n >>> k < n := by
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_self (Nat.pos_of_ne_zero hn) (Nat.one_lt_two_pow (by omega))

private theorem two_pow_half_mul_le {n : Nat} (hn : n ≠ 0) :
    2 ^ (n.log2 / 2) * 2 ^ (n.log2 / 2) ≤ n := by
  rw [← Nat.pow_add]
  have h2 : n.log2 / 2 + n.log2 / 2 ≤ n.log2 := by omega
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) h2) (Nat.log2_self_le hn)

private theorem two_pow_half_lt {n : Nat} (hn : n ≠ 0) (hk : 1 ≤ n.log2 / 2) :
    2 ^ (n.log2 / 2) < n := by
  have hsq := two_pow_half_mul_le hn
  have hgt1 : 1 < 2 ^ (n.log2 / 2) := Nat.one_lt_two_pow (by omega)
  have hpos : 0 < 2 ^ (n.log2 / 2) := by omega
  have hlt : 2 ^ (n.log2 / 2) < 2 ^ (n.log2 / 2) * 2 ^ (n.log2 / 2) := by
    calc 2 ^ (n.log2 / 2) = 2 ^ (n.log2 / 2) * 1 := (Nat.mul_one _).symm
      _ < 2 ^ (n.log2 / 2) * 2 ^ (n.log2 / 2) := Nat.mul_lt_mul_of_pos_left hgt1 hpos
  exact Nat.lt_of_lt_of_le hlt hsq

private theorem slice_split (l : List α) (lo leftLen rightLen : Nat)
    (hle : lo + leftLen + rightLen ≤ l.length) :
    (l.take (lo + leftLen + rightLen)).drop lo =
      (l.take (lo + leftLen)).drop lo ++
      (l.take (lo + leftLen + rightLen)).drop (lo + leftLen) := by
  induction lo generalizing l with
  | zero =>
    simp only [Nat.zero_add, List.drop_zero]
    apply List.ext_getElem
    · have h1 : leftLen ≤ l.length := by omega
      have h2 : leftLen + rightLen ≤ l.length := by omega
      simp only [List.length_take, List.length_append, List.length_drop, Nat.min_eq_left h1,
        Nat.min_eq_left h2]
      omega
    · intro i h1 h2
      have hle' : leftLen + rightLen ≤ l.length := by omega
      by_cases hil : i < leftLen
      · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_take]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_take, Nat.min_eq_left (by omega : leftLen ≤ l.length),
          List.getElem_drop, List.getElem_take]
        congr 1
        omega
  | succ lo ih =>
    cases l with
    | nil =>
      simp only [List.length_nil] at hle
      have : lo + 1 + leftLen + rightLen = (lo + leftLen + rightLen) + 1 := by omega
      rw [this] at hle
      exact False.elim (Nat.not_succ_le_zero _ hle)
    | cons x xs =>
      rw [show lo + 1 + leftLen + rightLen = (lo + leftLen + rightLen) + 1 by omega,
        show lo + 1 + leftLen = (lo + leftLen) + 1 by omega,
        List.take_succ_cons, List.take_succ_cons, List.drop_succ_cons, List.drop_succ_cons]
      congr 1
      exact ih xs (by simp only [List.length_cons] at hle; omega)

private theorem slice_step (arr : Array α) (lo hi : Nat) (hlt : lo < hi) (hle : hi ≤ arr.size) :
    (arr.toList.take hi).drop lo =
      (arr[lo]'(Nat.lt_of_lt_of_le hlt hle)) :: (arr.toList.take hi).drop (lo + 1) := by
  have hlen_l : lo < (arr.toList.take hi).length := by simp [List.length_take]; omega
  rw [List.drop_eq_getElem_cons hlen_l]
  congr 1
  simp [List.getElem_take, Array.getElem_toList]

private theorem slice_step_rev (arr : Array α) (lo hi : Nat) (hlt : lo < hi) (hle : hi ≤ arr.size) :
    (arr.toList.take hi).drop lo =
      (arr.toList.take (hi - 1)).drop lo ++ [arr[hi - 1]'(by omega)] := by
  have hlen_arr : arr.toList.length = arr.size := arr.length_toList
  have hj : hi - 1 ≤ arr.size := by omega
  apply List.ext_getElem
  · simp only [List.length_drop, List.length_take, List.length_append, List.length_singleton,
      hlen_arr, Nat.min_eq_left hle, Nat.min_eq_left hj]
    omega
  · intro m hm1 hm2
    simp only [List.length_drop, List.length_take, List.length_append, List.length_singleton,
      hlen_arr, Nat.min_eq_left hle, Nat.min_eq_left hj] at hm1 hm2
    by_cases hml : m < hi - 1 - lo
    · rw [List.getElem_append_left (by rw [List.length_drop, List.length_take, hlen_arr]; omega)]
      rw [List.getElem_drop, List.getElem_take, List.getElem_drop, List.getElem_take]
    · have hmeq : m = hi - 1 - lo := by omega
      subst hmeq
      rw [List.getElem_append_right (by rw [List.length_drop, List.length_take, hlen_arr]; omega)]
      simp only [List.length_drop, List.length_take, hlen_arr, Nat.min_eq_left hj, Nat.sub_self,
        List.getElem_singleton, List.getElem_drop, List.getElem_take]
      congr 1
      omega

private theorem ofFinDigitsRev_append {l₁ l₂ : List (Fin base)} :
    Nat.ofFinDigitsRev (l₁ ++ l₂) =
      Nat.ofFinDigitsRev l₂ * base ^ l₁.length + Nat.ofFinDigitsRev l₁ := by
  rw [Nat.ofFinDigitsRev_eq_ofFinDigits_reverse, Nat.ofFinDigitsRev_eq_ofFinDigits_reverse,
    Nat.ofFinDigitsRev_eq_ofFinDigits_reverse, List.reverse_append, Nat.ofFinDigits_append,
    List.length_reverse]

private theorem ofFinDigitsRev_concat {l : List (Fin base)} {d : Fin base} :
    Nat.ofFinDigitsRev (l ++ [d]) = d.val * base ^ l.length + Nat.ofFinDigitsRev l := by
  rw [ofFinDigitsRev_append]
  simp [Nat.ofFinDigitsRev, Nat.add_comm]

private theorem toFinDigitsFixedRev_add [NeZero base] (n : Nat) :
    Nat.toFinDigitsFixedRev n base (prec + k) =
      Nat.toFinDigitsFixedRev (n % base ^ k) base k ++
      Nat.toFinDigitsFixedRev (n / base ^ k) base prec := by
  calc
    Nat.toFinDigitsFixedRev n base (prec + k)
      = (Nat.toFinDigitsFixed n base (prec + k)).reverse :=
        Nat.toFinDigitsFixedRev_eq_reverse_toFinDigitsFixed (base := base) (prec := prec + k) n
    _ = ((n / base ^ k).toFinDigitsFixed base prec ++ (n % base ^ k).toFinDigitsFixed base k).reverse := by
        rw [Nat.toFinDigitsFixed_add]
    _ = (n % base ^ k).toFinDigitsFixedRev base k ++ (n / base ^ k).toFinDigitsFixedRev base prec := by
        rw [List.reverse_append, Nat.toFinDigitsFixedRev_eq_reverse_toFinDigitsFixed,
          Nat.toFinDigitsFixedRev_eq_reverse_toFinDigitsFixed]

private def bitFin (n : Nat) : Fin 2 :=
  if n &&& 1 == 0 then 0 else 1

private theorem bitFin_eq_ofNat (n : Nat) : bitFin n = Fin.ofNat 2 n := by
  unfold bitFin
  apply Fin.ext
  rw [Fin.val_ofNat]
  have h1 := Nat.and_one_is_mod (x := n)
  by_cases h : n &&& 1 = 0
  · rw [ite_eq_left (by simp [h])]; simp [← h1, h]
  · have hmod : n % 2 = 1 := by omega
    rw [ite_eq_right (fun hc => h (beq_iff_eq.mp hc))]
    exact hmod.symm

/-! ### `ofFinDigits` and `ofFinDigitsRev` -/

private def listLoop (base : Nat) : List (Fin base) → Nat → Nat
  | [], acc => acc
  | d :: l, acc => listLoop base l (acc * base + d.val)

private theorem listLoop_eq (base : Nat) (l : List (Fin base)) (acc : Nat) :
    listLoop base l acc = acc * base ^ l.length + Nat.ofFinDigits l := by
  induction l generalizing acc with
  | nil => simp [listLoop, Nat.ofFinDigits]
  | cons d l ih =>
    unfold listLoop
    rw [ih, Nat.ofFinDigits_cons, List.length_cons]
    rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_succ', Nat.add_assoc]

private def arrLoop (base : Nat) (arr : Array (Fin base)) (i hi acc : Nat) : Nat :=
  if h : i < hi then
    if hle : hi ≤ arr.size then
      arrLoop base arr (i + 1) hi (acc * base + (arr[i]'(Nat.lt_of_lt_of_le h hle)).val)
    else acc
  else acc
termination_by hi - i

private theorem arrLoop_eq (base : Nat) (arr : Array (Fin base)) (lo hi acc : Nat)
    (hle : hi ≤ arr.size) :
    arrLoop base arr lo hi acc =
      acc * base ^ (hi - lo) + Nat.ofFinDigits ((arr.toList.take hi).drop lo) := by
  induction hlen : hi - lo generalizing lo acc with
  | zero =>
    unfold arrLoop
    rw [dite_eq_right (by omega)]
    have hnil : (arr.toList.take hi).drop lo = [] := by
      simp [List.drop_eq_nil_iff, List.length_take]; omega
    simp [hnil, Nat.ofFinDigits]
  | succ k ih =>
    have hlt : lo < hi := by omega
    unfold arrLoop
    rw [dite_eq_left hlt, dite_eq_left hle]
    rw [ih (lo + 1) _ (by omega), slice_step arr lo hi hlt hle, Nat.ofFinDigits_cons]
    have htake_len : ((arr.toList.take hi).drop (lo + 1)).length = k := by
      simp [List.length_drop, List.length_take]; omega
    rw [htake_len]
    rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_succ', Nat.add_assoc]

private def arrLoop2 (arr : Array (Fin 2)) (i hi acc : Nat) : Nat :=
  if h : i < hi then
    if hle : hi ≤ arr.size then
      arrLoop2 arr (i + 1) hi ((acc <<< 1) + (arr[i]'(Nat.lt_of_lt_of_le h hle)).val)
    else acc
  else acc
termination_by hi - i

private theorem arrLoop2_eq (arr : Array (Fin 2)) (lo hi acc : Nat) (hle : hi ≤ arr.size) :
    arrLoop2 arr lo hi acc =
      acc * 2 ^ (hi - lo) + Nat.ofFinDigits ((arr.toList.take hi).drop lo) := by
  induction hlen : hi - lo generalizing lo acc with
  | zero =>
    unfold arrLoop2
    rw [dite_eq_right (by omega)]
    have hnil : (arr.toList.take hi).drop lo = [] := by
      simp [List.drop_eq_nil_iff, List.length_take]; omega
    simp [hnil, Nat.ofFinDigits]
  | succ k ih =>
    have hlt : lo < hi := by omega
    unfold arrLoop2
    rw [dite_eq_left hlt, dite_eq_left hle]
    rw [ih (lo + 1) _ (by omega), Nat.shiftLeft_eq, slice_step arr lo hi hlt hle, Nat.ofFinDigits_cons]
    have htake_len : ((arr.toList.take hi).drop (lo + 1)).length = k := by
      simp [List.length_drop, List.length_take]; omega
    rw [htake_len]
    rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_succ', Nat.add_assoc]

private def ofFinDigitsGo (base : Nat) (arr : Array (Fin base)) (lo len : Nat) : Nat :=
  if len ≤ 32 then
    arrLoop base arr lo (lo + len) 0
  else
    let half := len / 2
    let leftLen := len - half
    ofFinDigitsGo base arr lo leftLen * base ^ half + ofFinDigitsGo base arr (lo + leftLen) half
termination_by len

private theorem ofFinDigitsGo_eq (base : Nat) (arr : Array (Fin base)) (lo len : Nat)
    (hle : lo + len ≤ arr.size) :
    ofFinDigitsGo base arr lo len = Nat.ofFinDigits ((arr.toList.take (lo + len)).drop lo) := by
  induction len using Nat.strongRecOn generalizing lo with
  | ind len ih =>
    unfold ofFinDigitsGo
    split
    · rw [arrLoop_eq base arr lo (lo + len) 0 hle]; simp
    · dsimp only
      let half := len / 2
      let leftLen := len - half
      rw [ih leftLen (by omega) lo (by omega)]
      rw [ih half (by omega) (lo + leftLen) (by omega)]
      rw [show lo + len = lo + leftLen + half by omega, slice_split arr.toList lo leftLen half (by simp; omega), Nat.ofFinDigits_append]
      have hlen_r : ((arr.toList.take (lo + leftLen + half)).drop (lo + leftLen)).length = half := by
        simp [List.length_drop, List.length_take]; omega
      rw [hlen_r]

private def ofFinDigitsBinGo2 (arr : Array (Fin 2)) (lo len : Nat) : Nat :=
  if len ≤ 32 then
    arrLoop2 arr lo (lo + len) 0
  else
    let half := len / 2
    let leftLen := len - half
    (ofFinDigitsBinGo2 arr lo leftLen <<< half) + ofFinDigitsBinGo2 arr (lo + leftLen) half
termination_by len

private theorem ofFinDigitsBinGo2_eq (arr : Array (Fin 2)) (lo len : Nat)
    (hle : lo + len ≤ arr.size) :
    ofFinDigitsBinGo2 arr lo len = Nat.ofFinDigits ((arr.toList.take (lo + len)).drop lo) := by
  induction len using Nat.strongRecOn generalizing lo with
  | ind len ih =>
    unfold ofFinDigitsBinGo2
    split
    · rw [arrLoop2_eq arr lo (lo + len) 0 hle]; simp
    · dsimp only
      let half := len / 2
      let leftLen := len - half
      rw [ih leftLen (by omega) lo (by omega)]
      rw [ih half (by omega) (lo + leftLen) (by omega)]
      rw [show lo + len = lo + leftLen + half by omega, slice_split arr.toList lo leftLen half (by simp; omega), Nat.ofFinDigits_append,
        Nat.shiftLeft_eq]
      have hlen_r : ((arr.toList.take (lo + leftLen + half)).drop (lo + leftLen)).length = half := by
        simp [List.length_drop, List.length_take]; omega
      rw [hlen_r]

/-- Divide-and-conquer implementation of `Nat.ofFinDigits`. -/
public def ofFinDigits (l : List (Fin base)) : Nat :=
  if l.length ≤ 16 then
    listLoop base l 0
  else
    let arr := l.toArray
    if h2 : base = 2 then
      ofFinDigitsBinGo2 (h2 ▸ arr) 0 arr.size
    else
      ofFinDigitsGo base arr 0 arr.size

@[csimp] public theorem ofFinDigits_eq : @Nat.ofFinDigits = @ofFinDigits := by
  funext base l
  unfold ofFinDigits
  split
  · rw [listLoop_eq]; simp
  · by_cases h2 : base = 2
    · rw [dite_eq_left h2]
      subst h2
      rw [ofFinDigitsBinGo2_eq (l.toArray) 0 (l.toArray).size (by simp)]
      simp
    · rw [dite_eq_right h2]
      rw [ofFinDigitsGo_eq base l.toArray 0 l.toArray.size (by simp)]
      simp

private def arrLoopRev (base : Nat) (arr : Array (Fin base)) (lo i acc : Nat) : Nat :=
  if h : lo < i then
    if hi : i ≤ arr.size then
      let j := i - 1
      arrLoopRev base arr lo j (acc * base + (arr[j]'(Nat.lt_of_lt_of_le (by omega) hi)).val)
    else acc
  else acc
termination_by i - lo

private theorem arrLoopRev_eq (base : Nat) (arr : Array (Fin base)) (lo hi acc : Nat)
    (hle : hi ≤ arr.size) :
    arrLoopRev base arr lo hi acc =
      acc * base ^ (hi - lo) + Nat.ofFinDigitsRev ((arr.toList.take hi).drop lo) := by
  induction hlen : hi - lo generalizing hi acc with
  | zero =>
    unfold arrLoopRev
    rw [dite_eq_right (by omega)]
    have hnil : (arr.toList.take hi).drop lo = [] := by
      simp [List.drop_eq_nil_iff, List.length_take]; omega
    simp [hnil, Nat.ofFinDigitsRev]
  | succ k ih =>
    have hlt : lo < hi := by omega
    unfold arrLoopRev
    rw [dite_eq_left hlt, dite_eq_left hle]
    rw [ih (hi - 1) _ (by omega), slice_step_rev arr lo hi hlt hle, ofFinDigitsRev_concat]
    have hlen_l : ((arr.toList.take (hi - 1)).drop lo).length = k := by
      simp [List.length_drop, List.length_take]; omega
    rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_succ', Nat.add_assoc, hlen_l]
    omega

private def arrLoopRev2 (arr : Array (Fin 2)) (lo i acc : Nat) : Nat :=
  if h : lo < i then
    if hi : i ≤ arr.size then
      let j := i - 1
      arrLoopRev2 arr lo j ((acc <<< 1) + (arr[j]'(Nat.lt_of_lt_of_le (by omega) hi)).val)
    else acc
  else acc
termination_by i - lo

private theorem arrLoopRev2_eq (arr : Array (Fin 2)) (lo hi acc : Nat) (hle : hi ≤ arr.size) :
    arrLoopRev2 arr lo hi acc =
      acc * 2 ^ (hi - lo) + Nat.ofFinDigitsRev ((arr.toList.take hi).drop lo) := by
  induction hlen : hi - lo generalizing hi acc with
  | zero =>
    unfold arrLoopRev2
    rw [dite_eq_right (by omega)]
    have hnil : (arr.toList.take hi).drop lo = [] := by
      simp [List.drop_eq_nil_iff, List.length_take]; omega
    simp [hnil, Nat.ofFinDigitsRev]
  | succ k ih =>
    have hlt : lo < hi := by omega
    unfold arrLoopRev2
    rw [dite_eq_left hlt, dite_eq_left hle]
    rw [ih (hi - 1) _ (by omega), Nat.shiftLeft_eq, slice_step_rev arr lo hi hlt hle,
      ofFinDigitsRev_concat]
    have hlen_l : ((arr.toList.take (hi - 1)).drop lo).length = k := by
      simp [List.length_drop, List.length_take]; omega
    rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_succ', Nat.add_assoc, hlen_l]
    omega

private def ofFinDigitsRevGo (base : Nat) (arr : Array (Fin base)) (lo len : Nat) : Nat :=
  if len ≤ 32 then
    arrLoopRev base arr lo (lo + len) 0
  else
    let half := len / 2
    let leftLen := len - half
    ofFinDigitsRevGo base arr (lo + leftLen) half * base ^ leftLen +
      ofFinDigitsRevGo base arr lo leftLen
termination_by len

private theorem ofFinDigitsRevGo_eq (base : Nat) (arr : Array (Fin base)) (lo len : Nat)
    (hle : lo + len ≤ arr.size) :
    ofFinDigitsRevGo base arr lo len = Nat.ofFinDigitsRev ((arr.toList.take (lo + len)).drop lo) := by
  induction len using Nat.strongRecOn generalizing lo with
  | ind len ih =>
    unfold ofFinDigitsRevGo
    split
    · rw [arrLoopRev_eq base arr lo (lo + len) 0 hle]; simp
    · dsimp only
      let half := len / 2
      let leftLen := len - half
      rw [ih half (by omega) (lo + leftLen) (by omega)]
      rw [ih leftLen (by omega) lo (by omega)]
      rw [show lo + len = lo + leftLen + half by omega, slice_split arr.toList lo leftLen half (by simp; omega), ofFinDigitsRev_append]
      have hlen_l : ((arr.toList.take (lo + leftLen)).drop lo).length = leftLen := by
        simp [List.length_drop, List.length_take]; omega
      rw [hlen_l]

private def ofFinDigitsBinRevGo2 (arr : Array (Fin 2)) (lo len : Nat) : Nat :=
  if len ≤ 32 then
    arrLoopRev2 arr lo (lo + len) 0
  else
    let half := len / 2
    let leftLen := len - half
    (ofFinDigitsBinRevGo2 arr (lo + leftLen) half <<< leftLen) +
      ofFinDigitsBinRevGo2 arr lo leftLen
termination_by len

private theorem ofFinDigitsBinRevGo2_eq (arr : Array (Fin 2)) (lo len : Nat)
    (hle : lo + len ≤ arr.size) :
    ofFinDigitsBinRevGo2 arr lo len =
      Nat.ofFinDigitsRev ((arr.toList.take (lo + len)).drop lo) := by
  induction len using Nat.strongRecOn generalizing lo with
  | ind len ih =>
    unfold ofFinDigitsBinRevGo2
    split
    · rw [arrLoopRev2_eq arr lo (lo + len) 0 hle]; simp
    · dsimp only
      let half := len / 2
      let leftLen := len - half
      rw [ih half (by omega) (lo + leftLen) (by omega)]
      rw [ih leftLen (by omega) lo (by omega)]
      rw [show lo + len = lo + leftLen + half by omega, slice_split arr.toList lo leftLen half (by simp; omega), ofFinDigitsRev_append,
        Nat.shiftLeft_eq]
      have hlen_l : ((arr.toList.take (lo + leftLen)).drop lo).length = leftLen := by
        simp [List.length_drop, List.length_take]; omega
      rw [hlen_l]

/-- Divide-and-conquer implementation of `Nat.ofFinDigitsRev`. -/
public def ofFinDigitsRev (l : List (Fin base)) : Nat :=
  if l.length ≤ 16 then
    Nat.ofFinDigitsRev l
  else
    let arr := l.toArray
    if h2 : base = 2 then
      ofFinDigitsBinRevGo2 (h2 ▸ arr) 0 arr.size
    else
      ofFinDigitsRevGo base arr 0 arr.size

@[csimp] public theorem ofFinDigitsRev_eq : @Nat.ofFinDigitsRev = @ofFinDigitsRev := by
  funext base l
  unfold ofFinDigitsRev
  split
  · rfl
  · by_cases h2 : base = 2
    · rw [dite_eq_left h2]
      subst h2
      rw [ofFinDigitsBinRevGo2_eq (l.toArray) 0 (l.toArray).size (by simp)]
      simp
    · rw [dite_eq_right h2]
      rw [ofFinDigitsRevGo_eq base l.toArray 0 l.toArray.size (by simp)]
      simp

/-! ### `toFinDigitsFixed` and `toFinDigitsFixedRev` -/

private def loopBin2 (n : Nat) : Nat → List (Fin 2) → List (Fin 2)
  | 0, acc => acc
  | prec + 1, acc => loopBin2 (n >>> 1) prec (bitFin n :: acc)

private def goBin2 (n prec : Nat) (acc : List (Fin 2)) : List (Fin 2) :=
  if prec ≤ 32 then loopBin2 n prec acc else
    let k := prec / 2
    let q := n >>> k
    let r := n - (q <<< k)
    goBin2 q (prec - k) (goBin2 r k acc)
termination_by prec

private def loopGen (base : Nat) [NeZero base] (n : Nat) : Nat → List (Fin base) → List (Fin base)
  | 0, acc => acc
  | prec + 1, acc =>
    let q := n / base
    have hr : n - q * base < base := by
      rw [sub_mul_div_eq_mod]; exact Nat.mod_lt n (Nat.pos_of_ne_zero (NeZero.ne base))
    loopGen base q prec (⟨n - q * base, hr⟩ :: acc)

private def goGen (base : Nat) [NeZero base] (n prec : Nat) (acc : List (Fin base)) : List (Fin base) :=
  if prec ≤ 16 then loopGen base n prec acc else
    let k := prec / 2
    let p := base ^ k
    let q := n / p
    let r := n - q * p
    goGen base q (prec - k) (goGen base r k acc)
termination_by prec

private theorem loopBin2_eq (n : Nat) :
    ∀ prec (acc : List (Fin 2)), loopBin2 n prec acc = Nat.toFinDigitsFixed n 2 prec ++ acc := by
  intro prec
  induction prec generalizing n with
  | zero => intro acc; rfl
  | succ prec ih =>
    intro acc
    rw [loopBin2, ih, Nat.toFinDigitsFixed_succ, bitFin_eq_ofNat, Nat.shiftRight_eq_div_pow,
      List.append_cons]

private theorem goBin2_eq (n : Nat) :
    ∀ prec (acc : List (Fin 2)), goBin2 n prec acc = Nat.toFinDigitsFixed n 2 prec ++ acc := by
  intro prec
  induction prec using Nat.strongRecOn generalizing n with
  | ind prec ih =>
    intro acc
    unfold goBin2
    split
    · exact loopBin2_eq n prec acc
    · dsimp only
      rw [ih (prec / 2) (by omega) (n - (n >>> (prec / 2) <<< (prec / 2))) _,
        ih (prec - prec / 2) (by omega) (n >>> (prec / 2)) _,
        ← List.append_assoc]
      have hq : n >>> (prec / 2) = n / 2 ^ (prec / 2) := Nat.shiftRight_eq_div_pow n (prec / 2)
      have hr : n - (n >>> (prec / 2) <<< (prec / 2)) = n % 2 ^ (prec / 2) := by
        rw [hq, Nat.shiftLeft_eq, sub_mul_div_eq_mod]
      rw [hr, hq, ← Nat.toFinDigitsFixed_add, Nat.sub_add_cancel (Nat.div_le_self ..)]

private theorem loopGen_eq (base : Nat) [NeZero base] (n : Nat) :
    ∀ prec (acc : List (Fin base)),
      loopGen base n prec acc = Nat.toFinDigitsFixed n base prec ++ acc := by
  intro prec
  induction prec generalizing n with
  | zero => intro acc; rfl
  | succ prec ih =>
    intro acc
    rw [loopGen, ih, Nat.toFinDigitsFixed_succ, List.append_cons]
    congr 3
    apply Fin.ext
    simp [sub_mul_div_eq_mod]

private theorem goGen_eq (base : Nat) [NeZero base] (n : Nat) :
    ∀ prec (acc : List (Fin base)),
      goGen base n prec acc = Nat.toFinDigitsFixed n base prec ++ acc := by
  intro prec
  induction prec using Nat.strongRecOn generalizing n with
  | ind prec ih =>
    intro acc
    unfold goGen
    split
    · exact loopGen_eq base n prec acc
    · dsimp only
      rw [ih (prec / 2) (by omega) (n - n / base ^ (prec / 2) * base ^ (prec / 2)) _,
        ih (prec - prec / 2) (by omega) (n / base ^ (prec / 2)) _,
        ← List.append_assoc]
      have hr : n - n / base ^ (prec / 2) * base ^ (prec / 2) = n % base ^ (prec / 2) :=
        sub_mul_div_eq_mod n (base ^ (prec / 2))
      rw [hr, ← Nat.toFinDigitsFixed_add, Nat.sub_add_cancel (Nat.div_le_self ..)]

/-- Divide-and-conquer implementation of `Nat.toFinDigitsFixed`. -/
public def toFinDigitsFixed (n base prec : Nat) [NeZero base] : List (Fin base) :=
  if h2 : base = 2 then
    h2 ▸ goBin2 n prec []
  else
    goGen base n prec []

@[csimp] public theorem toFinDigitsFixed_eq : @Nat.toFinDigitsFixed = @toFinDigitsFixed := by
  funext n base prec _
  unfold toFinDigitsFixed
  split
  · rename_i h2; subst h2
    rw [goBin2_eq, List.append_nil]
  · rw [goGen_eq, List.append_nil]

private def loopBinRev2 (n : Nat) : Nat → List (Fin 2) → List (Fin 2)
  | 0, acc => acc.reverse
  | prec + 1, acc => loopBinRev2 (n >>> 1) prec (bitFin n :: acc)

private def arrLoopBin2 (n : Nat) : Nat → Array (Fin 2) → Array (Fin 2)
  | 0, a => a
  | prec + 1, a => arrLoopBin2 (n >>> 1) prec (a.push (bitFin n))

private def goBinArr2 (arr : Array (Fin 2)) (n prec : Nat) : Array (Fin 2) :=
  if prec ≤ 32 then
    arrLoopBin2 n prec arr
  else
    let k := prec / 2
    let left := prec - k
    let q := n >>> left
    let r := n - (q <<< left)
    goBinArr2 (goBinArr2 arr r left) q k
termination_by prec

private def loopGenRev (base : Nat) [NeZero base] (n : Nat) : Nat → List (Fin base) → List (Fin base)
  | 0, acc => acc.reverse
  | prec + 1, acc =>
    let q := n / base
    have hr : n - q * base < base := by
      rw [sub_mul_div_eq_mod]; exact Nat.mod_lt n (Nat.pos_of_ne_zero (NeZero.ne base))
    loopGenRev base q prec (⟨n - q * base, hr⟩ :: acc)

private def arrLoopGen (base : Nat) [NeZero base] (n : Nat) : Nat → Array (Fin base) → Array (Fin base)
  | 0, a => a
  | prec + 1, a =>
    let q := n / base
    have hr : n - q * base < base := by
      rw [sub_mul_div_eq_mod]; exact Nat.mod_lt n (Nat.pos_of_ne_zero (NeZero.ne base))
    arrLoopGen base q prec (a.push ⟨n - q * base, hr⟩)

private def goGenArr (base : Nat) [NeZero base] (arr : Array (Fin base)) (n prec : Nat) : Array (Fin base) :=
  if prec ≤ 16 then
    arrLoopGen base n prec arr
  else
    let k := prec / 2
    let left := prec - k
    let p := base ^ left
    let q := n / p
    let r := n - q * p
    goGenArr base (goGenArr base arr r left) q k
termination_by prec

private theorem loopBinRev2_eq (n : Nat) :
    ∀ prec (acc : List (Fin 2)),
      loopBinRev2 n prec acc = acc.reverse ++ Nat.toFinDigitsFixedRev n 2 prec := by
  intro prec
  induction prec generalizing n with
  | zero => intro acc; simp [loopBinRev2, Nat.toFinDigitsFixedRev]
  | succ prec ih =>
    intro acc
    rw [loopBinRev2, ih, List.reverse_cons, List.append_assoc, List.singleton_append,
      Nat.toFinDigitsFixedRev, bitFin_eq_ofNat, Nat.shiftRight_eq_div_pow]

private theorem toArray_append {l₁ l₂ : List α} :
    (l₁ ++ l₂).toArray = l₁.toArray ++ l₂.toArray := by
  apply Array.ext
  · simp
  · intro i h1 h2
    have hsz1 : l₁.toArray.size = l₁.length := l₁.size_toArray
    have hsz2 : (l₁ ++ l₂).toArray.size = l₁.length + l₂.length := by simp
    simp only [List.getElem_toArray, Array.getElem_append, hsz1]
    split <;> simp_all [List.getElem_append]

private theorem arrLoopBin2_eq (n : Nat) :
    ∀ prec (arr : Array (Fin 2)),
      arrLoopBin2 n prec arr = arr ++ (Nat.toFinDigitsFixedRev n 2 prec).toArray := by
  intro prec
  induction prec generalizing n with
  | zero => intro arr; simp [arrLoopBin2, Nat.toFinDigitsFixedRev]
  | succ prec ih =>
    intro arr
    rw [arrLoopBin2, ih, Nat.toFinDigitsFixedRev, bitFin_eq_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.pow_one, Array.push_eq_append, List.toArray_cons, Array.append_assoc]
    congr 1
    simp

private theorem goBinArr2_eq (arr : Array (Fin 2)) (n : Nat) :
    ∀ prec, goBinArr2 arr n prec = arr ++ (Nat.toFinDigitsFixedRev n 2 prec).toArray := by
  intro prec
  induction prec using Nat.strongRecOn generalizing arr n with
  | ind prec ih =>
    unfold goBinArr2
    split
    · exact arrLoopBin2_eq n prec arr
    · dsimp only
      let k := prec / 2
      let left := prec - k
      rw [ih left (by omega) arr (n - (n >>> left <<< left))]
      rw [ih k (by omega) _ (n >>> left), Array.append_assoc]
      have hadd : prec = k + left := (Nat.add_sub_cancel' (Nat.div_le_self ..)).symm
      have hsplit := toFinDigitsFixedRev_add (base := 2) (prec := k) (k := left) n
      rw [← hadd] at hsplit
      rw [hsplit, toArray_append]
      have hq : n >>> left = n / 2 ^ left := Nat.shiftRight_eq_div_pow n left
      have hr : n - (n >>> left <<< left) = n % 2 ^ left := by
        rw [hq, Nat.shiftLeft_eq, sub_mul_div_eq_mod]
      rw [hr, hq]

private theorem loopGenRev_eq (base : Nat) [NeZero base] (n : Nat) :
    ∀ prec (acc : List (Fin base)),
      loopGenRev base n prec acc = acc.reverse ++ Nat.toFinDigitsFixedRev n base prec := by
  intro prec
  induction prec generalizing n with
  | zero => intro acc; simp [loopGenRev, Nat.toFinDigitsFixedRev]
  | succ prec ih =>
    intro acc
    rw [loopGenRev, ih, List.reverse_cons, List.append_assoc, List.singleton_append,
      Nat.toFinDigitsFixedRev]
    congr 2
    apply Fin.ext
    simp [sub_mul_div_eq_mod]

private theorem arrLoopGen_eq (base : Nat) [NeZero base] (n : Nat) :
    ∀ prec (arr : Array (Fin base)),
      arrLoopGen base n prec arr = arr ++ (Nat.toFinDigitsFixedRev n base prec).toArray := by
  intro prec
  induction prec generalizing n with
  | zero => intro arr; simp [arrLoopGen, Nat.toFinDigitsFixedRev]
  | succ prec ih =>
    intro arr
    rw [arrLoopGen, ih, Array.push_eq_append, Array.append_assoc]
    congr 1
    symm
    rw [Nat.toFinDigitsFixedRev, List.toArray_cons]
    congr 1
    congr 1
    congr 1
    apply Fin.ext
    exact (sub_mul_div_eq_mod n base).symm

private theorem goGenArr_eq (base : Nat) [NeZero base] (arr : Array (Fin base)) (n : Nat) :
    ∀ prec, goGenArr base arr n prec = arr ++ (Nat.toFinDigitsFixedRev n base prec).toArray := by
  intro prec
  induction prec using Nat.strongRecOn generalizing arr n with
  | ind prec ih =>
    unfold goGenArr
    split
    · exact arrLoopGen_eq base n prec arr
    · dsimp only
      let k := prec / 2
      let left := prec - k
      rw [ih left (by omega) arr (n - n / base ^ left * base ^ left)]
      rw [ih k (by omega) _ (n / base ^ left), Array.append_assoc]
      have hadd : prec = k + left := (Nat.add_sub_cancel' (Nat.div_le_self ..)).symm
      have hsplit := toFinDigitsFixedRev_add (base := base) (prec := k) (k := left) n
      rw [← hadd] at hsplit
      rw [hsplit, toArray_append]
      have hr : n - n / base ^ left * base ^ left = n % base ^ left := sub_mul_div_eq_mod n (base ^ left)
      rw [hr]

/-- Divide-and-conquer implementation of `Nat.toFinDigitsFixedRev`. -/
public def toFinDigitsFixedRev (n base prec : Nat) [NeZero base] : List (Fin base) :=
  if h2 : base = 2 then
    h2 ▸ (if prec ≤ 32 then loopBinRev2 n prec [] else (goBinArr2 #[] n prec).toList)
  else
    if prec ≤ 16 then loopGenRev base n prec [] else (goGenArr base #[] n prec).toList

@[csimp] public theorem toFinDigitsFixedRev_eq : @Nat.toFinDigitsFixedRev = @toFinDigitsFixedRev := by
  funext n base prec _
  unfold toFinDigitsFixedRev
  split
  · rename_i h2; subst h2
    split
    · rw [loopBinRev2_eq]; simp
    · rw [goBinArr2_eq]; simp
  · split
    · rw [loopGenRev_eq]; simp
    · rw [goGenArr_eq]; simp

/-! ### `toFinDigits` and `toFinDigitsRev` -/

private def loopToBin2 (n : Nat) (acc : List (Fin 2)) : List (Fin 2) :=
  if n = 0 then acc else loopToBin2 (n >>> 1) (bitFin n :: acc)
termination_by n
decreasing_by exact shiftRight_lt_self (by omega) (by decide)

private def goToBin2 (n : Nat) (acc : List (Fin 2)) : List (Fin 2) :=
  if hn : n = 0 then acc else
    let k := n.log2 / 2
    if hk : 16 ≤ k then
      have hlt_k : 2 ^ k < n := two_pow_half_lt hn (by omega)
      have hlt : n >>> k < n := shiftRight_lt_self hn (by omega)
      let q := n >>> k
      let r := n - (q <<< k)
      goToBin2 q (Nat.toFinDigitsFixed r 2 k ++ acc)
    else
      loopToBin2 n acc
termination_by n
decreasing_by exact hlt

private def loopToGen (base : Nat) (hbase : 2 ≤ base) (n : Nat) (acc : List (Fin base)) : List (Fin base) :=
  have : NeZero base := ⟨by omega⟩
  if hn : n = 0 then acc else
    let q := n / base
    have hr : n - q * base < base := by
      rw [sub_mul_div_eq_mod]; exact Nat.mod_lt n (Nat.pos_of_ne_zero (NeZero.ne base))
    have hlt : n / base < n := Nat.div_lt_self (by omega) (by omega)
    loopToGen base hbase q (⟨n - q * base, hr⟩ :: acc)
termination_by n
decreasing_by exact hlt

private def goToGen (base : Nat) (hbase : 2 ≤ base) (blogp1 n : Nat) (acc : List (Fin base)) : List (Fin base) :=
  have : NeZero base := ⟨by omega⟩
  let k := n.log2 / (2 * blogp1)
  if h : 8 ≤ k ∧ base ^ k ≤ n then
    have hgt1 : 1 < base ^ k := Nat.lt_of_lt_of_le hbase (Nat.le_self_pow (by omega) _)
    have hlt : n / base ^ k < n := Nat.div_lt_self (by omega) hgt1
    let p := base ^ k
    let q := n / p
    let r := n - q * p
    goToGen base hbase blogp1 q (Nat.toFinDigitsFixed r base k ++ acc)
  else
    loopToGen base hbase n acc
termination_by n

private theorem loopToBin2_eq (n : Nat) :
    ∀ acc, loopToBin2 n acc = Nat.toFinDigits n 2 ++ acc := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro acc
    unfold loopToBin2
    by_cases hn : n = 0
    · rw [ite_eq_left hn]; subst hn; rw [Nat.toFinDigits_zero, List.nil_append]
    · rw [ite_eq_right hn]
      rw [ih (n >>> 1) (shiftRight_lt_self hn (by decide)), Nat.toFinDigits_of_ne_zero (Nat.le_refl 2) hn,
        List.append_cons, bitFin_eq_ofNat, Nat.shiftRight_eq_div_pow]

private theorem goToBin2_eq (n : Nat) :
    ∀ acc, goToBin2 n acc = Nat.toFinDigits n 2 ++ acc := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro acc
    unfold goToBin2
    by_cases hn : n = 0
    · rw [dite_eq_left hn]; subst hn; rw [Nat.toFinDigits_zero, List.nil_append]
    · rw [dite_eq_right hn]
      dsimp only
      let k := n.log2 / 2
      by_cases hk : 16 ≤ k
      · rw [dite_eq_left hk]
        have hle : 2 ^ k ≤ n := by
          have := two_pow_half_mul_le hn
          exact Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.one_le_two_pow)) this
        rw [ih (n >>> k) (shiftRight_lt_self hn (by omega)), Nat.toFinDigits_eq_append (Nat.le_refl 2) hle,
          List.append_assoc]
        have hq : n >>> k = n / 2 ^ k := Nat.shiftRight_eq_div_pow n k
        have hr : n - (n >>> k <<< k) = n % 2 ^ k := by
          rw [hq, Nat.shiftLeft_eq, sub_mul_div_eq_mod]
        rw [hr, hq]
      · rw [dite_eq_right hk]
        exact loopToBin2_eq n acc

private theorem loopToGen_eq (base : Nat) (hbase : 2 ≤ base) (n : Nat) :
    ∀ acc, loopToGen base hbase n acc = Nat.toFinDigits n base ++ acc := by
  have : NeZero base := ⟨by omega⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro acc
    unfold loopToGen
    by_cases hn : n = 0
    · rw [dite_eq_left hn]; subst hn; rw [Nat.toFinDigits_zero, List.nil_append]
    · rw [dite_eq_right hn]
      rw [ih (n / base) (Nat.div_lt_self (by omega) (by omega)), Nat.toFinDigits_of_ne_zero hbase hn,
        List.append_cons]
      congr 3
      apply Fin.ext
      exact sub_mul_div_eq_mod n base

private theorem goToGen_eq (base : Nat) (hbase : 2 ≤ base) (blogp1 n : Nat) :
    ∀ acc, goToGen base hbase blogp1 n acc = Nat.toFinDigits n base ++ acc := by
  have : NeZero base := ⟨by omega⟩
  induction n using Nat.strongRecOn generalizing blogp1 with
  | ind n ih =>
    intro acc
    unfold goToGen
    let k := n.log2 / (2 * blogp1)
    by_cases hk : 8 ≤ k ∧ base ^ k ≤ n
    · rw [dite_eq_left hk]
      have hgt1 : 1 < base ^ k := Nat.lt_of_lt_of_le hbase (Nat.le_self_pow (by omega) _)
      have hlt : n / base ^ k < n := Nat.div_lt_self (by omega) hgt1
      rw [ih (n / base ^ k) hlt blogp1, Nat.toFinDigits_eq_append hbase hk.2, List.append_assoc]
      congr 3
      rw [sub_mul_div_eq_mod]
    · rw [dite_eq_right hk]
      exact loopToGen_eq base hbase n acc

/-- Divide-and-conquer implementation of `Nat.toFinDigits`. -/
public def toFinDigits (n base : Nat) : List (Fin base) :=
  if hbase : base < 2 then []
  else if h2 : base = 2 then
    h2 ▸ goToBin2 n []
  else
    goToGen base (by omega) (base.log2 + 1) n []

@[csimp] public theorem toFinDigits_eq : @Nat.toFinDigits = @toFinDigits := by
  funext n base
  unfold toFinDigits
  if hbase : base < 2 then
    rw [dite_eq_left hbase, Nat.toFinDigits, dite_eq_left (.inr hbase)]
  else if h2 : base = 2 then
    rw [dite_eq_right hbase, dite_eq_left h2]
    subst h2
    rw [goToBin2_eq, List.append_nil]
  else
    rw [dite_eq_right hbase, dite_eq_right h2, goToGen_eq base (by omega), List.append_nil]

private def loopToBinRev2 (n : Nat) (acc : List (Fin 2)) : List (Fin 2) :=
  if n = 0 then acc.reverse else loopToBinRev2 (n >>> 1) (bitFin n :: acc)
termination_by n
decreasing_by exact shiftRight_lt_self (by omega) (by decide)

private def goToBinRev2 (n : Nat) (acc : List (Fin 2)) : List (Fin 2) :=
  if hn : n = 0 then acc else
    let k := n.log2 / 2
    if hk : 16 ≤ k then
      have hlt_k : 2 ^ k < n := two_pow_half_lt hn (by omega)
      have hlt : n >>> k < n := shiftRight_lt_self hn (by omega)
      let q := n >>> k
      let r := n - (q <<< k)
      goToBinRev2 q (acc ++ Nat.toFinDigitsFixedRev r 2 k)
    else
      acc ++ loopToBinRev2 n []
termination_by n
decreasing_by exact hlt

private def loopToGenRev (base : Nat) (hbase : 2 ≤ base) (n : Nat) (acc : List (Fin base)) : List (Fin base) :=
  have : NeZero base := ⟨by omega⟩
  if hn : n = 0 then acc.reverse else
    let q := n / base
    have hr : n - q * base < base := by
      rw [sub_mul_div_eq_mod]; exact Nat.mod_lt n (Nat.pos_of_ne_zero (NeZero.ne base))
    have hlt : n / base < n := Nat.div_lt_self (by omega) (by omega)
    loopToGenRev base hbase q (⟨n - q * base, hr⟩ :: acc)
termination_by n
decreasing_by exact hlt

private def goToGenRev (base : Nat) (hbase : 2 ≤ base) (blogp1 n : Nat) (acc : List (Fin base)) : List (Fin base) :=
  have : NeZero base := ⟨by omega⟩
  let k := n.log2 / (2 * blogp1)
  if h : 8 ≤ k ∧ base ^ k ≤ n then
    have hgt1 : 1 < base ^ k := Nat.lt_of_lt_of_le hbase (Nat.le_self_pow (by omega) _)
    have hlt : n / base ^ k < n := Nat.div_lt_self (by omega) hgt1
    let p := base ^ k
    let q := n / p
    let r := n - q * p
    goToGenRev base hbase blogp1 q (acc ++ Nat.toFinDigitsFixedRev r base k)
  else
    acc ++ loopToGenRev base hbase n []
termination_by n

private theorem toFinDigitsRev_of_ne_zero (h : 2 ≤ base) [NeZero base] (hn : n ≠ 0) :
    Nat.toFinDigitsRev n base = Fin.ofNat base n :: (n / base).toFinDigitsRev base := by
  rw [Nat.toFinDigitsRev_eq_reverse_toFinDigits, Nat.toFinDigits_of_ne_zero h hn,
    List.reverse_append, List.reverse_singleton, List.singleton_append,
    ← Nat.toFinDigitsRev_eq_reverse_toFinDigits]

private theorem toFinDigitsRev_eq_append (h : 2 ≤ base) [NeZero base] (hk : base ^ k ≤ n) :
    Nat.toFinDigitsRev n base =
      (n % base ^ k).toFinDigitsFixedRev base k ++ (n / base ^ k).toFinDigitsRev base := by
  calc
    Nat.toFinDigitsRev n base = (Nat.toFinDigits n base).reverse :=
      Nat.toFinDigitsRev_eq_reverse_toFinDigits (base := base) n
    _ = (Nat.toFinDigits (n / base ^ k) base ++ Nat.toFinDigitsFixed (n % base ^ k) base k).reverse := by
      rw [Nat.toFinDigits_eq_append h hk]
    _ = (n % base ^ k).toFinDigitsFixedRev base k ++ (n / base ^ k).toFinDigitsRev base := by
      rw [List.reverse_append, Nat.toFinDigitsFixedRev_eq_reverse_toFinDigitsFixed,
        Nat.toFinDigitsRev_eq_reverse_toFinDigits]

private theorem loopToBinRev2_eq (n : Nat) :
    ∀ acc, loopToBinRev2 n acc = acc.reverse ++ Nat.toFinDigitsRev n 2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro acc
    unfold loopToBinRev2
    by_cases hn : n = 0
    · rw [ite_eq_left hn]; subst hn
      rw [Nat.toFinDigitsRev_eq_reverse_toFinDigits, Nat.toFinDigits_zero, List.reverse_nil, List.append_nil]
    · rw [ite_eq_right hn]
      rw [ih (n >>> 1) (shiftRight_lt_self hn (by decide)), List.reverse_cons,
        toFinDigitsRev_of_ne_zero (Nat.le_refl 2) hn, List.append_assoc, List.singleton_append,
        bitFin_eq_ofNat, Nat.shiftRight_eq_div_pow]

private theorem goToBinRev2_eq (n : Nat) :
    ∀ acc, goToBinRev2 n acc = acc ++ Nat.toFinDigitsRev n 2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro acc
    unfold goToBinRev2
    by_cases hn : n = 0
    · rw [dite_eq_left hn]; subst hn
      rw [Nat.toFinDigitsRev_eq_reverse_toFinDigits, Nat.toFinDigits_zero, List.reverse_nil,
        List.append_nil]
    · rw [dite_eq_right hn]
      dsimp only
      let k := n.log2 / 2
      by_cases hk : 16 ≤ k
      · rw [dite_eq_left hk]
        have hle : 2 ^ k ≤ n := by
          have := two_pow_half_mul_le hn
          exact Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.one_le_two_pow)) this
        rw [ih (n >>> k) (shiftRight_lt_self hn (by omega)),
          toFinDigitsRev_eq_append (Nat.le_refl 2) hle, List.append_assoc]
        have hq : n >>> k = n / 2 ^ k := Nat.shiftRight_eq_div_pow n k
        have hr : n - (n >>> k <<< k) = n % 2 ^ k := by
          rw [hq, Nat.shiftLeft_eq, sub_mul_div_eq_mod]
        rw [hr, hq]
      · rw [dite_eq_right hk]
        simpa using loopToBinRev2_eq n []

private theorem loopToGenRev_eq (base : Nat) (hbase : 2 ≤ base) (n : Nat) :
    ∀ acc, loopToGenRev base hbase n acc = acc.reverse ++ Nat.toFinDigitsRev n base := by
  have : NeZero base := ⟨by omega⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro acc
    unfold loopToGenRev
    by_cases hn : n = 0
    · rw [dite_eq_left hn]; subst hn
      rw [Nat.toFinDigitsRev_eq_reverse_toFinDigits, Nat.toFinDigits_zero, List.reverse_nil, List.append_nil]
    · rw [dite_eq_right hn]
      rw [ih (n / base) (Nat.div_lt_self (by omega) (by omega)), List.reverse_cons,
        toFinDigitsRev_of_ne_zero hbase hn, List.append_assoc, List.singleton_append]
      congr 3
      exact sub_mul_div_eq_mod n base

private theorem goToGenRev_eq (base : Nat) (hbase : 2 ≤ base) (blogp1 n : Nat) :
    ∀ acc, goToGenRev base hbase blogp1 n acc = acc ++ Nat.toFinDigitsRev n base := by
  have : NeZero base := ⟨by omega⟩
  induction n using Nat.strongRecOn generalizing blogp1 with
  | ind n ih =>
    intro acc
    unfold goToGenRev
    let k := n.log2 / (2 * blogp1)
    by_cases hk : 8 ≤ k ∧ base ^ k ≤ n
    · rw [dite_eq_left hk]
      have hgt1 : 1 < base ^ k := Nat.lt_of_lt_of_le hbase (Nat.le_self_pow (by omega) _)
      have hlt : n / base ^ k < n := Nat.div_lt_self (by omega) hgt1
      rw [ih (n / base ^ k) hlt blogp1, toFinDigitsRev_eq_append hbase hk.2, List.append_assoc]
      congr 3
      rw [sub_mul_div_eq_mod]
    · rw [dite_eq_right hk]
      simpa using loopToGenRev_eq base hbase n []

/-- Divide-and-conquer implementation of `Nat.toFinDigitsRev`. -/
public def toFinDigitsRev (n base : Nat) : List (Fin base) :=
  if hbase : base < 2 then []
  else if h2 : base = 2 then
    h2 ▸ goToBinRev2 n []
  else
    goToGenRev base (by omega) (base.log2 + 1) n []

@[csimp] public theorem toFinDigitsRev_eq : @Nat.toFinDigitsRev = @toFinDigitsRev := by
  funext n base
  unfold toFinDigitsRev
  if hbase : base < 2 then
    rw [dite_eq_left hbase, Nat.toFinDigitsRev_eq_reverse_toFinDigits, Nat.toFinDigits,
      dite_eq_left (.inr hbase), List.reverse_nil]
  else if h2 : base = 2 then
    rw [dite_eq_right hbase, dite_eq_left h2]
    subst h2
    simpa using (goToBinRev2_eq n []).symm
  else
    rw [dite_eq_right hbase, dite_eq_right h2]
    simpa using (goToGenRev_eq base (by omega) (base.log2 + 1) n []).symm

end Internal
