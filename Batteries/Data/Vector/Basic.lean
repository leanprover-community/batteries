/-
Copyright (c) 2024 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas, François G. Dorais, Chad Sharp
-/
module

import Batteries.Data.UInt

public section

/-!
# Vectors

`Vector α n` is a thin wrapper around `Array α` for arrays of fixed size `n`.
-/

namespace Vector

/--
Returns `true` when all elements of the vector are pairwise distinct using `==` for comparison.
-/
@[expose, inline] def allDiff [BEq α] (as : Vector α n) : Bool :=
  as.toArray.allDiff

/--
Set an element of a vector using a `USize` index and a proof that the index is within bounds.
-/
@[expose, inline]
def uset (xs : Vector α n) (i : USize) (v : α) (h : i.toNat < n) : Vector α n :=
  ⟨xs.toArray.uset i v (xs.size_toArray.symm ▸ h), by simp⟩

/-- Updating at a `USize` index agrees with `set` at its natural number value. -/
@[simp, grind =]
theorem uset_eq_set (xs : Vector α n) (i : USize) (v : α) (h : i.toNat < n) :
    xs.uset i v h = xs.set i.toNat v h := by
  apply toArray_inj.mp
  simp [uset, Array.uset_eq_set]

private theorem USize.succ_toNat_of_lt {start stop : USize} {n : Nat}
    (h_lt : start < stop) (h_stop : stop.toNat ≤ n) (h_su : n < USize.size) :
    (start + 1).toNat = start.toNat + 1 := by
  have h_lt_nat := USize.lt_iff_toNat_lt.mp h_lt
  cases System.Platform.numBits_eq
  all_goals
    simp_all only [USize.size, USize.toNat_add, USize.reduceToNat]
    omega

/-- Computes the monadic left scan using `USize` indices. -/
@[inline]
def scanlMFast [Monad m] (f : β → α → m β) (init : β) (as : Vector α n)
    (h_su : n < USize.size) : m (Vector β (n + 1)) :=
  loop init (i := 0) (n_usize := USize.ofNat n)
    (h_n := USize.toNat_ofNat_of_le_of_lt h_su (Nat.le_refl n))
    (h_i := by simp [USize.toNat_zero])
    (acc := Vector.emptyWithCapacity (n + 1))
where
  /-- Accumulates the partial results of the left scan. -/
  @[specialize]
  loop (cur : β) (i n_usize : USize) (h_n : n_usize.toNat = n)
      (h_i : i.toNat ≤ n) (acc : Vector β i.toNat) : m (Vector β (n + 1)) := do
    if h_lt : i < n_usize then
      have h_lt_nat : i.toNat < n := by rw [← h_n]; exact USize.lt_iff_toNat_lt.mp h_lt
      have h_inc : (i + 1).toNat = i.toNat + 1 := USize.succ_toNat_of_lt h_lt (by omega) h_su
      let next ← f cur (as.uget i (by omega))
      loop next (i + 1) n_usize h_n (by omega) (acc.push cur |>.cast h_inc.symm)
    else
      have : i.toNat = n := by grind only [USize.lt_iff_toNat_lt]
      return acc.push cur |>.cast (by omega)
  termination_by n - i.toNat
  decreasing_by
    rw [h_inc]
    omega

@[inline]
private unsafe def scanlMUnsafe [Monad m] (f : β → α → m β) (init : β) (as : Vector α n) :
    m (Vector β (n + 1)) :=
  scanlMFast f init as lcProof

/--
Fold an effectful function `f` over the array from the left, returning the list of partial results.
-/
@[expose, implemented_by scanlMUnsafe]
def scanlM [Monad m] (f : β → α → m β) (init : β) (as : Vector α n)
    : m (Vector β (n + 1)) :=
  loop init 0 (Nat.zero_le n) #v[]
where
  /-- Auxiliary tail-recursive function for scanlM -/
  loop (cur : β) (i : Nat) (hi : i ≤ n) (acc : Vector β i) :
      m (Vector β (n + 1)) := do
    if h_lt : i < n then
      let next ← f cur as[i]
      loop next (i + 1) (by omega) (acc.push cur)
    else
      return acc.push cur |>.cast (by omega)

-- proof-specific: The left scan pushes before converting the incremented index.
private theorem scanlM_loop_cast [Monad m] {f : β → α → m β} {as : Vector α n} {cur : β}
    {j₁ j₂ : Nat} (hj : j₁ = j₂) (h₁ : j₁ ≤ n) (acc : Vector β j₁) :
    scanlM.loop f as cur j₂ (by rwa [← hj]) (acc.cast hj) = scanlM.loop f as cur j₁ h₁ acc := by
  subst hj; rfl

-- proof-specific: Both left scan loops accumulate the same prefix at each index.
private theorem scanlM_loop_eq_scanlMFast_loop [Monad m]
    {f : β → α → m β} {as : Vector α n} {h_su : n < USize.size}
    (cur : β) (i : USize) (n_usize : USize) (h_n : n_usize.toNat = n)
    (h_i : i.toNat ≤ n) (acc : Vector β i.toNat) :
    scanlM.loop f as cur i.toNat h_i acc =
      scanlMFast.loop f as h_su cur i n_usize h_n h_i acc := by
  generalize h_k : n - i.toNat = k
  induction k generalizing cur i acc with
  | zero =>
    rw [scanlM.loop, scanlMFast.loop]
    have hi_eq : i.toNat = n := by omega
    have hnot : ¬ (i < n_usize) := by
      rw [USize.lt_iff_toNat_lt, h_n, hi_eq]
      exact Nat.lt_irrefl n
    simp [hi_eq, hnot]
  | succ k ih =>
    rw [scanlM.loop, scanlMFast.loop]
    have hlt_nat : i.toNat < n := by omega
    have hlt : i < n_usize := by rw [USize.lt_iff_toNat_lt, h_n]; exact hlt_nat
    have hinc : (i + 1).toNat = i.toNat + 1 := USize.succ_toNat_of_lt hlt (by omega) h_su
    simp only [hlt_nat, hlt, ↓reduceDIte]
    have huget : as.uget i (by omega) = as[i.toNat] := rfl
    rw [huget]
    apply bind_congr
    intro next
    rw [← ih next (i + 1) (by omega) ((acc.push cur).cast hinc.symm) (by omega)]
    exact (scanlM_loop_cast hinc.symm (by omega) (acc.push cur)).symm

/-- The fast left scan agrees with `scanlM` when the length fits in a `USize`. -/
theorem scanlM_eq_scanlMFast [Monad m]
    {f : β → α → m β} {init : β} {as : Vector α n} {h_su : n < USize.size} :
    scanlM f init as = scanlMFast f init as h_su := by
  unfold scanlM scanlMFast
  have h0 : (0 : USize).toNat = 0 := USize.toNat_zero
  have hacc : (Vector.emptyWithCapacity (n + 1) : Vector β 0) = #v[] := by
    apply Vector.ext
    intro i hi
    omega
  rw [hacc]
  exact scanlM_loop_eq_scanlMFast_loop init 0 (USize.ofNat n)
    (USize.toNat_ofNat_of_le_of_lt h_su (Nat.le_refl n)) (by simp [h0]) #v[]

/-- Computes the monadic right scan using `USize` indices. -/
@[inline]
def scanrMFast [Monad m] (f : α → β → m β) (init : β) (as : Vector α n)
    (h_su : n < USize.size) : m (Vector β (n + 1)) :=
  have h_n := USize.toNat_ofNat_of_le_of_lt h_su (Nat.le_refl n)
  loop init (i := USize.ofNat n) (n_usize := USize.ofNat n)
    (h_n := h_n) (h_i := by simp [h_n]) (acc := Vector.replicate (n + 1) init)
where
  /-- Writes the partial results of the right scan into the output vector. -/
  @[specialize]
  loop (cur : β) (i n_usize : USize) (h_n : n_usize.toNat = n)
      (h_i : i.toNat ≤ n) (acc : Vector β (n + 1)) : m (Vector β (n + 1)) := do
    if h_gt : 0 < i then
      have h_gt_nat : 0 < i.toNat := USize.lt_iff_toNat_lt.mp h_gt
      let pred := i - 1
      have h_pred : pred.toNat = i.toNat - 1 := USize.pred_toNat h_gt
      let next ← f (as.uget pred (by omega)) cur
      loop next pred n_usize h_n (by omega) (acc.uset pred next (by omega))
    else
      return acc
  termination_by i.toNat
  decreasing_by
    rw [h_pred]
    omega

@[inline]
private unsafe def scanrMUnsafe [Monad m] (f : α → β → m β) (init : β) (as : Vector α n) :
    m (Vector β (n + 1)) :=
  scanrMFast f init as lcProof

/--
Fold an effectful function `f` over the array from the right, returning the list of partial results.
-/
@[expose, implemented_by scanrMUnsafe]
def scanrM [Monad m] (f : α → β → m β) (init : β) (as : Vector α n) :
    m (Vector β (n + 1)) :=
  loop init n (Nat.le_refl n) (#v[].cast (by omega))
where
  /-- Auxiliary tail-recursive function for scanrM -/
  loop (cur : β) (i : Nat) (hi : i ≤ n) (acc : Vector β (n - i)) :
      m (Vector β (n + 1)) := do
    if h_gt : 0 < i then
      let next ← f as[i - 1] cur
      loop next (i - 1) (by omega) (acc.push cur |>.cast (by omega))
    else
      return (acc.push cur).reverse.cast (by omega)

-- proof-specific: The right scan stores its completed suffix in reverse order in acc.
private theorem scanrM_loop_eq_scanrMFast_loop [Monad m]
    {f : α → β → m β} {as : Vector α n} (k : Nat) :
    ∀ (cur : β) (i n_usize : USize) (h_n : n_usize.toNat = n)
      (h_i : i.toNat ≤ n) (h_k : i.toNat = k)
      (acc : Vector β (n - k)) (fastAcc : Vector β (n + 1))
      (_hcur : fastAcc[k]'(by omega) = cur)
      (_hrest : ∀ (j : Nat) (hj₁ : k < j) (hj₂ : j ≤ n),
        fastAcc[j]'(by omega) = acc[n - j]'(by omega)),
      scanrM.loop f as cur k (by omega) acc =
        scanrMFast.loop f as cur i n_usize h_n h_i fastAcc := by
  induction k with
  | zero =>
    intro cur i n_usize h_n h_i h_k acc fastAcc hcur hrest
    rw [scanrM.loop, scanrMFast.loop]
    have hnot : ¬ 0 < i := by simp [USize.lt_iff_toNat_lt, h_k]
    simp only [Nat.lt_irrefl, hnot, ↓reduceDIte]
    congr 1
    apply Vector.ext
    intro j hj
    rw [Vector.getElem_cast, Vector.getElem_reverse, Vector.getElem_push]
    by_cases hj0 : j = 0
    · subst j
      simp [← hcur]
    · have hidx : n - 0 + 1 - 1 - j < n - 0 := by omega
      rw [dite_eq_left hidx]
      simpa using (hrest j (by omega) (by omega)).symm
  | succ k ih =>
    intro cur i n_usize h_n h_i h_k acc fastAcc hcur hrest
    rw [scanrM.loop, scanrMFast.loop]
    have hgt : 0 < i := by simp [USize.lt_iff_toNat_lt, h_k]
    have hpred : (i - 1).toNat = k := by rw [USize.pred_toNat hgt]; omega
    simp only [Nat.zero_lt_succ, hgt, ↓reduceDIte]
    have huget : as.uget (i - 1) (by omega) = as[k]'(by omega) := by
      -- The vector reads the same entry at the natural value of the machine index.
      change as[(i - 1).toNat]'(by omega) = _
      simp only [hpred]
    rw [huget]
    apply bind_congr
    intro next
    refine ih next (i - 1) n_usize h_n (by omega) hpred ((acc.push cur).cast (by omega))
      (fastAcc.uset (i - 1) next (by omega)) ?_ ?_
    · simp only [uset_eq_set, hpred, Vector.getElem_set_self]
    · intro j hj₁ hj₂
      rw [uset_eq_set, Vector.getElem_set_ne (h := by omega), Vector.getElem_cast,
        Vector.getElem_push]
      by_cases hji : j = k + 1
      · subst j
        simpa using hcur
      · have hlt : n - j < n - (k + 1) := by omega
        simpa only [hlt, ↓reduceDIte] using hrest j (by omega) hj₂

/-- The fast right scan agrees with `scanrM` when the length fits in a `USize`. -/
theorem scanrM_eq_scanrMFast [Monad m]
    {f : α → β → m β} {init : β} {as : Vector α n} {h_su : n < USize.size} :
    scanrM f init as = scanrMFast f init as h_su := by
  unfold scanrM scanrMFast
  have h_n := USize.toNat_ofNat_of_le_of_lt h_su (Nat.le_refl n)
  exact scanrM_loop_eq_scanrMFast_loop (f := f) (as := as) n init
    (USize.ofNat n) (USize.ofNat n) h_n (by omega) h_n
    (#v[].cast (by omega)) (Vector.replicate (n + 1) init)
    (by simp) (by intro j hj₁ hj₂; omega)

/--
Fold a function `f` over the list from the left, returning the vector of partial results.
-/
@[expose, inline]
def scanl (f : β → α → β) (init : β) (as : Vector α n) : Vector β (n + 1) :=
  Id.run <| as.scanlM (pure <| f · ·) init

/--
Fold a function `f` over the list from the right, returning the vector of partial results.
-/
@[expose, inline]
def scanr (f : α → β → β) (init : β) (as : Vector α n) : Vector β (n + 1) :=
  Id.run <| as.scanrM (pure <| f · ·) init
