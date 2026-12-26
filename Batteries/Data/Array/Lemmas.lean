/-
Copyright (c) 2021 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Mario Carneiro, Gabriel Ebner
-/
module

public import Batteries.Data.Array.Basic
public import Batteries.Data.List.Basic
import Batteries.Data.List.Lemmas
import all Init.Data.Array.Subarray

/-!
# Lemmas about `Array`
-/

public section

namespace Array

/-! ## equalSet -/

@[simp] theorem equalSet_eq_true [BEq α] [LawfulBEq α] (xs ys : Array α) :
    xs.equalSet ys = true ↔ ∀ a, a ∈ xs ↔ a ∈ ys := by
  simp only [equalSet, Bool.and_eq_true, all_eq_true', contains_iff_mem,
    iff_iff_implies_and_implies, forall_and]

/-! ## idxOf? -/

@[grind =]
theorem idxOf?_toList [BEq α] {a : α} {l : Array α} :
    l.toList.idxOf? a = l.idxOf? a := by
  rcases l with ⟨l⟩
  simp

/-! ## erase -/

@[simp, grind =] theorem toList_erase [BEq α] (l : Array α) (a : α) :
    (l.erase a).toList = l.toList.erase a := by
  rcases l with ⟨l⟩
  simp

@[simp] theorem size_eraseIdxIfInBounds (a : Array α) (i : Nat) :
    (a.eraseIdxIfInBounds i).size = if i < a.size then a.size-1 else a.size := by
  grind

theorem toList_drop (as: Array α) (n : Nat) :
    (as.drop n).toList = as.toList.drop n := by
  simp only [drop, toList_extract, size_eq_length_toList, List.drop_eq_extract]

/-! ## back -/

@[simp] theorem back_push {xs : Array α} {x : α} : (xs.push x).back = x := by
  simp [back_eq_getElem]

/-! ## set -/

/-! ## map -/

/-! ## mem -/

/-! ## insertAt -/

/-! ## extract -/

@[simp] theorem extract_empty_of_start_eq_stop {a : Array α} :
    a.extract i i = #[] := by grind

theorem extract_append_of_stop_le_size_left {a b : Array α} (h : j ≤ a.size) :
    (a ++ b).extract i j = a.extract i j := by grind

theorem extract_append_of_size_left_le_start {a b : Array α} (h : a.size ≤ i) :
    (a ++ b).extract i j = b.extract (i - a.size) (j - a.size) := by
  rw [extract_append]; grind

theorem extract_eq_of_size_le_stop {a : Array α} (h : a.size ≤ j) :
    a.extract i j = a.extract i := by grind

/-! ## swapIfInBounds -/
@[simp, grind =] theorem toList_swapIfInBounds {a : Array α} :
    (a.swapIfInBounds i j).toList = a.toList.swap i j := List.ext_getElem (by simp) (by grind)

/-! ### rangeMin/Max -/

private theorem compare_self_isGE [Ord α] [Std.TransOrd α] (a : α) : (compare a a).isGE := by
  rw [Std.compare_self]
  rfl

private theorem foldl_mem_or_eq_of_choice {f : α → α → α} {d : α} {l : List α}
    (hchoice : ∀ d y, f d y = d ∨ f d y = y) :
    l.foldl f d = d ∨ l.foldl f d ∈ l := by
  induction l generalizing d with
  | nil => exact Or.inl rfl
  | cons y ys ih =>
    rw [List.foldl_cons]
    rcases ih (d := f d y) with h | h
    · rcases hchoice d y with hd | hd
      · left
        rw [hd] at h ⊢
        exact h
      · right
        rw [hd] at h ⊢
        simp [h]
    · right
      simp [h]

private theorem foldl_isGE_of_choice [Ord α] [Std.TransOrd α] {f : α → α → α} {d : α}
    {l : List α} (hchoice : ∀ d y, f d y = d ∨ f d y = y)
    (hge_d : ∀ d y, f d y = d → (compare y d).isGE)
    (hge_y : ∀ d y, f d y = y → (compare d y).isGE) :
    ∀ x ∈ d :: l, (compare x (l.foldl f d)).isGE := by
  induction l generalizing d with
  | nil =>
    intro x hx
    simp only [List.mem_singleton] at hx
    subst x
    exact compare_self_isGE d
  | cons y ys ih =>
    intro x hx
    rw [List.foldl_cons]
    have hd'd : (compare d (f d y)).isGE := by
      rcases hchoice d y with h | h
      · rw [h]; exact compare_self_isGE d
      · rw [h]; exact hge_y d y h
    have hd'y : (compare y (f d y)).isGE := by
      rcases hchoice d y with h | h
      · rw [h]; exact hge_d d y h
      · rw [h]; exact compare_self_isGE y
    have hd'r := ih (d := f d y) _ List.mem_cons_self
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact Std.TransOrd.isGE_trans hd'd hd'r
    · exact Std.TransOrd.isGE_trans hd'y hd'r
    · exact ih (d := f d y) x (List.mem_cons_of_mem _ hx)

/-! ### min -/

private theorem minStep_choice [Ord α] (d y : α) :
    (if compare y d |>.isLT then y else d) = d ∨
      (if compare y d |>.isLT then y else d) = y := by
  grind

private theorem minStep_ge_d [Ord α] [Std.TransOrd α] (d y : α)
    (h : (if compare y d |>.isLT then y else d) = d) : (compare y d).isGE := by
  cases hc : compare y d <;> simp_all

private theorem minStep_ge_y [Ord α] [Std.TransOrd α] (d y : α)
    (h : (if compare y d |>.isLT then y else d) = y) : (compare d y).isGE := by
  cases hc : compare y d <;> simp_all [Std.OrientedCmp.gt_of_lt]

private theorem rangeMinWith_eq_foldl [Ord α] (xs : Array α) (d : α) (start stop : Nat) :
    xs.rangeMinWith d start stop =
      (xs.extract start stop).toList.foldl
        (fun min x => if compare x min |>.isLT then x else min) d := by
  unfold Array.rangeMinWith
  rw [Array.foldl_eq_foldl_extract, ← Array.foldl_toList]

@[grind]
theorem rangeMinWith_mem_or_eq [Ord α] (xs : Array α) (d : α) (start stop : Nat) :
    xs.rangeMinWith d start stop = d ∨
      xs.rangeMinWith d start stop ∈ xs.extract start stop := by
  rw [rangeMinWith_eq_foldl]
  rcases foldl_mem_or_eq_of_choice (f := fun min x => if compare x min |>.isLT then x else min)
    (d := d) (l := (xs.extract start stop).toList) minStep_choice with h | h
  · exact Or.inl h
  · exact Or.inr (Array.mem_toList_iff.mp h)

@[grind]
theorem rangeMinWith_le [Ord α] [Std.TransOrd α] (xs : Array α) (d : α) (start stop : Nat)
    {x : α} (hx : x = d ∨ x ∈ xs.extract start stop) :
    (compare (xs.rangeMinWith d start stop) x).isLE := by
  rw [rangeMinWith_eq_foldl]
  have h := foldl_isGE_of_choice (f := fun min x => if compare x min |>.isLT then x else min)
    (d := d) (l := (xs.extract start stop).toList) minStep_choice
    minStep_ge_d minStep_ge_y x ?_
  · exact Std.OrientedCmp.isGE_iff_isLE.mp h
  · rcases hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (Array.mem_toList_iff.mpr hx)

/-! ### max -/

@[grind]
theorem rangeMaxWith_mem_or_eq [Ord α] (xs : Array α) (d : α) (start stop : Nat) :
    xs.rangeMaxWith d start stop = d ∨
      xs.rangeMaxWith d start stop ∈ xs.extract start stop := by
  unfold Array.rangeMaxWith
  exact @rangeMinWith_mem_or_eq α (Ord.opposite (inferInstance : Ord α)) xs d start stop

@[grind]
theorem rangeMaxWith_ge [Ord α] [Std.TransOrd α] (xs : Array α) (d : α) (start stop : Nat)
    {x : α} (hx : x = d ∨ x ∈ xs.extract start stop) :
    (compare (xs.rangeMaxWith d start stop) x).isGE := by
  unfold Array.rangeMaxWith
  exact Std.OrientedCmp.isGE_iff_isLE.mpr
    (@rangeMinWith_le α (Ord.opposite (inferInstance : Ord α)) _ xs d start stop x hx)

private theorem getElem_mem_extract {xs : Array α} {start stop i : Nat}
    (h1 : start ≤ i) (h2 : i < stop) (h3 : i < xs.size) :
    xs[i]'h3 ∈ xs.extract start stop := by
  rw [Array.mem_extract_iff_getElem]
  refine ⟨i - start, by lia, ?_⟩
  simp only [Nat.add_sub_of_le h1]

private theorem mem_extract_of_mem_extract_succ {xs : Array α} {start stop : Nat} {a : α}
    (h : a ∈ xs.extract (start + 1) stop) : a ∈ xs.extract start stop := by
  rw [Array.mem_extract_iff_getElem] at h ⊢
  obtain ⟨k, hk, rfl⟩ := h
  refine ⟨k + 1, by lia, ?_⟩
  simp only [show start + (k + 1) = start + 1 + k by lia]

@[grind]
theorem rangeMinD_mem_or_eq [Ord α] (xs : Array α) (d : α) (start stop : Nat) :
    xs.rangeMinD d start stop = d ∨ xs.rangeMinD d start stop ∈ xs.extract start stop := by
  unfold Array.rangeMinD
  split
  · rename_i h
    rcases rangeMinWith_mem_or_eq xs (xs[start]'h.1) (start + 1) stop with hr | hr
    · exact Or.inr (by rw [hr]; exact getElem_mem_extract (Nat.le_refl _) h.2 h.1)
    · exact Or.inr (mem_extract_of_mem_extract_succ hr)
  · exact Or.inl rfl

@[grind]
theorem rangeMinD_le [Ord α] [Std.TransOrd α] (xs : Array α) (d : α) (start stop : Nat)
    {x : α} (hx : x ∈ xs.extract start stop) :
    (compare (xs.rangeMinD d start stop) x).isLE := by
  unfold Array.rangeMinD
  split
  · rename_i h
    rw [Array.mem_extract_iff_getElem] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    cases k with
    | zero =>
      exact rangeMinWith_le xs (xs[start]'h.1) (start + 1) stop (x := xs[start]) (Or.inl rfl)
    | succ k =>
      apply rangeMinWith_le
      exact Or.inr (by
        rw [Array.mem_extract_iff_getElem]
        refine ⟨k, by lia, ?_⟩
        simp only [show start + 1 + k = start + (k + 1) by lia])
  · rw [Array.mem_extract_iff_getElem] at hx
    obtain ⟨k, hk, -⟩ := hx
    lia

@[simp, grind =] theorem rangeMin?_eq_none_iff [Ord α] {xs : Array α} {start stop : Nat} :
    xs.rangeMin? start stop = none ↔ ¬(start < xs.size ∧ start < stop) := by
  unfold Array.rangeMin?
  split <;> simp_all

@[grind →]
theorem rangeMin?_mem [Ord α] {xs : Array α} {start stop : Nat} {a : α}
    (h : xs.rangeMin? start stop = some a) : a ∈ xs.extract start stop := by
  unfold Array.rangeMin? at h
  split at h
  · rename_i hlt
    injection h with h'
    subst h'
    rcases rangeMinD_mem_or_eq xs (xs[start]'hlt.1) start stop with hr | hr
    · rw [hr]
      exact getElem_mem_extract (Nat.le_refl _) hlt.2 hlt.1
    · exact hr
  · simp at h

@[grind →]
theorem rangeMin?_le [Ord α] [Std.TransOrd α] {xs : Array α} {start stop : Nat} {a x : α}
    (h : xs.rangeMin? start stop = some a) (hx : x ∈ xs.extract start stop) :
    (compare a x).isLE := by
  unfold Array.rangeMin? at h
  split at h
  · rename_i hlt
    injection h with h'
    subst h'
    exact rangeMinD_le xs (xs[start]'hlt.1) start stop hx
  · simp at h

@[grind]
theorem rangeMinI_mem_or_eq [Ord α] [Inhabited α] (xs : Array α) (start stop : Nat) :
    xs.rangeMinI start stop = default ∨ xs.rangeMinI start stop ∈ xs.extract start stop := by
  unfold Array.rangeMinI
  exact rangeMinD_mem_or_eq xs default start stop

@[grind]
theorem rangeMinI_le [Ord α] [Std.TransOrd α] [Inhabited α] (xs : Array α) (start stop : Nat)
    {x : α} (hx : x ∈ xs.extract start stop) :
    (compare (xs.rangeMinI start stop) x).isLE := by
  unfold Array.rangeMinI
  exact rangeMinD_le xs default start stop hx

@[grind]
theorem rangeMaxD_mem_or_eq [Ord α] (xs : Array α) (d : α) (start stop : Nat) :
    xs.rangeMaxD d start stop = d ∨ xs.rangeMaxD d start stop ∈ xs.extract start stop := by
  unfold Array.rangeMaxD
  exact @rangeMinD_mem_or_eq α (Ord.opposite (inferInstance : Ord α)) xs d start stop

@[grind]
theorem rangeMaxD_ge [Ord α] [Std.TransOrd α] (xs : Array α) (d : α) (start stop : Nat)
    {x : α} (hx : x ∈ xs.extract start stop) :
    (compare (xs.rangeMaxD d start stop) x).isGE := by
  unfold Array.rangeMaxD
  exact Std.OrientedCmp.isGE_iff_isLE.mpr
    (@rangeMinD_le α (Ord.opposite (inferInstance : Ord α)) _ xs d start stop x hx)

@[simp, grind =] theorem rangeMax?_eq_none_iff [Ord α] {xs : Array α} {start stop : Nat} :
    xs.rangeMax? start stop = none ↔ ¬(start < xs.size ∧ start < stop) := by
  unfold Array.rangeMax?
  exact @rangeMin?_eq_none_iff α (Ord.opposite (inferInstance : Ord α)) xs start stop

@[grind →]
theorem rangeMax?_mem [Ord α] {xs : Array α} {start stop : Nat} {a : α}
    (h : xs.rangeMax? start stop = some a) : a ∈ xs.extract start stop := by
  unfold Array.rangeMax? at h
  exact @rangeMin?_mem α (Ord.opposite (inferInstance : Ord α)) xs start stop a h

@[grind →]
theorem rangeMax?_ge [Ord α] [Std.TransOrd α] {xs : Array α} {start stop : Nat} {a x : α}
    (h : xs.rangeMax? start stop = some a) (hx : x ∈ xs.extract start stop) :
    (compare a x).isGE := by
  unfold Array.rangeMax? at h
  exact Std.OrientedCmp.isGE_iff_isLE.mpr
    (@rangeMin?_le α (Ord.opposite (inferInstance : Ord α)) _ xs start stop a x h hx)

@[grind]
theorem rangeMaxI_mem_or_eq [Ord α] [Inhabited α] (xs : Array α) (start stop : Nat) :
    xs.rangeMaxI start stop = default ∨ xs.rangeMaxI start stop ∈ xs.extract start stop := by
  unfold Array.rangeMaxI
  exact @rangeMinI_mem_or_eq α (Ord.opposite (inferInstance : Ord α)) _ xs start stop

@[grind]
theorem rangeMaxI_ge [Ord α] [Std.TransOrd α] [Inhabited α] (xs : Array α) (start stop : Nat)
    {x : α} (hx : x ∈ xs.extract start stop) :
    (compare (xs.rangeMaxI start stop) x).isGE := by
  unfold Array.rangeMaxI
  exact Std.OrientedCmp.isGE_iff_isLE.mpr
    (@rangeMinI_le α (Ord.opposite (inferInstance : Ord α)) _ _ xs start stop x hx)

end Array

namespace Subarray

private theorem any_eq_toList_any (as : Subarray α) (p : α → Bool) :
    as.any p = as.toList.any p := by
  rw [Bool.eq_iff_iff]
  rw [show as.any p = as.array.any p as.start as.stop from rfl]
  rw [Array.any_iff_exists]
  rw [show as.toList = (as.array.toList.take as.stop).drop as.start from
    Subarray.toList_eq_drop_take]
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i, hsize, hge, hlt, hp⟩
    refine ⟨as.array[i], ?_, hp⟩
    rw [List.mem_drop_iff_getElem]
    refine ⟨i - as.start, ?_, ?_⟩
    · rw [List.length_take, Nat.min_eq_left (by simpa using as.stop_le_array_size)]
      lia
    · simp only [Nat.add_sub_of_le hge, List.getElem_take, Array.getElem_toList]
  · rintro ⟨x, hx, hp⟩
    rw [List.mem_drop_iff_getElem] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    rw [List.length_take] at hj
    simp only [Array.length_toList] at hj
    have hstop := as.stop_le_array_size
    rw [Nat.min_eq_left hstop] at hj
    refine ⟨as.start + j, ?_, ?_, ?_, ?_⟩
    · lia
    · lia
    · lia
    · rw [List.getElem_take, Array.getElem_toList] at hp
      exact hp

@[simp, grind =] theorem isEmpty_eq_toList_isEmpty (as : Subarray α) :
    as.isEmpty = as.toList.isEmpty := by
  rw [Bool.eq_iff_iff]
  simp only [Subarray.isEmpty, beq_iff_eq]
  rw [List.isEmpty_iff, Subarray.toList_eq_drop_take, List.eq_nil_iff_length_eq_zero]
  simp [List.length_take, Subarray.stop_le_array_size]
  have hle := as.start_le_stop
  constructor <;> intro h <;> lia

@[simp, grind =] theorem contains_eq_toList_contains [BEq α] (as : Subarray α) (a : α) :
    as.contains a = as.toList.contains a := by
  rw [Subarray.contains, List.contains_eq_any_beq]
  exact any_eq_toList_any as (a == ·)

@[grind =] theorem contains_eq_toArray_contains [BEq α] (as : Subarray α) (a : α) :
    as.contains a = as.toArray.contains a := by
  rw [contains_eq_toList_contains, ← Subarray.toArray_toList, List.contains_toArray]

@[simp, grind =] theorem popHead?_eq_none_iff {as : Subarray α} :
    as.popHead? = none ↔ as.toList = [] := by
  unfold Subarray.popHead?
  split
  · rename_i hlt
    have hpos : 0 < as.toList.length := by
      rw [Subarray.length_toList, Subarray.size_eq]
      lia
    constructor
    · intro h; simp at h
    · intro h
      rw [h] at hpos
      simp at hpos
  · rename_i hlt
    constructor
    · intro _
      apply List.eq_nil_of_length_eq_zero
      rw [Subarray.length_toList, Subarray.size_eq]
      have := as.start_le_stop
      lia
    · intro _; rfl

@[grind →]
theorem popHead?_some_toList {as : Subarray α} {p : α × Subarray α}
    (h : as.popHead? = some p) : as.toList = p.1 :: p.2.toList := by
  obtain ⟨a, tail⟩ := p
  unfold Subarray.popHead? at h
  split at h
  · rename_i hlt
    injection h with h'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    rw [Subarray.toList_eq_drop_take, Subarray.toList_eq_drop_take]
    have hstop : as.stop ≤ as.array.toList.length := by
      simpa using as.stop_le_array_size
    have hlen : as.start < (List.take as.stop as.array.toList).length := by
      rw [List.length_take, Nat.min_eq_left hstop]
      exact hlt
    rw [List.drop_eq_getElem_cons hlen]
    congr 1
    rw [List.getElem_take, Array.getElem_toList]
  · simp at h

end Subarray
