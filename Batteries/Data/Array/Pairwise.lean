/-
Copyright (c) 2024 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public section

namespace Array

/--
`Pairwise R as` means that all the elements of the array `as` are `R`-related to all elements with
larger indices.

`Pairwise R #[1, 2, 3] ↔ R 1 2 ∧ R 1 3 ∧ R 2 3`

For example `as.Pairwise (· ≠ ·)` asserts that `as` has no duplicates, `as.Pairwise (· < ·)` asserts
that `as` is strictly sorted and `as.Pairwise (· ≤ ·)` asserts that `as` is weakly sorted.
-/
def Pairwise (R : α → α → Prop) (as : Array α) : Prop := as.toList.Pairwise R

theorem pairwise_iff_getElem {as : Array α} : as.Pairwise R ↔
    ∀ (i j : Nat) (_ : i < as.size) (_ : j < as.size), i < j → R as[i] as[j] := by
  unfold Pairwise; simp [List.pairwise_iff_getElem, length_toList]

instance (R : α → α → Prop) [DecidableRel R] (as) : Decidable (Pairwise R as) :=
  have : (∀ (j : Fin as.size) (i : Fin j.val), R as[i.val] (as[j.val])) ↔ Pairwise R as := by
    rw [pairwise_iff_getElem]
    constructor
    · intro h i j _ hj hlt; exact h ⟨j, hj⟩ ⟨i, hlt⟩
    · intro h ⟨j, hj⟩ ⟨i, hlt⟩; exact h i j (Nat.lt_trans hlt hj) hj hlt
  decidable_of_iff _ this

@[grind ←]
theorem pairwise_empty : #[].Pairwise R := by
  unfold Pairwise; exact List.Pairwise.nil

@[grind ←]
theorem pairwise_singleton (R : α → α → Prop) (a) : #[a].Pairwise R := by
  unfold Pairwise; exact List.pairwise_singleton ..

@[grind =]
theorem pairwise_pair : #[a, b].Pairwise R ↔ R a b := by
  unfold Pairwise; exact List.pairwise_pair

@[grind =]
theorem pairwise_append {as bs : Array α} :
    (as ++ bs).Pairwise R ↔ as.Pairwise R ∧ bs.Pairwise R ∧ (∀ x ∈ as, ∀ y ∈ bs, R x y) := by
  unfold Pairwise; simp [← mem_toList_iff, toList_append, ← List.pairwise_append]

@[grind =]
theorem pairwise_push {as : Array α} :
    (as.push a).Pairwise R ↔ as.Pairwise R ∧ (∀ x ∈ as, R x a) := by
  unfold Pairwise
  simp [← mem_toList_iff, toList_push, List.pairwise_append]

@[grind ←]
theorem pairwise_extract {as : Array α} (h : as.Pairwise R) (start stop) :
    (as.extract start stop).Pairwise R := by
  simp only [pairwise_iff_getElem, getElem_extract, size_extract] at h ⊢
  intro _ _ _ _ hlt
  apply h
  exact Nat.add_lt_add_left hlt start

@[grind ←]
theorem pairwise_take {as : Array α} (h : as.Pairwise R) (n : Nat) :
    (as.take n).Pairwise R := by
  rw [take_eq_extract]
  exact pairwise_extract h 0 n

@[grind ←]
theorem pairwise_drop {as : Array α} (h : as.Pairwise R) (n : Nat) :
    (as.drop n).Pairwise R := by
  rw [drop_eq_extract]
  exact pairwise_extract h n as.size

@[grind ←]
theorem pairwise_pop {as : Array α} (h : as.Pairwise R) :
    as.pop.Pairwise R := by
  rw [pairwise_iff_getElem] at h ⊢
  intro i j hi hj hlt
  have hi' : i < as.size := Nat.lt_of_lt_of_le hi (by rw [size_pop]; exact Nat.sub_le _ _)
  have hj' : j < as.size := Nat.lt_of_lt_of_le hj (by rw [size_pop]; exact Nat.sub_le _ _)
  rw [getElem_pop, getElem_pop]
  exact h i j hi' hj' hlt

theorem Pairwise.getElem_ne {as : Array α} (h : as.Pairwise R)
    (hsymm : ∀ {a b}, R a b → R b a) {i j : Nat}
    (hi : i < as.size) (hj : j < as.size) (hne : i ≠ j) : R as[i] as[j] := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact pairwise_iff_getElem.mp h i j hi hj hlt
  · exact hsymm (pairwise_iff_getElem.mp h j i hj hi hgt)

theorem pairwise_iff_getElem_ne {as : Array α} (hsymm : ∀ {a b}, R a b → R b a) :
    as.Pairwise R ↔ ∀ (i j : Nat) (_ : i < as.size) (_ : j < as.size), i ≠ j → R as[i] as[j] := by
  constructor
  · intro h i j hi hj hne
    exact h.getElem_ne hsymm hi hj hne
  · intro h
    rw [pairwise_iff_getElem]
    intro i j hi hj hlt
    exact h i j hi hj (Nat.ne_of_lt hlt)

theorem pairwise_toArray {l : List α} : l.toArray.Pairwise R ↔ l.Pairwise R :=
  Iff.rfl

theorem Pairwise.getElem {as : Array α} (h : as.Pairwise R) {i j : Nat}
    (hi : i < as.size) (hj : j < as.size) (hlt : i < j) : R as[i] as[j] :=
  pairwise_iff_getElem.mp h i j hi hj hlt

theorem Pairwise.imp {R S : α → α → Prop} {as : Array α}
    (h : ∀ {a b}, R a b → S a b) (hp : as.Pairwise R) : as.Pairwise S := by
  unfold Pairwise at hp ⊢
  exact hp.imp h

theorem Pairwise.imp_of_mem {R S : α → α → Prop} {as : Array α}
    (h : ∀ {a b}, a ∈ as → b ∈ as → R a b → S a b) (hp : as.Pairwise R) : as.Pairwise S := by
  unfold Pairwise at hp ⊢
  exact hp.imp_of_mem fun ha hb hab => h (mem_toList_iff.mp ha) (mem_toList_iff.mp hb) hab

theorem Pairwise.and {R S : α → α → Prop} {as : Array α}
    (hR : as.Pairwise R) (hS : as.Pairwise S) : as.Pairwise (fun a b => R a b ∧ S a b) := by
  unfold Pairwise at hR hS ⊢
  exact hR.and hS

theorem pairwise_and (R S : α → α → Prop) {as : Array α} :
    as.Pairwise (fun a b => R a b ∧ S a b) ↔ as.Pairwise R ∧ as.Pairwise S := by
  constructor
  · intro h
    exact ⟨h.imp fun hab => hab.1, h.imp fun hab => hab.2⟩
  · intro ⟨hR, hS⟩
    exact hR.and hS

@[grind ←]
theorem pairwise_of_forall {as : Array α} (h : ∀ a ∈ as, ∀ b ∈ as, R a b) :
    as.Pairwise R := by
  rw [pairwise_iff_getElem]
  intro i j hi hj _
  exact h as[i] (getElem_mem hi) as[j] (getElem_mem hj)

theorem pairwise_of_forall_getElem {as : Array α}
    (h : ∀ (i j : Nat) (_ : i < as.size) (_ : j < as.size), R as[i] as[j]) :
    as.Pairwise R := by
  rw [pairwise_iff_getElem]
  intro i j hi hj _
  exact h i j hi hj

@[simp, grind =]
theorem pairwise_replicate {n : Nat} {a : α} :
    (Array.replicate n a).Pairwise R ↔ n ≤ 1 ∨ R a a := by
  unfold Pairwise
  rw [toList_replicate, List.pairwise_replicate]

@[grind =]
theorem pairwise_ofFn {n : Nat} {f : Fin n → α} :
    (Array.ofFn f).Pairwise R ↔ ∀ i j : Fin n, i < j → R (f i) (f j) := by
  rw [pairwise_iff_getElem]
  simp only [size_ofFn, getElem_ofFn]
  constructor
  · intro h i j hij
    exact h i.val j.val i.isLt j.isLt hij
  · intro h i j hi hj hij
    exact h ⟨i, hi⟩ ⟨j, hj⟩ hij

@[grind =]
theorem pairwise_map {f : α → β} {as : Array α} :
    (as.map f).Pairwise R ↔ as.Pairwise (fun a b => R (f a) (f b)) := by
  unfold Pairwise
  rw [toList_map, List.pairwise_map]

theorem Pairwise.map {R : α → α → Prop} {S : β → β → Prop} {f : α → β} {as : Array α}
    (h : ∀ {a b}, R a b → S (f a) (f b)) (hp : as.Pairwise R) : (as.map f).Pairwise S := by
  rw [pairwise_map]
  exact hp.imp h

@[grind =]
theorem pairwise_filter (p : α → Bool) (R : α → α → Prop) {as : Array α} :
    (as.filter p).Pairwise R ↔ as.Pairwise (fun x y => p x = true → p y = true → R x y) := by
  unfold Pairwise
  rw [toList_filter]
  exact List.pairwise_filter

theorem Pairwise.filter {p : α → Bool} {as : Array α} (hp : as.Pairwise R) :
    (as.filter p).Pairwise R :=
  (pairwise_filter p R).mpr (hp.imp fun h _ _ => h)

@[simp, grind =]
theorem pairwise_reverse {as : Array α} :
    as.reverse.Pairwise R ↔ as.Pairwise (fun a b => R b a) := by
  unfold Pairwise
  rw [toList_reverse, List.pairwise_reverse]

theorem Pairwise.reverse {as : Array α} (hp : as.Pairwise (fun a b => R b a)) :
    as.reverse.Pairwise R :=
  pairwise_reverse.mpr hp

@[grind ←]
theorem Pairwise.eraseIdx {as : Array α} {i : Nat} (hp : as.Pairwise R) (h : i < as.size) :
    (as.eraseIdx i h).Pairwise R := by
  unfold Pairwise at hp ⊢
  rw [toList_eraseIdx]
  exact hp.sublist (List.eraseIdx_sublist _ _)

theorem pairwise_setIfInBounds {as : Array α} {i : Nat} {a : α} (hi : i < as.size) :
    (as.setIfInBounds i a).Pairwise R ↔
      (∀ (j : Nat) (hj : j < i), R (as[j]'(Nat.lt_trans hj hi)) a) ∧
      (∀ (j : Nat) (hj : j < as.size), i < j → R a as[j]) ∧
      (∀ (j k : Nat) (hj : j < as.size) (hk : k < as.size),
        j < k → j ≠ i → k ≠ i → R as[j] as[k]) := by
  rw [pairwise_iff_getElem]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro j hji
      have hj : j < as.size := Nat.lt_trans hji hi
      have h0 := h j i (by rw [size_setIfInBounds]; exact hj)
        (by rw [size_setIfInBounds]; exact hi) hji
      rw [getElem_setIfInBounds hj, getElem_setIfInBounds hi, ite_eq_left rfl,
        ite_eq_right (Ne.symm (Nat.ne_of_lt hji))] at h0
      exact h0
    · intro j hj hij
      have h0 := h i j (by rw [size_setIfInBounds]; exact hi)
        (by rw [size_setIfInBounds]; exact hj) hij
      rw [getElem_setIfInBounds hi, getElem_setIfInBounds hj, ite_eq_left rfl,
        ite_eq_right (Nat.ne_of_lt hij)] at h0
      exact h0
    · intro j k hj hk hjk hji hki
      have h0 := h j k (by rw [size_setIfInBounds]; exact hj)
        (by rw [size_setIfInBounds]; exact hk) hjk
      rw [getElem_setIfInBounds hj, getElem_setIfInBounds hk] at h0
      simpa only [ite_eq_right (Ne.symm hji), ite_eq_right (Ne.symm hki)] using h0
  · intro ⟨hleft, hright, hrest⟩ j k hj hk hjk
    have hj' : j < as.size := by simpa using hj
    have hk' : k < as.size := by simpa using hk
    rw [getElem_setIfInBounds hj', getElem_setIfInBounds hk']
    by_cases hji : i = j
    · subst hji
      simp only [↓reduceIte, ite_eq_right (Nat.ne_of_lt hjk)]
      exact hright k hk' hjk
    · by_cases hki : i = k
      · subst hki
        simp only [ite_eq_right hji, ↓reduceIte]
        exact hleft j hjk
      · simp only [ite_eq_right hji, ite_eq_right hki]
        exact hrest j k hj' hk' hjk (Ne.symm hji) (Ne.symm hki)

theorem Pairwise.setIfInBounds {as : Array α} {i : Nat} {a : α}
    (hp : as.Pairwise R)
    (hleft : ∀ (j : Nat), j < i → ∀ (hj : j < as.size), R as[j] a)
    (hright : ∀ (j : Nat) (_ : j < as.size), i < j → R a as[j]) :
    (as.setIfInBounds i a).Pairwise R := by
  by_cases hi : i < as.size
  · rw [pairwise_setIfInBounds hi]
    refine ⟨fun j hji => hleft j hji (Nat.lt_trans hji hi), hright, ?_⟩
    intro j k hj hk hjk _ _
    exact hp.getElem hj hk hjk
  · rw [pairwise_iff_getElem] at hp ⊢
    intro j k hj hk hjk
    have hj' : j < as.size := by simpa using hj
    have hk' : k < as.size := by simpa using hk
    rw [getElem_setIfInBounds hj', getElem_setIfInBounds hk']
    have hij : i ≠ j := fun h => hi (h ▸ hj')
    have hik : i ≠ k := fun h => hi (h ▸ hk')
    simpa only [ite_eq_right hij, ite_eq_right hik] using hp j k hj' hk' hjk
