/-
Copyright (c) 2024 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro, François G. Dorais
-/
module

import all Init.Data.Array.QSort.Basic

/-!
# Correctness of `Array.qsort`

We prove that `Array.qsort lt lo hi` permutes its input, leaves the array unchanged outside the
range `lo..=hi`, and sorts that range whenever `lt` is irreflexive and transitive.
-/

namespace Array

/-- `bs` agrees with `as` outside `[lo, hi]` and every entry of `bs` in `[lo, hi]` is an entry of
`as` in `[lo, hi]`. -/
private structure QSortStab (lo hi : Nat) (as bs : Vector α n) : Prop where
  eq : ∀ k (h : k < n), k < lo ∨ hi < k → bs[k] = as[k]
  mem : ∀ k (h : k < n), lo ≤ k → k ≤ hi →
    ∃ k', ∃ h' : k' < n, lo ≤ k' ∧ k' ≤ hi ∧ bs[k] = as[k']

private theorem QSortStab.refl (as : Vector α n) : QSortStab lo hi as as :=
  ⟨fun _ _ _ => rfl, fun k h h₁ h₂ => ⟨k, h, h₁, h₂, rfl⟩⟩

private theorem QSortStab.trans (h₁ : QSortStab lo hi as bs) (h₂ : QSortStab lo hi bs cs) :
    QSortStab lo hi as cs where
  eq k h hk := (h₂.eq k h hk).trans (h₁.eq k h hk)
  mem k h hlo hhi := by
    obtain ⟨k', h', hlo', hhi', e⟩ := h₂.mem k h hlo hhi
    obtain ⟨k'', h'', hlo'', hhi'', e'⟩ := h₁.mem k' h' hlo' hhi'
    exact ⟨k'', h'', hlo'', hhi'', e.trans e'⟩

private theorem QSortStab.mono (h : QSortStab lo hi as bs) (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    QSortStab lo' hi' as bs where
  eq k hk hk' := h.eq k hk (by lia)
  mem k hk h₁ h₂ := by
    by_cases hk' : lo ≤ k ∧ k ≤ hi
    · obtain ⟨k', h', _, _, e⟩ := h.mem k hk hk'.1 hk'.2
      exact ⟨k', h', by lia, by lia, e⟩
    · exact ⟨k, hk, h₁, h₂, h.eq k hk (by lia)⟩

private theorem QSortStab.swap (as : Vector α n) (hi₁ : i < n) (hj₁ : j < n)
    (hi' : lo ≤ i ∧ i ≤ hi) (hj' : lo ≤ j ∧ j ≤ hi) :
    QSortStab lo hi as (as.swap i j hi₁ hj₁) where
  eq k h hk := by rw [Vector.getElem_swap]; grind
  mem k h h₁ h₂ := by
    rw [Vector.getElem_swap]
    split
    · exact ⟨j, hj₁, hj'.1, hj'.2, rfl⟩
    · split
      · exact ⟨i, hi₁, hi'.1, hi'.2, rfl⟩
      · exact ⟨k, h, h₁, h₂, rfl⟩

private theorem qpartition_loop_spec (lt : α → α → Bool)
    (lo hi : Nat) (hhi : hi < n) (pivot : α) (as : Vector α n) (i k : Nat) (ilo ik w)
    (h₁ : ∀ j (h : j < n), lo ≤ j → j < i → lt as[j] pivot)
    (h₂ : ∀ j (h : j < n), i ≤ j → j < k → ¬lt as[j] pivot)
    (h₃ : as[hi] = pivot) :
    let r := qpartition.loop lt lo hi hhi pivot as i k ilo ik w
    r.2.Perm as ∧ QSortStab lo hi as r.2 ∧
    ∃ hm : r.1.1 < n, r.2[r.1.1] = pivot ∧
      (∀ j (h : j < n), lo ≤ j → j < r.1.1 → lt r.2[j] pivot) ∧
      (∀ j (h : j < n), r.1.1 < j → j ≤ hi → ¬lt r.2[j] pivot) ∧
      ((∃ j, ∃ h : j < n, i ≤ j ∧ j < hi ∧ ¬lt as[j] pivot) → r.1.1 < hi) := by
  fun_induction qpartition.loop lt lo hi hhi pivot as i k ilo ik w with
  | case1 as i k ilo ik w h hlt ih =>
    obtain ⟨hp, hs, hm, e, l, r, ex⟩ := ih
      (by intro j hj _ _; rw [Vector.getElem_swap]; grind)
      (by intro j hj _ _; rw [Vector.getElem_swap]; grind)
      (by rw [Vector.getElem_swap]; grind)
    refine ⟨hp.trans (Vector.swap_perm ..), (QSortStab.swap as _ _ (by lia) (by lia)).trans hs,
      hm, e, l, r, fun ⟨j, hj, h₁', h₂', h₃'⟩ => ex ?_⟩
    by_cases hji : j = i
    · subst hji
      refine ⟨k, by lia, ?_, h, ?_⟩
      · have : j ≠ k := by rintro rfl; exact h₃' hlt
        lia
      · rw [Vector.getElem_swap]; grind
    · refine ⟨j, hj, ?_, h₂', ?_⟩
      · have : j ≠ k := by rintro rfl; exact h₃' hlt
        lia
      · rw [Vector.getElem_swap]; grind
  | case2 as i k ilo ik w h hlt ih =>
    obtain ⟨hp, hs, hm, e, l, r, ex⟩ := ih h₁ (by intro j hj _ _; grind) h₃
    exact ⟨hp, hs, hm, e, l, r, ex⟩
  | case3 as i k ilo ik w h =>
    dsimp only
    refine ⟨Vector.swap_perm .., QSortStab.swap as _ _ (by lia) (by lia), by lia,
      ?_, ?_, ?_, ?_⟩
    · rw [Vector.getElem_swap]; grind
    · intro j hj _ _; rw [Vector.getElem_swap]; grind
    · intro j hj _ _; rw [Vector.getElem_swap]; grind
    · intro ⟨j, hj, _, _, _⟩; lia


private theorem ite_swap_spec (c : Bool) (as : Vector α n) (hi₁ : i < n) (hj₁ : j < n)
    (hi' : lo ≤ i ∧ i ≤ hi) (hj' : lo ≤ j ∧ j ≤ hi) :
    (if c then as.swap i j hi₁ hj₁ else as).Perm as ∧
      QSortStab lo hi as (if c then as.swap i j hi₁ hj₁ else as) := by
  split
  · exact ⟨Vector.swap_perm .., QSortStab.swap as _ _ hi' hj'⟩
  · exact ⟨.refl _, .refl _⟩

private theorem qpartition_loop_start (lt : α → α → Bool) (as bs : Vector α n) (lo hi : Nat)
    (w : lo ≤ hi) (hhi : hi < n) (hp : bs.Perm as) (hs : QSortStab lo hi as bs)
    (hex : (∀ a b, lt a b → ¬lt b a) → lo < hi →
      ∃ j, ∃ h : j < n, lo ≤ j ∧ j < hi ∧ ¬lt bs[j] bs[hi]) :
    let r := qpartition.loop lt lo hi hhi bs[hi] bs lo lo (Nat.le_refl _) (Nat.le_refl _) w
    r.2.Perm as ∧ QSortStab lo hi as r.2 ∧ ∃ hm : r.1.1 < n,
      (∀ j (h : j < n), lo ≤ j → j < r.1.1 → lt r.2[j] r.2[r.1.1]) ∧
      (∀ j (h : j < n), r.1.1 < j → j ≤ hi → ¬lt r.2[j] r.2[r.1.1]) ∧
      ((∀ a b, lt a b → ¬lt b a) → lo < hi → r.1.1 < hi) := by
  obtain ⟨hp', hs', hm, e, l, r, ex⟩ :=
    qpartition_loop_spec lt lo hi hhi bs[hi] bs lo lo (Nat.le_refl _) (Nat.le_refl _) w
      (fun _ _ _ _ => by lia) (fun _ _ _ _ => by lia) rfl
  refine ⟨hp'.trans hp, hs.trans hs', hm, ?_, ?_, fun asymm h => ex (hex asymm h)⟩
  · intro j hj h₁ h₂; rw [e]; exact l j hj h₁ h₂
  · intro j hj h₁ h₂; rw [e]; exact r j hj h₁ h₂

private theorem ite_swap_not_lt (lt : α → α → Bool) (asymm : ∀ a b, lt a b → ¬lt b a)
    (as : Vector α n) (hi₁ : i < n) (hj₁ : j < n) (hij : i ≠ j) :
    ¬lt (if lt as[i] as[j] then as.swap i j hi₁ hj₁ else as)[i]
      (if lt as[i] as[j] then as.swap i j hi₁ hj₁ else as)[j] := by
  split
  · rw [Vector.getElem_swap, Vector.getElem_swap]; grind
  · assumption

private theorem qpartition_spec (lt : α → α → Bool)
    (as : Vector α n) (lo hi : Nat) (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) :
    let r := qpartition as lt lo hi w hlo hhi
    r.2.Perm as ∧ QSortStab lo hi as r.2 ∧ ∃ hm : r.1.1 < n,
      (∀ j (h : j < n), lo ≤ j → j < r.1.1 → lt r.2[j] r.2[r.1.1]) ∧
      (∀ j (h : j < n), r.1.1 < j → j ≤ hi → ¬lt r.2[j] r.2[r.1.1]) ∧
      ((∀ a b, lt a b → ¬lt b a) → lo < hi → r.1.1 < hi) := by
  unfold qpartition
  dsimp only
  have hmid : lo ≤ (lo + hi) / 2 ∧ (lo + hi) / 2 ≤ hi := by lia
  have hlo' : lo ≤ lo ∧ lo ≤ hi := by lia
  have hhi' : lo ≤ hi ∧ hi ≤ hi := by lia
  obtain ⟨p₁, s₁⟩ := ite_swap_spec (lt as[(lo + hi) / 2] as[lo]) as hlo (by lia) hlo' hmid
  generalize (if lt as[(lo + hi) / 2] as[lo] then _ else _) = as₁ at p₁ s₁
  obtain ⟨p₂, s₂⟩ := ite_swap_spec (lt as₁[hi] as₁[lo]) as₁ hlo hhi hlo' hhi'
  generalize (if lt as₁[hi] as₁[lo] then _ else _) = as₂ at p₂ s₂
  have hmidn : (lo + hi) / 2 < n := by lia
  obtain ⟨p₃, s₃⟩ :=
    ite_swap_spec (lt as₂[(lo + hi) / 2] as₂[hi]) as₂ hmidn hhi hmid hhi'
  have e₃ := fun asymm => ite_swap_not_lt lt asymm as₂ hmidn hhi
  generalize (if lt as₂[(lo + hi) / 2] as₂[hi] then _ else _) = as₃ at p₃ s₃ e₃
  exact qpartition_loop_start lt as as₃ lo hi w hhi (p₃.trans (p₂.trans p₁))
    (s₁.trans (s₂.trans s₃)) fun asymm h =>
      ⟨(lo + hi) / 2, hmidn, hmid.1, by lia, e₃ asymm (by lia)⟩

private theorem qsort_sort_spec (lt : α → α → Bool) (as : Vector α n) (lo hi : Nat)
    (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) :
    (qsort.sort lt as lo hi w hlo hhi).Perm as ∧
      QSortStab lo hi as (qsort.sort lt as lo hi w hlo hhi) := by
  fun_induction qsort.sort lt as lo hi w hlo hhi with
  | case1 as lo hi w hlo hhi h mid hmid as₁ e =>
    have := qpartition_spec lt as lo hi w hlo hhi
    rw [e] at this
    exact ⟨this.1, this.2.1⟩
  | case2 as lo hi w hlo hhi h mid hmid as₁ e _ ih₁ ih₂ =>
    have := qpartition_spec lt as lo hi w hlo hhi
    rw [e] at this
    dsimp only at this
    exact ⟨ih₂.1.trans (ih₁.1.trans this.1),
      this.2.1.trans ((ih₁.2.mono (Nat.le_refl _) (by lia)).trans (ih₂.2.mono (by lia)
        (Nat.le_refl _)))⟩
  | case3 => exact ⟨.refl _, .refl _⟩

private theorem qsort_sort_sorted (lt : α → α → Bool) (asymm : ∀ a b, lt a b → ¬lt b a)
    (trans : ∀ a b c, lt a b → lt b c → lt a c) (as : Vector α n) (lo hi : Nat)
    (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) :
    ∀ i j (hi_n : i < n) (hj_n : j < n), lo ≤ i → i < j → j ≤ hi →
      ¬lt (qsort.sort lt as lo hi w hlo hhi)[j] (qsort.sort lt as lo hi w hlo hhi)[i] := by
  fun_induction qsort.sort lt as lo hi w hlo hhi with
  | case1 as lo hi w hlo hhi h mid hmid as₁ e =>
    have := (qpartition_spec lt as lo hi w hlo hhi).2.2.2.2.2 asymm h
    rw [e] at this
    dsimp only at this
    lia
  | case2 as lo hi w hlo hhi h mid hmid as₁ e _ ih₁ ih₂ =>
    obtain ⟨-, -, hm, hl, hr, -⟩ := qpartition_spec lt as lo hi w hlo hhi
    simp only [e] at hm hl hr
    obtain ⟨-, s₁⟩ := qsort_sort_spec lt as₁ lo mid (by lia) hlo (by lia)
    generalize qsort.sort lt as₁ lo mid _ _ _ = cs at s₁ ih₁ ih₂ ⊢
    obtain ⟨-, s₂⟩ := qsort_sort_spec lt cs (mid + 1) hi (by lia) (by lia) hhi
    generalize qsort.sort lt cs (mid + 1) hi _ _ _ = ds at s₂ ih₂ ⊢
    intro i j hi' hj' h₁ h₂ h₃
    by_cases hjm : j ≤ mid
    · rw [s₂.eq i hi' (by lia), s₂.eq j hj' (by lia)]
      exact ih₁ i j hi' hj' h₁ h₂ hjm
    by_cases him : mid + 1 ≤ i
    · exact ih₂ i j hi' hj' him h₂ h₃
    obtain ⟨i', hi'', hi₁, hi₂, ei⟩ := s₁.mem i hi' h₁ (by lia)
    obtain ⟨j', hj'', hj₁, hj₂, ej⟩ := s₂.mem j hj' (by lia) h₃
    rw [s₂.eq i hi' (by lia), ei, ej, s₁.eq j' hj'' (by lia)]
    have hrj := hr j' hj'' (by lia) hj₂
    by_cases him' : i' = mid
    · subst him'; exact hrj
    · exact fun h => hrj (trans _ _ _ h (hl i' hi'' hi₁ (by lia)))
  | case3 as lo hi w hlo hhi h => intro i j _ _ _ _ _; lia

public theorem qsort_perm {xs : Array α} {lt : α → α → Bool} {lo hi : Nat} :
    (xs.qsort lt lo hi).Perm xs := by
  unfold qsort
  split
  · exact .refl _
  · simpa using (qsort_sort_spec lt xs.toVector _ _ _ _ _).1.toArray

@[simp] public theorem size_qsort {xs : Array α} {lt : α → α → Bool} {lo hi : Nat} :
    (xs.qsort lt lo hi).size = xs.size :=
  qsort_perm.size_eq

@[simp] public theorem mem_qsort {xs : Array α} {lt : α → α → Bool} {lo hi : Nat} {a : α} :
    a ∈ xs.qsort lt lo hi ↔ a ∈ xs :=
  qsort_perm.mem_iff

/-- `Array.qsort lt lo hi` does not change the array outside the range `lo..=hi`. -/
public theorem getElem_qsort_of_lt_or_gt {xs : Array α} {lt : α → α → Bool} {lo hi k : Nat}
    (hk : k < (xs.qsort lt lo hi).size) (h : k < lo ∨ hi < k) :
    (xs.qsort lt lo hi)[k] = xs[k]'(by simpa using hk) := by
  simp only [size_qsort] at hk
  unfold qsort
  split
  · rfl
  · obtain ⟨-, s⟩ := qsort_sort_spec lt xs.toVector _ _ _ _ _
    rw [Vector.getElem_toArray]
    by_cases hk' : k < min lo (xs.size - 1) ∨
        max (min lo (xs.size - 1)) (min hi (xs.size - 1)) < k
    · simpa using s.eq k hk hk'
    · obtain ⟨k', hk'', h₁, h₂, e⟩ := s.mem k hk (by lia) (by lia)
      obtain rfl : k' = k := by lia
      simpa using e

/--
{lean}`xs.qsort lt lo hi` sorts the range `lo..=hi` of the array whenever {name}`lt` is irreflexive
and transitive, i.e. a strict partial order.
-/
public theorem qsort_sorted_of_trans {xs : Array α} {lt : α → α → Bool} {lo hi : Nat}
    (irrefl : ∀ a, ¬lt a a) (trans : ∀ a b c, lt a b → lt b c → lt a c)
    {i j : Nat} (hlo : lo ≤ i) (hij : i < j) (hj : j ≤ hi)
    (hj' : j < (xs.qsort lt lo hi).size) :
    ¬lt (xs.qsort lt lo hi)[j] (xs.qsort lt lo hi)[i] := by
  have asymm : ∀ a b, lt a b → ¬lt b a := fun a b h h' => irrefl a (trans a b a h h')
  simp only [size_qsort] at hj'
  unfold qsort
  split
  · lia
  · simp only [Vector.getElem_toArray]
    exact qsort_sort_sorted lt asymm trans _ _ _ _ _ _ i j (by lia) hj' (by lia) hij (by lia)

/--
The result of {name}`Array.qsort` is sorted whenever {name}`lt` is irreflexive and transitive,
i.e. a strict partial order.
-/
public theorem pairwise_qsort_of_trans {xs : Array α} {lt : α → α → Bool}
    (irrefl : ∀ a, ¬lt a a) (trans : ∀ a b c, lt a b → lt b c → lt a c) :
    (xs.qsort lt).toList.Pairwise (fun a b => ¬lt b a) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [Array.getElem_toList, Array.length_toList] at hj ⊢
  exact qsort_sorted_of_trans irrefl trans (Nat.zero_le _) hij
    (by simp only [size_qsort] at hj; lia) hj

private theorem trans_of_asymm_of_trans_not {lt : α → α → Bool}
    (asymm : ∀ a b, lt a b → ¬lt b a) (trans : ∀ a b c, ¬lt a b → ¬lt b c → ¬lt a c)
    (a b c : α) (hab : lt a b) (hbc : lt b c) : lt a c :=
  Decidable.byContradiction fun hac => trans a c b hac (asymm b c hbc) hab

/--
{lean}`xs.qsort lt lo hi` sorts the range `lo..=hi` of the array, as long as {name}`lt` is
asymmetric and its negation is transitive ({lean}`∀ a b c, ¬lt a b → ¬lt b c → ¬lt a c`), i.e. a
strict weak order. See {name}`qsort_sorted_of_trans` for a version which only needs a strict
partial order.
-/
public theorem qsort_sorted {xs : Array α} {lt : α → α → Bool} {lo hi : Nat}
    (asymm : ∀ a b, lt a b → ¬lt b a) (trans : ∀ a b c, ¬lt a b → ¬lt b c → ¬lt a c)
    {i j : Nat} (hlo : lo ≤ i) (hij : i < j) (hj : j ≤ hi)
    (hj' : j < (xs.qsort lt lo hi).size) :
    ¬lt (xs.qsort lt lo hi)[j] (xs.qsort lt lo hi)[i] :=
  qsort_sorted_of_trans (fun a h => asymm a a h h) (trans_of_asymm_of_trans_not asymm trans)
    hlo hij hj hj'

/--
The result of {name}`Array.qsort` is sorted, as long as {name}`lt` is asymmetric and its negation is
transitive ({lean}`∀ a b c, ¬lt a b → ¬lt b c → ¬lt a c`), i.e. a strict weak order.
See {name}`pairwise_qsort_of_trans` for a version which only needs a strict partial order.
-/
public theorem pairwise_qsort {xs : Array α} {lt : α → α → Bool}
    (asymm : ∀ a b, lt a b → ¬lt b a) (trans : ∀ a b c, ¬lt a b → ¬lt b c → ¬lt a c) :
    (xs.qsort lt).toList.Pairwise (fun a b => ¬lt b a) :=
  pairwise_qsort_of_trans (fun a h => asymm a a h h) (trans_of_asymm_of_trans_not asymm trans)

end Array
