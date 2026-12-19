/-
Copyright (c) 2021 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro
-/
module

public import Batteries.Data.UnionFind.Basic
import Batteries.Tactic.SeqFocus

public section

namespace Batteries.UnionFind

@[simp] theorem arr_empty : empty.arr = #[] := rfl
@[simp] theorem parent_empty : empty.parent a = a := rfl
@[simp] theorem rank_empty : empty.rank a = 0 := rfl
@[simp] theorem rootD_empty : empty.rootD a = a := rfl

@[simp] theorem arr_push {m : UnionFind} : m.push.arr = m.arr.push ⟨m.arr.size, 0⟩ := rfl

@[simp] theorem parentD_push {arr : Array UFNode} :
    parentD (arr.push ⟨arr.size, 0⟩) a = parentD arr a := by
  simp [parentD]; split <;> split <;> try simp [Array.getElem_push, *]
  · next h1 h2 =>
    simp [Nat.lt_succ_iff] at h1 h2
    exact Nat.le_antisymm h2 h1
  · next h1 h2 => cases h1 (Nat.lt_succ_of_lt h2)

@[simp] theorem parent_push {m : UnionFind} : m.push.parent a = m.parent a := by simp [parent]

@[simp] theorem rankD_push {arr : Array UFNode} :
    rankD (arr.push ⟨arr.size, 0⟩) a = rankD arr a := by
  simp [rankD]; split <;> split <;> try simp [Array.getElem_push, *]
  next h1 h2 => cases h1 (Nat.lt_succ_of_lt h2)

@[simp] theorem rank_push {m : UnionFind} : m.push.rank a = m.rank a := by simp [rank]

@[simp] theorem rankMax_push {m : UnionFind} : m.push.rankMax = m.rankMax := by simp [rankMax]

@[simp] theorem root_push {self : UnionFind} : self.push.rootD x = self.rootD x :=
  rootD_ext fun _ => parent_push

@[simp] theorem arr_link : (link self x y yroot).arr = linkAux self.arr x y := rfl

theorem parentD_linkAux {self} {x y : Fin self.size} :
    parentD (linkAux self x y) i =
    if x.1 = y then
      parentD self i
    else
      if self[y.1].rank < self[x.1].rank then
        if y = i then x else parentD self i
      else
        if x = i then y else parentD self i := by
  dsimp only [linkAux]; split <;> [rfl; split] <;> [rw [parentD_set]; split] <;> rw [parentD_set]
  split <;> [(subst i; rwa [ite_eq_right, parentD_eq]); rw [parentD_set]]

theorem parent_link {self} {x y : Fin self.size} (yroot) {i} :
    (link self x y yroot).parent i =
    if x.1 = y then
      self.parent i
    else
      if self.rank y < self.rank x then
        if y = i then x else self.parent i
      else
        if x = i then y else self.parent i := by
  simp [rankD_eq]; exact parentD_linkAux

theorem root_link {self : UnionFind} {x y : Fin self.size}
    (xroot : self.parent x = x) (yroot : self.parent y = y) :
    ∃ r, (r = x ∨ r = y) ∧ ∀ i,
      (link self x y yroot).rootD i =
      if self.rootD i = x ∨ self.rootD i = y then r.1 else self.rootD i := by
  if h : x.1 = y then
    refine ⟨x, .inl rfl, fun i => ?_⟩
    rw [rootD_ext (m2 := self) (fun _ => by rw [parent_link, ite_eq_left h])]
    split <;> [obtain _ | _ := ‹_› <;> simp [*]; rfl]
  else
  have {x y : Fin self.size}
      (xroot : self.parent x = x) (yroot : self.parent y = y) {m : UnionFind}
      (hm : ∀ i, m.parent i = if y = i then x.1 else self.parent i) :
      ∃ r, (r = x ∨ r = y) ∧ ∀ i,
        m.rootD i = if self.rootD i = x ∨ self.rootD i = y then r.1 else self.rootD i := by
    let rec go (i) :
        m.rootD i = if self.rootD i = x ∨ self.rootD i = y then x.1 else self.rootD i := by
      if h : m.parent i = i then
        rw [rootD_eq_self.2 h]; rw [hm i] at h; split at h
        · rw [ite_eq_left, h]; simp [← h, rootD_eq_self, xroot]
        · rw [rootD_eq_self.2 ‹_›]; split <;> [skip; rfl]
          next h' => exact h'.resolve_right (Ne.symm ‹_›)
      else
        have _ := Nat.sub_lt_sub_left (m.lt_rankMax i) (m.rank_lt h)
        rw [← rootD_parent, go (m.parent i)]
        rw [hm i]; split <;> [subst i; rw [rootD_parent]]
        simp [rootD_eq_self.2 xroot, rootD_eq_self.2 yroot]
    termination_by m.rankMax - m.rank i
    exact ⟨x, .inl rfl, go⟩
  if hr : self.rank y < self.rank x then
    exact this xroot yroot fun i => by simp [parent_link, h, hr]
  else
    simpa (config := {singlePass := true}) [or_comm] using
      this yroot xroot fun i => by simp [parent_link, h, hr]

nonrec theorem Equiv.rfl : Equiv self a a := rfl
nonrec theorem Equiv.symm : Equiv self a b → Equiv self b a := .symm
nonrec theorem Equiv.trans : Equiv self a b → Equiv self b c → Equiv self a c := .trans

@[simp] theorem equiv_empty : Equiv empty a b ↔ a = b := by simp [Equiv]

@[simp] theorem equiv_push : Equiv self.push a b ↔ Equiv self a b := by simp [Equiv]

@[simp] theorem equiv_rootD : Equiv self (self.rootD a) a := by simp [Equiv, rootD_rootD]
@[simp] theorem equiv_rootD_l : Equiv self (self.rootD a) b ↔ Equiv self a b := by
  simp [Equiv, rootD_rootD]
@[simp] theorem equiv_rootD_r : Equiv self a (self.rootD b) ↔ Equiv self a b := by
  simp [Equiv, rootD_rootD]

theorem equiv_find : Equiv (self.find x).1 a b ↔ Equiv self a b := by simp [Equiv, find_root_1]

theorem equiv_link {self : UnionFind} {x y : Fin self.size}
    (xroot : self.parent x = x) (yroot : self.parent y = y) :
    Equiv (link self x y yroot) a b ↔
    Equiv self a b ∨ Equiv self a x ∧ Equiv self y b ∨ Equiv self a y ∧ Equiv self x b := by
  have {m : UnionFind} {x y : Fin self.size}
      (xroot : self.rootD x = x) (yroot : self.rootD y = y)
      (hm : ∀ i, m.rootD i = if self.rootD i = x ∨ self.rootD i = y then x.1 else self.rootD i) :
      Equiv m a b ↔
      Equiv self a b ∨ Equiv self a x ∧ Equiv self y b ∨ Equiv self a y ∧ Equiv self x b := by
    simp [Equiv, hm, xroot, yroot]
    by_cases h1 : rootD self a = x <;> by_cases h2 : rootD self b = x <;>
      simp [h1, h2, imp_false, Decidable.not_not, -left_eq_ite_iff]
    · simp [Ne.symm h2, -left_eq_ite_iff]; split <;> simp [@eq_comm _ _ (rootD self b), *]
    · by_cases h1 : rootD self a = y <;> by_cases h2 : rootD self b = y <;>
        simp [@eq_comm _ _ (rootD self b), *]
  obtain ⟨r, ha, hr⟩ := root_link xroot yroot; revert hr
  rw [← rootD_eq_self] at xroot yroot
  obtain rfl | rfl := ha
  · exact this xroot yroot
  · simpa [or_comm, and_comm] using this yroot xroot

theorem equiv_union {self : UnionFind} {x y : Fin self.size} :
    Equiv (union self x y) a b ↔
    Equiv self a b ∨ Equiv self a x ∧ Equiv self y b ∨ Equiv self a y ∧ Equiv self x b := by
  simp [union]; rw [equiv_link (by simp [← rootD_eq_self, rootD_rootD])]; simp [equiv_find]

/-! ### `mkEmpty` -/

@[simp] theorem arr_mkEmpty (c : Nat) : (mkEmpty c).arr = #[] := rfl
@[simp] theorem size_mkEmpty (c : Nat) : (mkEmpty c).size = 0 := rfl
@[simp] theorem parent_mkEmpty (c : Nat) (x : Nat) : (mkEmpty c).parent x = x := by
  simp [parent, parentD, mkEmpty]
@[simp] theorem rank_mkEmpty (c : Nat) (x : Nat) : (mkEmpty c).rank x = 0 := by
  simp [rank, rankD, mkEmpty]
@[simp] theorem rootD_mkEmpty (c : Nat) (x : Nat) : (mkEmpty c).rootD x = x := by
  simp [rootD, mkEmpty, size]
@[simp] theorem equiv_mkEmpty (c : Nat) (x y : Nat) :
    (mkEmpty c).Equiv x y ↔ x = y := by
  simp [Equiv]

/-! ### `!`/`D`/`N` variants -/

@[simp] theorem rootN_val (self : UnionFind) (x : Fin n) (h : n = self.size) :
    (self.rootN x h).val = self.rootD x := by
  subst n
  simp [rootN, rootD]

@[simp] theorem root!_of_lt (self : UnionFind) {x : Nat} (h : x < self.size) :
    self.root! x = self.rootD x := by
  simp [root!, rootD, h]

@[simp] theorem findN_fst (self : UnionFind) (x : Fin n) (h : n = self.size) :
    (self.findN x h).1 = (self.find (x.cast h)).1 := by
  subst n
  rfl

@[simp] theorem findN_snd_val (self : UnionFind) (x : Fin n) (h : n = self.size) :
    (self.findN x h).2.val = self.rootD x := by
  subst n
  simp [findN, find_root_2, rootD]

@[simp] theorem find!_fst_of_lt (self : UnionFind) {x : Nat} (h : x < self.size) :
    (self.find! x).1 = (self.find ⟨x, h⟩).1 := by
  simp [find!, h]

@[simp] theorem find!_snd_of_lt (self : UnionFind) {x : Nat} (h : x < self.size) :
    (self.find! x).2 = self.rootD x := by
  simp [find!, find_root_2, rootD, h]

@[simp] theorem findD_fst_of_lt (self : UnionFind) {x : Nat} (h : x < self.size) :
    (self.findD x).1 = (self.find ⟨x, h⟩).1 := by
  simp [findD, h]

@[simp] theorem findD_snd_of_lt (self : UnionFind) {x : Nat} (h : x < self.size) :
    (self.findD x).2 = self.rootD x := by
  simp [findD, find_root_2, rootD, h]

@[simp] theorem findD_of_not_lt (self : UnionFind) {x : Nat} (h : ¬ x < self.size) :
    self.findD x = (self, x) := by
  simp [findD, h]

@[simp] theorem link!_of_lt (self : UnionFind) {x y : Nat} (yroot : self.parent y = y)
    (hx : x < self.size) (hy : y < self.size) :
    self.link! x y yroot = self.link ⟨x, hx⟩ ⟨y, hy⟩ yroot := by
  simp [link!, hx, hy]

@[simp] theorem union!_of_lt (self : UnionFind) {x y : Nat}
    (hx : x < self.size) (hy : y < self.size) :
    self.union! x y = self.union ⟨x, hx⟩ ⟨y, hy⟩ := by
  simp [union!, hx, hy]

@[simp] theorem checkEquiv!_of_lt (self : UnionFind) {x y : Nat}
    (hx : x < self.size) (hy : y < self.size) :
    self.checkEquiv! x y = self.checkEquiv ⟨x, hx⟩ ⟨y, hy⟩ := by
  simp [checkEquiv!, hx, hy]

private theorem coe_eq_rec_fin {n m : Nat} (h : n = m) (x : Fin m) :
    (h ▸ x).val = x.val := by
  subst n
  rfl

@[simp] theorem checkEquiv_toBool (self : UnionFind) (x y : Fin self.size) :
    (self.checkEquiv x y).2 = (self.rootD x == self.rootD y) := by
  simp [checkEquiv, coe_eq_rec_fin]

@[simp] theorem checkEquivD_toBool (self : UnionFind) (x y : Nat) :
    (self.checkEquivD x y).2 = (self.rootD x == self.rootD y) := by
  by_cases hx : x < self.size
  · by_cases hy : y < self.size
    · have hy' : y < (self.find ⟨x, hx⟩).1.size := by simp [hy]
      simp only [checkEquivD, findD_fst_of_lt self hx, findD_snd_of_lt self hx,
        findD_fst_of_lt _ hy', findD_snd_of_lt _ hy']
      rw [find_root_1]
    · have hy' : ¬ y < (self.find ⟨x, hx⟩).1.size := by simp [hy]
      simp only [checkEquivD, findD_fst_of_lt self hx, findD_snd_of_lt self hx,
        findD_of_not_lt _ hy']
      simp [rootD, hy]
  · by_cases hy : y < self.size
    · simp only [checkEquivD, findD_of_not_lt self hx,
        findD_fst_of_lt self hy, findD_snd_of_lt self hy]
      simp [rootD, hx]
    · simp [checkEquivD, findD, rootD, hx, hy]

@[simp] theorem checkEquivN_toBool (self : UnionFind) (x y : Fin n) (h : n = self.size) :
    (self.checkEquivN x y h).2 = (self.rootD x == self.rootD y) := by
  subst n
  simp [checkEquivN, checkEquiv_toBool]
