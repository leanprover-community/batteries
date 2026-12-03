/-
Copyright (c) 2024 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Batteries.Data.DArray.Basic

public section

namespace Batteries.DArray

@[ext, grind ext]
protected theorem ext {a b : DArray n α} (h : ∀ i, a.fget i = b.fget i) : a = b := by
  rw [← mk_fget a, ← mk_fget b, funext h]

theorem get_eq_fget (a : DArray n α) (i) (h : i < n) : a.get i h = a.fget ⟨i, h⟩ := rfl

@[simp]
theorem get_mk (i) (h : i < n) : DArray.get (.mk init) i = init ⟨i, h⟩ :=
  fget_mk init ⟨i, h⟩

theorem fset_mk {α : Fin n → Type _} {init : (i : Fin n) → α i} (i : Fin n) (v : α i) :
    DArray.fset (.mk init) i v = .mk fun j => if h : i = j then h ▸ v else init j := by
  simp [DArray.fset, DArray.get]

@[simp, grind =]
theorem fget_fset (a : DArray n α) (i : Fin n) (v : α i) : (a.fset i v).fget i = v := by
  simp [DArray.fset]

@[grind =]
theorem fget_fset_ne (a : DArray n α) (v : α i) (h : i ≠ j) : (a.fset i v).fget j = a.fget j := by
  simp [DArray.fset, DArray.get, h]

@[simp, grind =]
theorem fset_fset (a : DArray n α) (i : Fin n) (v w : α i) :
    (a.fset i v).fset i w = a.fset i w := by
  ext j
  if h : i = j then
    rw [← h, fget_fset, fget_fset]
  else
    rw [fget_fset_ne _ _ h, fget_fset_ne _ _ h, fget_fset_ne _ _ h]

@[simp, grind =]
theorem fset_fget (a : DArray n α) (i : Fin n) : a.fset i (a.fget i) = a := by
  ext j
  if h : i = j then
    cases h; rw [fget_fset]
  else
    rw [fget_fset_ne _ _ h]

theorem fset_comm (a : DArray n α) (h : i ≠ j) (v : α i) (w : α j) :
    (a.fset i v).fset j w = (a.fset j w).fset i v := by
  ext k
  if hi : i = k then
    cases hi; rw [fget_fset_ne _ _ h.symm, fget_fset, fget_fset]
  else if hj : j = k then
    cases hj; rw [fget_fset, fget_fset_ne _ _ hi, fget_fset]
  else
    rw [fget_fset_ne _ _ hj, fget_fset_ne _ _ hi, fget_fset_ne _ _ hi, fget_fset_ne _ _ hj]

theorem modifyF_eq [Functor f] (a : DArray n α) (i : Fin n) (t : α i → f (α i)) :
    a.modifyF i t = a.fset i <$> t (a.fget i) := rfl

theorem modify_eq (a : DArray n α) (i : Fin n) (t : α i → α i) :
    a.modify i t = a.fset i (t (a.fget i)) := rfl

@[simp]
theorem modifyF_pure [Applicative f] [LawfulApplicative f] (a : DArray n α) (i : Fin n) :
    a.modifyF (f := f) i pure = pure a := by
  simp [modifyF_eq]

theorem fget_modifyF [Functor f] [LawfulFunctor f] (a : DArray n α) (i : Fin n)
    (t : α i → f (α i)) : (DArray.fget . i) <$> a.modifyF i t = t (a.fget i) := by
  simp [DArray.modifyF]

@[simp, grind =]
theorem fget_modify (a : DArray n α) (i : Fin n) (t : α i → α i) :
    (a.modify i t).fget i = t (a.fget i) := fget_modifyF (f:=Id) a i t

@[grind =]
theorem fget_modify_ne (a : DArray n α) (t : α i → α i) (h : i ≠ j) :
    (a.modify i t).fget j = a.fget j := fget_fset_ne _ _ h

@[simp]
theorem fset_modify (a : DArray n α) (i : Fin n) (t : α i → α i) (v : α i) :
    (a.fset i v).modify i t = a.fset i (t v) := by
  ext j
  if h : i = j then
    cases h; simp
  else
    simp [h, fget_modify_ne, fget_fset_ne]

@[simp]
theorem uget_eq_fget (a : DArray n α) (i : USize) (h : i.toNat < n) :
    a.uget i h = a.fget ⟨i.toNat, h⟩ := rfl

@[simp]
theorem uset_eq_fset (a : DArray n α) (i : USize) (h : i.toNat < n) (v : α ⟨i.toNat, h⟩) :
    a.uset i h v = a.fset ⟨i.toNat, h⟩ v := rfl

@[simp]
theorem umodifyF_eq_modifyF [Functor f] (a : DArray n α) (i : USize) (h : i.toNat < n)
    (t : α ⟨i.toNat, h⟩ → f (α ⟨i.toNat, h⟩)) : a.umodifyF i h t = a.modifyF ⟨i.toNat, h⟩ t := rfl

@[simp]
theorem umodify_eq_modify (a : DArray n α) (i : USize) (h : i.toNat < n)
    (t : α ⟨i.toNat, h⟩ → α ⟨i.toNat, h⟩) : a.umodify i h t = a.modify ⟨i.toNat, h⟩ t := rfl

@[simp]
theorem copy_eq (a : DArray n α) : a.copy = a := mk_fget a

theorem heq_of_fget {α β : Fin n → Type u} {a : DArray n α} {b : DArray n β} (h : α = β)
    (H : ∀ i, a.fget i ≍ b.fget i) : a ≍ b := by
  cases h
  exact heq_of_eq <| DArray.ext fun i => eq_of_heq (H i)

theorem fget_push_lt {α : Fin n → Type u} {β : Type u} (a : DArray n α) (v : β) {i : Fin (n+1)}
    (h : i.val < n) : (a.push v).fget i = cast (Push_of_lt h).symm (a.fget ⟨i.val, h⟩) := by
  simp [DArray.push, h]

@[simp]
theorem fget_push_last {α : Fin n → Type u} {β : Type u} (a : DArray n α) (v : β) :
    (a.push v).fget (Fin.last n) = cast (Push_of_not_lt (Nat.lt_irrefl n)).symm v := by
  simp [DArray.push]

@[simp, grind =]
theorem fget_pop {α : Fin (n+1) → Type u} (a : DArray (n+1) α) (i : Fin n) :
    a.pop.fget i = a.fget i.castSucc := by
  simp [DArray.pop]; rfl

theorem pop_push {α : Fin n → Type u} {β : Type u} (a : DArray n α) (v : β) :
    (a.push v).pop ≍ a :=
  heq_of_fget Pop_Push fun i => by
    rw [fget_pop]
    exact (heq_of_eq (fget_push_lt a v (i := i.castSucc) i.isLt)).trans (cast_heq ..)

/-! ### mk -/

theorem mk_inj {α : Fin n → Type u} {f g : (i : Fin n) → α i} : mk f = mk g ↔ f = g := by
  refine ⟨fun h => funext fun i => ?_, congrArg _⟩
  rw [← fget_mk f, h, fget_mk]

/-! ### fset and modify -/

theorem fget_fset_eq_dite (a : DArray n α) (i j : Fin n) (v : α i) :
    (a.fset i v).fget j = if h : i = j then h ▸ v else a.fget j := by
  simp [DArray.fset, DArray.get]

theorem fget_modify_eq_dite (a : DArray n α) (i j : Fin n) (t : α i → α i) :
    (a.modify i t).fget j = if h : i = j then h ▸ t (a.fget i) else a.fget j :=
  fget_fset_eq_dite ..

theorem fset_modify_self (a : DArray n α) (i : Fin n) (t : α i → α i) (v : α i) :
    (a.modify i t).fset i v = a.fset i v := by
  simp [modify_eq]

theorem modify_id (a : DArray n α) (i : Fin n) : a.modify i id = a := by
  simp [modify_eq]

theorem modify_modify (a : DArray n α) (i : Fin n) (s t : α i → α i) :
    (a.modify i s).modify i t = a.modify i fun x => t (s x) := by
  simp [modify_eq]

theorem modify_comm (a : DArray n α) (h : i ≠ j) (s : α i → α i) (t : α j → α j) :
    (a.modify i s).modify j t = (a.modify j t).modify i s := by
  simp only [modify_eq, fget_fset_ne _ _ h, fget_fset_ne _ _ h.symm]
  exact fset_comm _ h ..

theorem modify_fset_ne (a : DArray n α) (h : i ≠ j) (v : α i) (t : α j → α j) :
    (a.fset i v).modify j t = (a.modify j t).fset i v := by
  simp only [modify_eq, fget_fset_ne _ _ h]
  exact fset_comm _ h ..

/-! ### push and pop -/

theorem fget_push_castSucc {α : Fin n → Type u} {β : Type u} (a : DArray n α) (v : β) (i : Fin n) :
    (a.push v).fget i.castSucc = cast (Push_of_lt (i := i.castSucc) i.isLt).symm (a.fget i) :=
  fget_push_lt a v (i := i.castSucc) i.isLt

theorem Push_Pop {α : Fin (n+1) → Type u} : Push (Pop α) (α (Fin.last n)) = α := by
  funext i
  if h : i.val < n then
    exact Push_of_lt h
  else
    cases (Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.not_lt.1 h)) : i = Fin.last n)
    exact Push_of_not_lt h

theorem push_pop {α : Fin (n+1) → Type u} (a : DArray (n+1) α) :
    a.pop.push (a.fget (Fin.last n)) ≍ a :=
  heq_of_fget Push_Pop fun i => by
    if h : i.val < n then
      rw [fget_push_lt _ _ h, fget_pop]
      exact cast_heq ..
    else
      cases (Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.not_lt.1 h)) : i = Fin.last n)
      rw [fget_push_last]
      exact cast_heq ..

theorem push_inj {α : Fin n → Type u} {β : Type u} {a b : DArray n α} {v w : β} :
    a.push v = b.push w ↔ a = b ∧ v = w := by
  refine ⟨fun h => ⟨DArray.ext fun i => ?_, ?_⟩, fun ⟨h, h'⟩ => h ▸ h' ▸ rfl⟩
  · have := congrArg (fun a => DArray.fget a i.castSucc) h
    simp only [fget_push_castSucc] at this
    exact eq_of_heq <| (cast_heq ..).symm.trans <| (heq_of_eq this).trans (cast_heq ..)
  · have := congrArg (fun a => DArray.fget a (Fin.last n)) h
    simp only [fget_push_last] at this
    exact eq_of_heq <| (cast_heq ..).symm.trans <| (heq_of_eq this).trans (cast_heq ..)

@[simp]
theorem pop_fset_last {α : Fin (n+1) → Type u} (a : DArray (n+1) α) (v : α (Fin.last n)) :
    (a.fset (Fin.last n) v).pop = a.pop := by
  ext i
  rw [fget_pop, fget_pop, fget_fset_ne _ _ (Fin.ne_of_gt i.castSucc_lt_last)]

@[simp]
theorem pop_fset_castSucc {α : Fin (n+1) → Type u} (a : DArray (n+1) α) (i : Fin n)
    (v : α i.castSucc) : (a.fset i.castSucc v).pop = a.pop.fset i v := by
  ext j
  if h : i = j then
    cases h; rw [fget_pop, fget_fset, fget_fset]
  else
    rw [fget_pop, fget_fset_ne _ _ h, fget_fset_ne _ _ (by simpa [Fin.ext_iff] using h), fget_pop]

theorem push_fset {α : Fin n → Type u} {β : Type u} (a : DArray n α) (i : Fin n) (v : α i) (w : β) :
    (a.fset i v).push w =
      (a.push w).fset i.castSucc (cast (Push_of_lt (i := i.castSucc) i.isLt).symm v) := by
  ext j
  if h : j.val < n then
    rw [fget_push_lt _ _ h]
    if hi : i.val = j.val then
      cases (Fin.ext hi : i.castSucc = j)
      rw [fget_fset]; simp
    else
      rw [fget_fset_ne _ _ (by simpa [Fin.ext_iff] using hi),
        fget_fset_ne _ _ (by simpa [Fin.ext_iff] using hi), fget_push_lt _ _ h]
  else
    cases (Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ j.isLt) (Nat.not_lt.1 h)) : j = Fin.last n)
    rw [fget_push_last, fget_fset_ne _ _ (Fin.ne_of_lt i.castSucc_lt_last), fget_push_last]

theorem push_modify {α : Fin n → Type u} {β : Type u} (a : DArray n α) (i : Fin n) (t : α i → α i)
    (w : β) : (a.modify i t).push w = (a.push w).modify i.castSucc fun x =>
      cast (Push_of_lt (i := i.castSucc) i.isLt).symm
        (t (cast (Push_of_lt (i := i.castSucc) i.isLt) x)) := by
  simp [modify_eq, push_fset, fget_push_castSucc]

theorem fset_push_last {α : Fin n → Type u} {β : Type u} (a : DArray n α) (v : β)
    (w : Push α β (Fin.last n)) : (a.push v).fset (Fin.last n) w =
      a.push (cast (Push_of_not_lt (Nat.lt_irrefl n)) w) := by
  ext j
  if h : j.val < n then
    rw [fget_fset_ne _ _ (Fin.ne_of_gt h), fget_push_lt _ _ h, fget_push_lt _ _ h]
  else
    cases (Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ j.isLt) (Nat.not_lt.1 h)) : j = Fin.last n)
    simp
