/-
Copyright (c) 2024 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Batteries.Data.DArray.Basic

public section

namespace Batteries.DArray

@[ext]
protected theorem ext {a b : DArray n α} (h : ∀ i, a.fget i = b.fget i) : a = b := by
  rw [← mk_fget a, ← mk_fget b, funext h]

theorem get_eq_fget (a : DArray n α) (i) (h : i < n) : a.get i h = a.fget ⟨i, h⟩ := rfl

@[simp]
theorem get_mk (i) (h : i < n) : DArray.get (.mk init) i = init ⟨i, h⟩ :=
  fget_mk init ⟨i, h⟩

theorem fset_mk {α : Fin n → Type _} {init : (i : Fin n) → α i} (i : Fin n) (v : α i) :
    DArray.fset (.mk init) i v = .mk fun j => if h : i = j then h ▸ v else init j := by
  simp [DArray.fset, DArray.get]

@[simp]
theorem fget_fset (a : DArray n α) (i : Fin n) (v : α i) : (a.fset i v).fget i = v := by
  simp [DArray.fset]

theorem fget_fset_ne (a : DArray n α) (v : α i) (h : i ≠ j) : (a.fset i v).fget j = a.fget j := by
  simp [DArray.fset, DArray.get, h]

@[simp]
theorem fset_fset (a : DArray n α) (i : Fin n) (v w : α i) :
    (a.fset i v).fset i w = a.fset i w := by
  ext j
  if h : i = j then
    rw [← h, fget_fset, fget_fset]
  else
    rw [fget_fset_ne _ _ h, fget_fset_ne _ _ h, fget_fset_ne _ _ h]

@[simp]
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

@[simp]
theorem fget_modify (a : DArray n α) (i : Fin n) (t : α i → α i) :
    (a.modify i t).fget i = t (a.fget i) := fget_modifyF (f:=Id) a i t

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

@[simp]
theorem fget_pop {α : Fin (n+1) → Type u} (a : DArray (n+1) α) (i : Fin n) :
    a.pop.fget i = a.fget i.castSucc := by
  simp [DArray.pop]; rfl

theorem pop_push {α : Fin n → Type u} {β : Type u} (a : DArray n α) (v : β) :
    (a.push v).pop ≍ a :=
  heq_of_fget Pop_Push fun i => by
    rw [fget_pop]
    exact (heq_of_eq (fget_push_lt a v (i := i.castSucc) i.isLt)).trans (cast_heq ..)

theorem foldlM_eq_fin_foldlM [Monad m] (a : DArray n α) (f : β → {i : Fin n} → α i → m β) (init) :
    a.foldlM f init = Fin.foldlM n (f · <| a.fget ·) init := rfl

theorem foldl_eq_foldlM (a : DArray n α) (f : β → {i : Fin n} → α i → β) (init) :
    a.foldl f init = Id.run (a.foldlM (m := Id) f init) := rfl

theorem foldl_eq_fin_foldl (a : DArray n α) (f : β → {i : Fin n} → α i → β) (init) :
    a.foldl f init = Fin.foldl n (f · <| a.fget ·) init := by
  rw [foldl_eq_foldlM, foldlM_eq_fin_foldlM, Fin.foldl_eq_foldlM]; rfl

theorem foldrM_eq_fin_foldrM [Monad m] (a : DArray n α) (f : {i : Fin n} → α i → β → m β) (init) :
    a.foldrM f init = Fin.foldrM n (f <| a.fget ·) init := rfl

theorem foldr_eq_foldrM (a : DArray n α) (f : {i : Fin n} → α i → β → β) (init) :
    a.foldr f init = Id.run (a.foldrM (m := Id) f init) := rfl

theorem foldr_eq_fin_foldr (a : DArray n α) (f : {i : Fin n} → α i → β → β) (init) :
    a.foldr f init = Fin.foldr n (f <| a.fget ·) init := by
  rw [foldr_eq_foldrM, foldrM_eq_fin_foldrM, Fin.foldr_eq_foldrM]; rfl

@[simp]
theorem fget_map {α : Fin n → Type u} {β : Fin n → Type v} (f : {i : Fin n} → α i → β i)
    (a : DArray n α) (i : Fin n) : (a.map f).fget i = f (a.fget i) := by
  simp [DArray.map]

@[simp]
theorem size_amap (f : {i : Fin n} → α i → β) (a : DArray n α) :
    (a.amap f).size = n := by
  simp [amap]

@[simp]
theorem getElem_amap (f : {i : Fin n} → α i → β) (a : DArray n α) (i : Nat)
    (h : i < (a.amap f).size) : (a.amap f)[i] = f (a.fget ⟨i, by simpa using h⟩) := by
  simp [amap]
