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

/-! ### map and amap -/

@[simp, grind =]
theorem fget_map {α : Fin n → Type u} {β : Fin n → Type v} (f : {i : Fin n} → α i → β i)
    (a : DArray n α) (i : Fin n) : (a.map f).fget i = f (a.fget i) := by
  simp [DArray.map]

@[simp, grind =]
theorem size_amap (f : {i : Fin n} → α i → β) (a : DArray n α) :
    (a.amap f).size = n := by
  simp [amap]

@[simp, grind =]
theorem getElem_amap (f : {i : Fin n} → α i → β) (a : DArray n α) (i : Nat)
    (h : i < (a.amap f).size) : (a.amap f)[i] = f (a.fget ⟨i, by simpa using h⟩) := by
  simp [amap]

section map
variable {α : Fin n → Type u} {β : Fin n → Type v} {γ : Fin n → Type w}

@[simp]
theorem map_mk (f : {i : Fin n} → α i → β i) (g : (i : Fin n) → α i) :
    (mk g).map f = mk fun i => f (g i) := by
  ext; simp

@[simp]
theorem map_id (a : DArray n α) : a.map (fun x => x) = a := by
  ext; simp

@[simp]
theorem map_map (f : {i : Fin n} → α i → β i) (g : {i : Fin n} → β i → γ i) (a : DArray n α) :
    (a.map f).map g = a.map fun x => g (f x) := by
  ext; simp

theorem map_fset (f : {i : Fin n} → α i → β i) (a : DArray n α) (i : Fin n) (v : α i) :
    (a.fset i v).map f = (a.map f).fset i (f v) := by
  ext j
  if h : i = j then
    cases h; simp
  else
    rw [fget_map, fget_fset_ne _ _ h, fget_fset_ne _ _ h, fget_map]

theorem map_pop {α : Fin (n+1) → Type u} {β : Fin (n+1) → Type v}
    (f : {i : Fin (n+1)} → α i → β i) (a : DArray (n+1) α) :
    (a.map f).pop = a.pop.map (β := Pop β) f := by
  ext i
  rw [fget_pop, fget_map, fget_map, fget_pop]

@[simp]
theorem amap_map {δ : Type w} (f : {i : Fin n} → α i → β i) (g : {i : Fin n} → β i → δ)
    (a : DArray n α) : (a.map f).amap g = a.amap fun x => g (f x) := by
  simp [amap]

theorem map_amap {δ : Type v} {ε : Type w} (f : {i : Fin n} → α i → δ) (g : δ → ε)
    (a : DArray n α) : (a.amap f).map g = a.amap fun x => g (f x) := by
  apply Array.ext <;> simp

end map

theorem map_push {α : Fin n → Type u} {γ : Type u} {β : Fin (n+1) → Type v} (a : DArray n α)
    (v : γ) (f : {i : Fin (n+1)} → Push α γ i → β i) : (a.push v).map f ≍
      (a.map (β := Pop β) fun {i} x =>
        f (i := i.castSucc) (cast (Push_of_lt (i := i.castSucc) i.isLt).symm x)).push
      (f (i := Fin.last n) (cast (Push_of_not_lt (Nat.lt_irrefl n)).symm v)) := by
  have h := push_pop ((a.push v).map f)
  rw [map_pop, fget_map, fget_push_last] at h
  refine h.symm.trans (heq_of_eq ?_)
  congr 1
  ext i
  rw [fget_map, fget_map, fget_pop, fget_push_castSucc]

theorem amap_fset {α : Fin n → Type u} {β : Type v} (f : {i : Fin n} → α i → β) (a : DArray n α)
    (i : Fin n) (v : α i) :
    (a.fset i v).amap f = (a.amap f).set i.val (f v) (by simp) := by
  apply Array.ext
  · simp
  · intro j hj _
    simp only [getElem_amap, Array.getElem_set]
    split
    · next h => cases h; rw [fget_fset]
    · next h => rw [fget_fset_ne _ _ (by simpa [Fin.ext_iff] using h)]

theorem amap_pop {α : Fin (n+1) → Type u} {β : Type v} (f : {i : Fin (n+1)} → α i → β)
    (a : DArray (n+1) α) : a.pop.amap (fun x => f x) = (a.amap f).pop := by
  apply Array.ext
  · simp
  · intro j hj _
    simp only [getElem_amap, Array.getElem_pop, fget_pop]
    rfl

theorem amap_eq_push {α : Fin (n+1) → Type u} {β : Type v} (f : {i : Fin (n+1)} → α i → β)
    (a : DArray (n+1) α) :
    a.amap f = (a.pop.amap (fun x => f x)).push (f (a.fget (Fin.last n))) := by
  apply Array.ext
  · simp
  · intro j hj _
    simp only [getElem_amap, Array.getElem_push, size_amap]
    split
    · rw [fget_pop]; rfl
    · next h =>
      simp only [size_amap] at hj
      have : j = n := by omega
      cases this; rfl

theorem amap_push {α : Fin n → Type u} {γ : Type u} {β : Type v} (a : DArray n α) (v : γ)
    (f : {i : Fin (n+1)} → Push α γ i → β) : (a.push v).amap f =
      (a.amap fun {i} x =>
        f (i := i.castSucc) (cast (Push_of_lt (i := i.castSucc) i.isLt).symm x)).push
      (f (i := Fin.last n) (cast (Push_of_not_lt (Nat.lt_irrefl n)).symm v)) := by
  rw [amap_eq_push, fget_push_last]
  congr 1
  apply Array.ext
  · simp
  · intro j hj _
    simp only [getElem_amap, fget_pop, fget_push_castSucc]

/-! ### folds -/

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
theorem foldlM_zero [Monad m] (a : DArray 0 α) (f : β → {i : Fin 0} → α i → m β) (init) :
    a.foldlM f init = pure init := by
  simp [foldlM_eq_fin_foldlM]

@[simp]
theorem foldrM_zero [Monad m] (a : DArray 0 α) (f : {i : Fin 0} → α i → β → m β) (init) :
    a.foldrM f init = pure init := by
  simp [foldrM_eq_fin_foldrM]

@[simp]
theorem foldl_zero (a : DArray 0 α) (f : β → {i : Fin 0} → α i → β) (init) :
    a.foldl f init = init := by
  simp [foldl_eq_fin_foldl]

@[simp]
theorem foldr_zero (a : DArray 0 α) (f : {i : Fin 0} → α i → β → β) (init) :
    a.foldr f init = init := by
  simp [foldr_eq_fin_foldr]

theorem foldlM_pure [Monad m] [LawfulMonad m] (a : DArray n α) (f : β → {i : Fin n} → α i → β)
    (init) : a.foldlM (m := m) (fun x _ y => pure (f x y)) init = pure (a.foldl f init) := by
  rw [foldlM_eq_fin_foldlM, foldl_eq_fin_foldl, Fin.foldlM_pure]

theorem foldrM_pure [Monad m] [LawfulMonad m] (a : DArray n α) (f : {i : Fin n} → α i → β → β)
    (init) : a.foldrM (m := m) (fun x y => pure (f x y)) init = pure (a.foldr f init) := by
  rw [foldrM_eq_fin_foldrM, foldr_eq_fin_foldr, Fin.foldrM_pure]

theorem foldlM_map [Monad m] {α : Fin n → Type u} {β : Fin n → Type v}
    (g : {i : Fin n} → α i → β i) (a : DArray n α) (f : δ → {i : Fin n} → β i → m δ) (init) :
    (a.map g).foldlM f init = a.foldlM (fun x _ y => f x (g y)) init := by
  simp [foldlM_eq_fin_foldlM]

theorem foldrM_map [Monad m] {α : Fin n → Type u} {β : Fin n → Type v}
    (g : {i : Fin n} → α i → β i) (a : DArray n α) (f : {i : Fin n} → β i → δ → m δ) (init) :
    (a.map g).foldrM f init = a.foldrM (fun x y => f (g x) y) init := by
  simp [foldrM_eq_fin_foldrM]

theorem foldl_map {α : Fin n → Type u} {β : Fin n → Type v}
    (g : {i : Fin n} → α i → β i) (a : DArray n α) (f : δ → {i : Fin n} → β i → δ) (init) :
    (a.map g).foldl f init = a.foldl (fun x _ y => f x (g y)) init := by
  simp [foldl_eq_fin_foldl]

theorem foldr_map {α : Fin n → Type u} {β : Fin n → Type v}
    (g : {i : Fin n} → α i → β i) (a : DArray n α) (f : {i : Fin n} → β i → δ → δ) (init) :
    (a.map g).foldr f init = a.foldr (fun x y => f (g x) y) init := by
  simp [foldr_eq_fin_foldr]

theorem foldlM_eq_foldlM_pop [Monad m] [LawfulMonad m] {α : Fin (n+1) → Type u}
    (a : DArray (n+1) α) (f : β → {i : Fin (n+1)} → α i → m β) (init) :
    a.foldlM f init = a.pop.foldlM (fun x _ y => f x y) init >>= (f · (a.fget (Fin.last n))) := by
  simp only [foldlM_eq_fin_foldlM, Fin.foldlM_succ_last, fget_pop]

theorem foldrM_eq_foldrM_pop [Monad m] [LawfulMonad m] {α : Fin (n+1) → Type u}
    (a : DArray (n+1) α) (f : {i : Fin (n+1)} → α i → β → m β) (init) :
    a.foldrM f init = f (a.fget (Fin.last n)) init >>= a.pop.foldrM (fun x y => f x y) := by
  simp only [foldrM_eq_fin_foldrM, Fin.foldrM_succ_last]
  congr 1; funext x; simp only [foldrM_eq_fin_foldrM, fget_pop]

theorem foldl_eq_foldl_pop {α : Fin (n+1) → Type u}
    (a : DArray (n+1) α) (f : β → {i : Fin (n+1)} → α i → β) (init) :
    a.foldl f init = f (a.pop.foldl (fun x _ y => f x y) init) (a.fget (Fin.last n)) := by
  simp only [foldl_eq_fin_foldl, Fin.foldl_succ_last, fget_pop]

theorem foldr_eq_foldr_pop {α : Fin (n+1) → Type u}
    (a : DArray (n+1) α) (f : {i : Fin (n+1)} → α i → β → β) (init) :
    a.foldr f init = a.pop.foldr (fun x y => f x y) (f (a.fget (Fin.last n)) init) := by
  simp only [foldr_eq_fin_foldr, Fin.foldr_succ_last, fget_pop]

theorem foldlM_push [Monad m] [LawfulMonad m] {α : Fin n → Type u} {γ : Type u} (a : DArray n α)
    (v : γ) (f : β → {i : Fin (n+1)} → Push α γ i → m β) (init) :
    (a.push v).foldlM f init =
      a.foldlM (fun x i y => f x (cast (Push_of_lt (i := i.castSucc) i.isLt).symm y)) init >>=
        (f (i := Fin.last n) · (cast (Push_of_not_lt (Nat.lt_irrefl n)).symm v)) := by
  simp [foldlM_eq_fin_foldlM, Fin.foldlM_succ_last, fget_push_castSucc]

theorem foldrM_push [Monad m] [LawfulMonad m] {α : Fin n → Type u} {γ : Type u} (a : DArray n α)
    (v : γ) (f : {i : Fin (n+1)} → Push α γ i → β → m β) (init) :
    (a.push v).foldrM f init =
      f (i := Fin.last n) (cast (Push_of_not_lt (Nat.lt_irrefl n)).symm v) init >>=
        a.foldrM fun {i} x y => f (cast (Push_of_lt (i := i.castSucc) i.isLt).symm x) y := by
  simp only [foldrM_eq_fin_foldrM, Fin.foldrM_succ_last, fget_push_castSucc, fget_push_last]
  congr 1

theorem foldl_push {α : Fin n → Type u} {γ : Type u} (a : DArray n α)
    (v : γ) (f : β → {i : Fin (n+1)} → Push α γ i → β) (init) :
    (a.push v).foldl f init = f (i := Fin.last n)
      (a.foldl (fun x i y => f x (cast (Push_of_lt (i := i.castSucc) i.isLt).symm y)) init)
      (cast (Push_of_not_lt (Nat.lt_irrefl n)).symm v) := by
  simp [foldl_eq_fin_foldl, Fin.foldl_succ_last, fget_push_castSucc]

theorem foldr_push {α : Fin n → Type u} {γ : Type u} (a : DArray n α)
    (v : γ) (f : {i : Fin (n+1)} → Push α γ i → β → β) (init) :
    (a.push v).foldr f init =
      a.foldr (fun {i} x y => f (cast (Push_of_lt (i := i.castSucc) i.isLt).symm x) y)
        (f (i := Fin.last n) (cast (Push_of_not_lt (Nat.lt_irrefl n)).symm v) init) := by
  simp [foldr_eq_fin_foldr, Fin.foldr_succ_last, fget_push_castSucc]

theorem foldlM_amap [Monad m] [LawfulMonad m] {α : Fin n → Type u} {γ : Type v}
    (g : {i : Fin n} → α i → γ) (a : DArray n α) (f : β → γ → m β) (init) :
    (a.amap g).foldlM f init = a.foldlM (fun x _ y => f x (g y)) init := by
  induction n generalizing init with
  | zero => rw [foldlM_zero]; simp [amap]
  | succ n ih => rw [amap_eq_push, Array.foldlM_push, ih, foldlM_eq_foldlM_pop]

theorem foldrM_amap [Monad m] [LawfulMonad m] {α : Fin n → Type u} {γ : Type v}
    (g : {i : Fin n} → α i → γ) (a : DArray n α) (f : γ → β → m β) (init) :
    (a.amap g).foldrM f init = a.foldrM (fun x y => f (g x) y) init := by
  induction n generalizing init with
  | zero => rw [foldrM_zero]; simp [amap]
  | succ n ih =>
    rw [amap_eq_push, Array.foldrM_push, foldrM_eq_foldrM_pop]
    congr 1; funext x; exact ih ..

theorem foldl_amap {α : Fin n → Type u} {γ : Type v}
    (g : {i : Fin n} → α i → γ) (a : DArray n α) (f : β → γ → β) (init) :
    (a.amap g).foldl f init = a.foldl (fun x _ y => f x (g y)) init := by
  induction n generalizing init with
  | zero => rw [foldl_zero]; simp [amap]
  | succ n ih => rw [amap_eq_push, Array.foldl_push, ih, foldl_eq_foldl_pop]

theorem foldr_amap {α : Fin n → Type u} {γ : Type v}
    (g : {i : Fin n} → α i → γ) (a : DArray n α) (f : γ → β → β) (init) :
    (a.amap g).foldr f init = a.foldr (fun x y => f (g x) y) init := by
  induction n generalizing init with
  | zero => rw [foldr_zero]; simp [amap]
  | succ n ih => rw [amap_eq_push, Array.foldr_push, ih, foldr_eq_foldr_pop]

/-! ### forIn -/

private theorem foldlM_step_done [Monad m] [LawfulMonad m] (f : Fin n → β → m (ForInStep β)) (x) :
    Fin.foldlM n (fun s i => match s with | .yield x => f i x | .done x => pure (.done x))
      (ForInStep.done x) = pure (.done x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Fin.foldlM_succ]; simp only [pure_bind]; exact ih ..

private theorem forIn_loop_eq [Monad m] [LawfulMonad m] {α : Fin n → Type u} (a : DArray n α)
    (f : Sigma α → β → m (ForInStep β)) (i) (h : i ≤ n) (x : β) :
    forIn.loop a f i h x = ForInStep.value <$> Fin.foldlM i (fun s (j : Fin i) => match s with
      | .yield x => f ⟨⟨n-i+j, by omega⟩, a.fget ⟨n-i+j, by omega⟩⟩ x
      | .done x => pure (.done x)) (ForInStep.yield x) := by
  induction i generalizing x with
  | zero => simp [forIn.loop, ForInStep.value]
  | succ i ih =>
    have key (k : Nat) (hk : k < n) (l : Nat) (hl : l < n) (e : k = l) :
        f ⟨⟨k, hk⟩, a.fget ⟨k, hk⟩⟩ = f ⟨⟨l, hl⟩, a.fget ⟨l, hl⟩⟩ := by cases e; rfl
    rw [forIn.loop, Fin.foldlM_succ, map_bind]
    simp only [Fin.val_zero, Fin.val_succ]
    rw [key _ _ (n - (i+1) + 0) (by omega) (by omega)]
    congr 1; funext s
    cases s with
    | done x =>
      rw [foldlM_step_done (fun j : Fin i => f ⟨⟨n-(i+1)+(j+1), by omega⟩, a.fget _⟩)]
      simp [ForInStep.value]
    | yield x =>
      simp only [ih]
      congr 2; funext s j
      cases s with
      | done => rfl
      | yield => simp only; rw [key (n-i+j) (by omega) (n-(i+1)+(j+1)) (by omega) (by omega)]

theorem forIn_eq_foldlM [Monad m] [LawfulMonad m] {α : Fin n → Type u} (a : DArray n α)
    (init : β) (f : Sigma α → β → m (ForInStep β)) :
    ForIn.forIn a init f = ForInStep.value <$> a.foldlM (fun s i x => match s with
      | .yield y => f ⟨i, x⟩ y
      | .done y => pure (.done y)) (ForInStep.yield init) := by
  have key (k : Nat) (hk : k < n) (l : Nat) (hl : l < n) (e : k = l) :
      f ⟨⟨k, hk⟩, a.fget ⟨k, hk⟩⟩ = f ⟨⟨l, hl⟩, a.fget ⟨l, hl⟩⟩ := by cases e; rfl
  refine (forIn_loop_eq a f n (Nat.le_refl n) init).trans ?_
  rw [foldlM_eq_fin_foldlM]
  congr 2; funext s j
  cases s with
  | done => rfl
  | yield => simp only; rw [key _ _ j.val j.isLt (by omega)]

@[simp]
theorem forIn_yield_eq_foldlM [Monad m] [LawfulMonad m] {α : Fin n → Type u} (a : DArray n α)
    (init : β) (f : Sigma α → β → m γ) (g : Sigma α → β → γ → β) :
    ForIn.forIn a init (fun x y => (fun z => .yield (g x y z)) <$> f x y) =
      a.foldlM (fun y i x => g ⟨i, x⟩ y <$> f ⟨i, x⟩ y) init := by
  rw [forIn_eq_foldlM, foldlM_eq_fin_foldlM, foldlM_eq_fin_foldlM]
  have (k : Nat) (h : Fin k → β → m γ) (g : Fin k → β → γ → β) (x : β) :
      ForInStep.value <$> Fin.foldlM k (fun s i => match s with
        | .yield y => (fun z => .yield (g i y z)) <$> h i y
        | .done y => pure (.done y)) (ForInStep.yield x) =
      Fin.foldlM k (fun y i => g i y <$> h i y) x := by
    induction k generalizing x with
    | zero => simp [ForInStep.value]
    | succ k ih =>
      simp only [Fin.foldlM_succ, map_bind, bind_map_left]
      congr 1; funext z; exact ih ..
  exact this ..

@[simp]
theorem forIn_pure_yield_eq_foldl [Monad m] [LawfulMonad m] {α : Fin n → Type u} (a : DArray n α)
    (init : β) (f : Sigma α → β → β) :
    ForIn.forIn a init (fun x y => pure (.yield (f x y))) =
      pure (f := m) (a.foldl (fun y i x => f ⟨i, x⟩ y) init) := by
  have := forIn_yield_eq_foldlM (m := m) a init (fun _ _ => pure PUnit.unit) (fun x y _ => f x y)
  simp only [map_pure] at this
  rw [this, foldlM_pure]

theorem forIn_map [Monad m] [LawfulMonad m] {α : Fin n → Type u} {β : Fin n → Type v}
    (g : {i : Fin n} → α i → β i) (a : DArray n α) (init : γ) (f : Sigma β → γ → m (ForInStep γ)) :
    ForIn.forIn (a.map g) init f = ForIn.forIn a init fun x y => f ⟨x.1, g x.2⟩ y := by
  rw [forIn_eq_foldlM, forIn_eq_foldlM, foldlM_map]

theorem forIn_amap [Monad m] [LawfulMonad m] {α : Fin n → Type u} {γ : Type v}
    (g : {i : Fin n} → α i → γ) (a : DArray n α) (init : β) (f : γ → β → m (ForInStep β)) :
    ForIn.forIn (a.amap g) init f = ForIn.forIn a init fun x y => f (g x.2) y := by
  rw [Array.forIn_eq_foldlM, forIn_eq_foldlM, foldlM_amap]
  rfl
