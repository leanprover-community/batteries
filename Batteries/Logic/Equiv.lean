/-
Copyright (c) 2015 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Mario Carneiro, François G. Dorais
-/
module

public meta import Batteries.Tactic.Trans

/-!
# Equivalences

`Equiv α β`, written `α ≃ β`, is a function `α → β` bundled with a two-sided inverse.

The definition matches Mathlib's `Equiv`, field for field, so that the two libraries share one
type. Batteries provides no coercion to functions: the maps are `e.toFun` and `e.invFun`, and the
lemmas below are stated in terms of these projections. Mathlib adds the coercion through
`EquivLike` and its own simp normal form on top of this file.

The API covers the groupoid operations `Equiv.refl`, `Equiv.symm` and `Equiv.trans`, and their
laws.
-/

open Function

/-- `α ≃ β` is the type of functions from `α → β` with a two-sided inverse. -/
public structure Equiv (α β : Sort _) where
  /-- The forward map of an equivalence. -/
  protected toFun : α → β
  /-- The backward map of an equivalence. -/
  protected invFun : β → α
  /-- The backward map is a left inverse of the forward map. -/
  protected left_inv : LeftInverse invFun toFun := by intro; first | rfl | ext <;> rfl
  /-- The backward map is a right inverse of the forward map. -/
  protected right_inv : RightInverse invFun toFun := by intro; first | rfl | ext <;> rfl

@[inherit_doc]
infixl:25 " ≃ " => Equiv

namespace Equiv

/-- `Perm α` is the type of bijections from `α` to itself. -/
public abbrev Perm (α : Sort _) := Equiv α α

/-! ## Projections -/

@[simp, grind =] public theorem invFun_toFun (e : α ≃ β) (x : α) : e.invFun (e.toFun x) = x :=
  e.left_inv x

@[simp, grind =] public theorem toFun_invFun (e : α ≃ β) (y : β) : e.toFun (e.invFun y) = y :=
  e.right_inv y

@[simp] public theorem invFun_comp_toFun (e : α ≃ β) : e.invFun ∘ e.toFun = id :=
  funext e.invFun_toFun

@[simp] public theorem toFun_comp_invFun (e : α ≃ β) : e.toFun ∘ e.invFun = id :=
  funext e.toFun_invFun

public theorem invFun_eq_of_toFun_eq {e₁ e₂ : α ≃ β} (h : e₁.toFun = e₂.toFun) :
    e₁.invFun = e₂.invFun := by
  funext y
  rw [← e₂.invFun_toFun (e₁.invFun y), ← h, toFun_invFun]

/-- An equivalence is determined by its forward map. -/
public theorem toFun_injective : Injective (Equiv.toFun : (α ≃ β) → α → β) := by
  intro e₁ e₂ h
  have h' := invFun_eq_of_toFun_eq h
  cases e₁; cases e₂; cases h; cases h'; rfl

public theorem ext_toFun {e₁ e₂ : α ≃ β} (h : ∀ x, e₁.toFun x = e₂.toFun x) :
    e₁ = e₂ :=
  toFun_injective (funext h)

public theorem toFun_inj {e₁ e₂ : α ≃ β} : e₁.toFun = e₂.toFun ↔ e₁ = e₂ :=
  toFun_injective.eq_iff

public theorem injective_toFun (e : α ≃ β) : Injective e.toFun :=
  e.left_inv.injective

public theorem surjective_toFun (e : α ≃ β) : Surjective e.toFun :=
  e.right_inv.surjective

public theorem toFun_eq_iff_eq_invFun (e : α ≃ β) {x : α} {y : β} :
    e.toFun x = y ↔ x = e.invFun y := by
  grind

public theorem invFun_eq_iff_eq_toFun (e : α ≃ β) {x : α} {y : β} :
    e.invFun y = x ↔ y = e.toFun x := by
  grind

/-! ## Groupoid operations -/

/-- Any type is equivalent to itself. -/
@[expose, refl] public protected def refl (α : Sort _) : α ≃ α :=
  ⟨id, id, fun _ => rfl, fun _ => rfl⟩

public instance inhabited' : Inhabited (α ≃ α) := ⟨Equiv.refl α⟩

/-- Inverse of an equivalence `e : α ≃ β`. -/
@[expose, symm, implicit_reducible]
public protected def symm (e : α ≃ β) : β ≃ α :=
  ⟨e.invFun, e.toFun, e.right_inv, e.left_inv⟩

/-- Composition of equivalences `e₁ : α ≃ β` and `e₂ : β ≃ γ`. -/
@[expose, trans]
public protected def trans (e₁ : α ≃ β) (e₂ : β ≃ γ) : α ≃ γ :=
  ⟨e₂.toFun ∘ e₁.toFun, e₁.invFun ∘ e₂.invFun,
    fun x => (congrArg e₁.invFun (e₂.left_inv (e₁.toFun x))).trans (e₁.left_inv x),
    fun z => (congrArg e₂.toFun (e₁.right_inv (e₂.invFun z))).trans (e₂.right_inv z)⟩

public instance : Trans Equiv Equiv Equiv where
  trans := Equiv.trans

@[simp] public theorem trans_eq_trans (e₁ : α ≃ β) (e₂ : β ≃ γ) :
    Trans.trans e₁ e₂ = e₁.trans e₂ := rfl

@[simp, grind =] public theorem refl_toFun (x : α) : (Equiv.refl α).toFun x = x := rfl

@[simp, grind =] public theorem refl_invFun (x : α) : (Equiv.refl α).invFun x = x := rfl

@[simp, grind =] public theorem symm_toFun (e : α ≃ β) : e.symm.toFun = e.invFun := rfl

@[simp, grind =] public theorem symm_invFun (e : α ≃ β) : e.symm.invFun = e.toFun := rfl

@[simp, grind =] public theorem trans_toFun (e₁ : α ≃ β) (e₂ : β ≃ γ) (x : α) :
    (e₁.trans e₂).toFun x = e₂.toFun (e₁.toFun x) := rfl

@[simp, grind =] public theorem trans_invFun (e₁ : α ≃ β) (e₂ : β ≃ γ) (z : γ) :
    (e₁.trans e₂).invFun z = e₁.invFun (e₂.invFun z) := rfl

@[simp] public theorem symm_mk (f : α → β) (g hl hr) : (mk f g hl hr).symm = mk g f hr hl := rfl

/-! ## Groupoid laws -/

@[simp, grind =] public theorem symm_symm (e : α ≃ β) : e.symm.symm = e := rfl

@[simp, grind =] public theorem refl_symm : (Equiv.refl α).symm = Equiv.refl α := rfl

@[simp, grind =] public theorem symm_trans (e₁ : α ≃ β) (e₂ : β ≃ γ) :
    (e₁.trans e₂).symm = e₂.symm.trans e₁.symm := rfl

@[simp] public theorem trans_refl (e : α ≃ β) : e.trans (Equiv.refl β) = e := rfl

@[simp] public theorem refl_trans (e : α ≃ β) : (Equiv.refl α).trans e = e := rfl

@[simp] public theorem symm_trans_self (e : α ≃ β) : e.symm.trans e = Equiv.refl β :=
  ext_toFun e.toFun_invFun

@[simp] public theorem self_trans_symm (e : α ≃ β) : e.trans e.symm = Equiv.refl α :=
  ext_toFun e.invFun_toFun

public theorem trans_assoc (e₁ : α ≃ β) (e₂ : β ≃ γ) (e₃ : γ ≃ δ) :
    (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) := rfl

/-! ## Casts -/

/-- Equivalence between equal types. -/
@[expose] public protected def cast {α β : Sort _} (h : α = β) : α ≃ β where
  toFun := cast h
  invFun := cast h.symm
  left_inv := by grind
  right_inv := by grind

@[simp] public theorem cast_toFun {α β : Sort _} (h : α = β) (x : α) :
    (Equiv.cast h).toFun x = cast h x := rfl

public theorem cast_symm {α β : Sort _} (h : α = β) :
    Equiv.cast h.symm = (Equiv.cast h).symm := rfl

@[simp] public theorem cast_refl {α : Sort _} (h : α = α := rfl) :
    Equiv.cast h = Equiv.refl α := rfl

public theorem cast_trans {α β γ : Sort _} (h₁ : α = β) (h₂ : β = γ) :
    Equiv.cast (h₁.trans h₂) = (Equiv.cast h₁).trans (Equiv.cast h₂) := by
  subst h₁ h₂; rfl

end Equiv
