import Batteries.Tactic.Simps

structure MyEquiv (α β : Sort _) where
  toFun : α → β
  invFun : β → α

namespace MyEquiv

@[simps] protected def refl (α) : MyEquiv α α := ⟨id, id⟩

@[simps] protected def trans (e₁ : MyEquiv α β) (e₂ : MyEquiv β γ) : MyEquiv α γ :=
  ⟨e₂.toFun ∘ e₁.toFun, e₁.invFun ∘ e₂.invFun⟩

@[simps] instance : Trans MyEquiv MyEquiv MyEquiv where
  trans := MyEquiv.trans

end MyEquiv

/-- info: MyEquiv.refl_toFun.{u_1} (α : Sort u_1) (a : α) : (MyEquiv.refl α).toFun a = id a -/
#guard_msgs in #check MyEquiv.refl_toFun

/--
info: MyEquiv.trans_invFun.{u_1, u_2, u_3} {α : Sort u_1} {β : Sort u_2} {γ : Sort u_3} (e₁ : MyEquiv α β) (e₂ : MyEquiv β γ)
  (a✝ : γ) : (e₁.trans e₂).invFun a✝ = (e₁.invFun ∘ e₂.invFun) a✝
-/
#guard_msgs in #check MyEquiv.trans_invFun

-- the `Trans` instance gets the lemma `trans_def`, as in Mathlib
example (e₁ : MyEquiv α β) (e₂ : MyEquiv β γ) : Trans.trans e₁ e₂ = e₁.trans e₂ :=
  MyEquiv.trans_def e₁ e₂

example (e₁ : MyEquiv α β) (e₂ : MyEquiv β γ) : Trans.trans e₁ e₂ = e₁.trans e₂ := by simp

-- custom projections
structure Iso (α β : Type) where
  hom : α → β
  inv : β → α

def Iso.Simps.apply (e : Iso α β) : α → β := e.hom

initialize_simps_projections Iso (hom → apply)

@[simps] def Iso.swap : Iso (α × β) (β × α) := ⟨Prod.swap, Prod.swap⟩

example (x : α × β) : Iso.swap.hom x = x.swap := Iso.swap_apply x

-- notation classes from core and extra attributes
@[simps (attr := grind =), instance_reducible]
def pairAdd : Add (Nat × Nat) := ⟨fun a b => (a.1 + b.1, a.2 + b.2)⟩

/-- info: pairAdd_add (a b : Nat × Nat) : a + b = (a.fst + b.fst, a.snd + b.snd) -/
#guard_msgs in #check pairAdd_add

-- selecting projections
@[simps! fst] def pr : Nat × Nat := (1, 2)

/-- info: pr_fst : pr.fst = 1 -/
#guard_msgs in #check pr_fst

/-- error: Unknown identifier `pr_snd` -/
#guard_msgs in #check pr_snd
