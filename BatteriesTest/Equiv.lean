import Batteries.Logic.Equiv

/-- Swap the components of a pair. -/
def prodComm (α β) : α × β ≃ β × α where
  toFun p := (p.2, p.1)
  invFun p := (p.2, p.1)

/-- Negation on `Int` as a permutation. -/
def negPerm : Equiv.Perm Int where
  toFun := (- ·)
  invFun := (- ·)
  left_inv := Int.neg_neg
  right_inv := Int.neg_neg

example (p : Nat × Bool) : (prodComm Nat Bool).symm.toFun ((prodComm Nat Bool).toFun p) = p := by
  simp

example (e : α ≃ β) (f : β ≃ γ) (x : α) : (e.trans f).invFun ((e.trans f).toFun x) = x := by
  grind

example (e : α ≃ β) (f : β ≃ γ) : (e.trans f).trans f.symm = e := by
  rw [Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.trans_refl]

example (e : α ≃ β) (f : β ≃ γ) : α ≃ γ := calc
  α ≃ β := e
  _ ≃ γ := f

example : negPerm.trans negPerm = Equiv.refl Int :=
  Equiv.ext_toFun Int.neg_neg

/-- info: (true, 3) -/
#guard_msgs in
#eval (prodComm Nat Bool).toFun (3, true)
