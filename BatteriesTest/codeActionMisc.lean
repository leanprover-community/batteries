import Batteries.CodeAction.Misc

/-!
The code examples in the docstrings of `Batteries.CodeAction.Misc`. The code actions leave holes,
so each output is checked to elaborate with only the errors those holes produce.
-/

namespace InstanceStub

/-! `instanceStub`: input -/

/--
error: don't know how to synthesize placeholder
context:
⊢ Monad Id
-/
#guard_msgs in
instance : Monad Id := _

/-! `instanceStub`: minimal skeleton -/

/--
error: don't know how to synthesize placeholder
context:
⊢ {α β : Type u_1} → Id α → (α → Id β) → Id β
---
error: don't know how to synthesize placeholder
context:
⊢ {α : Type u_1} → α → Id α
-/
#guard_msgs in
instance : Monad Id where
  pure := _
  bind := _

/-! `instanceStub`: maximal skeleton -/

/--
error: don't know how to synthesize placeholder
context:
⊢ {α β : Type u_1} → Id α → (α → Id β) → Id β
---
error: don't know how to synthesize placeholder
context:
⊢ {α β : Type u_1} → Id α → (Unit → Id β) → Id β
---
error: don't know how to synthesize placeholder
context:
⊢ {α β : Type u_1} → Id α → (Unit → Id β) → Id α
---
error: don't know how to synthesize placeholder
context:
⊢ {α β : Type u_1} → Id (α → β) → (Unit → Id α) → Id β
---
error: don't know how to synthesize placeholder
context:
⊢ {α : Type u_1} → α → Id α
---
error: don't know how to synthesize placeholder
context:
⊢ {α β : Type u_1} → α → Id β → Id α
---
error: don't know how to synthesize placeholder
context:
⊢ {α β : Type u_1} → (α → β) → Id α → Id β
-/
#guard_msgs in
instance : Monad Id where
  map := _
  mapConst := _
  pure := _
  seq := _
  seqLeft := _
  seqRight := _
  bind := _

end InstanceStub

namespace EqnStub

/-! `eqnStub`: input -/

/--
error: don't know how to synthesize placeholder
context:
⊢ Lean.Expr → Unit
-/
#guard_msgs in
def foo : Lean.Expr → Unit := _

end EqnStub

namespace EqnStub'

/-! `eqnStub`: output -/

/--
error: don't know how to synthesize placeholder
context:
typeName : Lean.Name
idx : Nat
struct : Lean.Expr
⊢ Unit
---
error: don't know how to synthesize placeholder
context:
data : Lean.MData
expr : Lean.Expr
⊢ Unit
---
error: don't know how to synthesize placeholder
context:
a✝ : Lean.Literal
⊢ Unit
---
error: don't know how to synthesize placeholder
context:
declName : Lean.Name
type value body : Lean.Expr
nondep : Bool
⊢ Unit
---
error: don't know how to synthesize placeholder
context:
binderName : Lean.Name
binderType body : Lean.Expr
binderInfo : Lean.BinderInfo
⊢ Unit
---
error: don't know how to synthesize placeholder
context:
binderName : Lean.Name
binderType body : Lean.Expr
binderInfo : Lean.BinderInfo
⊢ Unit
---
error: don't know how to synthesize placeholder
context:
fn arg : Lean.Expr
⊢ Unit
---
error: don't know how to synthesize placeholder
context:
declName : Lean.Name
us : List Lean.Level
⊢ Unit
---
error: don't know how to synthesize placeholder
context:
u : Lean.Level
⊢ Unit
---
error: don't know how to synthesize placeholder
context:
mvarId : Lean.MVarId
⊢ Unit
---
error: don't know how to synthesize placeholder
context:
fvarId : Lean.FVarId
⊢ Unit
---
error: don't know how to synthesize placeholder
context:
deBruijnIndex : Nat
⊢ Unit
-/
#guard_msgs in
def foo : Lean.Expr → Unit := fun
  | .bvar deBruijnIndex => _
  | .fvar fvarId => _
  | .mvar mvarId => _
  | .sort u => _
  | .const declName us => _
  | .app fn arg => _
  | .lam binderName binderType body binderInfo => _
  | .forallE binderName binderType body binderInfo => _
  | .letE declName type value body nondep => _
  | .lit _ => _
  | .mdata data expr => _
  | .proj typeName idx struct => _

end EqnStub'

/-! `casesExpand`: input -/

/--
error: unsolved goals
case zero
⊢ 0 = 0

case succ
n✝ : Nat
a✝ : n✝ = n✝
⊢ n✝ + 1 = n✝ + 1
-/
#guard_msgs in
example (x : Nat) : x = x := by
  induction x

/-! `casesExpand`: output -/

/--
warning: declaration uses `sorry`
-/
#guard_msgs in
example (x : Nat) : x = x := by
  induction x with
  | zero => sorry
  | succ n ih => sorry
