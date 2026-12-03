module

import Batteries.Data.DArray

/-! The representation of `DArray` is not visible from other modules. -/

open Batteries

/-- error: -/
#guard_msgs (substring := true) in
def badLift (a : DArray 1 fun _ => Nat) : Nat :=
  Quot.lift (fun f : Fin 1 → Nat => f 0) (fun _ _ h => h.elim) a

/-- error: -/
#guard_msgs (substring := true) in
def badMk : DArray 1 fun _ => Nat := Quot.mk _ fun _ => 5

def viaCases (a : DArray 1 fun _ => Nat) : Nat := a.casesMk fun f => f 0

example (f : (i : Fin 1) → Nat) : viaCases (.mk f) = f 0 := by simp [viaCases]

def pushed (a : DArray 1 fun _ => Nat) : String := (a.push "qux").get 1

def popped (a : DArray 2 fun _ => Nat) : Nat := (a.pop.set 0 (v := 3)).get 0
