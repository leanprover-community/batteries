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

def total (a : DArray n fun _ => Nat) : Nat := a.foldl (fun s _ x => s + x) 0

def totalFor (a : DArray n fun _ => Nat) : Nat := Id.run do
  let mut s := 0
  for ⟨_, x⟩ in a do
    s := s + x
  return s

example (f : Nat → String) (a : DArray n fun _ => Nat) (i : Fin n) :
    (a.map (β := fun _ => String) f).fget i = f (a.fget i) := by simp
