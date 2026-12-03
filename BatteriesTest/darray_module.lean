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

/-! ### grind -/

example (a : DArray n α) (i) (v : α i) : (a.fset i v).fget i = v := by grind

example (a : DArray n α) (i j) (v : α i) (h : i ≠ j) : (a.fset i v).fget j = a.fget j := by grind

example (a : DArray n α) (i) (v w : α i) : (a.fset i v).fset i w = a.fset i w := by grind

example (a : DArray n α) (i) : a.fset i (a.fget i) = a := by grind

example (a : DArray n α) (i) (t : α i → α i) : (a.modify i t).fget i = t (a.fget i) := by grind

example (a : DArray n α) (i j) (h : i ≠ j) (v : α i) (w : α j) :
    ((a.fset i v).fset j w).fget i = v := by grind

example (a : DArray n α) (i j) (h : i ≠ j) (v : α i) (w : α j) :
    (a.fset i v).fset j w = (a.fset j w).fset i v := by grind

example (a : DArray n fun _ => Nat) (i) :
    (a.map (β := fun _ => Nat) fun x => x + 1).fget i = a.fget i + 1 := by grind

example (a b : DArray n α) (h : ∀ i, a.fget i = b.fget i) : a = b := by grind

example (a : DArray n fun _ => Nat) (i j) :
    ((a.fset i 3).fget j = 3) ∨ a.fget j = (a.fset i 3).fget j := by grind

example (a : DArray n fun _ => Nat) : (a.amap (fun x => x)).size = n := by grind

example (f : UInt64 → Nat → UInt64) (a : DArray n fun _ => Nat) :
    (a.amap (fun x => x)).foldl f 0 = a.foldl (fun s _ x => f s x) 0 := DArray.foldl_amap ..
