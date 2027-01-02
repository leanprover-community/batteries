/-
Copyright (c) 2018 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

public section

set_option doc.verso.suggestions true

namespace Batteries
/--
A difference List is a Function that, given a List, returns the original
contents of the difference List prepended to the given List.
This structure supports {lit}`O(1)` {lit}`append` and {lit}`push` operations on lists, making
it useful for append-heavy uses such as logging and pretty printing.
-/
structure DList (α : Type u) where
  /--
  "Run" a {name}`DList` by appending it on the right by a {lean}`List α` to get another
  {lean}`List α`.
  -/
  apply     : List α → List α
  /--
  The {name}`DList.apply` function of a {name}`DList` is completely determined by the list
  {lit}`apply []`.
  -/
  invariant : ∀ l, apply l = apply [] ++ l

attribute [simp] DList.apply

namespace DList
variable {α : Type u}
open List

/--
{lit}`O(1)` ({name}`apply` is {lit}`O(|l|)`). Convert a {lean}`List α` into a
{lean}`DList α`.
-/
@[expose] def ofList (l : List α) : DList α :=
  ⟨(l ++ ·), fun t => by simp⟩

/-- {lit}`O(1)` ({name}`apply` is {lit}`O(1)`). Return an empty {lean}`DList α`. -/
@[expose] def empty : DList α :=
  ⟨id, fun _ => rfl⟩

instance : EmptyCollection (DList α) := ⟨DList.empty⟩

instance : Inhabited (DList α) := ⟨DList.empty⟩

/--
{lit}`O(apply())`. Convert a {lean}`DList α` into a {lean}`List α` by running the {name}`apply`
function.
-/
@[expose] def toList : DList α → List α
  | ⟨f, _⟩ => f []

@[simp] theorem toList_mk : toList ⟨f, h⟩ = f [] := rfl

/--
{lit}`O(1)` ({name}`apply` is {lit}`O(1)`). A {lean}`DList α` corresponding to the list
{lean}`[a]`.
-/
@[expose] def singleton (a : α) : DList α where
  apply     := fun t => a :: t
  invariant := fun _ => rfl

/-- {lit}`O(1)` ({name}`apply` is {lit}`O(1)`). Prepend an element on a {lean}`DList α`. -/
@[expose] def cons : α → DList α → DList α
  | a, ⟨f, h⟩ => {
    apply     := fun t => a :: f t
    invariant := by intro t; simp; rw [h]
  }

/-- {lit}`O(1)` ({name}`apply` is {lit}`O(1)`). Append two {lean}`DList α`. -/
@[expose] def append : DList α → DList α → DList α
  | ⟨f, h₁⟩, ⟨g, h₂⟩ => {
    apply     := f ∘ g
    invariant := by
      intro t
      show f (g t) = (f (g [])) ++ t
      rw [h₁ (g t), h₂ t, ← append_assoc (f []) (g []) t, ← h₁ (g [])]
    }

/--
{lit}`O(1)` ({name}`apply` is {lit}`O(1)`). Append an element at the end of a
{lean}`DList α`.
-/
@[expose] def push : DList α → α → DList α
  | ⟨f, h⟩, a => {
    apply     := fun t => f (a :: t)
    invariant := by
      intro t
      show f (a :: t) = f (a :: nil) ++ t
      rw [h [a], h (a::t), append_assoc (f []) [a] t]
      rfl
  }

instance : Append (DList α) := ⟨DList.append⟩

/-- Convert a lazily-evaluated {name}`List` to a {name}`DList` -/
@[expose] def ofThunk (l : Thunk (List α)) : DList α :=
  ⟨fun xs => l.get ++ xs, fun t => by simp⟩

/-- Concatenates a list of difference lists to form a single difference list. Similar to
{name}`List.flatten`. -/
@[expose] def join {α : Type _} : List (DList α) → DList α
  | [] => DList.empty
  | x :: xs => x ++ DList.join xs
