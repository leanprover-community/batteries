/-
Copyright (c) 2017 Robert Y. Lewis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Y. Lewis, Keeley Hoek, Mario Carneiro, François G. Dorais, Quang Dao
-/
module

public import Batteries.Data.Nat.Lemmas -- shake: keep

public section

namespace Fin

/-- `min n m` as an element of `Fin (m + 1)` -/
@[expose, inline, implicit_reducible] def clamp (n m : Nat) : Fin (m + 1) :=
  ⟨min n m, Nat.lt_succ_of_le (Nat.min_le_right ..)⟩

/-- Heterogeneous monadic fold over `Fin n` from right to left:
```
Fin.foldrM n f xₙ = do
  let xₙ₋₁ : α (n-1) ← f (n-1) xₙ
  let xₙ₋₂ : α (n-2) ← f (n-2) xₙ₋₁
  ...
  let x₀ : α 0 ← f 0 x₁
  pure x₀
```
This is the dependent version of `Fin.foldrM`. -/
@[expose, inline] def dfoldrM [Monad m] (n : Nat) (α : Fin (n + 1) → Type _)
    (f : ∀ (i : Fin n), α i.succ → m (α i.castSucc)) (init : α (last n)) : m (α 0) :=
  loop n (Nat.lt_succ_self n) init where
  /--
  Inner loop for `Fin.dfoldrM`.
  ```
  Fin.dfoldrM.loop n f i h xᵢ = do
    let xᵢ₋₁ ← f (i-1) xᵢ
    ...
    let x₁ ← f 1 x₂
    let x₀ ← f 0 x₁
    pure x₀
  ```
  -/
  @[specialize] loop (i : Nat) (h : i < n + 1) (x : α ⟨i, h⟩) : m (α 0) :=
    match i with
    | i + 1 => (f ⟨i, Nat.lt_of_succ_lt_succ h⟩ x) >>= loop i (Nat.lt_of_succ_lt h)
    | 0 => pure x

/-- Heterogeneous fold over `Fin n` from the right: `foldr 3 f x = f 0 (f 1 (f 2 x))`, where
`f 2 : α 3 → α 2`, `f 1 : α 2 → α 1`, etc.

This is the dependent version of `Fin.foldr`. -/
@[expose, inline] def dfoldr (n : Nat) (α : Fin (n + 1) → Type _)
    (f : ∀ (i : Fin n), α i.succ → α i.castSucc) (init : α (last n)) : α 0 :=
  dfoldrM (m := Id) n α f init

/-- Heterogeneous monadic fold over `Fin n` from left to right:
```
Fin.foldlM n f x₀ = do
  let x₁ : α 1 ← f 0 x₀
  let x₂ : α 2 ← f 1 x₁
  ...
  let xₙ : α n ← f (n-1) xₙ₋₁
  pure xₙ
```
This is the dependent version of `Fin.foldlM`. -/
@[expose, inline] def dfoldlM [Monad m] (n : Nat) (α : Fin (n + 1) → Type _)
    (f : ∀ (i : Fin n), α i.castSucc → m (α i.succ)) (init : α 0) : m (α (last n)) :=
  loop 0 (Nat.zero_lt_succ n) init where
  /-- Inner loop for `Fin.dfoldlM`.
    ```
  Fin.foldM.loop n α f i h xᵢ = do
    let xᵢ₊₁ : α (i+1) ← f i xᵢ
    ...
    let xₙ : α n ← f (n-1) xₙ₋₁
    pure xₙ
  ```
  -/
  @[specialize] loop (i : Nat) (h : i < n + 1) (x : α ⟨i, h⟩) : m (α (last n)) :=
    if h' : i < n then
      (f ⟨i, h'⟩ x) >>= loop (i + 1) (Nat.succ_lt_succ h')
    else
      haveI : ⟨i, h⟩ = last n := by ext; simp; omega
      _root_.cast (congrArg (fun i => m (α i)) this) (pure x)

/-- Heterogeneous fold over `Fin n` from the left: `foldl 3 f x = f 0 (f 1 (f 2 x))`, where
`f 0 : α 0 → α 1`, `f 1 : α 1 → α 2`, etc.

This is the dependent version of `Fin.foldl`. -/
@[expose, inline] def dfoldl (n : Nat) (α : Fin (n + 1) → Type _)
    (f : ∀ (i : Fin n), α i.castSucc → α i.succ) (init : α 0) : α (last n) :=
  dfoldlM (m := Id) n α f init

/-- Sum of a tuple indexed by `Fin n`. -/
@[expose, inline] protected def sum [Zero α] [Add α] (x : Fin n → α) : α :=
  foldr n (x · + ·) 0

/-- Product of a tuple indexed by `Fin n`. -/
@[expose, inline] protected def prod [One α] [Mul α] (x : Fin n → α) : α :=
  foldr n (x · * ·) 1

/-- Count the number of true values of a decidable predicate on `Fin n`. -/
@[expose, inline] protected def countP (p : Fin n → Bool) : Nat :=
  Fin.sum (p · |>.toNat)

/--
`findSome? f` returns `f i` for the first `i` for which `f i` is `some _`, or `none` if no such
element is found. The function `f` is not evaluated on further inputs after the first `i` is found.
-/
@[expose, inline] def findSome? (f : Fin n → Option α) : Option α :=
  foldl n (fun r i => r <|> f i) none

/--
`findSomeRev? f` returns `f i` for the last `i` for which `f i` is `some _`, or `none` if no such
element is found. The function `f` is not evaluated on further inputs after the first `i` is found.
-/
@[expose, inline] def findSomeRev? (f : Fin n → Option α) : Option α :=
  findSome? (f ·.rev)


/--
`find? p` returns the first `i` for which `p i = true`, or `none` if no such element is found.
The function `p` is not evaluated on further inputs after the first `i` is found.
-/
@[inline] abbrev find? (p : Fin n → Bool) : Option (Fin n) :=
  findSome? <| Option.guard p

/--
`find? p` returns the first `i` for which `p i = true`, or `none` if no such element is found.
The function `p` is not evaluated on further inputs after the first `i` is found.
-/
@[inline] abbrev findRev? (p : Fin n → Bool) : Option (Fin n) :=
  findSomeRev? <| Option.guard p

/--
Returns true if `p i` is true for some `i`.

Short-circuits upon encountering the first true.
-/
protected abbrev any (p : Fin n → Bool) := find? p |>.isSome

/--
Returns true if `p i` is true for every `i`.

Short-circuits upon encountering the first false.
-/
protected abbrev all (p : Fin n → Bool) := find? (! p ·) |>.isNone

/-- Compute `i / n`, where `n` is a `Nat` and inferred the type of `i`. -/
@[expose] def divNat (i : Fin (m * n)) : Fin m :=
  ⟨i / n, Nat.div_lt_of_lt_mul <| Nat.mul_comm m n ▸ i.is_lt⟩

/-- Compute `i % n`, where `n` is a `Nat` and inferred the type of `i`. -/
@[expose] def modNat (i : Fin (m * n)) : Fin n :=
  ⟨i % n, Nat.mod_lt _ <| Nat.pos_of_mul_pos_left i.pos⟩

/--
Compute the element of `Fin (m * n)` with quotient `i : Fin m` and remainder `j : Fin n`
when divided by `n`.
-/
@[expose] def mkDivMod (i : Fin m) (j : Fin n) : Fin (m * n) :=
  ⟨i.val.mkDivMod j, Nat.mkDivMod_lt_mul_of_lt i.is_lt j⟩
