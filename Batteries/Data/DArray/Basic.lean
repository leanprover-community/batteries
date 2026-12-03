/-
Copyright (c) 2024 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public section

namespace Batteries

/-!
# Dependent Arrays

`DArray` is a heterogenous array where the type of each item depends on the index. The model
for this type is the dependent function type `(i : Fin n) → α i` where `α i` is the type assigned
to items at index `i`.

The implementation of `DArray` is based on Lean's dynamic array type. This means that the array
values are stored in a contiguous memory region and can be accessed in constant time. Lean's arrays
also support destructive updates when the array is exclusive (RC=1).

### Implementation Details

Lean's array API does not directly support dependent arrays. Each `DArray n α` is internally stored
as an `Array NonScalar` with length `n`. This is sound since Lean's array implementation does not
record nor use the type of the items stored in the array. So it is safe to use `UnsafeCast` to
convert array items to the appropriate type when necessary.
-/

/--
`DArray` is a heterogenous array where the type of each item depends on the index.

The logical model is the dependent function type `(i : Fin n) → α i`: `DArray.mk` and `DArray.fget`
convert between the two. `cases` and `induction` split a `DArray` as `mk fget`.
-/
-- At runtime a `DArray` is an `Array NonScalar`, so every function that looks inside the quotient
-- must be `implemented_by`. A quotient rather than an inductive type: the compiler represents a
-- one-field inductive type by its field, so code in any module could match on the constructor, or
-- project, and run the array as a closure. A quotient has no constructor to match on and no
-- projections; only `Quot.mk`, `Quot.lift` and `Quot.rec` can see the function. The bodies of
-- `DArray`, `mk` and `fget` are not exposed, so other modules cannot see the quotient either, short
-- of `import all`. Files that are not modules still can: applying `Quot.mk`, `Quot.lift` or
-- `Quot.rec` to a `DArray` there is undefined behavior.
def DArray (n : Nat) (α : Fin n → Type u) : Type u :=
  Quot fun _ _ : (i : Fin n) → α i => False

namespace DArray

/-- The item types of `DArray.push`: the types `α` followed by the type `β`. -/
-- A `match` on `Nat.ble`, not `if`, so that instances can be found for `Push α β i` at literal `i`.
abbrev Push {n : Nat} (α : Fin n → Type u) (β : Type u) : Fin (n+1) → Type u := fun i =>
  match h : Nat.ble (i.val+1) n with
  | true => α ⟨i.val, Nat.le_of_ble_eq_true h⟩
  | false => β

/-- The item types of `DArray.pop`: all the types `α` except the last. -/
-- Not `i.castSucc`, so that instances can be found for `Pop α i` at literal `i`.
abbrev Pop {n : Nat} (α : Fin (n+1) → Type u) : Fin n → Type u := fun i =>
  α ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

theorem Push_of_lt {α : Fin n → Type u} {β : Type u} {i : Fin (n+1)} (h : i.val < n) :
    Push α β i = α ⟨i.val, h⟩ := by
  simp only [Push]
  split
  · rfl
  · next h' => cases h'.symm.trans (Nat.ble_eq_true_of_le h)

theorem Push_of_not_lt {α : Fin n → Type u} {β : Type u} {i : Fin (n+1)} (h : ¬ i.val < n) :
    Push α β i = β := by
  simp only [Push]
  split
  · next h' => exact absurd (Nat.le_of_ble_eq_true h') h
  · rfl

theorem Pop_Push {α : Fin n → Type u} {β : Type u} : Pop (Push α β) = α :=
  funext fun i => Push_of_lt i.isLt

section unsafe_implementation

private unsafe abbrev data : DArray n α → Array NonScalar := unsafeCast

private unsafe def mkImpl (get : (i : Fin n) → α i) : DArray n α :=
  unsafeCast <| Array.ofFn fun i => (unsafeCast (get i) : NonScalar)

private unsafe def fgetImpl (a : DArray n α) (i) : α i :=
  unsafeCast <| a.data[i.val]'lcProof

private unsafe def ugetImpl (a : DArray n α) (i : USize) (h : i.toNat < n) : α ⟨i.toNat, h⟩ :=
  unsafeCast <| a.data.uget i lcProof

private unsafe def fsetImpl (a : DArray n α) (i) (v : α i) : DArray n α :=
  unsafeCast <| a.data.set i (unsafeCast v) lcProof

private unsafe def usetImpl (a : DArray n α) (i : USize) (h : i.toNat < n) (v : α ⟨i.toNat, h⟩) :
    DArray n α := unsafeCast <| a.data.uset i (unsafeCast v) lcProof

private unsafe def modifyFImpl [Functor f] (a : DArray n α) (i : Fin n)
    (t : α i → f (α i)) : f (DArray n α) :=
  let v := unsafeCast <| a.data[i.val]'lcProof
  -- Make sure `v` is unshared, if possible, by replacing its array entry by `box(0)`.
  let a := unsafeCast <| a.data.set i (unsafeCast ()) lcProof
  fsetImpl a i <$> t v

private unsafe def umodifyFImpl [Functor f] (a : DArray n α) (i : USize) (h : i.toNat < n)
    (t : α ⟨i.toNat, h⟩ → f (α ⟨i.toNat, h⟩)) : f (DArray n α) :=
  let v := unsafeCast <| a.data.uget i lcProof
  -- Make sure `v` is unshared, if possible, by replacing its array entry by `box(0)`.
  let a := unsafeCast <| a.data.uset i (unsafeCast ()) lcProof
  usetImpl a i h <$> t v

private unsafe def pushImpl {α : Fin n → Type u} {β : Type u} (a : DArray n α) (v : β) :
    DArray (n+1) (Push α β) :=
  unsafeCast <| a.data.push <| unsafeCast v

private unsafe def popImpl {α : Fin (n+1) → Type u} (a : DArray (n+1) α) : DArray n (Pop α) :=
  unsafeCast <| a.data.pop

private unsafe def copyImpl (a : DArray n α) : DArray n α :=
  unsafeCast <| a.data.extract 0 n

@[specialize]
private unsafe def foldlMImpl {α : Fin n → Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (a : DArray n α) (f : β → {i : Fin n} → α i → m β) (init : β) : m β :=
  if n < USize.size then
    loop (USize.ofNat n) 0 init
  else
    have : Inhabited β := ⟨init⟩
    -- array data exceeds the entire address space!
    panic! "out of memory"
where
  -- loop invariant: `stop.toNat = n` and `i ≤ stop`
  @[specialize] loop (stop i : USize) (x : β) : m β :=
    if i < stop then f x (a.ugetImpl i lcProof) >>= loop stop (i+1) else pure x

@[specialize]
private unsafe def foldrMImpl {α : Fin n → Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (a : DArray n α) (f : {i : Fin n} → α i → β → m β) (init : β) : m β :=
  if n < USize.size then
    loop (USize.ofNat n) init
  else
    have : Inhabited β := ⟨init⟩
    -- array data exceeds the entire address space!
    panic! "out of memory"
where
  -- loop invariant: `i.toNat ≤ n`
  @[specialize] loop (i : USize) (x : β) : m β :=
    if i = 0 then pure x else f (a.ugetImpl (i-1) lcProof) x >>= loop (i-1)

@[specialize]
private unsafe def mapImpl {α : Fin n → Type u} {β : Fin n → Type v}
    (f : {i : Fin n} → α i → β i) (a : DArray n α) : DArray n β :=
  unsafeCast <| a.data.mapIdx fun i x =>
    (unsafeCast (f (i := ⟨i, lcProof⟩) (unsafeCast x)) : NonScalar)

@[specialize]
private unsafe def amapImpl {α : Fin n → Type u} {β : Type v}
    (f : {i : Fin n} → α i → β) (a : DArray n α) : Array β :=
  unsafeCast <| mapImpl (β := fun _ => β) f a

end unsafe_implementation

-- `noinline` on `mk` and `fget`: their bodies treat the array as a function.

/-- Makes a new `DArray` with given item values. `O(n*g)` where `fget i` is `O(g)`. -/
@[noinline, implemented_by mkImpl]
def mk (fget : (i : Fin n) → α i) : DArray n α := Quot.mk _ fget

/-- Gets the `DArray` item at index `i`. `O(1)`. -/
@[noinline, implemented_by fgetImpl]
protected def fget (a : DArray n α) (i : Fin n) : α i :=
  Quot.lift id (fun _ _ h => h.elim) a i

@[simp, grind =]
theorem fget_mk {α : Fin n → Type u} (fget : (i : Fin n) → α i) (i : Fin n) :
    (mk fget).fget i = fget i := by rfl

@[simp]
theorem mk_fget (a : DArray n α) : mk a.fget = a :=
  Quot.ind (β := fun a : DArray n α => mk a.fget = a) (fun _ => rfl) a

/-- Case analysis on a `DArray` as `mk fget`. It is the default for `cases` and `induction`. -/
@[elab_as_elim, cases_eliminator, induction_eliminator, inline]
def casesMk {α : Fin n → Type u} {motive : DArray n α → Sort v}
    (mk : (fget : (i : Fin n) → α i) → motive (mk fget)) (a : DArray n α) : motive a :=
  mk_fget a ▸ mk a.fget

@[simp]
theorem casesMk_mk {α : Fin n → Type u} {motive : DArray n α → Sort v}
    (h : (fget : (i : Fin n) → α i) → motive (mk fget)) (fget : (i : Fin n) → α i) :
    casesMk h (mk fget) = h fget := by rfl

instance (α : Fin n → Type _) [(i : Fin n) → Inhabited (α i)] : Inhabited (DArray n α) where
  default := mk fun _ => default

@[inherit_doc DArray.fget, expose, inline]
protected def get (a : DArray n α) (i) (h : i < n := by get_elem_tactic) : α ⟨i, h⟩ :=
  a.fget ⟨i, h⟩

/-- Gets the `DArray` item at index `i : USize`. Slightly faster than `get`; `O(1)`. -/
@[implemented_by ugetImpl, expose]
protected def uget (a : DArray n α) (i : USize) (h : i.toNat < n) : α ⟨i.toNat, h⟩ :=
  a.fget ⟨i.toNat, h⟩

/-- Sets the `DArray` item at index `i`. `O(1)` if exclusive else `O(n)`. -/
@[implemented_by fsetImpl, expose]
protected def fset (a : DArray n α) (i : Fin n) (v : α i) : DArray n α :=
  mk fun j => if h : i = j then h ▸ v else a.get j

/--
Sets the `DArray` item at index `i : USize`.
Slightly faster than `set` and `O(1)` if exclusive else `O(n)`.
-/
@[implemented_by usetImpl, expose]
protected def uset (a : DArray n α) (i : USize) (h : i.toNat < n) (v : α ⟨i.toNat, h⟩) :=
  a.fset ⟨i.toNat, h⟩ v

/--
Sets the `DArray` item at index `i`. `O(1)` if exclusive else `O(n)`. Name the value to have the
bound proved automatically: `a.set i (v := v)`.
-/
@[simp]
protected abbrev set (a : DArray n α) (i) (h : i < n := by get_elem_tactic) (v : α ⟨i, h⟩) :=
  a.fset ⟨i, h⟩ v

/-- Modifies the `DArray` item at index `i` using transform `t` and the functor `f`. -/
@[implemented_by modifyFImpl, expose]
protected def modifyF [Functor f] (a : DArray n α) (i : Fin n)
    (t : α i → f (α i)) : f (DArray n α) := a.fset i <$> t (a.fget i)

/-- Modifies the `DArray` item at index `i` using transform `t`. -/
@[expose, inline]
protected def modify (a : DArray n α) (i : Fin n) (t : α i → α i) : DArray n α :=
  a.modifyF (f:=Id) i t

/-- Modifies the `DArray` item at index `i : USize` using transform `t` and the functor `f`. -/
@[implemented_by umodifyFImpl, expose]
protected def umodifyF [Functor f] (a : DArray n α) (i : USize) (h : i.toNat < n)
    (t : α ⟨i.toNat, h⟩ → f (α ⟨i.toNat, h⟩)) : f (DArray n α) := a.uset i h <$> t (a.uget i h)

/-- Modifies the `DArray` item at index `i : USize` using transform `t`. -/
@[expose, inline]
protected def umodify (a : DArray n α) (i : USize) (h : i.toNat < n)
    (t : α ⟨i.toNat, h⟩ → α ⟨i.toNat, h⟩) : DArray n α :=
  a.umodifyF (f:=Id) i h t

/-- Copies the `DArray` to an exclusive `DArray`. `O(1)` if exclusive else `O(n)`. -/
@[implemented_by copyImpl, expose]
protected def copy (a : DArray n α) : DArray n α := mk a.fget

/-- Push an element onto the end of a `DArray`. `O(1)` if exclusive else `O(n)`. -/
@[implemented_by pushImpl, expose]
protected def push {α : Fin n → Type u} {β : Type u} (a : DArray n α) (v : β) :
    DArray (n+1) (Push α β) :=
  mk fun i =>
    if h : i.val < n then cast (Push_of_lt h).symm (a.fget ⟨i.val, h⟩)
    else cast (Push_of_not_lt h).symm v

/-- Delete the last item of a `DArray`. `O(1)`. -/
@[implemented_by popImpl, expose]
protected def pop {α : Fin (n+1) → Type u} (a : DArray (n+1) α) : DArray n (Pop α) :=
  mk fun i => a.fget ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

/--
Folds a monadic function over a `DArray` from left to right:
```
DArray.foldlM a f x₀ = do
  let x₁ ← f x₀ (a.fget 0)
  let x₂ ← f x₁ (a.fget 1)
  ...
  let xₙ ← f xₙ₋₁ (a.fget (n-1))
  pure xₙ
```
-/
@[implemented_by foldlMImpl, expose]
def foldlM {α : Fin n → Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (a : DArray n α) (f : β → {i : Fin n} → α i → m β) (init : β) : m β :=
  Fin.foldlM n (f · <| a.fget ·) init

/-- Folds a function over a `DArray` from the left. -/
@[expose, inline]
def foldl (a : DArray n α) (f : β → {i : Fin n} → α i → β) (init : β) : β :=
  Id.run <| a.foldlM (m := Id) f init

/--
Folds a monadic function over a `DArray` from right to left:
```
DArray.foldrM a f x₀ = do
  let x₁ ← f (a.fget (n-1)) x₀
  let x₂ ← f (a.fget (n-2)) x₁
  ...
  let xₙ ← f (a.fget 0) xₙ₋₁
  pure xₙ
```
-/
@[implemented_by foldrMImpl, expose]
def foldrM {α : Fin n → Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (a : DArray n α) (f : {i : Fin n} → α i → β → m β) (init : β) : m β :=
  Fin.foldrM n (f <| a.fget ·) init

/-- Folds a function over a `DArray` from the right. -/
@[expose, inline]
def foldr (a : DArray n α) (f : {i : Fin n} → α i → β → β) (init : β) : β :=
  Id.run <| a.foldrM (m := Id) f init

/-- Implementation of `ForIn` for `DArray`. -/
@[expose, inline]
def forIn {α : Fin n → Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (a : DArray n α) (init : β) (f : Sigma α → β → m (ForInStep β)) : m β :=
  loop n (Nat.le_refl n) init
where
  /-- Inner loop for `DArray.forIn`, visiting the last `i` items. -/
  @[specialize] loop : (i : Nat) → i ≤ n → β → m β
  | 0, _, x => pure x
  | i+1, h, x => do
    match ← f ⟨⟨n-1-i, by omega⟩, a.fget ⟨n-1-i, by omega⟩⟩ x with
    | .done x => pure x
    | .yield x => loop i (Nat.le_of_lt h) x

instance [Monad m] (α : Fin n → Type _) : ForIn m (DArray n α) (Sigma α) where
  forIn := forIn

/--
Applies `f : {i : Fin n} → α i → β i` to each element of a `DArray n α`,
returns the dependent array of results.
-/
@[implemented_by mapImpl, expose]
protected def map {α : Fin n → Type u} {β : Fin n → Type v} (f : {i : Fin n} → α i → β i)
    (a : DArray n α) : DArray n β :=
  mk fun i => f (a.fget i)

/--
Applies `f : {i : Fin n} → α i → β` to each element of a `DArray n α`,
returns the (non-dependent) array of results.
-/
@[implemented_by amapImpl, expose]
def amap {α : Fin n → Type u} {β : Type v} (f : {i : Fin n} → α i → β) (a : DArray n α) :
    Array β :=
  Array.ofFn fun i => f (a.fget i)
