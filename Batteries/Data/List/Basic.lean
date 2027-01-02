/-
Copyright (c) 2016 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/

module

/-!
# Definitions on `List`
-/

public section

namespace List

/-! ## New definitions -/

/-- Get the maximum element of a list.
If the given list is empty, returns `(default : α)` and produces a panic error message. -/
@[expose] def max! {α} [Inhabited α] [Max α] (xs : List α) : α :=
  match xs.max? with
  | none => panic! "List.max! called on empty list"
  | some x => x

/-- Get the minimum element of a list.
If the given list is empty, returns `(default : α)` and produces a panic error message. -/
@[expose] def min! {α} [Inhabited α] [Min α] (xs : List α) : α :=
  match xs.min? with
  | none => panic! "List.min! called on empty list"
  | some x => x

/--
Computes the "bag intersection" of `l₁` and `l₂`, that is,
the collection of elements of `l₁` which are also in `l₂`. As each element
is identified, it is removed from `l₂`, so elements are counted with multiplicity.
-/
@[expose] protected def bagInter {α} [BEq α] : List α → List α → List α
  | [], _ => []
  | _, [] => []
  | a :: l₁, l₂ => if l₂.elem a then a :: List.bagInter l₁ (l₂.erase a) else List.bagInter l₁ l₂

/-- Computes the difference of `l₁` and `l₂`, by removing each element in `l₂` from `l₁`. -/
@[expose] protected def diff {α} [BEq α] : List α → List α → List α
  | l, [] => l
  | l₁, a :: l₂ => if l₁.elem a then List.diff (l₁.erase a) l₂ else List.diff l₁ l₂

open Option Nat

/-- Get the head and tail of a list, if it is nonempty. -/
@[expose, inline] def next? : List α → Option (α × List α)
  | [] => none
  | a :: l => some (a, l)

/--
`after p xs` is the suffix of `xs` after the first element that satisfies
`p`, not including that element.
```lean
example : [0, 1, 2, 3].after (· == 1) = [2, 3] := rfl
example : [0, 1, 2, 3].dropWhile (· != 1) = [1, 2, 3] := rfl
```
-/
@[specialize] def after (p : α → Bool) : List α → List α
  | [] => []
  | x :: xs => bif p x then xs else after p xs

@[simp, grind =] theorem after_nil (p : α → Bool) : after p [] = [] := (rfl)

@[grind =] theorem after_cons (p : α → Bool) (x : α) (xs : List α) :
    after p (x :: xs) = if p x then xs else after p xs := by
  cases h : p x <;> simp [after, h]

theorem after_eq_tail_dropWhile (p : α → Bool) (l : List α) :
    after p l = (l.dropWhile (!p ·)).tail := by
  induction l with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [after, h, ih]

/-- Replaces the first element of the list for which `f` returns `some` with the returned value. -/
@[expose, simp] def replaceF (f : α → Option α) : List α → List α
  | [] => []
  | x :: xs => match f x with
    | none => x :: replaceF f xs
    | some a => a :: xs

/-- Tail-recursive version of `replaceF`. -/
@[inline] def replaceFTR (f : α → Option α) (l : List α) : List α := go l #[] where
  /-- Auxiliary for `replaceFTR`: `replaceFTR.go f xs acc = acc.toList ++ replaceF f xs`. -/
  @[specialize] go : List α → Array α → List α
  | [], acc => acc.toList
  | x :: xs, acc => match f x with
    | none => go xs (acc.push x)
    | some a' => acc.toListAppend (a' :: xs)

@[csimp] theorem replaceF_eq_replaceFTR : @replaceF = @replaceFTR := by
  funext α p l; simp [replaceFTR]
  let rec go (acc) : ∀ xs, replaceFTR.go p xs acc = acc.toList ++ xs.replaceF p
  | [] => by simp [replaceFTR.go, replaceF]
  | x::xs => by
    simp [replaceFTR.go, replaceF]; cases p x <;> simp
    · rw [go _ xs]; simp
  exact (go #[] _).symm

/--
Constructs the union of two lists, by inserting the elements of `l₁` in reverse order to `l₂`.
As a result, `l₂` will always be a suffix, but only the last occurrence of each element in `l₁`
will be retained (but order will otherwise be preserved).
-/
@[expose, inline] protected def union [BEq α] (l₁ l₂ : List α) : List α := foldr .insert l₂ l₁

instance [BEq α] : Union (List α) := ⟨List.union⟩

/--
Constructs the intersection of two lists, by filtering the elements of `l₁` that are in `l₂`.
Unlike `bagInter` this does not preserve multiplicity: `[1, 1].inter [1]` is `[1, 1]`.
-/
@[expose, inline] protected def inter [BEq α] (l₁ l₂ : List α) : List α := filter (elem · l₂) l₁

instance [BEq α] : Inter (List α) := ⟨List.inter⟩

/--
Split a list at an index. Ensures the left list always has the specified length
by right padding with the provided default element.
```
splitAtD 2 [a, b, c] x = ([a, b], [c])
splitAtD 4 [a, b, c] x = ([a, b, c, x], [])
```
-/
def splitAtD (n : Nat) (l : List α) (dflt : α) : List α × List α := go n l [] where
  /-- Auxiliary for `splitAtD`: `splitAtD.go dflt n l acc = (acc.reverse ++ left, right)`
  if `splitAtD n l dflt = (left, right)`. -/
  go : Nat → List α → List α → List α × List α
  | n+1, x :: xs, acc => go n xs (x :: acc)
  | 0, xs, acc => (acc.reverse, xs)
  | n, [], acc => (acc.reverseAux (replicate n dflt), [])

/-- Apply `f` to the last element of `l`, if it exists. -/
@[expose, inline] def modifyLast (f : α → α) (l : List α) : List α := go l #[] where
  /-- Auxiliary for `modifyLast`: `modifyLast.go f l acc = acc.toList ++ modifyLast f l`. -/
  @[specialize] go : List α → Array α → List α
  | [], _ => []
  | [x], acc => acc.toListAppend [f x]
  | x :: xs, acc => go xs (acc.push x)

theorem headD_eq_head? (l) (a : α) : headD l a = (head? l).getD a := by cases l <;> rfl

/--
Take `n` elements from a list `l`. If `l` has less than `n` elements, append `n - length l`
elements `x`.
-/
@[expose] def takeD : Nat → List α → α → List α
  | 0, _, _ => []
  | n+1, l, x => l.headD x :: takeD n l.tail x

@[simp] theorem takeD_zero (l) (a : α) : takeD 0 l a = [] := rfl
@[simp] theorem takeD_succ (l) (a : α) :
    takeD (n+1) l a = l.head?.getD a :: takeD n l.tail a := by simp [takeD]

@[simp] theorem takeD_nil (n) (a : α) : takeD n [] a = replicate n a := by
  induction n <;> simp [*, replicate_succ]

@[simp] theorem splitAtD_eq (n : Nat) (l : List α) (dflt : α) :
    splitAtD n l dflt = (takeD n l dflt, l.drop n) :=
  go n l []
where
  /-- Auxiliary for `splitAtD_eq`. -/
  go : ∀ n l acc, splitAtD.go dflt n l acc = (acc.reverse ++ takeD n l dflt, l.drop n)
  | n+1, x :: xs, acc => by simp [splitAtD.go, go n xs]
  | 0, xs, acc => by simp [splitAtD.go]
  | n+1, [], acc => by simp [splitAtD.go, reverseAux_eq, replicate_succ]

/-- Tail-recursive version of `takeD`. -/
@[expose] def takeDTR (n : Nat) (l : List α) (dflt : α) : List α := go n l #[] where
  /-- Auxiliary for `takeDTR`: `takeDTR.go dflt n l acc = acc.toList ++ takeD n l dflt`. -/
  go : Nat → List α → Array α → List α
  | n+1, x :: xs, acc => go n xs (acc.push x)
  | 0, _, acc => acc.toList
  | n, [], acc => acc.toListAppend (replicate n dflt)

theorem takeDTR_go_eq : ∀ n l, takeDTR.go dflt n l acc = acc.toList ++ takeD n l dflt
  | 0, _ => by simp [takeDTR.go]
  | _+1, [] => by simp [takeDTR.go, replicate_succ]
  | _+1, _::l => by simp [takeDTR.go, takeDTR_go_eq _ l]

@[csimp] theorem takeD_eq_takeDTR : @takeD = @takeDTR := by
  funext α f n l; simp [takeDTR, takeDTR_go_eq]


/-- Tail-recursive helper function for `scanlM` and `scanrM` -/
@[inline]
def scanAuxM [Monad m] (f : β → α → m β) (init : β) (l : List α) : m (List β) :=
  go l init []
where
  /-- Auxiliary for `scanAuxM` -/
  @[specialize] go : List α → β → List β → m (List β)
    | [], last, acc => pure <| last :: acc
    | x :: xs, last, acc => do go xs (← f last x) (last :: acc)

/--
Fold a list from left to right as with `foldl`, but the combining function
also receives each element's index added to an optional parameter `start`
(i.e. the numbers that `f` takes as its first argument will be greater than or equal to `start` and
less than `start + l.length`).
-/
@[expose, specialize] def foldlIdx (f : Nat → α → β → α) (init : α) :
    List β → (start : Nat := 0) → α
  | [], _ => init
  | b :: l, s => foldlIdx f (f s init b) l (s + 1)

/--
Fold a list from right to left as with `foldr`, but the combining function
also receives each element's index added to an optional parameter `start`
(i.e. the numbers that `f` takes as its first argument will be greater than or equal to `start` and
less than `start + l.length`).
-/
@[expose] def foldrIdx {α : Type u} {β : Type v} (f : Nat → α → β → β) (init : β) :
    (l : List α) → (start : Nat := 0) → β
  | [], _ => init
  | a :: l, s => f s a (foldrIdx f init l (s + 1))

/-- A tail-recursive version of `foldrIdx`. -/
@[inline] def foldrIdxTR (f : Nat → α → β → β) (init : β) (l : List α) (start : Nat := 0) : β :=
  l.foldr (fun a (acc, n) => (f (n - 1) a acc, n - 1)) (init, start + l.length) |>.1

@[csimp] theorem foldrIdx_eq_foldrIdxTR : @foldrIdx = @foldrIdxTR := by
  funext _ _ f
  have go i xs s : xs.foldr (fun a xa => (f (xa.2 - 1) a xa.1, xa.2 - 1)) (i, s + xs.length) =
    (foldrIdx f i xs s, s) := by induction xs generalizing s <;> grind [foldrIdx]
  grind [foldrIdxTR]

/-- `findIdxs p l s` is the list of indexes of elements of `l` that satisfy `p`, added to an
optional parameter `s` (so that the members of `findIdxs p l s` will be greater than or
equal to `s` and less than `l.length + s`).  -/
@[expose, inline] def findIdxs (p : α → Bool) (l : List α) (start : Nat := 0) : List Nat :=
  foldrIdx (fun i a is => bif p a then i :: is else is) [] l start

/--
Returns the elements of `l` that satisfy `p` together with their indexes in
`l` added to an optional parameter `start`. The returned list is ordered by index.
We have `l.findIdxsValues p s = (l.findIdxs p s).zip (l.filter p)`.
-/
@[expose, inline]
def findIdxsValues (p : α → Bool) (l : List α) (start : Nat := 0) : List (Nat × α) :=
  foldrIdx (fun i a l => if p a then (i, a) :: l else l) [] l start

/-- `findIdxNth p xs n` returns the index of the `n`th element for which `p` returns `true`.
For example:
```
findIdxNth (· < 3) [5, 1, 3, 2, 4, 0, 1, 4] 2 = 5
```
-/
@[expose, inline] def findIdxNth (p : α → Bool) (xs : List α) (n : Nat) : Nat := go xs n 0 where
  /-- Auxiliary for `findIdxNth`: `findIdxNth.go p l n acc = findIdxNth p l n + acc`. -/
  @[specialize] go : (xs : List α) → (n : Nat) → (s : Nat) → Nat
  | [], _, s => s
  | a :: xs, 0, s => bif p a then s else go xs 0 (s + 1)
  | a :: xs, n + 1, s => bif !(p a) then go xs (n + 1) (s + 1) else go xs n (s + 1)

/--
`idxsOf a l s` is the list of all indexes of `a` in `l`,  added to an
optional parameter `s`. For example:
```
idxsOf b [a, b, a, a] = [1]
idxsOf a [a, b, a, a] 5 = [5, 7, 8]
```
-/
@[expose, inline] def idxsOf [BEq α] (a : α) (xs : List α) (start : Nat := 0) : List Nat :=
  xs.findIdxs (· == a) start

/-- `idxOfNth a xs n` returns the index of the `n`th instance of `a` in `xs`, counting from `0`.

For example:
```
idxOfNth 1 [5, 1, 3, 2, 4, 0, 1, 4] 1 = 6
```
-/
@[expose] def idxOfNth [BEq α] (a : α) (xs : List α) (n : Nat) : Nat :=
  xs.findIdxNth (· == a) n

/-- `countPBefore p xs i hip` counts the number of `x` in `xs` before the `i`th index for
which `p x = true`.

For example:
```
countPBefore (· < 3) [5, 1, 3, 2, 4, 0, 1, 4] 5 = 2
```
-/
@[expose] def countPBefore (p : α → Bool) (xs : List α) (i : Nat) : Nat := go xs i 0 where
  /-- Auxiliary for `countPBefore`: `countPBefore.go p l i acc = countPBefore p l i + acc`. -/
  @[specialize] go : (xs : List α) → (i : Nat) → (s : Nat) → Nat
  | _ :: _, 0, s => s
  | a :: xs, i + 1, s => bif p a then go xs i (s + 1) else go xs i s
  | [], _, s => s

/-- `countBefore a xs n` counts the number of `x` in `xs` before the
`i`th index for which `x == a` is true.

For example:
```
countBefore 1 [5, 1, 3, 2, 4, 0, 1, 4] 6 = 1
```
-/
@[expose] def countBefore [BEq α] (a : α) : List α → Nat → Nat :=
  countPBefore (· == a)

/--
`lookmap` is a combination of `lookup` and `filterMap`.
`lookmap f l` will apply `f : α → Option α` to each element of the list,
replacing `a → b` at the first value `a` in the list such that `f a = some b`.
-/
@[expose, inline] def lookmap (f : α → Option α) (l : List α) : List α := go l #[] where
  /-- Auxiliary for `lookmap`: `lookmap.go f l acc = acc.toList ++ lookmap f l`. -/
  @[specialize] go : List α → Array α → List α
  | [], acc => acc.toList
  | a :: l, acc => match f a with
    | some b => acc.toListAppend (b :: l)
    | none => go l (acc.push a)

/--
`inits l` is the list of initial segments of `l`.
```
inits [1, 2, 3] = [[], [1], [1, 2], [1, 2, 3]]
```
-/
@[expose, simp] def inits : List α → List (List α)
  | [] => [[]]
  | a :: l => [] :: map (fun t => a :: t) (inits l)

/-- Tail-recursive version of `inits`. -/
def initsTR (l : List α) : List (List α) :=
  l.foldr (fun a arrs => (arrs.map fun t => a :: t).push []) #[[]] |>.toListRev

@[csimp] theorem inits_eq_initsTR : @inits = @initsTR := by
  funext α l; simp [initsTR]; induction l <;> simp [*, map_reverse]

/--
`tails l` is the list of terminal segments of `l`.
```
tails [1, 2, 3] = [[1, 2, 3], [2, 3], [3], []]
```
-/
@[expose, simp] def tails : List α → List (List α)
  | [] => [[]]
  | a :: l => (a :: l) :: tails l

/-- Tail-recursive version of `tails`. -/
def tailsTR (l : List α) : List (List α) := go l #[] where
  /-- Auxiliary for `tailsTR`: `tailsTR.go l acc = acc.toList ++ tails l`. -/
  go (l : List α) (acc : Array (List α)) : List (List α) :=
    match l with
    | [] => acc.toListAppend [[]]
    | _::xs => go xs (acc.push l)

@[csimp] theorem tails_eq_tailsTR : @tails = @tailsTR := by
  funext α
  have H (l : List α) : ∀ acc, tailsTR.go l acc = acc.toList ++ tails l := by
    induction l <;> simp [*, tailsTR.go]
  simp (config := { unfoldPartialApp := true }) [tailsTR, H]

/--
`sublists' l` is the list of all (non-contiguous) sublists of `l`.
It differs from `sublists` only in the order of appearance of the sublists;
`sublists'` uses the first element of the list as the MSB,
`sublists` uses the first element of the list as the LSB.
```
sublists' [1, 2, 3] = [[], [3], [2], [2, 3], [1], [1, 3], [1, 2], [1, 2, 3]]
```
-/
@[expose] def sublists' (l : List α) : List (List α) :=
  let f a arr := arr.foldl (init := arr) fun r l => r.push (a :: l)
  (l.foldr f #[[]]).toList

/--
`sublists l` is the list of all (non-contiguous) sublists of `l`; cf. `sublists'`
for a different ordering.
```
sublists [1, 2, 3] = [[], [1], [2], [1, 2], [3], [1, 3], [2, 3], [1, 2, 3]]
```
-/
@[expose] def sublists (l : List α) : List (List α) :=
  l.foldr (fun a acc => acc.flatMap fun x => [x, a :: x]) [[]]

/-- A version of `List.sublists` that has faster runtime performance but worse kernel performance -/
def sublistsFast (l : List α) : List (List α) :=
  let f a arr := arr.foldl (init := Array.mkEmpty (arr.size * 2))
    fun r l => (r.push l).push (a :: l)
  (l.foldr f #[[]]).toList

@[csimp] theorem sublists_eq_sublistsFast : @sublists = @sublistsFast :=
    funext <| fun _ => funext fun _ => foldr_hom Array.toList fun _ r =>
  flatMap_eq_foldl.trans <| (foldl_toArray _ _ _).symm.trans <|
  r.foldl_hom Array.toList <| fun r _ => r.toList_append.symm

section Forall₂

variable {r : α → β → Prop} {p : γ → δ → Prop}

/--
`Forall₂ R l₁ l₂` means that `l₁` and `l₂` have the same length,
and whenever `a` is the nth element of `l₁`, and `b` is the nth element of `l₂`,
then `R a b` is satisfied.
-/
inductive Forall₂ (R : α → β → Prop) : List α → List β → Prop
  /-- Two nil lists are `Forall₂`-related -/
  | nil : Forall₂ R [] []
  /-- Two cons lists are related by `Forall₂ R`
  if the heads are related by `R` and the tails are related by `Forall₂ R` -/
  | cons {a b l₁ l₂} : R a b → Forall₂ R l₁ l₂ → Forall₂ R (a :: l₁) (b :: l₂)

attribute [simp] Forall₂.nil

@[simp] theorem forall₂_cons {R : α → β → Prop} {a b l₁ l₂} :
    Forall₂ R (a :: l₁) (b :: l₂) ↔ R a b ∧ Forall₂ R l₁ l₂ :=
  ⟨fun | .cons h tail => ⟨h, tail⟩, fun ⟨head, tail⟩ => .cons head tail⟩

/--
Check for all elements `a`, `b`, where `a` and `b` are the nth element of the first and second
List respectively, that `r a b = true`.
-/
def all₂ (r : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a::as, b::bs =>
    if r a b then
      all₂ r as bs
    else false
  | _, _ => false

@[simp] theorem all₂_eq_true {r : α → β → Bool} :
    ∀ l₁ l₂, all₂ r l₁ l₂ ↔ Forall₂ (r · ·) l₁ l₂
  | [], [] => by simp [all₂]
  | a::as, b::bs => by
    by_cases h : r a b
      <;> simp [all₂, h, all₂_eq_true, forall₂_cons]
  | _::_, [] | [], _::_ => by
    simp [all₂]
    exact nofun

instance {R : α → β → Prop} [∀ a b, Decidable (R a b)] : ∀ l₁ l₂, Decidable (Forall₂ R l₁ l₂) :=
  fun l₁ l₂ => decidable_of_iff (all₂ (R · ·) l₁ l₂) (by simp [all₂_eq_true])

end Forall₂

/--
Transpose of a list of lists, treated as a matrix.
```
transpose [[1, 2], [3, 4], [5, 6]] = [[1, 3, 5], [2, 4, 6]]
```
-/
def transpose (l : List (List α)) : List (List α) := (l.foldr go #[]).toList where
  /-- `pop : List α → StateM (List α) (List α)` transforms the input list `old`
  by taking the head of the current state and pushing it on the head of `old`.
  If the state list is empty, then `old` is left unchanged. -/
  pop (old : List α) : StateM (List α) (List α)
    | [] => (old, [])
    | a :: l => (a :: old, l)

  /-- `go : List α → Array (List α) → Array (List α)` handles the insertion of
  a new list into all the lists in the array:
  `go [a, b, c] #[l₁, l₂, l₃] = #[a::l₁, b::l₂, c::l₃]`.
  If the new list is too short, the later lists are unchanged, and if it is too long
  the array is extended:
  ```
  go [a] #[l₁, l₂, l₃] = #[a::l₁, l₂, l₃]
  go [a, b, c, d] #[l₁, l₂, l₃] = #[a::l₁, b::l₂, c::l₃, [d]]
  ```
  -/
  go (l : List α) (acc : Array (List α)) : Array (List α) :=
    let (acc, l) := acc.mapM pop l
    l.foldl (init := acc) fun arr a => arr.push [a]

/--
List of all sections through a list of lists. A section
of `[L₁, L₂, ..., Lₙ]` is a list whose first element comes from
`L₁`, whose second element comes from `L₂`, and so on.
-/
@[expose, simp] def sections : List (List α) → List (List α)
  | [] => [[]]
  | l :: L => (sections L).flatMap fun s => l.map fun a => a :: s

/-- Optimized version of `sections`. -/
def sectionsTR (L : List (List α)) : List (List α) :=
  bif L.any isEmpty then [] else (L.foldr go #[[]]).toList
where
  /-- `go : List α → Array (List α) → Array (List α)` inserts one list into the accumulated
  list of sections `acc`: `go [a, b] #[l₁, l₂] = [a::l₁, b::l₁, a::l₂, b::l₂]`. -/
  go (l : List α) (acc : Array (List α)) : Array (List α) :=
    acc.foldl (init := #[]) fun acc' l' =>
      l.foldl (init := acc') fun acc' a =>
        acc'.push (a :: l')

theorem sections_eq_nil_of_isEmpty : ∀ {L}, L.any isEmpty → @sections α L = []
  | l :: L, h => by
    simp only [any, Bool.or_eq_true] at h
    match l, h with
    | [], .inl rfl => simp
    | l, .inr h => simp [sections, sections_eq_nil_of_isEmpty h]

@[csimp] theorem sections_eq_sectionsTR : @sections = @sectionsTR := by
  funext α L; simp [sectionsTR]
  cases e : L.any isEmpty <;> simp [sections_eq_nil_of_isEmpty, *]
  clear e; induction L with | nil => rfl | cons l L IH => ?_
  simp [IH, sectionsTR.go]
  rfl

/--
`extractP p l` returns a pair of an element `a` of `l` satisfying the predicate
`p`, and `l`, with `a` removed. If there is no such element `a` it returns `(none, l)`.
-/
@[expose] def extractP (p : α → Bool) (l : List α) : Option α × List α := go l #[] where
  /-- Auxiliary for `extractP`:
  `extractP.go p l xs acc = (some a, acc.toList ++ out)` if `extractP p xs = (some a, out)`,
  and `extractP.go p l xs acc = (none, l)` if `extractP p xs = (none, _)`. -/
  go : List α → Array α → Option α × List α
  | [], _ => (none, l)
  | a :: l, acc => bif p a then (some a, acc.toListAppend l) else go l (acc.push a)

/--
`revzip l` returns a list of pairs of the elements of `l` paired
with the elements of `l` in reverse order.
```
revzip [1, 2, 3, 4, 5] = [(1, 5), (2, 4), (3, 3), (4, 2), (5, 1)]
```
-/
@[expose] def revzip (l : List α) : List (α × α) := zip l l.reverse

/--
`product l₁ l₂` is the list of pairs `(a, b)` where `a ∈ l₁` and `b ∈ l₂`.
```
product [1, 2] [5, 6] = [(1, 5), (1, 6), (2, 5), (2, 6)]
```
-/
@[expose]
def product (l₁ : List α) (l₂ : List β) : List (α × β) := l₁.flatMap fun a => l₂.map (Prod.mk a)

/-- Optimized version of `product`. -/
def productTR (l₁ : List α) (l₂ : List β) : List (α × β) :=
  l₁.foldl (fun acc a => l₂.foldl (fun acc b => acc.push (a, b)) acc) #[] |>.toList

@[csimp] theorem product_eq_productTR : @product = @productTR := by
  funext α β l₁ l₂; simp only [product, productTR]
  rw [Array.foldl_toList_eq_flatMap]; rfl
  simp

/-- `sigma l₁ l₂` is the list of dependent pairs `(a, b)` where `a ∈ l₁` and `b ∈ l₂ a`.
```
sigma [1, 2] (λ_, [(5 : Nat), 6]) = [(1, 5), (1, 6), (2, 5), (2, 6)]
``` -/
@[expose]
protected def sigma {σ : α → Type _} (l₁ : List α) (l₂ : ∀ a, List (σ a)) : List (Σ a, σ a) :=
  l₁.flatMap fun a => (l₂ a).map (Sigma.mk a)

/-- Optimized version of `sigma`. -/
def sigmaTR {σ : α → Type _} (l₁ : List α) (l₂ : ∀ a, List (σ a)) : List (Σ a, σ a) :=
  l₁.foldl (fun acc a => (l₂ a).foldl (fun acc b => acc.push ⟨a, b⟩) acc) #[] |>.toList

@[csimp] theorem sigma_eq_sigmaTR : @List.sigma = @sigmaTR := by
  funext α β l₁ l₂; simp only [List.sigma, sigmaTR]
  rw [Array.foldl_toList_eq_flatMap]; rfl
  simp

/-- `ofFnNthVal f i` returns `some (f i)` if `i < n` and `none` otherwise. -/
def ofFnNthVal {n} (f : Fin n → α) (i : Nat) : Option α :=
  if h : i < n then some (f ⟨i, h⟩) else none

theorem ofFnNthVal_eq_getElem?_ofFn {n} (f : Fin n → α) (i : Nat) :
    ofFnNthVal f i = (ofFn f)[i]? := by
  simp [ofFnNthVal, List.getElem?_ofFn]

/-- `Disjoint l₁ l₂` means that `l₁` and `l₂` have no elements in common. -/
@[expose] def Disjoint (l₁ l₂ : List α) : Prop :=
  ∀ ⦃a⦄, a ∈ l₁ → a ∈ l₂ → False

/--
Returns the longest initial prefix of two lists such that they are pairwise related by `R`.
```
takeWhile₂ (· < ·) [1, 2, 4, 5] [5, 4, 3, 6] = ([1, 2], [5, 4])
```
-/
@[expose] def takeWhile₂ (R : α → β → Bool) : List α → List β → List α × List β
  | a::as, b::bs => if R a b then
      let (as', bs') := takeWhile₂ R as bs
      (a::as', b::bs')
    else ([], [])
  | _, _ => ([], [])

/-- Tail-recursive version of `takeWhile₂`. -/
@[inline] def takeWhile₂TR (R : α → β → Bool) (as : List α) (bs : List β) : List α × List β :=
  go as bs [] []
where
  /-- Auxiliary for `takeWhile₂TR`:
  `takeWhile₂TR.go R as bs acca accb = (acca.reverse ++ as', acca.reverse ++ bs')`
  if `takeWhile₂ R as bs = (as', bs')`. -/
  @[specialize] go : List α → List β → List α → List β → List α × List β
  | a::as, b::bs, acca, accb =>
    bif R a b then go as bs (a::acca) (b::accb) else (acca.reverse, accb.reverse)
  | _, _, acca, accb => (acca.reverse, accb.reverse)

@[csimp] theorem takeWhile₂_eq_takeWhile₂TR : @takeWhile₂ = @takeWhile₂TR := by
  funext α β R as bs; simp [takeWhile₂TR]
  let rec go (as bs acca accb) : takeWhile₂TR.go R as bs acca accb =
      (acca.reverse ++ (as.takeWhile₂ R bs).1, accb.reverse ++ (as.takeWhile₂ R bs).2) := by
    unfold takeWhile₂TR.go takeWhile₂; split <;> simp
    rename_i a as b bs; cases R a b <;> simp [go as bs]
  exact (go as bs [] []).symm

/--
`pwFilter R l` is a maximal sublist of `l` which is `Pairwise R`.
`pwFilter (·≠·)` is the erase duplicates function (cf. `eraseDups`), and `pwFilter (·<·)` finds
a maximal increasing subsequence in `l`. For example,
```
pwFilter (·<·) [0, 1, 5, 2, 6, 3, 4] = [0, 1, 2, 3, 4]
```
-/
@[expose] def pwFilter (R : α → α → Prop) [DecidableRel R] (l : List α) : List α :=
  l.foldr (fun x IH => if ∀ y ∈ IH, R x y then x :: IH else IH) []

/--
`IsChain R l` means that `R` holds between adjacent elements of `l`. Example:
```
IsChain R [a, b, c, d] ↔ R a b ∧ R b c ∧ R c d
```
-/
inductive IsChain (R : α → α → Prop) : List α → Prop where
  /-- A list of length 0 is a chain. -/
  | nil : IsChain R []
  /-- A list of length 1 is a chain. -/
  | singleton (a : α) : IsChain R [a]
  /-- If `a` relates to `b` and `b::l` is a chain, then `a :: b :: l` is also a chain. -/
  | cons_cons (hr : R a b) (h : IsChain R (b :: l)) : IsChain R (a :: b :: l)

attribute [simp, grind ←] IsChain.nil
attribute [simp, grind ←] IsChain.singleton

@[simp, grind =] theorem isChain_cons_cons : IsChain R (a :: b :: l) ↔ R a b ∧ IsChain R (b :: l) :=
  ⟨fun | .cons_cons hr h => ⟨hr, h⟩, fun ⟨hr, h⟩ => .cons_cons hr h⟩

instance {R : α → α → Prop} [h : DecidableRel R] : (l : List α) → Decidable (l.IsChain R)
  | [] => isTrue .nil | a :: l => go a l
where
  go (a : α) (l : List α) : Decidable ((a :: l).IsChain R) :=
    match l with
    | [] => isTrue <| .singleton a
    | b :: l => haveI := (go b l); decidable_of_iff' _ isChain_cons_cons

/-- *Deprecated:* Use `reverse ∘ eraseDups ∘ reverse` or just `eraseDups` instead. -/
@[deprecated "use `reverse ∘ eraseDups ∘ reverse` or just `eraseDups`" (since := "2026-01-03")]
abbrev eraseDup [BEq α] : List α → List α := pwFilter (· != ·)

/--
`rotate l n` rotates the elements of `l` to the left by `n`
```
rotate [0, 1, 2, 3, 4, 5] 2 = [2, 3, 4, 5, 0, 1]
```
-/
@[expose, inline] def rotate (l : List α) (n : Nat) : List α :=
  let (l₁, l₂) := List.splitAt (n % l.length) l
  l₂ ++ l₁

/-- `rotate'` is the same as `rotate`, but slower. Used for proofs about `rotate` -/
@[expose, simp] def rotate' : List α → Nat → List α
  | [], _ => []
  | l, 0 => l
  | a :: l, n+1 => rotate' (l ++ [a]) n

theorem length_rotate' (l : List α) (n : Nat) : (l.rotate' n).length = l.length := by
  induction n generalizing l with
  | zero => cases l <;> simp
  | succ n ih =>
    cases l with
    | nil => simp
    | cons a l =>
      rw [rotate', ih]
      simp

theorem mem_rotate' {a : α} {l : List α} {n : Nat} : a ∈ l.rotate' n ↔ a ∈ l := by
  induction n generalizing l with
  | zero => cases l <;> simp
  | succ n ih =>
    cases l with
    | nil => simp
    | cons b l =>
      rw [rotate', ih]
      simp only [mem_append, mem_cons, not_mem_nil, or_false]
      exact or_comm

theorem rotate'_add (l : List α) (m n : Nat) : l.rotate' (m + n) = (l.rotate' m).rotate' n := by
  induction m generalizing l with
  | zero =>
    cases l <;> simp
  | succ m ih =>
    cases l with
    | nil => simp
    | cons a l =>
      rw [Nat.add_right_comm, rotate', rotate', ih]

private theorem rotate'_eq_drop_append_take_of_le (n : Nat) (l : List α) (h : n ≤ l.length) :
    l.rotate' n = l.drop n ++ l.take n := by
  induction n generalizing l with
  | zero => cases l <;> simp
  | succ n ih =>
    cases l with
    | nil => simp at h
    | cons a l =>
      have h' : n ≤ l.length := by simp at h; omega
      have h'' : n ≤ (l ++ [a]).length := by simp; omega
      rw [rotate', ih (l ++ [a]) h'']
      simp only [drop_succ_cons, take_succ_cons, drop_append_of_le_length h',
        take_append_of_le_length h', List.append_assoc, singleton_append]

theorem rotate_eq_drop_append_take (l : List α) (n : Nat) :
    l.rotate n = l.drop (n % l.length) ++ l.take (n % l.length) := by
  simp [rotate, splitAt_eq]

theorem rotate'_length_mul (l : List α) (k : Nat) : l.rotate' (l.length * k) = l := by
  induction k with
  | zero =>
    cases l <;> simp
  | succ k ih =>
    have h0 : l.rotate' l.length = l := by
      rw [rotate'_eq_drop_append_take_of_le l.length l (Nat.le_refl _),
        drop_length, take_length, nil_append]
    rw [Nat.mul_succ, Nat.add_comm, rotate'_add, h0, ih]

theorem rotate'_mod (l : List α) (n : Nat) : l.rotate' (n % l.length) = l.rotate' n := by
  have h := (rotate'_length_mul (l.rotate' (n % l.length)) (n / l.length)).symm
  rw [length_rotate'] at h
  calc l.rotate' (n % l.length)
      = (l.rotate' (n % l.length)).rotate' (l.length * (n / l.length)) := h
    _ = l.rotate' (n % l.length + l.length * (n / l.length)) := (rotate'_add _ _ _).symm
    _ = l.rotate' n := by rw [Nat.add_comm, Nat.div_add_mod]

theorem rotate_eq_rotate' (l : List α) (n : Nat) : l.rotate n = l.rotate' n := by
  cases l with
  | nil => rw [rotate_eq_drop_append_take]; simp
  | cons a l =>
    have hle : n % (a :: l).length ≤ (a :: l).length :=
      Nat.le_of_lt (Nat.mod_lt n (Nat.succ_pos _))
    rw [rotate_eq_drop_append_take, ← rotate'_eq_drop_append_take_of_le _ _ hle, rotate'_mod]

theorem rotate'_eq_drop_append_take (n : Nat) (l : List α) :
    l.rotate' n = l.drop (n % l.length) ++ l.take (n % l.length) := by
  rw [← rotate_eq_rotate', rotate_eq_drop_append_take]

@[simp] theorem length_rotate (l : List α) (n : Nat) : (l.rotate n).length = l.length := by
  rw [rotate_eq_rotate', length_rotate']

@[simp] theorem mem_rotate {a : α} {l : List α} {n : Nat} : a ∈ l.rotate n ↔ a ∈ l := by
  rw [rotate_eq_rotate', mem_rotate']

@[simp] theorem rotate_zero (l : List α) : l.rotate 0 = l := by
  rw [rotate_eq_rotate']
  cases l <;> simp

@[simp] theorem rotate_nil (n : Nat) : ([] : List α).rotate n = [] := by
  rw [rotate_eq_rotate']
  simp

theorem rotate_mod (l : List α) (n : Nat) : l.rotate (n % l.length) = l.rotate n := by
  rw [rotate_eq_rotate', rotate_eq_rotate', rotate'_mod]

@[simp] theorem rotate_length_mul (l : List α) (k : Nat) : l.rotate (l.length * k) = l := by
  rw [rotate_eq_rotate', rotate'_length_mul]

theorem rotate_rotate (l : List α) (m n : Nat) : (l.rotate m).rotate n = l.rotate (m + n) := by
  rw [rotate_eq_rotate', rotate_eq_rotate', rotate_eq_rotate', rotate'_add]

theorem rotate_add (l : List α) (m n : Nat) : l.rotate (m + n) = (l.rotate m).rotate n :=
  (rotate_rotate l m n).symm

theorem rotate_append_length_eq (l l' : List α) : (l ++ l').rotate l.length = l' ++ l := by
  rw [rotate_eq_drop_append_take]
  by_cases hl' : 0 < l'.length
  · rw [length_append, Nat.mod_eq_of_lt (by omega),
      drop_append_of_le_length (Nat.le_refl _), take_append_of_le_length (Nat.le_refl _),
      drop_length, take_length, nil_append]
  · have hl'0 : l' = [] := eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos hl')
    subst hl'0
    simp [Nat.mod_self]

@[simp] theorem getElem_rotate (l : List α) (n i : Nat) (h : i < (l.rotate n).length) :
    (l.rotate n)[i] = l[(i + n) % l.length]'(by
      rw [length_rotate] at h
      exact Nat.mod_lt (i + n) (Nat.zero_lt_of_lt h)) := by
  have hi : i < l.length := by simpa [length_rotate] using h
  cases l with
  | nil => simp at hi
  | cons a l =>
    have hnk : n % (a :: l).length < (a :: l).length := Nat.mod_lt n (Nat.succ_pos _)
    simp only [rotate_eq_drop_append_take, getElem_append]
    have hlen : ((a :: l).drop (n % (a :: l).length)).length =
        (a :: l).length - n % (a :: l).length := length_drop
    split
    · next hlt =>
      rw [getElem_drop]
      congr 1
      have hlt2 : n % (a :: l).length + i < (a :: l).length := by
        rw [hlen] at hlt; omega
      have hmod : (i + n) % (a :: l).length = n % (a :: l).length + i := by
        rw [Nat.add_comm i n, ← Nat.mod_add_mod, Nat.mod_eq_of_lt hlt2]
      exact hmod.symm
    · next hge =>
      rw [getElem_take]
      congr 1
      have hge2 : (a :: l).length - n % (a :: l).length ≤ i := by
        rw [hlen] at hge; omega
      have hlt2 : i - ((a :: l).length - n % (a :: l).length) < (a :: l).length := by omega
      have hmod : (i + n) % (a :: l).length = i - ((a :: l).length - n % (a :: l).length) := by
        rw [Nat.add_comm i n, ← Nat.mod_add_mod]
        have h1 : n % (a :: l).length + i =
            (a :: l).length + (i - ((a :: l).length - n % (a :: l).length)) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]
      rw [hlen]
      exact hmod.symm

@[simp] theorem getElem?_rotate (l : List α) (n i : Nat) :
    (l.rotate n)[i]? = if i < l.length then l[(i + n) % l.length]? else none := by
  by_cases h : i < l.length
  · rw [getElem?_eq_getElem (by simpa [length_rotate] using h), getElem_rotate,
      getElem?_eq_getElem (Nat.mod_lt (i + n) (Nat.zero_lt_of_lt h))]
    simp [h]
  · rw [getElem?_eq_none (by simpa [length_rotate] using Nat.le_of_not_lt h)]
    simp [h]

@[simp] theorem rotate_replicate (n k : Nat) (a : α) :
    (replicate n a).rotate k = replicate n a := by
  apply ext_getElem
  · simp
  · intro i h₁ h₂
    simp [length_replicate]

theorem rotate_perm (l : List α) (n : Nat) : (l.rotate n).Perm l := by
  rw [rotate_eq_drop_append_take]
  exact perm_append_comm.trans (by rw [take_append_drop])

@[simp] theorem nodup_rotate {l : List α} {n : Nat} : (l.rotate n).Nodup ↔ l.Nodup :=
  (rotate_perm l n).nodup_iff

theorem Nodup.rotate_eq_iff {l : List α} (h : l.Nodup) (hl : 0 < l.length) {m n : Nat} :
    l.rotate m = l.rotate n ↔ m % l.length = n % l.length := by
  constructor
  · intro heq
    rw [← rotate_mod l m, ← rotate_mod l n] at heq
    have hm : m % l.length < l.length := Nat.mod_lt m hl
    have hn : n % l.length < l.length := Nat.mod_lt n hl
    let m' := m % l.length
    let n' := n % l.length
    let i := (l.length - m') % l.length
    have hi : i < l.length := Nat.mod_lt _ hl
    have hget := congrArg (fun xs => xs[i]?) heq
    simp only [getElem?_rotate, hi, ↓reduceIte] at hget
    have hlt1 : (i + m') % l.length < l.length := Nat.mod_lt _ hl
    have hlt2 : (i + n') % l.length < l.length := Nat.mod_lt _ hl
    rw [getElem?_eq_getElem hlt1, getElem?_eq_getElem hlt2] at hget
    have hget' : l[(i + m') % l.length] = l[(i + n') % l.length] := Option.some.inj hget
    have hinj : (i + m') % l.length = (i + n') % l.length := by
      have hpw := pairwise_iff_getElem.mp h
      rcases Nat.lt_trichotomy
          ((i + m') % l.length) ((i + n') % l.length) with hlt' | heq' | hgt'
      · exact absurd hget' (hpw _ _ hlt1 hlt2 hlt')
      · exact heq'
      · exact absurd hget'.symm (hpw _ _ hlt2 hlt1 hgt')
    have h1 : (i + m') % l.length = 0 := by
      dsimp only [i]
      by_cases hm0 : m' = 0
      · rw [hm0, Nat.sub_zero, Nat.mod_self, Nat.zero_add, Nat.zero_mod]
      · have hlt : l.length - m' < l.length := by omega
        rw [Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel (Nat.le_of_lt hm), Nat.mod_self]
    rw [h1] at hinj
    have h2 : n' = m' := by
      dsimp only [i] at hinj
      by_cases hm0 : m' = 0
      · rw [hm0, Nat.sub_zero, Nat.mod_self, Nat.zero_add, Nat.mod_mod] at hinj
        rw [hm0]
        exact hinj.symm
      · have hlt : l.length - m' < l.length := by omega
        rw [Nat.mod_eq_of_lt hlt] at hinj
        by_cases hle : m' ≤ n'
        · have heq' : l.length - m' + n' = l.length + (n' - m') := by omega
          rw [heq', Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hinj
          omega
        · have hsum_lt : n' + (l.length - m') < l.length := by omega
          have heq' : l.length - m' + n' = n' + (l.length - m') := by omega
          rw [heq', Nat.add_mod, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hlt,
            Nat.mod_eq_of_lt hsum_lt] at hinj
          omega
    exact h2.symm
  · intro hmod
    rw [← rotate_mod l m, ← rotate_mod l n, hmod]

theorem Nodup.rotate_eq_self_iff {l : List α} (h : l.Nodup) (hl : 0 < l.length) {n : Nat} :
    l.rotate n = l ↔ n % l.length = 0 := by
  have h1 : l.rotate n = l.rotate 0 ↔ n % l.length = 0 % l.length := h.rotate_eq_iff hl
  rw [rotate_zero, Nat.zero_mod] at h1
  exact h1

/--
`mapDiagM f l` calls `f` on all elements in the upper triangular part of `l × l`.
That is, for each `e ∈ l`, it will run `f e e` and then `f e e'`
for each `e'` that appears after `e` in `l`.
```
mapDiagM f [1, 2, 3] =
  return [← f 1 1, ← f 1 2, ← f 1 3, ← f 2 2, ← f 2 3, ← f 3 3]
```
-/
def mapDiagM [Monad m] (f : α → α → m β) (l : List α) : m (List β) := go l #[] where
  /-- Auxiliary for `mapDiagM`: `mapDiagM.go as f acc = (acc.toList ++ ·) <$> mapDiagM f as` -/
  go : List α → Array β → m (List β)
  | [], acc => pure acc.toList
  | x::xs, acc => do
    let b ← f x x
    let acc ← xs.foldlM (·.push <$> f x ·) (acc.push b)
    go xs acc

private theorem mapDiagM_go [Monad m] [LawfulMonad m] (f : α → α → m β) (l : List α)
    (acc : Array β) : mapDiagM.go f l acc = (acc.toList ++ ·) <$> mapDiagM f l := by
  unfold mapDiagM
  induction l generalizing acc with
  | nil => simp [mapDiagM.go]
  | cons x xs ih =>
    simp only [mapDiagM.go, foldlM_push_eq_append, LawfulMonad.bind_assoc,
      LawfulMonad.pure_bind, _root_.map_bind]
    congr; funext b; congr; funext bs
    rw [ih, ih (_ ++ _)]
    simp

@[simp] theorem mapDiagM_nil [Monad m] (f : α → α → m β) : mapDiagM f [] = pure [] := by
  simp [mapDiagM, mapDiagM.go]

@[simp] theorem mapDiagM_cons [Monad m] [LawfulMonad m] (f : α → α → m β) (x : α) (xs : List α) :
    mapDiagM f (x :: xs) =
      (do return (← f x x) :: (← xs.mapM (f x)) ++ (← mapDiagM f xs)) := by
  rw [mapDiagM, mapDiagM.go]
  simp [foldlM_push_eq_append, mapDiagM_go]

/--
`forDiagM f l` calls `f` on all elements in the upper triangular part of `l × l`.
That is, for each `e ∈ l`, it will run `f e e` and then `f e e'`
for each `e'` that appears after `e` in `l`.
```
forDiagM f [1, 2, 3] = do f 1 1; f 1 2; f 1 3; f 2 2; f 2 3; f 3 3
```
-/
@[expose, simp] def forDiagM [Monad m] (f : α → α → m PUnit) : List α → m PUnit
  | [] => pure ⟨⟩
  | x :: xs => do f x x; xs.forM (f x); xs.forDiagM f

theorem forDiagM_eq_mapDiagM [Monad m] [LawfulMonad m] (f : α → α → m PUnit) (l : List α) :
    forDiagM f l = (fun _ => ⟨⟩) <$> mapDiagM f l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have h (l : List α) : l.forM (f x) = (fun _ => ⟨⟩) <$> l.mapM (f x) := by
      induction l <;> simp_all
    simp [ih, h]

/-- `getRest l l₁` returns `some l₂` if `l = l₁ ++ l₂`.
  If `l₁` is not a prefix of `l`, returns `none` -/
def getRest [DecidableEq α] : List α → List α → Option (List α)
  | l, [] => some l
  | [], _ => none
  | x :: l, y :: l₁ => if x = y then getRest l l₁ else none

theorem getRest_eq_some_iff [DecidableEq α] {l l₁ l₂ : List α} :
    getRest l l₁ = some l₂ ↔ l = l₁ ++ l₂ := by
  fun_induction getRest l l₁ <;> simp_all [eq_comm]

/-- `List.dropSlice n m xs` removes a slice of length `m` at index `n` in list `xs`. -/
@[expose, simp] def dropSlice : Nat → Nat → List α → List α
  | _, _, [] => []
  | 0, m, xs => xs.drop m
  | n+1, m, x :: xs => x :: dropSlice n m xs

/-- Optimized version of `dropSlice`. -/
@[inline] def dropSliceTR (n m : Nat) (l : List α) : List α :=
  match m with
  | 0 => l
  | m+1 => go m l n #[]
where
  /-- Auxiliary for `dropSliceTR`: `dropSliceTR.go l m xs n acc = acc.toList ++ dropSlice n m xs`
  unless `n ≥ length xs`, in which case it is `l`. -/
  go (m : Nat) : List α → Nat → Array α → List α
  | [],    _,   _   => l
  | _::xs, 0,   acc => acc.toListAppend (xs.drop m)
  | x::xs, n+1, acc => go m xs n (acc.push x)

theorem dropSlice_zero₂ : ∀ n l, @dropSlice α n 0 l = l
  | 0, [] | 0, _::_ | _+1, [] => rfl
  | n+1, x::xs => by simp [dropSlice, dropSlice_zero₂]

@[csimp] theorem dropSlice_eq_dropSliceTR : @dropSlice = @dropSliceTR := by
  funext α n m l; simp [dropSliceTR]
  split; { rw [dropSlice_zero₂] }
  rename_i m
  let rec go (acc) : ∀ xs n, l = acc.toList ++ xs →
    dropSliceTR.go l m xs n acc = acc.toList ++ xs.dropSlice n (m+1)
  | [],    n
  | _::xs, 0 => fun h => by simp [dropSliceTR.go, dropSlice, h]
  | x::xs, n+1 => by simp [dropSliceTR.go, dropSlice]; intro h; rw [go _ xs]; {simp}; simp [h]
  exact (go #[] _ _ rfl).symm

/--
Left-biased version of `List.zipWith`. `zipWithLeft' f as bs` applies `f` to each
pair of elements `aᵢ ∈ as` and `bᵢ ∈ bs`. If `bs` is shorter than `as`, `f` is
applied to `none` for the remaining `aᵢ`. Returns the results of the `f`
applications and the remaining `bs`.
```
zipWithLeft' prod.mk [1, 2] ['a'] = ([(1, some 'a'), (2, none)], [])
zipWithLeft' prod.mk [1] ['a', 'b'] = ([(1, some 'a')], ['b'])
```
-/
@[expose, simp] def zipWithLeft' (f : α → Option β → γ) : List α → List β → List γ × List β
  | [], bs => ([], bs)
  | a :: as, [] => ((a :: as).map fun a => f a none, [])
  | a :: as, b :: bs => let r := zipWithLeft' f as bs; (f a (some b) :: r.1, r.2)

/-- Tail-recursive version of `zipWithLeft'`. -/
@[inline] def zipWithLeft'TR (f : α → Option β → γ)
    (as : List α) (bs : List β) : List γ × List β := go as bs #[] where
  /-- Auxiliary for `zipWithLeft'TR`: `zipWithLeft'TR.go l acc = acc.toList ++ zipWithLeft' l`. -/
  go : List α → List β → Array γ → List γ × List β
  | [], bs, acc => (acc.toList, bs)
  | as, [], acc => (as.foldl (fun acc a => acc.push (f a none)) acc |>.toList, [])
  | a :: as, b :: bs, acc => go as bs (acc.push (f a (some b)))

@[csimp] theorem zipWithLeft'_eq_zipWithLeft'TR : @zipWithLeft' = @zipWithLeft'TR := by
  funext α β γ f as bs; simp [zipWithLeft'TR]
  let rec go (acc) : ∀ as bs, zipWithLeft'TR.go f as bs acc =
      let (l, r) := as.zipWithLeft' f bs; (acc.toList ++ l, r)
  | [], bs => by simp [zipWithLeft'TR.go]
  | _::_, [] => by simp [zipWithLeft'TR.go]
  | a::as, b::bs => by simp [zipWithLeft'TR.go, go _ as bs]
  simp [go]

/--
Right-biased version of `List.zipWith`. `zipWithRight' f as bs` applies `f` to each
pair of elements `aᵢ ∈ as` and `bᵢ ∈ bs`. If `as` is shorter than `bs`, `f` is
applied to `none` for the remaining `bᵢ`. Returns the results of the `f`
applications and the remaining `as`.
```
zipWithRight' prod.mk [1] ['a', 'b'] = ([(some 1, 'a'), (none, 'b')], [])
zipWithRight' prod.mk [1, 2] ['a'] = ([(some 1, 'a')], [2])
```
-/
@[expose, inline]
def zipWithRight' (f : Option α → β → γ) (as : List α) (bs : List β) : List γ × List α :=
  zipWithLeft' (flip f) bs as

/--
Left-biased version of `List.zip`. `zipLeft' as bs` returns the list of
pairs `(aᵢ, bᵢ)` for `aᵢ ∈ as` and `bᵢ ∈ bs`. If `bs` is shorter than `as`, the
remaining `aᵢ` are paired with `none`. Also returns the remaining `bs`.
```
zipLeft' [1, 2] ['a'] = ([(1, some 'a'), (2, none)], [])
zipLeft' [1] ['a', 'b'] = ([(1, some 'a')], ['b'])
zipLeft' = zipWithLeft' prod.mk
```
-/
@[expose, inline]
def zipLeft' : List α → List β → List (α × Option β) × List β := zipWithLeft' Prod.mk

/--
Right-biased version of `List.zip`. `zipRight' as bs` returns the list of
pairs `(aᵢ, bᵢ)` for `aᵢ ∈ as` and `bᵢ ∈ bs`. If `as` is shorter than `bs`, the
remaining `bᵢ` are paired with `none`. Also returns the remaining `as`.
```
zipRight' [1] ['a', 'b'] = ([(some 1, 'a'), (none, 'b')], [])
zipRight' [1, 2] ['a'] = ([(some 1, 'a')], [2])
zipRight' = zipWithRight' prod.mk
```
-/
@[expose, inline]
def zipRight' : List α → List β → List (Option α × β) × List α := zipWithRight' Prod.mk

/--
Left-biased version of `List.zipWith`. `zipWithLeft f as bs` applies `f` to each pair
`aᵢ ∈ as` and `bᵢ ‌∈ bs`. If `bs` is shorter than `as`, `f` is applied to `none`
for the remaining `aᵢ`.
```
zipWithLeft prod.mk [1, 2] ['a'] = [(1, some 'a'), (2, none)]
zipWithLeft prod.mk [1] ['a', 'b'] = [(1, some 'a')]
zipWithLeft f as bs = (zipWithLeft' f as bs).fst
```
-/
@[expose, simp] def zipWithLeft (f : α → Option β → γ) : List α → List β → List γ
  | [], _ => []
  | a :: as, [] => (a :: as).map fun a => f a none
  | a :: as, b :: bs => f a (some b) :: zipWithLeft f as bs

/-- Tail-recursive version of `zipWithLeft`. -/
@[inline] def zipWithLeftTR (f : α → Option β → γ)
    (as : List α) (bs : List β) : List γ := go as bs #[] where
  /-- Auxiliary for `zipWithLeftTR`: `zipWithLeftTR.go l acc = acc.toList ++ zipWithLeft l`. -/
  go : List α → List β → Array γ → List γ
  | [], _, acc => acc.toList
  | as, [], acc => as.foldl (fun acc a => acc.push (f a none)) acc |>.toList
  | a :: as, b :: bs, acc => go as bs (acc.push (f a (some b)))

@[csimp] theorem zipWithLeft_eq_zipWithLeftTR : @zipWithLeft = @zipWithLeftTR := by
  funext α β γ f as bs; simp [zipWithLeftTR]
  let rec go (acc) : ∀ as bs, zipWithLeftTR.go f as bs acc = acc.toList ++ as.zipWithLeft f bs
  | [], bs => by simp [zipWithLeftTR.go]
  | _::_, [] => by simp [zipWithLeftTR.go]
  | a::as, b::bs => by simp [zipWithLeftTR.go, go _ as bs]
  simp [go]

/--
Right-biased version of `List.zipWith`. `zipWithRight f as bs` applies `f` to each
pair `aᵢ ∈ as` and `bᵢ ‌∈ bs`. If `as` is shorter than `bs`, `f` is applied to
`none` for the remaining `bᵢ`.
```
zipWithRight prod.mk [1, 2] ['a'] = [(some 1, 'a')]
zipWithRight prod.mk [1] ['a', 'b'] = [(some 1, 'a'), (none, 'b')]
zipWithRight f as bs = (zipWithRight' f as bs).fst
```
-/
@[expose, inline] def zipWithRight (f : Option α → β → γ) (as : List α) (bs : List β) : List γ :=
  zipWithLeft (flip f) bs as

/--
Left-biased version of `List.zip`. `zipLeft as bs` returns the list of pairs
`(aᵢ, bᵢ)` for `aᵢ ∈ as` and `bᵢ ∈ bs`. If `bs` is shorter than `as`, the
remaining `aᵢ` are paired with `none`.
```
zipLeft [1, 2] ['a'] = [(1, some 'a'), (2, none)]
zipLeft [1] ['a', 'b'] = [(1, some 'a')]
zipLeft = zipWithLeft prod.mk
```
-/
@[expose, inline] def zipLeft : List α → List β → List (α × Option β) := zipWithLeft Prod.mk

/--
Right-biased version of `List.zip`. `zipRight as bs` returns the list of pairs
`(aᵢ, bᵢ)` for `aᵢ ∈ as` and `bᵢ ∈ bs`. If `as` is shorter than `bs`, the
remaining `bᵢ` are paired with `none`.
```
zipRight [1, 2] ['a'] = [(some 1, 'a')]
zipRight [1] ['a', 'b'] = [(some 1, 'a'), (none, 'b')]
zipRight = zipWithRight prod.mk
```
-/
@[expose, inline] def zipRight : List α → List β → List (Option α × β) := zipWithRight Prod.mk

/--
If all elements of `xs` are `some xᵢ`, `allSome xs` returns the `xᵢ`. Otherwise
it returns `none`.
```
allSome [some 1, some 2] = some [1, 2]
allSome [some 1, none  ] = none
```
-/
@[expose, inline] def allSome (l : List (Option α)) : Option (List α) := l.mapM id

/--
`takeList as ns` extracts successive sublists from `as`. For `ns = n₁ ... nₘ`,
it first takes the `n₁` initial elements from `as`, then the next `n₂` ones,
etc. It returns the sublists of `as` -- one for each `nᵢ` -- and the remaining
elements of `as`. If `as` does not have at least as many elements as the sum of
the `nᵢ`, the corresponding sublists will have less than `nᵢ` elements.
```
takeList ['a', 'b', 'c', 'd', 'e'] [2, 1, 1] = ([['a', 'b'], ['c'], ['d']], ['e'])
takeList ['a', 'b'] [3, 1] = ([['a', 'b'], []], [])
```
-/
def takeList {α} : List α → List Nat → List (List α) × List α
  | xs, [] => ([], xs)
  | xs, n :: ns =>
    let (xs₁, xs₂) := xs.splitAt n
    let (xss, rest) := takeList xs₂ ns
    (xs₁ :: xss, rest)

/-- Tail-recursive version of `takeList`. -/
@[inline] def takeListTR
    (xs : List α) (ns : List Nat) : List (List α) × List α := go ns xs #[] where
  /-- Auxiliary for `takeListTR`: `takeListTR.go as as' acc = acc.toList ++ takeList as as'`. -/
  go : List Nat → List α → Array (List α) → List (List α) × List α
  | [], xs, acc => (acc.toList, xs)
  | n :: ns, xs, acc =>
    let (xs₁, xs₂) := xs.splitAt n
    go ns xs₂ (acc.push xs₁)

@[csimp] theorem takeList_eq_takeListTR : @takeList = @takeListTR := by
  funext α xs ns; simp [takeListTR]
  let rec go (acc) : ∀ ns xs, @takeListTR.go α ns xs acc =
      let (l, r) := xs.takeList ns; (acc.toList ++ l, r)
  | [], xs => by simp [takeListTR.go, takeList]
  | n::ns, xs => by simp [takeListTR.go, takeList, go _ ns]
  simp [go]

/-- Auxliary definition used to define `toChunks`.
  `toChunksAux n xs i` returns `(xs.take i, (xs.drop i).toChunks (n+1))`,
  that is, the first `i` elements of `xs`, and the remaining elements chunked into
  sublists of length `n+1`. -/
def toChunksAux {α} (n : Nat) : List α → Nat → List α × List (List α)
  | [], _ => ([], [])
  | x :: xs, 0 =>
    let (l, L) := toChunksAux n xs n
    ([], (x :: l) :: L)
  | x :: xs, i+1 =>
    let (l, L) := toChunksAux n xs i
    (x :: l, L)

/--
`xs.toChunks n` splits the list into sublists of size at most `n`,
such that `(xs.toChunks n).join = xs`.
```
[1, 2, 3, 4, 5, 6, 7, 8].toChunks 10 = [[1, 2, 3, 4, 5, 6, 7, 8]]
[1, 2, 3, 4, 5, 6, 7, 8].toChunks 3 = [[1, 2, 3], [4, 5, 6], [7, 8]]
[1, 2, 3, 4, 5, 6, 7, 8].toChunks 2 = [[1, 2], [3, 4], [5, 6], [7, 8]]
[1, 2, 3, 4, 5, 6, 7, 8].toChunks 0 = [[1, 2, 3, 4, 5, 6, 7, 8]]
```
-/
def toChunks {α} : Nat → List α → List (List α)
  | _, [] => []
  | 0, xs => [xs]
  | n, x :: xs =>
    let rec
    /-- Auxliary definition used to define `toChunks`.
    `toChunks.go xs acc₁ acc₂` pushes elements into `acc₁` until it reaches size `n`,
    then it pushes the resulting list to `acc₂` and continues until `xs` is exhausted. -/
    go : List α → Array α → Array (List α) → List (List α)
    | [], acc₁, acc₂ => acc₂.push acc₁.toList |>.toList
    | x :: xs, acc₁, acc₂ =>
      if acc₁.size == n then
        go xs ((Array.mkEmpty n).push x) (acc₂.push acc₁.toList)
      else
        go xs (acc₁.push x) acc₂
    go xs #[x] #[]

/-!
We add some n-ary versions of `List.zipWith` for functions with more than two arguments.
These can also be written in terms of `List.zip` or `List.zipWith`.
For example, `zipWith₃ f xs ys zs` could also be written as
`zipWith id (zipWith f xs ys) zs`
or as
`(zip xs <| zip ys zs).map fun ⟨x, y, z⟩ => f x y z`.
-/

-- TODO(Mario): tail recursive
/-- Ternary version of `List.zipWith`. -/
def zipWith₃ (f : α → β → γ → δ) : List α → List β → List γ → List δ
  | x :: xs, y :: ys, z :: zs => f x y z :: zipWith₃ f xs ys zs
  | _, _, _ => []

/-- Quaternary version of `List.zipWith`. -/
def zipWith₄ (f : α → β → γ → δ → ε) : List α → List β → List γ → List δ → List ε
  | x :: xs, y :: ys, z :: zs, u :: us => f x y z u :: zipWith₄ f xs ys zs us
  | _, _, _, _ => []

/-- Quinary version of `List.zipWith`. -/
def zipWith₅ (f : α → β → γ → δ → ε → ζ) : List α → List β → List γ → List δ → List ε → List ζ
  | x :: xs, y :: ys, z :: zs, u :: us, v :: vs => f x y z u v :: zipWith₅ f xs ys zs us vs
  | _, _, _, _, _ => []

/-- An auxiliary function for `List.mapWithPrefixSuffix`. -/
-- TODO(Mario): tail recursive
def mapWithPrefixSuffixAux {α β} (f : List α → α → List α → β) : List α → List α → List β
  | _, [] => []
  | prev, h :: t => f prev h t :: mapWithPrefixSuffixAux f (prev.concat h) t

/--
`List.mapWithPrefixSuffix f l` maps `f` across a list `l`.
For each `a ∈ l` with `l = pref ++ [a] ++ suff`, `a` is mapped to `f pref a suff`.
Example: if `f : list Nat → Nat → list Nat → β`,
`List.mapWithPrefixSuffix f [1, 2, 3]` will produce the list
`[f [] 1 [2, 3], f [1] 2 [3], f [1, 2] 3 []]`.
-/
def mapWithPrefixSuffix {α β} (f : List α → α → List α → β) (l : List α) : List β :=
  mapWithPrefixSuffixAux f [] l

/--
`List.mapWithComplement f l` is a variant of `List.mapWithPrefixSuffix`
that maps `f` across a list `l`.
For each `a ∈ l` with `l = pref ++ [a] ++ suff`, `a` is mapped to `f a (pref ++ suff)`,
i.e., the list input to `f` is `l` with `a` removed.
Example: if `f : Nat → list Nat → β`, `List.mapWithComplement f [1, 2, 3]` will produce the list
`[f 1 [2, 3], f 2 [1, 3], f 3 [1, 2]]`.
-/
def mapWithComplement {α β} (f : α → List α → β) : List α → List β :=
  mapWithPrefixSuffix fun pref a suff => f a (pref ++ suff)

/--
Map each element of a `List` to an action, evaluate these actions in order,
and collect the results.
-/
@[expose] protected def traverse [Applicative F] (f : α → F β) : List α → F (List β)
  | [] => pure []
  | x :: xs => List.cons <$> f x <*> List.traverse f xs

/--
`Subperm l₁ l₂`, denoted `l₁ <+~ l₂`, means that `l₁` is a sublist of
a permutation of `l₂`. This is an analogue of `l₁ ⊆ l₂` which respects
multiplicities of elements, and is used for the `≤` relation on multisets.
-/
@[expose] def Subperm (l₁ l₂ : List α) : Prop := ∃ l, l ~ l₁ ∧ l <+ l₂

@[inherit_doc] scoped infixl:50 " <+~ " => Subperm

/--
`O(|l₁| * (|l₁| + |l₂|))`. Computes whether `l₁` is a sublist of a permutation of `l₂`.
See `isSubperm_iff` for a characterization in terms of `List.Subperm`.
-/
@[expose] def isSubperm [BEq α] (l₁ l₂ : List α) : Bool := ∀ x ∈ l₁, count x l₁ ≤ count x l₂

/--
`O(|l|)`. Inserts `a` in `l` right before the first element such that `p` is true, or at the end of
the list if `p` always false on `l`.
-/
@[expose] def insertP (p : α → Bool) (a : α) (l : List α) : List α :=
  loop l []
where
  /-- Inner loop for `insertP`. Tail recursive. -/
  loop : List α → List α → List α
  | [], r => reverseAux (a :: r) [] -- Note: `reverseAux` is tail recursive.
  | b :: l, r => bif p b then reverseAux (a :: r) (b :: l) else loop l (b :: r)

/-- `dropPrefix? l p` returns
`some r` if `l = p' ++ r` for some `p'` which is paiwise `==` to `p`,
and `none` otherwise. -/
@[expose] def dropPrefix? [BEq α] : List α → List α → Option (List α)
  | list, [] => some list
  | [], _ :: _ => none
  | a :: as, b :: bs => if a == b then dropPrefix? as bs else none

theorem getRest_eq_dropPrefix? [DecidableEq α] : ∀ l l₁ : List α, getRest l l₁ = dropPrefix? l l₁
  | _, [] => by simp [getRest, dropPrefix?]
  | [], _ :: _ => by simp [getRest, dropPrefix?]
  | _ :: l, _ :: l₁ => by simp [getRest, dropPrefix?, getRest_eq_dropPrefix? l l₁]

/-- `dropSuffix? l s` returns
`some r` if `l = r ++ s'` for some `s'` which is paiwise `==` to `s`,
and `none` otherwise. -/
@[expose] def dropSuffix? [BEq α] (l s : List α) : Option (List α) :=
  let (r, s') := l.splitAt (l.length - s.length)
  if s' == s then some r else none

/-- `dropInfix? l i` returns
`some (p, s)` if `l = p ++ i' ++ s` for some `i'` which is paiwise `==` to `i`,
and `none` otherwise.

Note that this is an inefficient implementation, and if computation time is a concern you should be
using the Knuth-Morris-Pratt algorithm as implemented in `Batteries.Data.List.Matcher`.
-/
@[expose] def dropInfix? [BEq α] (l i : List α) : Option (List α × List α) :=
  go l []
where
  /-- Inner loop for `dropInfix?`. -/
  go : List α → List α → Option (List α × List α)
  | [], acc => if i.isEmpty then some (acc.reverse, []) else none
  | a :: as, acc => match (a :: as).dropPrefix? i with
    | none => go as (a :: acc)
    | some s => (acc.reverse, s)

/--
Computes the partial sums of the elements of a list.

Examples:

`[a, b, c].partialSums = [0, 0 + a, (0 + a) + b, ((0 + a) + b) + c]`
`[1, 2, 3].partialSums = [0, 1, 3, 6]`
-/
@[expose] def partialSums [Add α] [Zero α] (l : List α) : List α :=
  l.scanl (· + ·) 0

/--
Computes the partial products of the elements of a list.

Examples:

`[a, b, c].partialProds = [1, 1 * a, (1 * a) * b, ((1 * a) * b) * c]`
`[2, 3, 5].partialProds = [1, 2, 6, 30]`
-/
@[expose] def partialProds [Mul α] [One α] (l : List α) : List α :=
  l.scanl (· * ·) 1

/-- `swapAt xs i v` sets position `i` of `xs` to `v` and returns the displaced
element, or `v` itself (with `xs` unchanged) if `i` is out of bounds. -/
@[expose] def swapAt (xs : List α) (i : Nat) (v : α) : α × List α := (xs[i]?.getD v, xs.set i v)

/-- Tail-recursive version of `swapAt`. -/
@[inline] def swapAtTR (l : List α) (i : Nat) (v : α) : α × List α := go l i #[] where
  /-- Inner loop for `swapAtTR`. -/
  @[specialize] go : List α → Nat → Array α → α × List α
  | [], _, _ => (v, l)
  | a :: xs, 0, acc => (a, acc.toListAppend (v :: xs))
  | a :: xs, i + 1, acc => go xs i (acc.push a)

@[csimp] theorem swapAt_eq_swapAtTR : @swapAt = @swapAtTR := by
  funext α xs i v
  let rec go : ∀ xs i (acc : Array α), swapAtTR.go (acc.toList ++ xs) v xs i acc =
        (xs[i]?.getD v, acc.toList ++ xs.set i v)
  | [], _, _ | _::_, 0, _ => by simp [swapAtTR.go]
  | a::xs, i+1, acc => by simpa [swapAtTR.go] using go xs i (acc.push a)
  exact (go xs i #[]).symm

/-- `l.swap i j` exchanges the elements at positions `i` and `j` of `l`.
If either index is out of bounds, `l` is returned unchanged. -/
@[expose] def swap : List α → Nat → Nat → List α
  | [], _, _ => [] | a :: xs, 0, 0 => a :: xs
  | a :: xs, 0, i + 1 | a :: xs, i + 1, 0 => xs[i]?.getD a :: xs.set i a
  | a :: xs, i + 1, j + 1 => a :: swap xs i j

/-- Tail-recursive version of `swap`. -/
@[inline] def swapTR (l : List α) (i j : Nat) : List α := go l i j #[] where
  /-- Inner loop for `swapTR`. -/
  @[specialize] go : List α → Nat → Nat → Array α → List α
  | [], _, _, _ | _ :: _, 0, 0, _ => l
  | a :: xs, 0, i + 1, acc | a :: xs, i + 1, 0, acc =>
    acc.toListAppend (List.cons.uncurry (swapAt xs i a))
  | a :: xs, i + 1, j + 1, acc => go xs i j (acc.push a)

@[csimp] theorem swap_eq_swapTR : @swap = @swapTR := by
  funext α l i j
  let rec go : ∀ xs i j (acc : Array α),
      swapTR.go (acc.toList ++ xs) xs i j acc = acc.toList ++ swap xs i j
  | [], _, _, _ | _::_, 0, 0, _ | _::_, 0, _+1, _ | _::_, _+1, 0, _ => by
    simp [swapTR.go, swap, swapAt]
  | x::xs, i+1, j+1, acc => by simpa [swapTR.go, swap] using go xs i j (acc.push x)
  exact (go l i j #[]).symm
