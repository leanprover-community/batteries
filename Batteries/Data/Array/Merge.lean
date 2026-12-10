/-
Copyright (c) 2022 Jannis Limperg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jannis Limperg
-/
module

public import Init.Data.List.Sort.Lemmas

public section

namespace Array

/--
`O(|xs| + |ys|)`. Merge arrays `xs` and `ys`. If the arrays are sorted according to `lt`, then the
result is sorted as well. If two (or more) elements are equal according to `lt`, they are preserved.
-/
def merge (lt : α → α → Bool) (xs ys : Array α) : Array α :=
  go (Array.mkEmpty (xs.size + ys.size)) 0 0
where
  /-- Auxiliary definition for `merge`. -/
  go (acc : Array α) (i j : Nat) : Array α :=
    if hi : i ≥ xs.size then
      acc ++ ys[j:]
    else if hj : j ≥ ys.size then
      acc ++ xs[i:]
    else
      let x := xs[i]
      let y := ys[j]
      if lt x y then go (acc.push x) (i + 1) j else go (acc.push y) i (j + 1)
  termination_by xs.size + ys.size - (i + j)

-- We name `ord` so it can be provided as a named argument.
set_option linter.unusedVariables.funArgs false in
/--
`O(|xs| + |ys|)`. Merge arrays `xs` and `ys`, which must be sorted according to `compare` and must
not contain duplicates. Equal elements are merged using `merge`. If `merge` respects the order
(i.e. for all `x`, `y`, `y'`, `z`, if `x < y < z` and `x < y' < z` then `x < merge y y' < z`)
then the resulting array is again sorted.
-/
def mergeDedupWith [ord : Ord α] (xs ys : Array α) (merge : α → α → α) : Array α :=
  go (Array.mkEmpty (xs.size + ys.size)) 0 0
where
  /-- Auxiliary definition for `mergeDedupWith`. -/
  go (acc : Array α) (i j : Nat) : Array α :=
    if hi : i ≥ xs.size then
      acc ++ ys[j:]
    else if hj : j ≥ ys.size then
      acc ++ xs[i:]
    else
      let x := xs[i]
      let y := ys[j]
      match compare x y with
      | .lt => go (acc.push x) (i + 1) j
      | .gt => go (acc.push y) i (j + 1)
      | .eq => go (acc.push (merge x y)) (i + 1) (j + 1)
  termination_by xs.size + ys.size - (i + j)

/--
`O(|xs| + |ys|)`. Merge arrays `xs` and `ys`, which must be sorted according to `compare` and must
not contain duplicates. If an element appears in both `xs` and `ys`, only one copy is kept.
-/
@[inline] def mergeDedup [ord : Ord α] (xs ys : Array α) : Array α :=
  mergeDedupWith (ord := ord) xs ys fun x _ => x

set_option linter.unusedVariables false in
/--
`O(|xs| * |ys|)`. Merge `xs` and `ys`, which do not need to be sorted. Elements which occur in
both `xs` and `ys` are only added once. If `xs` and `ys` do not contain duplicates, then neither
does the result.
-/
def mergeUnsortedDedup [eq : BEq α] (xs ys : Array α) : Array α :=
  -- Ideally we would check whether `xs` or `ys` have spare capacity, to prevent
  -- copying if possible. But Lean arrays don't expose their capacity.
  if xs.size < ys.size then go ys xs else go xs ys
where
  /-- Auxiliary definition for `mergeUnsortedDedup`. -/
  @[inline] go (xs ys : Array α) :=
    let xsSize := xs.size
    ys.foldl (init := xs) fun xs y =>
      if xs.any (· == y) (stop := xsSize) then xs else xs.push y

-- We name `eq` so it can be provided as a named argument.
set_option linter.unusedVariables.funArgs false in
/--
`O(|xs|)`. Replace each run `[x₁, ⋯, xₙ]` of equal elements in `xs` with
`f ⋯ (f (f x₁ x₂) x₃) ⋯ xₙ`.
-/
def mergeAdjacentDups [eq : BEq α] (f : α → α → α) (xs : Array α) : Array α :=
  if h : 0 < xs.size then go (mkEmpty xs.size) 1 xs[0] xs[0] else xs
where
  /-- Auxiliary definition for `mergeAdjacentDups`. -/
  go (acc : Array α) (i : Nat) (prev hd : α) :=
    if h : i < xs.size then
      let x := xs[i]
      if x == prev then go acc (i + 1) x (f hd x) else go (acc.push hd) (i + 1) x x
    else
      acc.push hd
  termination_by xs.size - i

/--
`O(|xs|)`. Deduplicate a sorted array. The array must be sorted with to an order which agrees with
`==`, i.e. whenever `x == y` then `compare x y == .eq`.
-/
def dedupSorted [eq : BEq α] (xs ys : Array α) : Array α :=
  xs.mergeAdjacentDups (eq := eq) fun x _ => x

/-- `O(|xs| log |xs|)`. Sort and deduplicate an array. -/
def sortDedup [ord : Ord α] (xs : Array α) : Array α :=
  have := ord.toBEq
  dedupSorted <| xs.qsort (compare · · |>.isLT)

/-! ### Specification of `merge` -/

/-- Auxiliary specification of `merge.go`, the inner loop of `merge`: the result is the
accumulator extended by the merge of the remaining suffixes of the inputs. -/
private theorem merge_go_toList (lt : α → α → Bool) (xs ys : Array α) (acc : Array α) (i j : Nat)
    (hi : i ≤ xs.size) (hj : j ≤ ys.size) :
    (merge.go lt xs ys acc i j).toList =
      acc.toList ++ List.merge (xs.toList.drop i) (ys.toList.drop j) lt := by
  have hcopy (xs : Array α) (i : Nat) (h : i ≤ xs.size) :
      (xs.toSubarray i xs.size).copy.toList = xs.toList.drop i := by
    rw [Subarray.copy_eq_toArray, Subarray.toList_toArray, Subarray.toList_eq]
    rw [Array.array_toSubarray, Array.start_toSubarray, Array.stop_toSubarray]
    rw [Nat.min_self, Nat.min_eq_left h]
    rw [Array.toList_extract, ← Array.length_toList, List.extract_eq_drop_take', List.take_length]
  induction acc, i, j using merge.go.induct (lt := lt) (xs := xs) (ys := ys) with
  | case1 acc i j hix =>
    have hidrop : xs.toList.drop i = [] := List.drop_of_length_le (Array.length_toList ▸ hix)
    rw [merge.go.eq_def, dite_eq_left hix, Array.toList_append, hcopy ys j hj, hidrop,
      List.nil_merge]
  | case2 acc i j hix hjy =>
    have hjdrop : ys.toList.drop j = [] := List.drop_of_length_le (Array.length_toList ▸ hjy)
    rw [merge.go.eq_def, dite_eq_right hix, dite_eq_left hjy, Array.toList_append, hcopy xs i hi,
      hjdrop, List.merge_right]
  | case3 acc i j hix hjy x y hlt ih =>
    have hxi : xs.toList.drop i = xs[i] :: xs.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (Array.length_toList ▸ Nat.lt_of_not_ge hix),
        Array.getElem_toList]
    have hyj : ys.toList.drop j = ys[j] :: ys.toList.drop (j + 1) := by
      rw [List.drop_eq_getElem_cons (Array.length_toList ▸ Nat.lt_of_not_ge hjy),
        Array.getElem_toList]
    rw [merge.go.eq_def, dite_eq_right hix, dite_eq_right hjy, ite_eq_left hlt, ih (by omega) hj,
      hxi, hyj, List.cons_merge_cons_pos lt _ _ hlt, Array.toList_push, List.append_assoc,
      List.singleton_append]
  | case4 acc i j hix hjy x y hlt ih =>
    have hxi : xs.toList.drop i = xs[i] :: xs.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (Array.length_toList ▸ Nat.lt_of_not_ge hix),
        Array.getElem_toList]
    have hyj : ys.toList.drop j = ys[j] :: ys.toList.drop (j + 1) := by
      rw [List.drop_eq_getElem_cons (Array.length_toList ▸ Nat.lt_of_not_ge hjy),
        Array.getElem_toList]
    rw [merge.go.eq_def, dite_eq_right hix, dite_eq_right hjy, ite_eq_right hlt, ih hi (by omega),
      hxi, hyj, List.cons_merge_cons_neg lt _ _ hlt, Array.toList_push, List.append_assoc,
      List.singleton_append]

/-- `merge` on arrays is `List.merge` on the underlying lists. -/
theorem toList_merge (lt : α → α → Bool) (xs ys : Array α) :
    (merge lt xs ys).toList = List.merge xs.toList ys.toList lt :=
  merge_go_toList lt xs ys (Array.mkEmpty (xs.size + ys.size)) 0 0 (Nat.zero_le _) (Nat.zero_le _)

/-- `merge` preserves the total number of elements. -/
theorem size_merge (lt : α → α → Bool) (xs ys : Array α) :
    (merge lt xs ys).size = xs.size + ys.size := by
  rw [← Array.length_toList, toList_merge, List.length_merge, Array.length_toList,
    Array.length_toList]

/-- `merge` contains exactly the elements of the inputs. -/
theorem mem_merge {a : α} (lt : α → α → Bool) (xs ys : Array α) :
    a ∈ merge lt xs ys ↔ a ∈ xs ∨ a ∈ ys := by
  simp only [Array.mem_def, toList_merge]
  exact List.mem_merge

/-- `merge` produces a permutation of the concatenation of the inputs. -/
theorem merge_perm_append (lt : α → α → Bool) (xs ys : Array α) :
    List.Perm (merge lt xs ys).toList (xs.toList ++ ys.toList) := by
  rw [toList_merge]
  exact List.merge_perm_append lt

/-- Merging two arrays whose elements are sorted with respect to `lt` produces an array that
is sorted with respect to `lt`, provided `lt` is transitive and total
(i.e. `lt a b || lt b a` for all `a`, `b`). -/
theorem pairwise_merge (lt : α → α → Bool)
    (trans : ∀ a b c : α, lt a b = true → lt b c = true → lt a c = true)
    (total : ∀ a b : α, lt a b || lt b a)
    (xs ys : Array α)
    (h₁ : xs.toList.Pairwise fun a b => lt a b = true)
    (h₂ : ys.toList.Pairwise fun a b => lt a b = true) :
    List.Pairwise (fun a b => lt a b = true) (merge lt xs ys).toList := by
  rw [toList_merge]
  exact List.pairwise_merge trans total _ _ h₁ h₂

end Array
