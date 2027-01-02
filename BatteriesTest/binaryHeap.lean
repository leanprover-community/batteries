import Batteries.Data.BinaryHeap

open Batteries

/-! ### `heapSort` -/

#guard (#[] : Array Nat).heapSort == #[]
#guard #[1].heapSort == #[1]
#guard #[3, 1, 2, 5, 4].heapSort == #[1, 2, 3, 4, 5]
#guard #[2, 2, 1, 3, 1].heapSort == #[1, 1, 2, 2, 3]
#guard #[5, 4, 3, 2, 1].heapSort == #[1, 2, 3, 4, 5]
#guard #["pear", "apple", "fig"].heapSort == #["apple", "fig", "pear"]

/-- A deterministic pseudo-random array of length `n`. -/
def pseudoRandom (n : Nat) : Array Nat := Id.run do
  let mut out := #[]
  let mut x := 12345
  for _ in [0:n] do
    x := (x * 1103515245 + 12345) % 2147483648
    out := out.push (x % 1000)
  return out

#guard (pseudoRandom 500).heapSort == (pseudoRandom 500).qsort (· < ·)

-- `heapSort` with the opposite order sorts in descending order.
#guard (letI := (inferInstance : Ord Nat).opposite; #[3, 1, 2].heapSort) == #[3, 2, 1]

/-! ### Basic heap operations -/

#guard (BinaryHeap.empty : BinaryHeap Nat).max == none
#guard (BinaryHeap.empty : BinaryHeap Nat).size == 0
#guard (BinaryHeap.singleton 7).max == some 7
#guard (#[3, 1, 4, 1, 5].toBinaryHeap).max == some 5
#guard (#[3, 1, 4, 1, 5].toBinaryHeap).size == 5
#guard (#[3, 1, 4, 1, 5].toBinaryHeap).toSortedArray == #[5, 4, 3, 1, 1]
#guard (#v[3, 1, 2].toBinaryHeap).toSortedArray == #[3, 2, 1]

#guard ((#[3, 1, 4].toBinaryHeap).insert 9).max == some 9
#guard ((#[3, 1, 4].toBinaryHeap).insert 2).toSortedArray == #[4, 3, 2, 1]
#guard ([5, 3, 8, 1].foldl (·.insert ·) (BinaryHeap.empty : BinaryHeap Nat)).toSortedArray ==
  #[8, 5, 3, 1]

#guard (#[3, 1, 4].toBinaryHeap).popMax.toSortedArray == #[3, 1]
#guard (BinaryHeap.empty : BinaryHeap Nat).popMax.size == 0
#guard ((#[3, 1, 4].toBinaryHeap).extractMax.1) == some 4
#guard ((#[3, 1, 4].toBinaryHeap).extractMax.2.toSortedArray) == #[3, 1]

/-! ### `insertExtractMax` and `replaceMax` -/

#guard ((BinaryHeap.empty : BinaryHeap Nat).insertExtractMax 5).1 == 5
#guard ((#[3, 1, 4].toBinaryHeap).insertExtractMax 9).1 == 9
#guard ((#[3, 1, 4].toBinaryHeap).insertExtractMax 9).2.toSortedArray == #[4, 3, 1]
#guard ((#[3, 1, 4].toBinaryHeap).insertExtractMax 2).1 == 4
#guard ((#[3, 1, 4].toBinaryHeap).insertExtractMax 2).2.toSortedArray == #[3, 2, 1]

#guard ((BinaryHeap.empty : BinaryHeap Nat).replaceMax 5).1 == none
#guard ((BinaryHeap.empty : BinaryHeap Nat).replaceMax 5).2.toSortedArray == #[5]
#guard ((#[3, 1, 4].toBinaryHeap).replaceMax 9).1 == some 4
#guard ((#[3, 1, 4].toBinaryHeap).replaceMax 9).2.toSortedArray == #[9, 3, 1]
#guard ((#[3, 1, 4].toBinaryHeap).replaceMax 0).2.toSortedArray == #[3, 1, 0]

/-! ### `decreaseKey` and `increaseKey` -/

/-- Replace the element at index `i` using `decreaseKey`, or do nothing if out of range. -/
def decreaseAt (h : BinaryHeap Nat) (i : Nat) (x : Nat) : BinaryHeap Nat :=
  if hi : i < h.size then h.decreaseKey ⟨i, hi⟩ x else h

/-- Replace the element at index `i` using `increaseKey`, or do nothing if out of range. -/
def increaseAt (h : BinaryHeap Nat) (i : Nat) (x : Nat) : BinaryHeap Nat :=
  if hi : i < h.size then h.increaseKey ⟨i, hi⟩ x else h

#guard (decreaseAt (#[3, 1, 4, 1, 5].toBinaryHeap) 0 0).toSortedArray == #[4, 3, 1, 1, 0]
#guard (decreaseAt (#[3, 1, 4, 1, 5].toBinaryHeap) 0 0).max == some 4
#guard (increaseAt (#[3, 1, 4, 1, 5].toBinaryHeap) 4 9).max == some 9
#guard (increaseAt (#[3, 1, 4, 1, 5].toBinaryHeap) 4 9).size == 5

/-! ### Min-heap via `Ord.opposite` -/

section
local instance : Ord Nat := (inferInstance : Ord Nat).opposite

#guard (#[3, 1, 4, 1, 5].toBinaryHeap).max == some 1
#guard (#[3, 1, 4, 1, 5].toBinaryHeap).toSortedArray == #[1, 1, 3, 4, 5]
end

/-! ### Public lemmas are reachable with dot notation -/

example (a : Array Nat) : a.heapSort.Perm a := a.heapSort_perm
example (a : Array Nat) : a.heapSort.size = a.size := by simp
example (a : Array Nat) : a.heapSort.toList.Pairwise (compare · · |>.isLE) := a.heapSort_sorted
example (a : Array Nat) : a.toBinaryHeap.WF := Array.toBinaryHeap_wf
example (v : Vector Nat n) : v.toBinaryHeap.WF := Vector.toBinaryHeap_wf
example (h : BinaryHeap Nat) : h.toSortedArray.Perm h.arr := h.toSortedArray_perm
example (h : BinaryHeap Nat) (hwf : h.WF) (x : Nat) : (h.insert x).WF := BinaryHeap.insert_wf hwf
example (h : BinaryHeap Nat) (hwf : h.WF) : h.popMax.WF := BinaryHeap.popMax_wf hwf

/-! ### Larger sizes, edge sizes, and non-antisymmetric `Ord` tie-breaking -/

#guard (pseudoRandom 2000).heapSort == (pseudoRandom 2000).qsort (· < ·)
#guard (pseudoRandom 2000).toBinaryHeap.toSortedArray == (pseudoRandom 2000).qsort (· > ·)
#guard ((pseudoRandom 500).heapSort).size == 500
#guard (#["z", "m", "a", "b", "a", "k", "c", "d", "e", "f"].heapSort) ==
  #["a", "a", "b", "c", "d", "e", "f", "k", "m", "z"]

/-- Check that draining a heap by `extractMax` produces the same sequence as `toSortedArray`. -/
def drainAll (h : BinaryHeap Nat) : Array Nat := Id.run do
  let mut cur := h
  let mut out := #[]
  repeat do
    match cur.extractMax with
    | (none, _) => break
    | (some x, next) =>
      out := out.push x
      cur := next
  return out

#guard drainAll (BinaryHeap.empty : BinaryHeap Nat) == #[]
#guard drainAll (BinaryHeap.singleton 42) == #[42]
#guard drainAll ((pseudoRandom 300).toBinaryHeap) == (pseudoRandom 300).qsort (· > ·)
#guard drainAll (#[5, 4, 3, 2, 1].toBinaryHeap) == #[5, 4, 3, 2, 1]
#guard drainAll (#[1, 2, 3, 4, 5].toBinaryHeap) == #[5, 4, 3, 2, 1]
#guard drainAll (Array.replicate 30 7 |>.toBinaryHeap) == Array.replicate 30 7

-- Check edge sizes 0..25 for both `heapSort` and `toSortedArray`
#guard (List.range 26).all fun n =>
  let a := (pseudoRandom n).map (· % 7)
  a.heapSort == a.qsort (· < ·) && a.toBinaryHeap.toSortedArray == a.qsort (· > ·)

-- Check non-antisymmetric `Ord`: `heapSort` preserves exact tie-breaking of
-- `inst.opposite; a.toBinaryHeap.toSortedArray`.
#guard
  letI : Ord (Nat × Nat) := ⟨fun p q => compare p.1 q.1⟩
  let a : Array (Nat × Nat) := #[(2, 1), (1, 10), (2, 2), (1, 20), (1, 30), (3, 0), (2, 3)]
  let sortedAsc := a.heapSort
  let refAsc :=
    letI : Ord (Nat × Nat) := (inferInstance : Ord (Nat × Nat)).opposite
    a.toBinaryHeap.toSortedArray
  sortedAsc == refAsc &&
    sortedAsc == #[(1, 10), (1, 20), (1, 30), (2, 3), (2, 1), (2, 2), (3, 0)]
