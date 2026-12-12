/-
Copyright (c) 2023 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro
-/
module

public import Batteries.Data.BinomialHeap.Basic

public section

namespace Batteries.BinomialHeap
namespace Imp

theorem Heap.findMin_val : ((s : Heap α).findMin le k res).val = s.headD le res.val :=
  match s with
  | .nil => rfl
  | .cons r a c s => by rw [findMin, headD]; split <;> apply findMin_val

theorem Heap.deleteMin_fst : ((s : Heap α).deleteMin le).map (·.1) = s.head? le :=
  match s with
  | .nil => rfl
  | .cons r a c s => by simp only [deleteMin, findMin_val, Option.map, head?]

theorem HeapNode.WF.realSize_eq :
    ∀ {n} {s : HeapNode α}, s.WF le a n → s.realSize + 1 = 2 ^ n
  | _, .nil, rfl => rfl
  | _, .node .., ⟨_, rfl, _, c, s⟩ => by
    rw [realSize, realSize_eq c, Nat.pow_succ, Nat.mul_succ]
    simp [Nat.add_assoc, realSize_eq s]

theorem Heap.WF.size_eq :
    ∀ {s : Heap α}, s.WF le n → s.size = s.realSize
  | .nil, _ => rfl
  | .cons .., ⟨_, h₁, h₂⟩ => by
    simp [size, size_eq h₂]
    simp [Nat.one_shiftLeft, h₁.realSize_eq]

end Imp

namespace Imp

/-! ### `toListUnordered` and its length -/

/-- The length of the contents list of a `HeapNode` is its `realSize`. -/
theorem HeapNode.length_toListUnordered : ∀ s : HeapNode α, s.toListUnordered.length = s.realSize
  | .nil => rfl
  | .node a c s => by
    rw [HeapNode.toListUnordered, List.length_cons, List.length_append,
      HeapNode.length_toListUnordered c, HeapNode.length_toListUnordered s]
    simp only [HeapNode.realSize]
    omega

/-- The length of the contents list of a heap is its `realSize`. -/
theorem Heap.length_toListUnordered : ∀ s : Heap α, s.toListUnordered.length = s.realSize
  | .nil => rfl
  | .cons r a c s => by
    rw [Heap.toListUnordered_cons, List.length_cons, List.length_append,
      HeapNode.length_toListUnordered c, Heap.length_toListUnordered s]
    simp only [Heap.realSize]
    omega

/-! ### The minimum of a heap -/

/-- In a well-formed forest with root `a`, every element satisfies `le a`. -/
theorem HeapNode.WF.le_of_mem_toListUnordered {le : α → α → Bool} [TotalBLE le] {a : α}
    {s : HeapNode α}
    (htrans : ∀ {x y z : α}, le x y → le y z → le x z)
    (h : s.WF le a n) : ∀ y ∈ s.toListUnordered, le a y := by
  induction s generalizing n a with
  | nil => intro y hy; simp at hy
  | node b c s ihc ihs =>
    obtain ⟨r', -, hab, hc, hs⟩ := h
    have hab : le a b := hab
    intro y hy
    simp only [HeapNode.toListUnordered, List.mem_cons, List.mem_append] at hy
    rcases hy with rfl | hy | hy
    · exact hab
    · exact htrans hab (ihc hc y hy)
    · exact ihs hs y hy

/-- `Heap.headD le a s` returns a value that is `le`-below every element of `s`
(and below `a`). -/
theorem Heap.le_headD {le : α → α → Bool} [TotalBLE le] {s : Heap α} {a : α}
    (htrans : ∀ {x y z : α}, le x y → le y z → le x z)
    (h : s.WF le n) : (∀ y ∈ s.toListUnordered, le (s.headD le a) y) ∧ le (s.headD le a) a := by
  induction s generalizing n a with
  | nil =>
    exact ⟨fun y hy => by simp [Heap.toListUnordered_nil] at hy,
      (TotalBLE.total (a := a) (b := a)).elim id id⟩
  | cons r b c s ih =>
    obtain ⟨hn, hc, hs⟩ := h
    rw [Heap.toListUnordered_cons]
    simp only [Heap.headD]
    split
    · next hcond =>
      obtain ⟨h1, h2⟩ := ih hs (a := a)
      refine ⟨?_, h2⟩
      intro y hy
      rw [List.mem_cons, List.mem_append] at hy
      rcases hy with rfl | hy | hy
      · exact htrans h2 hcond
      · exact htrans (htrans h2 hcond) (hc.le_of_mem_toListUnordered (le := le) htrans y hy)
      · exact h1 y hy
    · next hcond =>
      obtain ⟨h1, h2⟩ := ih hs (a := b)
      have hba : le b a := TotalBLE.total.resolve_left hcond
      refine ⟨?_, htrans h2 hba⟩
      intro y hy
      rw [List.mem_cons, List.mem_append] at hy
      rcases hy with rfl | hy | hy
      · exact h2
      · exact htrans h2 (hc.le_of_mem_toListUnordered (le := le) htrans y hy)
      · exact h1 y hy

/-- `Heap.headD le a s` returns `a` or an element of `s`. -/
theorem Heap.headD_mem (s : Heap α) (a : α) :
    s.headD le a ∈ a :: s.toListUnordered := by
  induction s generalizing a with
  | nil => exact .head ..
  | cons r b c s ih =>
    rw [Heap.toListUnordered_cons]
    simp only [Heap.headD]
    split
    · rcases List.mem_cons.mp (ih a) with hmem | hmem
      · rw [hmem]; exact .head ..
      · exact .tail _ (.tail _ (List.mem_append_right _ hmem))
    · rcases List.mem_cons.mp (ih b) with hmem | hmem
      · rw [hmem]; exact .tail _ (.head ..)
      · exact .tail _ (.tail _ (List.mem_append_right _ hmem))

/-- `Heap.head?` on a nonempty heap. -/
theorem Heap.head?_cons (r : Nat) (a : α) (c : HeapNode α) (s : Heap α) :
    (Heap.cons r a c s).head? le = some (s.headD le a) := rfl

/-- `Heap.head?` returns `none` exactly on the empty heap. -/
theorem Heap.head?_eq_none_iff {s : Heap α} : s.head? le = none ↔ s = .nil := by
  cases s <;> simp [Heap.head?]

/-- `Heap.isEmpty` returns `true` exactly on the empty heap. -/
theorem Heap.isEmpty_eq_true {s : Heap α} : s.isEmpty = true ↔ s = .nil := by
  cases s with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons r a c s => exact ⟨fun h => by contradiction, fun h => by contradiction⟩

/-- The value returned by `Heap.head?` is an element of the heap. -/
theorem Heap.head?_mem {s : Heap α} {x : α} (h : s.head? le = some x) :
    x ∈ s.toListUnordered := by
  cases s with
  | nil => simp [Heap.head?] at h
  | cons r a c s =>
    rw [Heap.head?_cons] at h
    cases h
    rw [Heap.toListUnordered_cons]
    rcases List.mem_cons.mp (Heap.headD_mem s a) with hm | hm
    · rw [hm]; exact .head ..
    · exact .tail _ (List.mem_append_right _ hm)

/-- The value returned by `Heap.head?` on a well-formed heap is `le`-below every element. -/
theorem Heap.le_head? {le : α → α → Bool} [TotalBLE le] {s : Heap α} {x : α}
    (htrans : ∀ {x y z : α}, le x y → le y z → le x z)
    (hwf : s.WF le n) (h : s.head? le = some x) :
    ∀ y ∈ s.toListUnordered, le x y := by
  cases s with
  | nil => simp [Heap.head?] at h
  | cons r a c s =>
    rw [Heap.head?_cons] at h
    cases h
    obtain ⟨hn, hc, hs⟩ := hwf
    obtain ⟨h1, h2⟩ := Heap.le_headD (le := le) (a := a) htrans hs
    intro y hy
    rw [Heap.toListUnordered_cons, List.mem_cons, List.mem_append] at hy
    rcases hy with rfl | hy | hy
    · exact h2
    · exact htrans h2 (hc.le_of_mem_toListUnordered (le := le) htrans y hy)
    · exact h1 y hy

/-- A heap's contents are its minimum (if any) followed by the contents of its `tail`. -/
theorem Heap.toListUnordered_head?_tail (s : Heap α) :
    List.Perm s.toListUnordered ((s.head? le).toList ++ (s.tail le).toListUnordered) := by
  simp only [Heap.tail]
  match eq : s.tail? le with
  | none =>
    cases s with cases eq | nil => exact List.Perm.refl _
  | some tl =>
    simp only [Heap.tail?] at eq
    match eq₂ : s.deleteMin le, eq with
    | some (a, tl), rfl =>
      have h1 := Heap.toListUnordered_deleteMin eq₂
      have h2 : (s.head? le).toList = [a] := by
        rw [← Heap.deleteMin_fst (le := le) (s := s), eq₂]
        rfl
      rw [h2]
      exact h1

end Imp
end BinomialHeap

/-! ### Contents (`toListUnordered`) of the `BinomialHeap` operations -/

/-- The empty heap has no contents. -/
theorem BinomialHeap.toListUnordered_empty : (empty : BinomialHeap α le).toListUnordered = [] :=
  Imp.Heap.toListUnordered_nil

/-- The contents of a singleton heap. -/
theorem BinomialHeap.toListUnordered_singleton (a : α) :
    (singleton (le := le) a).toListUnordered = [a] :=
  Imp.Heap.toListUnordered_singleton a

/-- Merging two heaps preserves their contents (up to permutation). -/
theorem BinomialHeap.toListUnordered_merge (b₁ b₂ : BinomialHeap α le) :
    List.Perm (merge b₁ b₂).toListUnordered (b₁.toListUnordered ++ b₂.toListUnordered) := by
  obtain ⟨h₁, -⟩ := b₁
  obtain ⟨h₂, -⟩ := b₂
  exact Imp.Heap.toListUnordered_merge le h₁ h₂

/-- Inserting an element adds it to the contents of the heap. -/
theorem BinomialHeap.toListUnordered_insert (a : α) (b : BinomialHeap α le) :
    List.Perm (insert a b).toListUnordered (a :: b.toListUnordered) := by
  obtain ⟨h, -⟩ := b
  refine (Imp.Heap.toListUnordered_merge ..).trans ?_
  rw [Imp.Heap.toListUnordered_singleton]
  exact List.Perm.refl _

/-- Auxiliary lemma for `BinomialHeap.toListUnordered_ofList`. -/
private theorem BinomialHeap.toListUnordered_foldl_insert (as : List α)
    (b : BinomialHeap α le) :
    List.Perm (as.foldl (flip insert) b).toListUnordered (as ++ b.toListUnordered) := by
  induction as generalizing b with
  | nil => exact List.Perm.refl _
  | cons a as ih =>
    refine (ih (insert a b)).trans ?_
    exact (List.Perm.append_left _ (toListUnordered_insert a b)).trans List.perm_middle

/-- The contents of a heap built from a list are that list (up to permutation). -/
theorem BinomialHeap.toListUnordered_ofList (as : List α) :
    List.Perm (ofList le as).toListUnordered as :=
  (toListUnordered_foldl_insert as empty).trans (by
    rw [toListUnordered_empty, List.append_nil])

/-- The contents of a heap built from an array are that array's list (up to permutation). -/
theorem BinomialHeap.toListUnordered_ofArray (as : Array α) :
    List.Perm (ofArray le as).toListUnordered as.toList := by
  unfold BinomialHeap.ofArray
  rw [← Array.foldl_toList]
  exact (toListUnordered_foldl_insert as.toList empty).trans (by
    rw [toListUnordered_empty, List.append_nil])

/-- `deleteMin` removes exactly the returned element from the contents of the heap. -/
theorem BinomialHeap.toListUnordered_deleteMin {b : BinomialHeap α le}
    (eq : b.deleteMin = some (a, b')) :
    List.Perm b.toListUnordered (a :: b'.toListUnordered) := by
  obtain ⟨h, wf⟩ := b
  simp only [BinomialHeap.deleteMin] at eq
  split at eq
  · contradiction
  · next x tl heq =>
    cases eq
    exact Imp.Heap.toListUnordered_deleteMin heq

/-- `tail?` removes exactly one element from the contents of the heap. -/
theorem BinomialHeap.toListUnordered_tail? {b : BinomialHeap α le} (eq : b.tail? = some b') :
    ∃ a, List.Perm b.toListUnordered (a :: b'.toListUnordered) := by
  obtain ⟨h, wf⟩ := b
  simp only [BinomialHeap.tail?] at eq
  split at eq
  · contradiction
  · next tl heq =>
    cases eq
    exact Imp.Heap.toListUnordered_tail? heq

/-- A heap's contents are its minimum (if any) followed by the contents of its `tail`. -/
theorem BinomialHeap.toListUnordered_head?_tail (b : BinomialHeap α le) :
    List.Perm b.toListUnordered (b.head?.toList ++ b.tail.toListUnordered) := by
  obtain ⟨h, -⟩ := b
  exact Imp.Heap.toListUnordered_head?_tail h

/-! ### The minimum of a `BinomialHeap` -/

/-- `head?` returns `none` exactly on the empty heap. -/
theorem BinomialHeap.head?_eq_none_iff {b : BinomialHeap α le} :
    b.head? = none ↔ b.isEmpty = true := by
  obtain ⟨h, wf⟩ := b
  rw [show BinomialHeap.head? ⟨h, wf⟩ = Imp.Heap.head? le h from rfl,
    Imp.Heap.head?_eq_none_iff]
  cases h with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons r a c s => exact ⟨fun hh => by contradiction, fun hh => by contradiction⟩

/-- The value returned by `head?` is an element of the heap. -/
theorem BinomialHeap.head?_mem {b : BinomialHeap α le} {x : α} (h : b.head? = some x) :
    x ∈ b.toListUnordered :=
  Imp.Heap.head?_mem h

/-- The value returned by `head?` is `le`-below every element of the heap. -/
theorem BinomialHeap.le_head? {le : α → α → Bool} [TotalBLE le]
    (htrans : ∀ {x y z : α}, le x y → le y z → le x z)
    {b : BinomialHeap α le} {x : α} (h : b.head? = some x) :
    ∀ y ∈ b.toListUnordered, le x y := by
  obtain ⟨h, wf⟩ := b
  exact Imp.Heap.le_head? htrans wf h

/-- `deleteMin` returns the minimum of the heap. -/
theorem BinomialHeap.deleteMin_head? {b : BinomialHeap α le}
    (eq : b.deleteMin = some (a, b')) : b.head? = some a := by
  obtain ⟨h, wf⟩ := b
  simp only [BinomialHeap.deleteMin] at eq
  split at eq
  · contradiction
  · next x tl heq =>
    cases eq
    have hfst := Imp.Heap.deleteMin_fst (le := le) (s := h)
    rw [heq] at hfst
    simp at hfst
    exact hfst.symm

/-- The size of a heap is the length of its contents. -/
theorem BinomialHeap.length_toListUnordered (b : BinomialHeap α le) :
    b.toListUnordered.length = b.size := by
  obtain ⟨h, wf⟩ := b
  rw [show BinomialHeap.toListUnordered ⟨h, wf⟩ = Imp.Heap.toListUnordered h from rfl,
    Imp.Heap.length_toListUnordered, ← Imp.Heap.WF.size_eq wf,
    show BinomialHeap.size ⟨h, wf⟩ = h.size from rfl]
