/-
Copyright (c) 2021 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro, François G. Dorais, Chad Sharp
-/
module

public section

namespace Batteries

/-- A max-heap data structure. -/
structure BinaryHeap (α : Type w) [Ord α] where
  /-- `O(1)`. Get data array for a `BinaryHeap`. -/
  arr : Array α

namespace BinaryHeap

/-- Given a node, return the index of its larger child, if it exists -/
@[inline]
def maxChild [Ord α] (a : Vector α sz) (i : Fin sz) : Option (Fin sz) :=
  let left := 2 * i.1 + 1
  let right := left + 1
  if hleft : left < sz then
    if hright : right < sz then
      if compare a[left] a[right] |>.isLT then
        some ⟨right, hright⟩
      else
        some ⟨left, hleft⟩
    else
      some ⟨left, hleft⟩
  else none

/-- maxChild returns an index greater than i. -/
theorem maxChild_gt [Ord α] {a : Vector α sz} {i : Fin sz} {j : Fin sz}
    (h : maxChild a i = some j) : i < j := by
  grind only [maxChild]

/-- Core operation for binary heaps, expressed directly on arrays.
Given an array which is a max-heap, push item `i` down to restore the max-heap property. -/
@[specialize]
def heapifyDown [Ord α] (a : Vector α sz) (i : Fin sz) :
    Vector α sz :=
  match h : maxChild a i with
  | none => a
  | some j =>
    have : i < j := maxChild_gt h
    if compare a[i] a[j] |>.isLT then
      heapifyDown (a.swap i j) j
    else a
termination_by sz - i

/-- Core operation for binary heaps, expressed directly on arrays.
Construct a heap from an unsorted array, by heapifying all the elements. -/
def mkHeap [Ord α] (a : Vector α sz) : Vector α sz :=
  loop (sz / 2) a (Nat.div_le_self ..)
where
  /-- Inner loop for `mkHeap`. -/
  @[specialize]
  loop : (i : Nat) → (a : Vector α sz) → i ≤ sz → Vector α sz
  | 0, a, _ => a
  | i+1, a, h =>
    let a' := heapifyDown a ⟨i, Nat.lt_of_succ_le h⟩
    loop i a' (Nat.le_trans (Nat.le_succ _) h)

/-- Core operation for binary heaps, expressed directly on arrays.
Given an array which is a max-heap, push item `i` up to restore the max-heap property. -/
@[specialize]
def heapifyUp [Ord α] (a : Vector α sz) (i : Fin sz) :
    Vector α sz :=
  match i with
  | ⟨0, _⟩ => a
  | ⟨i'+1, hi⟩ =>
    let j := i'/2
    if compare a[j] a[i] |>.isLT then
      heapifyUp (a.swap i j) ⟨j, by get_elem_tactic⟩
    else a

end Batteries.BinaryHeap

/-!
# Runtime implementations via `@[csimp]`

The definitions and theorems in the `Batteries.BinaryHeap.Internal` namespace implement `heapifyDown`,
`heapifyUp`, `mkHeap`, `toSortedArray`, and `Array.heapSort` at runtime using unboxed `USize` index
arithmetic and hole-sinking single writes (avoiding boxed `Nat` arithmetic, `Array.swap` double
writes, `Option` boxing, and `Ord.opposite` closure allocation). They are public only because
`@[csimp]` requires it; they are not part of the public API and may change without warning.
-/

namespace Batteries.BinaryHeap.Internal

private theorem usize_numBits_ge_32 : 32 ≤ System.Platform.numBits := by
  rcases System.Platform.numBits_eq with h | h <;> omega

private theorem usize_toNat_one : (1 : USize).toNat = 1 := by
  rw [USize.toNat_ofNat]
  exact Nat.mod_eq_of_lt
    (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 32)
      (Nat.pow_le_pow_right (by decide) usize_numBits_ge_32))

private theorem usize_toNat_two : (2 : USize).toNat = 2 := by
  rw [USize.toNat_ofNat]
  exact Nat.mod_eq_of_lt
    (Nat.lt_of_lt_of_le (by decide : 2 < 2 ^ 32)
      (Nat.pow_le_pow_right (by decide) usize_numBits_ge_32))

private theorem usize_one_mod_numBits : 1 % System.Platform.numBits = 1 :=
  Nat.mod_eq_of_lt (by have := usize_numBits_ge_32; omega)

private theorem usize_two_mul_add_one {sz hole : USize} (hsmall : sz.toNat < 2 ^ 30)
    (hhole : hole < sz) :
    (2 * hole + 1).toNat = 2 * hole.toNat + 1 ∧ hole < 2 * hole + 1 := by
  have hlt : hole.toNat < 2 ^ 30 := Nat.lt_trans (USize.lt_iff_toNat_lt.mp hhole) hsmall
  have hpow : 2 ^ 31 ≤ 2 ^ System.Platform.numBits :=
    Nat.pow_le_pow_right (by decide) (by have := usize_numBits_ge_32; omega)
  have h1 : (2 * hole).toNat = 2 * hole.toNat := by
    rw [USize.toNat_mul, usize_toNat_two]
    exact Nat.mod_eq_of_lt (by
      have : 2 ^ 31 = 2147483648 := rfl; have : 2 ^ 30 = 1073741824 := rfl; omega)
  have h2 : (2 * hole + 1).toNat = 2 * hole.toNat + 1 := by
    rw [USize.toNat_add, h1, usize_toNat_one]
    exact Nat.mod_eq_of_lt (by
      have : 2 ^ 31 = 2147483648 := rfl; have : 2 ^ 30 = 1073741824 := rfl; omega)
  exact ⟨h2, by rw [USize.lt_iff_toNat_lt, h2]; omega⟩

private theorem usize_add_one {sz a : USize} (hsmall : sz.toNat < 2 ^ 30) (ha : a < sz) :
    (a + 1).toNat = a.toNat + 1 ∧ a < a + 1 := by
  have hlt : a.toNat < 2 ^ 30 := Nat.lt_trans (USize.lt_iff_toNat_lt.mp ha) hsmall
  have hpow : 2 ^ 31 ≤ 2 ^ System.Platform.numBits :=
    Nat.pow_le_pow_right (by decide) (by have := usize_numBits_ge_32; omega)
  have h2 : (a + 1).toNat = a.toNat + 1 := by
    rw [USize.toNat_add, usize_toNat_one]
    exact Nat.mod_eq_of_lt (by
      have : 2 ^ 31 = 2147483648 := rfl; have : 2 ^ 30 = 1073741824 := rfl; omega)
  exact ⟨h2, by rw [USize.lt_iff_toNat_lt, h2]; omega⟩

private theorem usize_pred_of_small {n : USize} (hsmall : n.toNat < 2 ^ 30) (hne : n ≠ 0) :
    (n - 1).toNat = n.toNat - 1 ∧ n - 1 < n := by
  have hpos : 1 ≤ n.toNat :=
    Nat.pos_of_ne_zero (fun h => hne (USize.toNat_inj.mp (by simpa using h)))
  have hpow : 2 ^ 31 ≤ 2 ^ System.Platform.numBits :=
    Nat.pow_le_pow_right (by decide) (by have := usize_numBits_ge_32; omega)
  have h1 : (n - 1).toNat = n.toNat - 1 := by
    rw [USize.toNat_sub, usize_toNat_one]
    have hadd : 2 ^ System.Platform.numBits - 1 + n.toNat = 2 ^ System.Platform.numBits + (n.toNat - 1) := by omega
    rw [hadd, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨h1, USize.lt_iff_toNat_lt.mpr (by rw [h1]; omega)⟩

private theorem usize_parent_of_small {hole : USize} (hsmall : hole.toNat < 2 ^ 30) (h0 : hole ≠ 0) :
    ((hole - 1) >>> 1).toNat = (hole.toNat - 1) / 2 ∧ (hole - 1) >>> 1 < hole := by
  have hpos : 1 ≤ hole.toNat :=
    Nat.pos_of_ne_zero (fun h => h0 (USize.toNat_inj.mp (by simpa using h)))
  have hpow : 2 ^ 31 ≤ 2 ^ System.Platform.numBits :=
    Nat.pow_le_pow_right (by decide) (by have := usize_numBits_ge_32; omega)
  have hsub : (hole - 1).toNat = hole.toNat - 1 := by
    rw [USize.toNat_sub, usize_toNat_one]
    have hadd : 2 ^ System.Platform.numBits - 1 + hole.toNat = 2 ^ System.Platform.numBits + (hole.toNat - 1) := by omega
    rw [hadd, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)
  have hshr : ((hole - 1) >>> 1).toNat = (hole.toNat - 1) / 2 := by
    rw [USize.toNat_shiftRight, usize_toNat_one, usize_one_mod_numBits, Nat.shiftRight_eq_div_pow, hsub]
  exact ⟨hshr, USize.lt_iff_toNat_lt.mpr (by rw [hshr]; omega)⟩

private theorem usize_shr1 (i : USize) : (i >>> 1).toNat = i.toNat / 2 := by
  rw [USize.toNat_shiftRight, usize_toNat_one, usize_one_mod_numBits, Nat.shiftRight_eq_div_pow]

private theorem usize_lt_of_lt_pow30 {n : Nat} (hsmall : n < 2 ^ 30) :
    n < USize.size :=
  Nat.lt_trans hsmall (Nat.lt_of_lt_of_le (by decide : 2 ^ 30 < 2 ^ 32) USize.le_size)

/-- Generic comparison-based `maxChild` used to unify forward and opposite `Ord` proofs. -/
@[specialize]
def maxChildGen [ord : Ord α] (a : Vector α sz) (i : Fin sz) : Option (Fin sz) :=
  let left := 2 * i.1 + 1
  let right := left + 1
  if hleft : left < sz then
    if hright : right < sz then
      if (ord.compare a[left] a[right]).isLT then
        some ⟨right, hright⟩
      else
        some ⟨left, hleft⟩
    else
      some ⟨left, hleft⟩
  else none

private theorem maxChildGen_gt [ord : Ord α] {a : Vector α sz} {i j : Fin sz}
    (h : maxChildGen a i = some j) : i < j := by
  unfold maxChildGen at h
  dsimp only at h
  split at h
  · split at h
    · split at h
      · injection h with hj; subst hj; exact Fin.mk_lt_mk.mpr (by omega)
      · injection h with hj; subst hj; exact Fin.mk_lt_mk.mpr (by omega)
    · injection h with hj; subst hj; exact Fin.mk_lt_mk.mpr (by omega)
  · contradiction

/-- Generic comparison-based `heapifyDown` used to unify forward and opposite `Ord` proofs. -/
@[specialize]
def heapifyDownGen [ord : Ord α] {n : Nat} (a : Vector α n) (i : Fin n) : Vector α n :=
  match h : maxChildGen a i with
  | none => a
  | some j =>
    have : i < j := maxChildGen_gt h
    if (ord.compare a[i] a[j]).isLT then
      heapifyDownGen (a.swap i j) j
    else a
termination_by n - i
decreasing_by have := maxChildGen_gt h; omega

/-- Generic comparison-based `heapifyUp` used to unify forward and opposite `Ord` proofs. -/
@[specialize]
def heapifyUpGen [ord : Ord α] {n : Nat} (a : Vector α n) (i : Fin n) : Vector α n :=
  match i with
  | ⟨0, _⟩ => a
  | ⟨i' + 1, hi⟩ =>
    let j := i' / 2
    if (ord.compare a[j] a[i' + 1]).isLT then
      heapifyUpGen (a.swap (i' + 1) j hi (by get_elem_tactic)) ⟨j, by get_elem_tactic⟩
    else a

/-- Generic comparison-based `mkHeap.loop` used to unify forward and opposite `Ord` proofs. -/
@[specialize]
def mkHeapLoopGen [ord : Ord α] : (i : Nat) → (a : Vector α sz) → i ≤ sz → Vector α sz
  | 0, a, _ => a
  | i + 1, a, h =>
    let a' := heapifyDownGen a ⟨i, Nat.lt_of_succ_le h⟩
    mkHeapLoopGen i a' (Nat.le_trans (Nat.le_succ _) h)

/-- Generic comparison-based `toSortedArray` loop. -/
@[specialize]
def toSortedArrayLoopGen [ord : Ord α] : (sz : Nat) → Vector α sz → Array α → Array α
  | 0, _, out => out
  | sz + 1, a, out =>
    let out' := out.push a[0]
    if h0 : 0 < sz then
      let a' := heapifyDownGen (ord := ord) (a.swap 0 sz (Nat.zero_lt_succ sz) (Nat.lt_succ_self sz) |>.pop) ⟨0, h0⟩
      toSortedArrayLoopGen (ord := ord) sz ⟨a'.toArray, by simp⟩ out'
    else
      out'

/-- Hole-sinking sift-down using unboxed `USize` indices and a single `Array.uset` per level. -/
@[specialize]
def siftDownGen [ord : Ord α] {n : Nat} (v : Vector α n)
    (sz : USize) (hsz : sz.toNat ≤ n) (hsmall : sz.toNat < 2 ^ 30)
    (x : α) (i : USize) (hi : i < sz) : Vector α n :=
  go v.toArray v.size_toArray i hi
where
  /-- Tail-recursive inner loop for `siftDownGen`. -/
  @[specialize]
  go (a : Array α) (ha : a.size = n) (hole : USize) (hhole : hole < sz) : Vector α n :=
    have hsz_a : sz.toNat ≤ a.size := ha.symm ▸ hsz
    let left := 2 * hole + 1
    if hleft : left < sz then
      have t1 := usize_two_mul_add_one hsmall hhole
      have hleft_a : left.toNat < a.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hleft) hsz_a
      let right := left + 1
      if hright : right < sz then
        have t2 := usize_add_one hsmall hleft
        have hright_a : right.toNat < a.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hright) hsz_a
        let al := a.uget left hleft_a
        let ar := a.uget right hright_a
        if (ord.compare al ar).isLT then
          if (ord.compare x ar).isLT then
            let a' := a.uset hole ar (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hhole) hsz_a)
            go a' (by simp [a', Array.uset_eq_set, ha]) right hright
          else
            ⟨a.uset hole x (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hhole) hsz_a),
              by simp [Array.uset_eq_set, ha]⟩
        else
          if (ord.compare x al).isLT then
            let a' := a.uset hole al (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hhole) hsz_a)
            go a' (by simp [a', Array.uset_eq_set, ha]) left hleft
          else
            ⟨a.uset hole x (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hhole) hsz_a),
              by simp [Array.uset_eq_set, ha]⟩
      else
        let al := a.uget left hleft_a
        if (ord.compare x al).isLT then
          let a' := a.uset hole al (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hhole) hsz_a)
          go a' (by simp [a', Array.uset_eq_set, ha]) left hleft
        else
          ⟨a.uset hole x (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hhole) hsz_a),
            by simp [Array.uset_eq_set, ha]⟩
    else
      ⟨a.uset hole x (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hhole) hsz_a),
        by simp [Array.uset_eq_set, ha]⟩
  termination_by sz.toNat - hole.toNat
  decreasing_by
    · apply Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hhole) (Nat.le_refl _))
      have h2 : (2 * hole + 1).toNat = 2 * hole.toNat + 1 := t1.1
      change hole.toNat < (2 * hole + 1 + 1).toNat; rw [t2.1, h2]; omega
    · apply Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hhole) (Nat.le_refl _))
      change hole.toNat < (2 * hole + 1).toNat; rw [t1.1]; omega
    · apply Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hhole) (Nat.le_refl _))
      change hole.toNat < (2 * hole + 1).toNat; rw [t1.1]; omega

private theorem heapifyDownGen_none [ord : Ord α] {n : Nat} (a : Vector α n) (i : Fin n)
    (h : maxChildGen a i = none) : heapifyDownGen (ord := ord) a i = a := by
  rw [heapifyDownGen]
  split
  · rfl
  · rename_i j hj; rw [h] at hj; contradiction

private theorem heapifyDownGen_some [ord : Ord α] {n : Nat} (a : Vector α n) (i j : Fin n)
    (h : maxChildGen (ord := ord) a i = some j) :
    heapifyDownGen (ord := ord) a i =
      if (ord.compare a[i] a[j]).isLT then heapifyDownGen (ord := ord) (a.swap i j) j else a := by
  rw [heapifyDownGen]
  split
  · rename_i hn; rw [h] at hn; contradiction
  · rename_i j' hj
    rw [h] at hj
    have hjj := Option.some.inj hj
    subst hjj
    rfl

private theorem siftDownGen_go_eq_heapifyDownGen [ord : Ord α] {n : Nat}
    (a : Array α) (ha : a.size = n) (sz : USize) (hsz : sz.toNat = n)
    (hsmall : sz.toNat < 2 ^ 30) (x : α) (hole : USize) (hhole : hole < sz) :
    siftDownGen.go (ord := ord) sz (Nat.le_of_eq hsz) hsmall x a ha hole hhole =
      heapifyDownGen (ord := ord) ⟨a.set hole.toNat x
        (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hhole) (ha.symm ▸ Nat.le_of_eq hsz)),
        by simp [ha]⟩ (⟨hole.toNat, hsz ▸ USize.lt_iff_toNat_lt.mp hhole⟩ : Fin n) := by
  unfold siftDownGen.go
  have hsz_le : sz.toNat ≤ n := Nat.le_of_eq hsz
  have hsz_a : sz.toNat ≤ a.size := ha.symm ▸ hsz_le
  have hhole_a : hole.toNat < a.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hhole) hsz_a
  have hhole_n : hole.toNat < n := hsz ▸ USize.lt_iff_toNat_lt.mp hhole
  let b : Vector α n := ⟨a.set hole.toNat x hhole_a, by simp [ha]⟩
  have hget_b : ∀ (idx : Nat) (hi_a : idx < a.size) (hi_b : idx < n),
      hole.toNat ≠ idx → b[idx]'hi_b = a[idx]'hi_a := fun idx hi_a hi_b hne => by
    have hi_s : idx < (a.set hole.toNat x hhole_a).size := by rw [Array.size_set]; exact hi_a
    change (a.set hole.toNat x hhole_a)[idx]'hi_s = a[idx]'hi_a
    exact Array.getElem_set_ne hhole_a hi_a hne
  dsimp +zeta only
  by_cases hleft : 2 * hole + 1 < sz
  · have t1 := usize_two_mul_add_one hsmall hhole
    have hleft_n : 2 * hole.toNat + 1 < n := by
      have := USize.lt_iff_toNat_lt.mp hleft; rw [t1.1] at this; exact hsz ▸ this
    have hleft_a : (2 * hole + 1 : USize).toNat < a.size :=
      Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hleft) hsz_a
    simp only [hleft, ↓reduceDIte]
    have hbl : b[2 * hole.toNat + 1]'hleft_n = a[(2 * hole + 1).toNat]'hleft_a := by
      have := hget_b (2 * hole + 1).toNat hleft_a (t1.1 ▸ hleft_n) (by rw [t1.1]; omega)
      simpa [t1.1] using this
    have hbh : b[hole.toNat]'hhole_n = x := by
      have hh_s : hole.toNat < (a.set hole.toNat x hhole_a).size := by rw [Array.size_set]; exact hhole_a
      change (a.set hole.toNat x hhole_a)[hole.toNat]'hh_s = x
      simp
    by_cases hright : 2 * hole + 1 + 1 < sz
    · have t2 := usize_add_one hsmall hleft
      have hright_n : 2 * hole.toNat + 1 + 1 < n := by
        have := USize.lt_iff_toNat_lt.mp hright; rw [t2.1, t1.1] at this; exact hsz ▸ this
      have hright_a : (2 * hole + 1 + 1 : USize).toNat < a.size :=
        Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hright) hsz_a
      simp only [hright, ↓reduceDIte]
      have hbr : b[2 * hole.toNat + 1 + 1]'hright_n = a[(2 * hole + 1 + 1).toNat]'hright_a := by
        have := hget_b (2 * hole + 1 + 1).toNat hright_a (by rw [t2.1, t1.1]; exact hright_n) (by rw [t2.1, t1.1]; omega)
        simpa [t2.1, t1.1] using this
      by_cases hcmp : (ord.compare (a.uget (2 * hole + 1) hleft_a) (a.uget (2 * hole + 1 + 1) hright_a)).isLT = true
      · have hmc_eq : maxChildGen (ord := ord) b ⟨hole.toNat, hhole_n⟩ = some ⟨2 * hole.toNat + 1 + 1, hright_n⟩ := by
          unfold maxChildGen; dsimp +zeta only
          rw [dite_eq_left hleft_n, dite_eq_left hright_n]
          have hcmp' : (ord.compare (b[2 * hole.toNat + 1]'hleft_n) (b[2 * hole.toNat + 1 + 1]'hright_n)).isLT = true := by
            rw [hbl, hbr]; exact hcmp
          simp only [hcmp', ↓reduceIte]
        rw [heapifyDownGen_some (ord := ord) b ⟨hole.toNat, hhole_n⟩ _ hmc_eq]
        dsimp +zeta only
        simp only [Fin.getElem_fin, hbh, hbr]
        dsimp only [Array.uget] at hcmp ⊢
        by_cases hlt_xr : (ord.compare x (a.uget (2 * hole + 1 + 1) hright_a)).isLT = true
        · have hlt_xr' : (ord.compare x (GetElem.getElem a (2 * hole + 1 + 1).toNat hright_a)).isLT = true := hlt_xr
          simp only [hcmp, hlt_xr', ↓reduceIte]
          let a' := a.uset hole (GetElem.getElem a (2 * hole + 1 + 1).toNat hright_a)
            (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hhole) hsz_a)
          have ha' : a'.size = n := by simp [a', Array.uset_eq_set, ha]
          rw [siftDownGen_go_eq_heapifyDownGen (ord := ord) a' ha' sz hsz hsmall x (2 * hole + 1 + 1) hright]
          have hfin : (⟨(2 * hole + 1 + 1).toNat, by rw [t2.1, t1.1]; exact hright_n⟩ : Fin n) =
              ⟨2 * hole.toNat + 1 + 1, hright_n⟩ := Fin.ext (by simp [t2.1, t1.1])
          rw [hfin]
          have hrec : (⟨a'.set (2 * hole + 1 + 1).toNat x
              (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hright) (ha'.symm ▸ hsz_le)),
              by simp [ha']⟩ : Vector α n) =
              b.swap hole.toNat (2 * hole.toNat + 1 + 1) hhole_n hright_n := by
            apply Vector.ext; intro k hk
            have hswap : (b.swap hole.toNat (2 * hole.toNat + 1 + 1) hhole_n hright_n)[k]'hk =
                if k = hole.toNat then b[2 * hole.toNat + 1 + 1]'hright_n
                else if k = 2 * hole.toNat + 1 + 1 then b[hole.toNat]'hhole_n
                else b[k]'hk := by
              simp only [Vector.getElem_swap]
            rw [hswap]
            have hk_a' : k < (a'.set (2 * hole + 1 + 1).toNat x
                (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hright) (ha'.symm ▸ hsz_le))).size := by
              rw [Array.size_set, ha']; exact hk
            change (a'.set (2 * hole + 1 + 1).toNat x _)[k]'hk_a' = _
            simp only [b, a', Array.uset_eq_set, Array.getElem_set, t2.1, t1.1]
            by_cases hk1 : k = hole.toNat
            · subst hk1
              simp only [show 2 * hole.toNat + 1 + 1 ≠ hole.toNat by omega, ↓reduceIte]
              have hi : ∀ (i1 i2 : Nat) (heq : i1 = i2) (h1 : i1 < a.size) (h2 : i2 < a.size),
                  a[i1]'h1 = a[i2]'h2 := by intro i1 i2 heq; subst heq; intro _ _; rfl
              exact (hi _ _ (by rw [t2.1, t1.1]) _ _).trans hbr.symm
            · by_cases hk2 : k = 2 * hole.toNat + 1 + 1
              · subst hk2
                simp only [show 2 * hole.toNat + 1 + 1 ≠ hole.toNat by omega, ↓reduceIte]
                exact hbh.symm
              · simp only [hk1, hk2, Ne.symm hk1, Ne.symm hk2, ↓reduceIte]
                exact (hget_b k (by rw [ha]; exact hk) hk (by omega)).symm
          rw [hrec]
        · have hlt_xr' : ¬ (ord.compare x (GetElem.getElem a (2 * hole + 1 + 1).toNat hright_a)).isLT = true := hlt_xr
          simp only [hcmp, hlt_xr', Bool.false_eq_true, ↓reduceIte]
          apply Vector.ext; intro k hk
          change (a.uset hole x hhole_a)[k]'(by rw [Array.uset_eq_set, Array.size_set]; exact ha.symm ▸ hk) =
            (a.set hole.toNat x hhole_a)[k]'(by rw [Array.size_set]; exact ha.symm ▸ hk)
          simp only [Array.uset_eq_set]
      · have hmc_eq : maxChildGen (ord := ord) b ⟨hole.toNat, hhole_n⟩ = some ⟨2 * hole.toNat + 1, hleft_n⟩ := by
          unfold maxChildGen; dsimp +zeta only
          rw [dite_eq_left hleft_n, dite_eq_left hright_n]
          dsimp only [Array.uget] at hcmp
          rw [hbl, hbr]
          simp only [hcmp, Bool.false_eq_true, ↓reduceIte]
        rw [heapifyDownGen_some (ord := ord) b ⟨hole.toNat, hhole_n⟩ _ hmc_eq]
        dsimp +zeta only
        simp only [Fin.getElem_fin, hbh, hbl]
        dsimp only [Array.uget] at hcmp ⊢
        by_cases hlt_xl : (ord.compare x (a.uget (2 * hole + 1) hleft_a)).isLT = true
        · have hlt_xl' : (ord.compare x (GetElem.getElem a (2 * hole + 1).toNat hleft_a)).isLT = true := hlt_xl
          simp only [hcmp, hlt_xl', Bool.false_eq_true, ↓reduceIte]
          let a' := a.uset hole (GetElem.getElem a (2 * hole + 1).toNat hleft_a)
            (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hhole) hsz_a)
          have ha' : a'.size = n := by simp [a', Array.uset_eq_set, ha]
          rw [siftDownGen_go_eq_heapifyDownGen (ord := ord) a' ha' sz hsz hsmall x (2 * hole + 1) hleft]
          have hfin : (⟨(2 * hole + 1).toNat, t1.1 ▸ hleft_n⟩ : Fin n) =
              ⟨2 * hole.toNat + 1, hleft_n⟩ := Fin.ext t1.1
          rw [hfin]
          have hrec : (⟨a'.set (2 * hole + 1).toNat x
              (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hleft) (ha'.symm ▸ hsz_le)),
              by simp [ha']⟩ : Vector α n) =
              b.swap hole.toNat (2 * hole.toNat + 1) hhole_n hleft_n := by
            apply Vector.ext; intro k hk
            have hswap : (b.swap hole.toNat (2 * hole.toNat + 1) hhole_n hleft_n)[k]'hk =
                if k = hole.toNat then b[2 * hole.toNat + 1]'hleft_n
                else if k = 2 * hole.toNat + 1 then b[hole.toNat]'hhole_n
                else b[k]'hk := by
              simp only [Vector.getElem_swap]
            rw [hswap]
            have hk_a' : k < (a'.set (2 * hole + 1).toNat x
                (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hleft) (ha'.symm ▸ hsz_le))).size := by
              rw [Array.size_set, ha']; exact hk
            change (a'.set (2 * hole + 1).toNat x _)[k]'hk_a' = _
            simp only [b, a', Array.uset_eq_set, Array.getElem_set, t1.1]
            by_cases hk1 : k = hole.toNat
            · subst hk1
              simp only [show 2 * hole.toNat + 1 ≠ hole.toNat by omega, ↓reduceIte]
              have hi : ∀ (i1 i2 : Nat) (heq : i1 = i2) (h1 : i1 < a.size) (h2 : i2 < a.size),
                  a[i1]'h1 = a[i2]'h2 := by intro i1 i2 heq; subst heq; intro _ _; rfl
              exact (hi (2 * hole.toNat + 1) (2 * hole + 1).toNat t1.1.symm _ _).trans hbl.symm
            · by_cases hk2 : k = 2 * hole.toNat + 1
              · subst hk2
                simp only [show 2 * hole.toNat + 1 ≠ hole.toNat by omega, ↓reduceIte]
                exact hbh.symm
              · simp only [hk1, hk2, Ne.symm hk1, Ne.symm hk2, ↓reduceIte]
                exact (hget_b k (by rw [ha]; exact hk) hk (by omega)).symm
          rw [hrec]
        · have hlt_xl' : ¬ (ord.compare x (GetElem.getElem a (2 * hole + 1).toNat hleft_a)).isLT = true := hlt_xl
          simp only [hcmp, hlt_xl', Bool.false_eq_true, ↓reduceIte]
          apply Vector.ext; intro k hk
          change (a.uset hole x hhole_a)[k]'(by rw [Array.uset_eq_set, Array.size_set]; exact ha.symm ▸ hk) =
            (a.set hole.toNat x hhole_a)[k]'(by rw [Array.size_set]; exact ha.symm ▸ hk)
          simp only [Array.uset_eq_set]
    · have t2 := usize_add_one hsmall hleft
      have hnot_right_n : ¬ (2 * hole.toNat + 1 + 1 < n) := by
        intro hlt; apply hright
        exact USize.lt_iff_toNat_lt.mpr (by rw [t2.1, t1.1]; omega)
      simp only [hright, ↓reduceDIte]
      have hmc_eq : maxChildGen (ord := ord) b ⟨hole.toNat, hhole_n⟩ = some ⟨2 * hole.toNat + 1, hleft_n⟩ := by
        unfold maxChildGen; dsimp +zeta only
        rw [dite_eq_left hleft_n, dite_eq_right hnot_right_n]
      rw [heapifyDownGen_some (ord := ord) b ⟨hole.toNat, hhole_n⟩ _ hmc_eq]
      dsimp +zeta only
      simp only [Fin.getElem_fin, hbh, hbl]
      dsimp only [Array.uget]
      by_cases hlt_xl : (ord.compare x (GetElem.getElem a (2 * hole + 1).toNat hleft_a)).isLT = true
      · simp only [hlt_xl, ↓reduceIte]
        let a' := a.uset hole (GetElem.getElem a (2 * hole + 1).toNat hleft_a)
          (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hhole) hsz_a)
        have ha' : a'.size = n := by simp [a', Array.uset_eq_set, ha]
        rw [siftDownGen_go_eq_heapifyDownGen (ord := ord) a' ha' sz hsz hsmall x (2 * hole + 1) hleft]
        have hfin : (⟨(2 * hole + 1).toNat, t1.1 ▸ hleft_n⟩ : Fin n) =
            ⟨2 * hole.toNat + 1, hleft_n⟩ := Fin.ext t1.1
        rw [hfin]
        have hrec : (⟨a'.set (2 * hole + 1).toNat x
            (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hleft) (ha'.symm ▸ hsz_le)),
            by simp [ha']⟩ : Vector α n) =
            b.swap hole.toNat (2 * hole.toNat + 1) hhole_n hleft_n := by
          apply Vector.ext; intro k hk
          have hswap : (b.swap hole.toNat (2 * hole.toNat + 1) hhole_n hleft_n)[k]'hk =
              if k = hole.toNat then b[2 * hole.toNat + 1]'hleft_n
              else if k = 2 * hole.toNat + 1 then b[hole.toNat]'hhole_n
              else b[k]'hk := by
            simp only [Vector.getElem_swap]
          rw [hswap]
          have hk_a' : k < (a'.set (2 * hole + 1).toNat x
              (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hleft) (ha'.symm ▸ hsz_le))).size := by
            rw [Array.size_set, ha']; exact hk
          change (a'.set (2 * hole + 1).toNat x _)[k]'hk_a' = _
          simp only [b, a', Array.uset_eq_set, Array.getElem_set, t1.1]
          by_cases hk1 : k = hole.toNat
          · subst hk1
            simp only [show 2 * hole.toNat + 1 ≠ hole.toNat by omega, ↓reduceIte]
            have hi : ∀ (i1 i2 : Nat) (heq : i1 = i2) (h1 : i1 < a.size) (h2 : i2 < a.size),
                a[i1]'h1 = a[i2]'h2 := by intro i1 i2 heq; subst heq; intro _ _; rfl
            exact (hi (2 * hole.toNat + 1) (2 * hole + 1).toNat t1.1.symm _ _).trans hbl.symm
          · by_cases hk2 : k = 2 * hole.toNat + 1
            · subst hk2
              simp only [show 2 * hole.toNat + 1 ≠ hole.toNat by omega, ↓reduceIte]
              exact hbh.symm
            · simp only [hk1, hk2, Ne.symm hk1, Ne.symm hk2, ↓reduceIte]
              exact (hget_b k (by rw [ha]; exact hk) hk (by omega)).symm
        rw [hrec]
      · simp only [hlt_xl, Bool.false_eq_true, ↓reduceIte]
        apply Vector.ext; intro k hk
        change (a.uset hole x hhole_a)[k]'(by rw [Array.uset_eq_set, Array.size_set]; exact ha.symm ▸ hk) =
          (a.set hole.toNat x hhole_a)[k]'(by rw [Array.size_set]; exact ha.symm ▸ hk)
        simp only [Array.uset_eq_set]
  · have t1 := usize_two_mul_add_one hsmall hhole
    have hnot_left_n : ¬ (2 * hole.toNat + 1 < n) := by
      intro hlt; apply hleft
      exact USize.lt_iff_toNat_lt.mpr (by rw [t1.1]; omega)
    have hmc_eq : maxChildGen (ord := ord) b ⟨hole.toNat, hhole_n⟩ = none := by
      unfold maxChildGen; dsimp +zeta only
      rw [dite_eq_right hnot_left_n]
    simp only [hleft, ↓reduceDIte]
    rw [heapifyDownGen_none (ord := ord) b ⟨hole.toNat, hhole_n⟩ hmc_eq]
    apply Vector.ext; intro k hk
    rfl
termination_by sz.toNat - hole.toNat
decreasing_by
  · apply Nat.sub_lt_sub_left (USize.lt_iff_toNat_lt.mp hhole)
    rw [t2.1, t1.1]; omega
  · apply Nat.sub_lt_sub_left (USize.lt_iff_toNat_lt.mp hhole)
    rw [t1.1]; omega
  · apply Nat.sub_lt_sub_left (USize.lt_iff_toNat_lt.mp hhole)
    rw [t1.1]; omega

private theorem siftDownGen_eq_heapifyDownGen [ord : Ord α] {n : Nat} (v : Vector α n)
    (sz : USize) (hsz : sz.toNat = n) (hsmall : sz.toNat < 2 ^ 30)
    (x : α) (i : USize) (hi : i < sz) :
    siftDownGen (ord := ord) v sz (Nat.le_of_eq hsz) hsmall x i hi =
      heapifyDownGen (ord := ord) ⟨v.toArray.set i.toNat x
        (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hi) (v.size_toArray.symm ▸ Nat.le_of_eq hsz)),
        by simp⟩ (⟨i.toNat, hsz ▸ USize.lt_iff_toNat_lt.mp hi⟩ : Fin n) :=
  siftDownGen_go_eq_heapifyDownGen (ord := ord) v.toArray v.size_toArray sz hsz hsmall x i hi

private theorem siftDownGen_go_congr [ord : Ord α] {n1 n2 : Nat}
    (a1 : Array α) (a2 : Array α) (ha1 : a1.size = n1) (ha2 : a2.size = n2)
    (sz : USize) (hsz1 : sz.toNat ≤ n1) (hsz2 : sz.toNat ≤ n2)
    (hsmall : sz.toNat < 2 ^ 30) (x : α) (hole : USize) (hhole : hole < sz)
    (hagree : ∀ j (hj : j < sz.toNat),
      a1[j]'(Nat.lt_of_lt_of_le hj (ha1.symm ▸ hsz1)) =
      a2[j]'(Nat.lt_of_lt_of_le hj (ha2.symm ▸ hsz2))) :
    ∀ k (hk : k < sz.toNat),
      (siftDownGen.go (ord := ord) sz hsz1 hsmall x a1 ha1 hole hhole).toArray[k]'(by
        have := (siftDownGen.go (ord := ord) sz hsz1 hsmall x a1 ha1 hole hhole).size_toArray
        exact Nat.lt_of_lt_of_le hk (this.symm ▸ hsz1)) =
      (siftDownGen.go (ord := ord) sz hsz2 hsmall x a2 ha2 hole hhole).toArray[k]'(by
        have := (siftDownGen.go (ord := ord) sz hsz2 hsmall x a2 ha2 hole hhole).size_toArray
        exact Nat.lt_of_lt_of_le hk (this.symm ▸ hsz2)) := by
  intro k hk
  unfold siftDownGen.go
  dsimp +zeta only
  have hsz_a1 : sz.toNat ≤ a1.size := ha1.symm ▸ hsz1
  have hsz_a2 : sz.toNat ≤ a2.size := ha2.symm ▸ hsz2
  have hhole_a1 : hole.toNat < a1.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hhole) hsz_a1
  have hhole_a2 : hole.toNat < a2.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hhole) hsz_a2
  by_cases hleft : 2 * hole + 1 < sz
  · have t1 := usize_two_mul_add_one hsmall hhole
    have hleft_a1 : (2 * hole + 1 : USize).toNat < a1.size :=
      Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hleft) hsz_a1
    have hleft_a2 : (2 * hole + 1 : USize).toNat < a2.size :=
      Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hleft) hsz_a2
    simp only [hleft, ↓reduceDIte]
    have hgl : a1[(2 * hole + 1).toNat]'hleft_a1 = a2[(2 * hole + 1).toNat]'hleft_a2 := by
      have := hagree (2 * hole + 1).toNat (USize.lt_iff_toNat_lt.mp hleft)
      simpa [t1.1] using this
    by_cases hright : 2 * hole + 1 + 1 < sz
    · have t2 := usize_add_one hsmall hleft
      have hright_a1 : (2 * hole + 1 + 1 : USize).toNat < a1.size :=
        Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hright) hsz_a1
      have hright_a2 : (2 * hole + 1 + 1 : USize).toNat < a2.size :=
        Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hright) hsz_a2
      simp only [hright, ↓reduceDIte]
      have hgr : a1[(2 * hole + 1 + 1).toNat]'hright_a1 = a2[(2 * hole + 1 + 1).toNat]'hright_a2 := by
        have := hagree (2 * hole + 1 + 1).toNat (USize.lt_iff_toNat_lt.mp hright)
        simpa [t2.1, t1.1] using this
      by_cases hcmp : (ord.compare (a1.uget (2 * hole + 1) hleft_a1) (a1.uget (2 * hole + 1 + 1) hright_a1)).isLT = true
      · have hcmp2 : (ord.compare (a2.uget (2 * hole + 1) hleft_a2) (a2.uget (2 * hole + 1 + 1) hright_a2)).isLT = true := by
          dsimp only [Array.uget] at hcmp ⊢; rw [← hgl, ← hgr]; exact hcmp
        simp only [hcmp, hcmp2, ↓reduceIte]
        by_cases hlt_r : (ord.compare x (a1.uget (2 * hole + 1 + 1) hright_a1)).isLT = true
        · have hlt_r2 : (ord.compare x (a2.uget (2 * hole + 1 + 1) hright_a2)).isLT = true := by
            dsimp only [Array.uget] at hlt_r ⊢; rw [← hgr]; exact hlt_r
          simp only [hlt_r, hlt_r2, ↓reduceIte]
          let a1' := a1.uset hole (a1.uget (2 * hole + 1 + 1) hright_a1) hhole_a1
          let a2' := a2.uset hole (a2.uget (2 * hole + 1 + 1) hright_a2) hhole_a2
          have ha1' : a1'.size = n1 := by simp [a1', Array.uset_eq_set, ha1]
          have ha2' : a2'.size = n2 := by simp [a2', Array.uset_eq_set, ha2]
          have hagree' : ∀ j (hj : j < sz.toNat),
              a1'[j]'(Nat.lt_of_lt_of_le hj (ha1'.symm ▸ hsz1)) =
              a2'[j]'(Nat.lt_of_lt_of_le hj (ha2'.symm ▸ hsz2)) := by
            intro j hj
            have hj1 : j < a1'.size := Nat.lt_of_lt_of_le hj (ha1'.symm ▸ hsz1)
            have hj2 : j < a2'.size := Nat.lt_of_lt_of_le hj (ha2'.symm ▸ hsz2)
            change a1'[j]'hj1 = a2'[j]'hj2
            simp only [a1', a2', Array.uset_eq_set, Array.getElem_set]
            split
            · next heq => subst heq; exact hgr
            · exact hagree j hj
          exact siftDownGen_go_congr (ord := ord) a1' a2' ha1' ha2' sz hsz1 hsz2 hsmall x (2 * hole + 1 + 1) hright hagree' k hk
        · have hlt_r2 : ¬ (ord.compare x (a2.uget (2 * hole + 1 + 1) hright_a2)).isLT = true := by
            dsimp only [Array.uget] at hlt_r ⊢; rw [← hgr]; exact hlt_r
          simp only [hlt_r, hlt_r2, Bool.false_eq_true, ↓reduceIte]
          have hk1 : k < (a1.uset hole x hhole_a1).size := by rw [Array.uset_eq_set, Array.size_set]; exact Nat.lt_of_lt_of_le hk hsz_a1
          have hk2 : k < (a2.uset hole x hhole_a2).size := by rw [Array.uset_eq_set, Array.size_set]; exact Nat.lt_of_lt_of_le hk hsz_a2
          change (a1.uset hole x hhole_a1)[k]'hk1 = (a2.uset hole x hhole_a2)[k]'hk2
          simp only [Array.uset_eq_set, Array.getElem_set]
          split
          · rfl
          · exact hagree k hk
      · have hcmp2 : ¬ (ord.compare (a2.uget (2 * hole + 1) hleft_a2) (a2.uget (2 * hole + 1 + 1) hright_a2)).isLT = true := by
          dsimp only [Array.uget] at hcmp ⊢; rw [← hgl, ← hgr]; exact hcmp
        simp only [hcmp, hcmp2, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt_l : (ord.compare x (a1.uget (2 * hole + 1) hleft_a1)).isLT = true
        · have hlt_l2 : (ord.compare x (a2.uget (2 * hole + 1) hleft_a2)).isLT = true := by
            dsimp only [Array.uget] at hlt_l ⊢; rw [← hgl]; exact hlt_l
          simp only [hlt_l, hlt_l2, ↓reduceIte]
          let a1' := a1.uset hole (a1.uget (2 * hole + 1) hleft_a1) hhole_a1
          let a2' := a2.uset hole (a2.uget (2 * hole + 1) hleft_a2) hhole_a2
          have ha1' : a1'.size = n1 := by simp [a1', Array.uset_eq_set, ha1]
          have ha2' : a2'.size = n2 := by simp [a2', Array.uset_eq_set, ha2]
          have hagree' : ∀ j (hj : j < sz.toNat),
              a1'[j]'(Nat.lt_of_lt_of_le hj (ha1'.symm ▸ hsz1)) =
              a2'[j]'(Nat.lt_of_lt_of_le hj (ha2'.symm ▸ hsz2)) := by
            intro j hj
            have hj1 : j < a1'.size := Nat.lt_of_lt_of_le hj (ha1'.symm ▸ hsz1)
            have hj2 : j < a2'.size := Nat.lt_of_lt_of_le hj (ha2'.symm ▸ hsz2)
            change a1'[j]'hj1 = a2'[j]'hj2
            simp only [a1', a2', Array.uset_eq_set, Array.getElem_set]
            split
            · next heq => subst heq; exact hgl
            · exact hagree j hj
          exact siftDownGen_go_congr (ord := ord) a1' a2' ha1' ha2' sz hsz1 hsz2 hsmall x (2 * hole + 1) hleft hagree' k hk
        · have hlt_l2 : ¬ (ord.compare x (a2.uget (2 * hole + 1) hleft_a2)).isLT = true := by
            dsimp only [Array.uget] at hlt_l ⊢; rw [← hgl]; exact hlt_l
          simp only [hlt_l, hlt_l2, Bool.false_eq_true, ↓reduceIte]
          have hk1 : k < (a1.uset hole x hhole_a1).size := by rw [Array.uset_eq_set, Array.size_set]; exact Nat.lt_of_lt_of_le hk hsz_a1
          have hk2 : k < (a2.uset hole x hhole_a2).size := by rw [Array.uset_eq_set, Array.size_set]; exact Nat.lt_of_lt_of_le hk hsz_a2
          change (a1.uset hole x hhole_a1)[k]'hk1 = (a2.uset hole x hhole_a2)[k]'hk2
          simp only [Array.uset_eq_set, Array.getElem_set]
          split
          · rfl
          · exact hagree k hk
    · simp only [hright, ↓reduceDIte]
      by_cases hlt_l : (ord.compare x (a1.uget (2 * hole + 1) hleft_a1)).isLT = true
      · have hlt_l2 : (ord.compare x (a2.uget (2 * hole + 1) hleft_a2)).isLT = true := by
          dsimp only [Array.uget] at hlt_l ⊢; rw [← hgl]; exact hlt_l
        simp only [hlt_l, hlt_l2, ↓reduceIte]
        let a1' := a1.uset hole (a1.uget (2 * hole + 1) hleft_a1) hhole_a1
        let a2' := a2.uset hole (a2.uget (2 * hole + 1) hleft_a2) hhole_a2
        have ha1' : a1'.size = n1 := by simp [a1', Array.uset_eq_set, ha1]
        have ha2' : a2'.size = n2 := by simp [a2', Array.uset_eq_set, ha2]
        have hagree' : ∀ j (hj : j < sz.toNat),
            a1'[j]'(Nat.lt_of_lt_of_le hj (ha1'.symm ▸ hsz1)) =
            a2'[j]'(Nat.lt_of_lt_of_le hj (ha2'.symm ▸ hsz2)) := by
          intro j hj
          have hj1 : j < a1'.size := Nat.lt_of_lt_of_le hj (ha1'.symm ▸ hsz1)
          have hj2 : j < a2'.size := Nat.lt_of_lt_of_le hj (ha2'.symm ▸ hsz2)
          change a1'[j]'hj1 = a2'[j]'hj2
          simp only [a1', a2', Array.uset_eq_set, Array.getElem_set]
          split
          · next heq => subst heq; exact hgl
          · exact hagree j hj
        exact siftDownGen_go_congr (ord := ord) a1' a2' ha1' ha2' sz hsz1 hsz2 hsmall x (2 * hole + 1) hleft hagree' k hk
      · have hlt_l2 : ¬ (ord.compare x (a2.uget (2 * hole + 1) hleft_a2)).isLT = true := by
          dsimp only [Array.uget] at hlt_l ⊢; rw [← hgl]; exact hlt_l
        simp only [hlt_l, hlt_l2, Bool.false_eq_true, ↓reduceIte]
        have hk1 : k < (a1.uset hole x hhole_a1).size := by rw [Array.uset_eq_set, Array.size_set]; exact Nat.lt_of_lt_of_le hk hsz_a1
        have hk2 : k < (a2.uset hole x hhole_a2).size := by rw [Array.uset_eq_set, Array.size_set]; exact Nat.lt_of_lt_of_le hk hsz_a2
        change (a1.uset hole x hhole_a1)[k]'hk1 = (a2.uset hole x hhole_a2)[k]'hk2
        simp only [Array.uset_eq_set, Array.getElem_set]
        split
        · rfl
        · exact hagree k hk
  · simp only [hleft, ↓reduceDIte]
    have hk1 : k < (a1.uset hole x hhole_a1).size := by rw [Array.uset_eq_set, Array.size_set]; exact Nat.lt_of_lt_of_le hk hsz_a1
    have hk2 : k < (a2.uset hole x hhole_a2).size := by rw [Array.uset_eq_set, Array.size_set]; exact Nat.lt_of_lt_of_le hk hsz_a2
    change (a1.uset hole x hhole_a1)[k]'hk1 = (a2.uset hole x hhole_a2)[k]'hk2
    simp only [Array.uset_eq_set, Array.getElem_set]
    split
    · rfl
    · exact hagree k hk
termination_by sz.toNat - hole.toNat
decreasing_by
  · apply Nat.sub_lt_sub_left (USize.lt_iff_toNat_lt.mp hhole)
    rw [t2.1, t1.1]; omega
  · apply Nat.sub_lt_sub_left (USize.lt_iff_toNat_lt.mp hhole)
    rw [t1.1]; omega
  · apply Nat.sub_lt_sub_left (USize.lt_iff_toNat_lt.mp hhole)
    rw [t1.1]; omega

private theorem siftDownGen_go_extract [ord : Ord α] {n : Nat}
    (a : Array α) (ha : a.size = n) (sz : USize) (hsz : sz.toNat ≤ n)
    (hsmall : sz.toNat < 2 ^ 30) (x : α) (hole : USize) (hhole : hole < sz) :
    ∀ k (hk : k < sz.toNat),
      (siftDownGen.go (ord := ord) sz hsz hsmall x a ha hole hhole).toArray[k]'(by
        have := (siftDownGen.go (ord := ord) sz hsz hsmall x a ha hole hhole).size_toArray
        exact Nat.lt_of_lt_of_le hk (this.symm ▸ hsz)) =
      (siftDownGen.go (ord := ord) sz (Nat.le_refl _) hsmall x (a.extract 0 sz.toNat)
        (by simp [Nat.min_eq_left (ha.symm ▸ hsz)]) hole hhole).toArray[k]'(by
        have := (siftDownGen.go (ord := ord) sz (Nat.le_refl _) hsmall x (a.extract 0 sz.toNat)
          (by simp [Nat.min_eq_left (ha.symm ▸ hsz)]) hole hhole).size_toArray
        exact Nat.lt_of_lt_of_le hk (this.symm ▸ Nat.le_refl _)) :=
  siftDownGen_go_congr (ord := ord) a (a.extract 0 sz.toNat) ha (by simp [Nat.min_eq_left (ha.symm ▸ hsz)])
    sz hsz (Nat.le_refl _) hsmall x hole hhole (fun _ _ => by simp [Array.getElem_extract])

/-- Hole-sinking sift-up using unboxed `USize` indices and a single `Array.uset` per level. -/
@[specialize]
def siftUpGen [ord : Ord α] {n : Nat} (v : Vector α n)
    (hsmall : n < 2 ^ 30) (x : α) (i : USize) (hi : i.toNat < n) : Vector α n :=
  go v.toArray v.size_toArray i hi
where
  /-- Tail-recursive inner loop for `siftUpGen`. -/
  @[specialize]
  go (a : Array α) (ha : a.size = n) (hole : USize) (hhole : hole.toNat < n) : Vector α n :=
    if h0 : hole = 0 then
      ⟨a.uset 0 x (ha.symm ▸ Nat.lt_of_le_of_lt (Nat.zero_le _) hhole), by simp [Array.uset_eq_set, ha]⟩
    else
      have hsm_h : hole.toNat < 2 ^ 30 := Nat.lt_trans hhole hsmall
      have tp := usize_parent_of_small hsm_h h0
      have hp : ((hole - 1) >>> 1).toNat < n :=
        Nat.lt_trans (USize.lt_iff_toNat_lt.mp tp.2) hhole
      let ap := a.uget ((hole - 1) >>> 1) (ha.symm ▸ hp)
      if (ord.compare ap x).isLT then
        let a' := a.uset hole ap (ha.symm ▸ hhole)
        go a' (by simp [a', Array.uset_eq_set, ha]) ((hole - 1) >>> 1) hp
      else
        ⟨a.uset hole x (ha.symm ▸ hhole), by simp [Array.uset_eq_set, ha]⟩
  termination_by hole.toNat
  decreasing_by exact USize.lt_iff_toNat_lt.mp tp.2

private theorem heapifyUpGen_eq_succ [ord : Ord α] {n : Nat} (a : Vector α n)
    {m : Nat} (hm : m + 1 < n) (hj : m / 2 < n) (f : Fin n) (hf : (⟨m + 1, hm⟩ : Fin n) = f) :
    heapifyUpGen (ord := ord) a f =
      if (ord.compare (a[m / 2]'hj) (a[f.1]'f.2)).isLT then
        heapifyUpGen (ord := ord) (a.swap f.1 (m / 2) f.2 hj) ⟨m / 2, hj⟩
      else a := by
  subst hf; simp only [heapifyUpGen]

private theorem siftUpGen_go_eq_heapifyUpGen [ord : Ord α] {n : Nat}
    (a : Array α) (ha : a.size = n) (hsmall : n < 2 ^ 30)
    (x : α) (hole : USize) (hhole : hole.toNat < n) :
    siftUpGen.go (ord := ord) hsmall x a ha hole hhole =
      heapifyUpGen (ord := ord) ⟨a.set hole.toNat x (ha.symm ▸ hhole), by simp [ha]⟩ ⟨hole.toNat, hhole⟩ := by
  unfold siftUpGen.go
  by_cases h0 : hole = 0
  · subst h0
    rw [dite_eq_left rfl]
    have hgen0 : ∀ (w : Vector α n) (f : Fin n), f.1 = 0 → heapifyUpGen (ord := ord) w f = w := by
      intro w ⟨iv, hi⟩ hiv
      cases iv with
      | zero => rw [heapifyUpGen]
      | succ _ => simp at hiv
    rw [hgen0 _ _ (USize.toNat_zero)]
    apply Vector.ext; intro k hk
    simp [Array.uset_eq_set, Array.getElem_set]
  · rw [dite_eq_right h0]
    have hsm_h : hole.toNat < 2 ^ 30 := Nat.lt_trans hhole hsmall
    have tp := usize_parent_of_small hsm_h h0
    have hpos : 1 ≤ hole.toNat :=
      Nat.pos_of_ne_zero (fun h => h0 (USize.toNat_inj.mp (by simpa using h)))
    have hp : ((hole - 1) >>> 1).toNat < n := Nat.lt_trans (USize.lt_iff_toNat_lt.mp tp.2) hhole
    have hne_p : ((hole - 1) >>> 1).toNat ≠ hole.toNat := by rw [tp.1]; omega
    have hp_a : ((hole - 1) >>> 1).toNat < a.size := ha.symm ▸ hp
    have hhole_a : hole.toNat < a.size := ha.symm ▸ hhole
    have hp_a' : ((hole - 1) >>> 1).toNat < (a.set hole.toNat x hhole_a).size := by
      rw [Array.size_set]; exact hp_a
    have hget_p : a.uget ((hole - 1) >>> 1) hp_a =
        (a.set hole.toNat x hhole_a)[((hole - 1) >>> 1).toNat]'hp_a' := by
      dsimp only [Array.uget]
      exact (Array.getElem_set_ne hhole_a hp_a (Ne.symm hne_p)).symm
    have hh_s : hole.toNat < (a.set hole.toNat x hhole_a).size := by
      rw [Array.size_set]; exact hhole_a
    have hget_h : (a.set hole.toNat x hhole_a)[hole.toNat]'hh_s = x := by
      simp
    obtain ⟨m, hm⟩ : ∃ m, hole.toNat = m + 1 := ⟨hole.toNat - 1, by omega⟩
    have hm_n : m + 1 < n := hm ▸ hhole
    have hdiv_eq : (hole.toNat - 1) / 2 = m / 2 := by rw [hm]; rfl
    have hp_eq : ((hole - 1) >>> 1).toNat = m / 2 := by rw [tp.1, hdiv_eq]
    have hj_n : m / 2 < n := hp_eq ▸ hp
    have hj_a : m / 2 < (a.set hole.toNat x hhole_a).size := by rw [Array.size_set]; exact ha.symm ▸ hj_n
    have hm_a : m + 1 < (a.set hole.toNat x hhole_a).size := by rw [Array.size_set]; exact ha.symm ▸ hm_n
    have hcase_eq : (ord.compare (a.uget ((hole - 1) >>> 1) hp_a) x).isLT =
        (ord.compare ((a.set hole.toNat x hhole_a)[m / 2]'hj_a) ((a.set hole.toNat x hhole_a)[m + 1]'hm_a)).isLT := by
      dsimp only [Array.uget] at hget_p ⊢
      simp only [hp_eq, ← hm, hget_h] at hget_p ⊢
      exact congrArg (fun z => (ord.compare z x).isLT) hget_p
    by_cases hlt : (ord.compare (a.uget ((hole - 1) >>> 1) hp_a) x).isLT = true
    · simp only [hlt, ↓reduceIte]
      have hlt' : (ord.compare ((a.set hole.toNat x hhole_a)[m / 2]'hj_a) ((a.set hole.toNat x hhole_a)[m + 1]'hm_a)).isLT = true := by
        rw [← hcase_eq]; exact hlt
      have hfin : (⟨m + 1, hm_n⟩ : Fin n) = ⟨hole.toNat, hhole⟩ := Fin.ext hm.symm
      rw [heapifyUpGen_eq_succ (ord := ord) ⟨a.set hole.toNat x hhole_a, by simp [ha]⟩ hm_n hj_n ⟨hole.toNat, hhole⟩ hfin]
      let vSet : Vector α n := ⟨a.set hole.toNat x hhole_a, by simp [ha]⟩
      have hsw_eq : vSet.swap hole.toNat (m / 2) hhole hj_n =
          vSet.swap (m + 1) (m / 2) hm_n hj_n := by
        have hsw_get : ∀ (i1 i2 : Nat) (h1 : i1 < n) (h2 : i2 < n), i1 = i2 →
            vSet.swap i1 (m / 2) h1 hj_n = vSet.swap i2 (m / 2) h2 hj_n := by
          intro i1 i2 h1 h2 hii; subst hii; rfl
        exact hsw_get hole.toNat (m + 1) hhole hm_n hm
      have hrhs_ite : (if (ord.compare (GetElem.getElem vSet (m / 2) hj_n)
            (GetElem.getElem vSet hole.toNat hhole)).isLT = true then
          heapifyUpGen (ord := ord) (vSet.swap hole.toNat (m / 2) hhole hj_n) ⟨m / 2, hj_n⟩
        else vSet) =
          heapifyUpGen (ord := ord) (vSet.swap (m + 1) (m / 2) hm_n hj_n) ⟨m / 2, hj_n⟩ := by
        have hlt'' : (ord.compare (GetElem.getElem vSet (m / 2) hj_n) (GetElem.getElem vSet hole.toNat hhole)).isLT = true := by
          have hget_m : (a.set hole.toNat x hhole_a)[hole.toNat]'hh_s = (a.set hole.toNat x hhole_a)[m + 1]'hm_a := by
            simp only [← hm]
          change (ord.compare ((a.set hole.toNat x hhole_a)[m / 2]'hj_a) ((a.set hole.toNat x hhole_a)[hole.toNat]'hh_s)).isLT = true
          rw [hget_m]; exact hlt'
        simp only [hlt'', ↓reduceIte, hsw_eq]
      change _ = if (ord.compare (GetElem.getElem vSet (m / 2) hj_n)
            (GetElem.getElem vSet hole.toNat hhole)).isLT = true then
          heapifyUpGen (ord := ord) (vSet.swap hole.toNat (m / 2) hhole hj_n) ⟨m / 2, hj_n⟩
        else vSet
      rw [hrhs_ite]
      let a' := a.uset hole (a.uget ((hole - 1) >>> 1) hp_a) hhole_a
      have ha' : a'.size = n := by simp [a', Array.uset_eq_set, ha]
      have hp_a' : ((hole - 1) >>> 1).toNat < a'.size := by rw [ha']; exact hp
      rw [siftUpGen_go_eq_heapifyUpGen (ord := ord) a' ha' hsmall x ((hole - 1) >>> 1) hp]
      have hfin_p : (⟨((hole - 1) >>> 1).toNat, hp_eq ▸ hp⟩ : Fin n) = ⟨m / 2, hj_n⟩ := Fin.ext hp_eq
      rw [hfin_p]
      have hrec : (⟨a'.set ((hole - 1) >>> 1).toNat x hp_a', by simp [ha']⟩ : Vector α n) =
          vSet.swap (m + 1) (m / 2) hm_n hj_n := by
        apply Vector.ext; intro k hk
        have hswap : (vSet.swap (m + 1) (m / 2) hm_n hj_n)[k]'hk =
            if k = m + 1 then vSet[m / 2]'hj_n
            else if k = m / 2 then vSet[m + 1]'hm_n
            else vSet[k]'hk := by
          simp only [Vector.getElem_swap]
        rw [hswap]
        have hk_a' : k < (a'.set ((hole - 1) >>> 1).toNat x hp_a').size := by
          rw [Array.size_set, ha']; exact hk
        change (a'.set ((hole - 1) >>> 1).toNat x hp_a')[k]'hk_a' = _
        have hvSet : ∀ (j : Nat) (hj : j < n),
            vSet[j]'hj = (a.set hole.toNat x hhole_a)[j]'(by rw [Array.size_set]; exact ha.symm ▸ hj) :=
          fun _ _ => rfl
        simp only [hvSet, a', Array.uset_eq_set, Array.getElem_set, hm]
        by_cases hk1 : k = m + 1
        · subst hk1
          have hget_p' : (a.set hole.toNat x hhole_a)[((hole - 1) >>> 1).toNat]'(by rw [Array.size_set]; exact hp_a) =
              (a.set hole.toNat x hhole_a)[m / 2]'hj_a := by
            have hi : ∀ (i1 i2 : Nat) (hi : i1 = i2) (h1 : i1 < (a.set hole.toNat x hhole_a).size)
                (h2 : i2 < (a.set hole.toNat x hhole_a).size),
                (a.set hole.toNat x hhole_a)[i1]'h1 = (a.set hole.toNat x hhole_a)[i2]'h2 := by
              intro i1 i2 hi; subst hi; intro h1 h2; rfl
            exact hi _ _ hp_eq _ _
          have hgp : a[((hole - 1) >>> 1).toNat]'hp_a = (a.set hole.toNat x hhole_a)[m / 2]'hj_a :=
            hget_p.trans hget_p'
          have hgp' : (a.set hole.toNat x hhole_a)[m / 2]'hj_a = a[m / 2]'(by rw [ha]; exact hj_n) := by
            simp [Array.getElem_set, hm, show m + 1 ≠ m / 2 by omega]
          simp only [show ((hole - 1) >>> 1).toNat ≠ m + 1 by omega, show m + 1 ≠ m / 2 by omega, ↓reduceIte]
          dsimp only [Array.uget]
          exact hgp.trans hgp'
        · by_cases hk2 : k = m / 2
          · subst hk2
            have hp_eq' : ((hole - 1) >>> 1).toNat = m / 2 := hp_eq
            simp only [hp_eq', show m / 2 ≠ m + 1 by omega, ↓reduceIte]
          · have hk3 : ((hole - 1) >>> 1).toNat ≠ k := by omega
            have hk1' : m + 1 ≠ k := Ne.symm hk1
            simp only [hk1, hk2, hk3, hk1', ↓reduceIte]
      rw [hrec]
    · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
      have hnot' : ¬ (ord.compare ((a.set hole.toNat x hhole_a)[m / 2]'hj_a)
          ((a.set hole.toNat x hhole_a)[m + 1]'hm_a)).isLT = true :=
        fun h => hlt (by rw [hcase_eq]; exact h)
      have hfin : (⟨m + 1, hm_n⟩ : Fin n) = ⟨hole.toNat, hhole⟩ := Fin.ext hm.symm
      rw [heapifyUpGen_eq_succ (ord := ord) ⟨a.set hole.toNat x hhole_a, by simp [ha]⟩ hm_n hj_n ⟨hole.toNat, hhole⟩ hfin]
      have hnot'' : ¬ (ord.compare (GetElem.getElem (⟨a.set hole.toNat x hhole_a, by simp [ha]⟩ : Vector α n) (m / 2) hj_n)
          (GetElem.getElem (⟨a.set hole.toNat x hhole_a, by simp [ha]⟩ : Vector α n) hole.toNat hhole)).isLT = true := by
        have hget_m : (a.set hole.toNat x hhole_a)[hole.toNat]'hh_s = (a.set hole.toNat x hhole_a)[m + 1]'hm_a := by
          simp only [← hm]
        change ¬ (ord.compare ((a.set hole.toNat x hhole_a)[m / 2]'hj_a) ((a.set hole.toNat x hhole_a)[hole.toNat]'hh_s)).isLT = true
        rw [hget_m]; exact hnot'
      simp only [hnot'', Bool.false_eq_true, ↓reduceIte]
      apply Vector.ext; intro k hk
      have h1 : (a.uset hole x hhole_a)[k]'(by rw [Array.uset_eq_set, Array.size_set]; exact ha.symm ▸ hk) =
          (a.set hole.toNat x hhole_a)[k]'(by rw [Array.size_set]; exact ha.symm ▸ hk) := by
        simp only [Array.uset_eq_set]
      exact h1
termination_by hole.toNat
decreasing_by exact USize.lt_iff_toNat_lt.mp tp.2

/-- Fast `USize` loop for `mkHeap`. -/
@[specialize]
def mkHeapLoopFast [ord : Ord α] {n : Nat} (v : Vector α n)
    (sz : USize) (hsz : sz.toNat = n) (hsmall : n < 2 ^ 30)
    (i : USize) (hi : i ≤ sz) : Vector α n :=
  if h0 : i = 0 then v
  else
    have hi_sm : i.toNat < 2 ^ 30 := by
      have := USize.le_iff_toNat_le.mp hi; omega
    have tp := usize_pred_of_small hi_sm h0
    have hlast_lt : (i - 1).toNat < sz.toNat :=
      Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp tp.2) (USize.le_iff_toNat_le.mp hi)
    have hlast_n : (i - 1).toNat < n := hsz ▸ hlast_lt
    let x := v.toArray.uget (i - 1) (v.size_toArray.symm ▸ hlast_n)
    let v' := siftDownGen (ord := ord) v sz (Nat.le_of_eq hsz) (hsz.symm ▸ hsmall) x (i - 1)
      (USize.lt_iff_toNat_lt.mpr hlast_lt)
    mkHeapLoopFast (ord := ord) v' sz hsz hsmall (i - 1) (USize.le_of_lt (USize.lt_iff_toNat_lt.mpr hlast_lt))
termination_by i.toNat
decreasing_by exact USize.lt_iff_toNat_lt.mp tp.2

private theorem mkHeapLoopFast_eq_gen [ord : Ord α] {n : Nat} (v : Vector α n)
    (sz : USize) (hsz : sz.toNat = n) (hsmall : n < 2 ^ 30) (i : USize) (hi : i ≤ sz) :
    mkHeapLoopFast (ord := ord) v sz hsz hsmall i hi =
      mkHeapLoopGen (ord := ord) i.toNat v (hsz ▸ USize.le_iff_toNat_le.mp hi) := by
  unfold mkHeapLoopFast
  by_cases h0 : i = 0
  · rw [dite_eq_left h0]
    have hi0 : i.toNat = 0 := by rw [h0]; rfl
    have hloop0 : ∀ (m : Nat) (hm : m = 0) (w : Vector α n) (hw : m ≤ n),
        mkHeapLoopGen (ord := ord) m w hw = w := by
      intro m hm w hw; subst hm; rfl
    exact (hloop0 i.toNat hi0 v _).symm
  · split
    · next h => exact absurd h h0
    · have hi_sm : i.toNat < 2 ^ 30 := by have := USize.le_iff_toNat_le.mp hi; omega
      have tp := usize_pred_of_small hi_sm h0
      have hlast_lt : (i - 1).toNat < sz.toNat :=
        Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp tp.2) (USize.le_iff_toNat_le.mp hi)
      have hlast_n : (i - 1).toNat < n := hsz ▸ hlast_lt
      obtain ⟨m, hm⟩ : ∃ m, i.toNat = m + 1 := ⟨i.toNat - 1, by
        have : 1 ≤ i.toNat := Nat.pos_of_ne_zero (fun h => h0 (USize.toNat_inj.mp (by simpa using h)))
        omega⟩
      have hsub_n : (i - 1).toNat = m := by rw [tp.1, hm]; omega
      have hloop_succ : ∀ (j k : Nat) (hk : j = k + 1) (w : Vector α n) (hw : j ≤ n),
          mkHeapLoopGen (ord := ord) j w hw =
            mkHeapLoopGen (ord := ord) k
              (heapifyDownGen (ord := ord) w ⟨k, Nat.lt_of_succ_le (by omega : k + 1 ≤ n)⟩)
              (Nat.le_trans (Nat.le_succ k) (by omega)) := by
        intro j k hk w hw; subst hk; rfl
      rw [hloop_succ i.toNat m hm v (hsz ▸ USize.le_iff_toNat_le.mp hi)]
      have hrec_eq : ∀ (k1 k2 : Nat) (hk : k1 = k2) (w1 w2 : Vector α n) (hw1 : k1 ≤ n) (hw2 : k2 ≤ n),
          w1 = w2 →
          mkHeapLoopGen (ord := ord) k1 w1 hw1 = mkHeapLoopGen (ord := ord) k2 w2 hw2 := by
        intro k1 k2 hk w1 w2 hw1 hw2 hww; subst hk; subst hww; rfl
      rw [mkHeapLoopFast_eq_gen (ord := ord) _ sz hsz hsmall (i - 1) (USize.le_of_lt (USize.lt_iff_toNat_lt.mpr hlast_lt))]
      refine hrec_eq (i - 1).toNat m hsub_n _ _ _ _ ?_
      rw [siftDownGen_eq_heapifyDownGen (ord := ord) (x := v.toArray.uget (i - 1) (v.size_toArray.symm ▸ hlast_n))
        v sz hsz (hsz.symm ▸ hsmall) (i - 1) (USize.lt_iff_toNat_lt.mpr hlast_lt)]
      have hvec_eq : ∀ (x y : Vector α n), x.toArray = y.toArray → x = y := by
        intro x y h; cases x; cases y; simp_all
      have hlast_v : (i - 1).toNat < v.toArray.size := by rw [v.size_toArray]; exact hlast_n
      have hvec : (⟨v.toArray.set (i - 1).toNat (v.toArray.uget (i - 1) hlast_v) hlast_v,
          by simp⟩ : Vector α n) = v := by
        apply hvec_eq
        apply Array.ext
        · simp
        · intro k hk1 hk2
          simp only [Vector.getElem_toArray, Array.getElem_set]
          split
          · next h => subst h; rfl
          · rfl
      have hgen_congr : ∀ (w1 w2 : Vector α n) (i1 i2 : Fin n),
          w1 = w2 → i1.1 = i2.1 →
          heapifyDownGen (ord := ord) w1 i1 = heapifyDownGen (ord := ord) w2 i2 := by
        intro w1 w2 i1 i2 hw hi; rw [hw, Fin.ext hi]
      refine hgen_congr _ _ _ ⟨m, Nat.lt_of_succ_le (by omega : m + 1 ≤ n)⟩ hvec ?_
      simp [hsub_n]
termination_by i.toNat
decreasing_by exact USize.lt_iff_toNat_lt.mp tp.2

/-- Fast `USize` extraction loop for `toSortedArray` and `Array.heapSort`. -/
@[specialize]
def extractSortedGen [ord : Ord α] {n : Nat} (v : Vector α n)
    (sz : USize) (hsz : sz.toNat ≤ n) (hsmall : sz.toNat < 2 ^ 30) (hpos : 0 < sz)
    (out : Array α) : Array α :=
  if h1 : sz ≤ 1 then
    out.push (v.toArray.uget 0 (v.size_toArray.symm ▸ Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hpos) hsz))
  else
    have hne0 : sz ≠ 0 := fun h => by
      have : (0 : USize).toNat < sz.toNat := USize.lt_iff_toNat_lt.mp hpos
      have : sz.toNat = 0 := by rw [h]; rfl
      omega
    have tp := usize_pred_of_small hsmall hne0
    have hlast : sz - 1 < sz := tp.2
    have h0' : (0 : USize) < sz - 1 := by
      have hnot : ¬ (sz.toNat ≤ 1) := fun h => h1 (USize.le_iff_toNat_le.mpr (by simpa using h))
      exact USize.lt_iff_toNat_lt.mpr (by rw [USize.toNat_zero, tp.1]; omega)
    have h0_sz : (0 : USize) < sz :=
      USize.lt_iff_toNat_lt.mpr (Nat.lt_trans (USize.lt_iff_toNat_lt.mp h0') (USize.lt_iff_toNat_lt.mp hlast))
    let a := v.toArray
    have ha : a.size = n := v.size_toArray
    have hsz_a : sz.toNat ≤ a.size := ha.symm ▸ hsz
    let m := a.uget 0 (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h0_sz) hsz_a)
    let x := a.uget (sz - 1) (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hlast) hsz_a)
    let a1 : Vector α n :=
      ⟨a.uset (sz - 1) m (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hlast) hsz_a),
        by simp [a, Array.uset_eq_set, ha]⟩
    have hlast_n : (sz - 1).toNat ≤ n := Nat.le_trans (Nat.le_of_lt (USize.lt_iff_toNat_lt.mp hlast)) hsz
    have hlast_sm : (sz - 1).toNat < 2 ^ 30 := Nat.lt_trans (USize.lt_iff_toNat_lt.mp hlast) hsmall
    let v' := siftDownGen (ord := ord) a1 (sz - 1) hlast_n hlast_sm x 0 h0'
    extractSortedGen (ord := ord) v' (sz - 1) hlast_n hlast_sm h0' (out.push m)
termination_by sz.toNat
decreasing_by exact USize.lt_iff_toNat_lt.mp tp.2

private theorem extractSortedGen_eq_loop [ord : Ord α] {n : Nat} (v : Vector α n)
    (sz : USize) (hsz : sz.toNat ≤ n) (hsmall : sz.toNat < 2 ^ 30) (hpos : 0 < sz)
    (out : Array α) :
    extractSortedGen (ord := ord) v sz hsz hsmall hpos out =
      toSortedArrayLoopGen (ord := ord) sz.toNat
        ⟨v.toArray.extract 0 sz.toNat, by simp [Nat.min_eq_left hsz]⟩ out := by
  unfold extractSortedGen
  split
  · rename_i h1
    have hsz1 : sz.toNat = 1 := by
      have hle : sz.toNat ≤ 1 := by simpa using USize.le_iff_toNat_le.mp h1
      have hpos' : 0 < sz.toNat := USize.lt_iff_toNat_lt.mp hpos
      omega
    have hloop1 : ∀ (m : Nat) (hm : m = 1) (a : Vector α m),
        toSortedArrayLoopGen (ord := ord) m a out = out.push (a[0]'(by omega)) := by
      intro m hm a; subst hm; simp only [toSortedArrayLoopGen]; simp
    rw [hloop1 sz.toNat hsz1]
    congr 1
    simp [Array.getElem_extract, Array.uget]
  · rename_i hnot1
    have hne0 : sz ≠ 0 := fun h => by
      have : (0 : USize).toNat < sz.toNat := USize.lt_iff_toNat_lt.mp hpos
      have : sz.toNat = 0 := by rw [h]; rfl
      omega
    have tp := usize_pred_of_small hsmall hne0
    have hlast : sz - 1 < sz := tp.2
    have h0' : (0 : USize) < sz - 1 := by
      have hnot : ¬ (sz.toNat ≤ 1) := fun h => hnot1 (USize.le_iff_toNat_le.mpr (by simpa using h))
      exact USize.lt_iff_toNat_lt.mpr (by rw [USize.toNat_zero, tp.1]; omega)
    have h0_sz : (0 : USize) < sz :=
      USize.lt_iff_toNat_lt.mpr (Nat.lt_trans (USize.lt_iff_toNat_lt.mp h0') (USize.lt_iff_toNat_lt.mp hlast))
    let a := v.toArray
    have ha : a.size = n := v.size_toArray
    have hsz_a : sz.toNat ≤ a.size := ha.symm ▸ hsz
    let m := a.uget 0 (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h0_sz) hsz_a)
    let x := a.uget (sz - 1) (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hlast) hsz_a)
    let a1 : Vector α n :=
      ⟨a.uset (sz - 1) m (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hlast) hsz_a),
        by simp [a, Array.uset_eq_set, ha]⟩
    have hlast_n : (sz - 1).toNat ≤ n := Nat.le_trans (Nat.le_of_lt (USize.lt_iff_toNat_lt.mp hlast)) hsz
    have hlast_sm : (sz - 1).toNat < 2 ^ 30 := Nat.lt_trans (USize.lt_iff_toNat_lt.mp hlast) hsmall
    let v' := siftDownGen (ord := ord) a1 (sz - 1) hlast_n hlast_sm x 0 h0'
    rw [extractSortedGen_eq_loop (ord := ord) v' (sz - 1) hlast_n hlast_sm h0' (out.push m)]
    obtain ⟨k, hk⟩ : ∃ k, sz.toNat = k + 1 := ⟨sz.toNat - 1, by
      have : 1 ≤ sz.toNat := Nat.pos_of_ne_zero (fun h => hne0 (USize.toNat_inj.mp (by simpa using h)))
      omega⟩
    have hsub_n : (sz - 1).toNat = k := by rw [tp.1, hk]; omega
    have h0_lt : 0 < k := by have := USize.lt_iff_toNat_lt.mp h0'; omega
    have hloop_succ : ∀ (m : Nat) (hm : m = k + 1) (b : Vector α m) (o : Array α),
        toSortedArrayLoopGen (ord := ord) m b o =
          if h0 : 0 < k then
            toSortedArrayLoopGen (ord := ord) k
              ⟨(heapifyDownGen (ord := ord) ((hm.symm ▸ b : Vector α (k + 1)).swap 0 k (Nat.zero_lt_succ k) (Nat.lt_succ_self k) |>.pop) ⟨0, h0⟩).toArray,
                by simp⟩ (o.push (b[0]'(by omega)))
          else o.push (b[0]'(by omega)) := by
      intro m hm b o; subst hm; simp only [toSortedArrayLoopGen]
    rw [hloop_succ sz.toNat hk]
    simp only [h0_lt, ↓reduceDIte]
    have hm_eq : m = ((⟨a.extract 0 sz.toNat, by simp [a, Nat.min_eq_left hsz]⟩ : Vector α sz.toNat))[0]'(by omega) := by
      simp [m, a, Array.getElem_extract, Array.uget]
    have hstep : ∀ (k1 k2 : Nat) (hk12 : k1 = k2) (w1 : Vector α k1) (w2 : Vector α k2),
        (∀ idx (h1 : idx < k1) (h2 : idx < k2), w1[idx]'h1 = w2[idx]'h2) →
        toSortedArrayLoopGen (ord := ord) k1 w1 (out.push m) = toSortedArrayLoopGen (ord := ord) k2 w2 (out.push m) := by
      intro k1 k2 hk12; subst hk12; intro w1 w2 hww
      have hv : w1 = w2 := by apply Vector.ext; intro i hi; exact hww i hi hi
      rw [hv]
    rw [← hm_eq]
    apply hstep (sz - 1).toNat k hsub_n
    intro idx hidx1 hidx_k
    have h1 := siftDownGen_go_extract (ord := ord) a1.toArray (by simp [a1, Array.uset_eq_set, ha])
      (sz - 1) hlast_n hlast_sm x 0 h0' idx (by rw [hsub_n]; exact hidx_k)
    have hext1_sz : (a1.toArray.extract 0 (sz - 1).toNat).size = (sz - 1).toNat := by
      simp [a1, Array.uset_eq_set]; omega
    let vExt : Vector α (sz - 1).toNat := ⟨a1.toArray.extract 0 (sz - 1).toNat, hext1_sz⟩
    let f0 : Fin (sz - 1).toNat := ⟨(0 : USize).toNat, USize.lt_iff_toNat_lt.mp h0'⟩
    have h2 : siftDownGen (ord := ord) vExt (sz - 1) (Nat.le_refl _) hlast_sm x 0 h0' =
        heapifyDownGen (ord := ord) ⟨vExt.toArray.set (0 : USize).toNat x
          (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h0') (vExt.size_toArray.symm ▸ Nat.le_refl _)),
          by simp⟩ f0 :=
      siftDownGen_go_eq_heapifyDownGen (ord := ord) vExt.toArray vExt.size_toArray (sz - 1) rfl hlast_sm x 0 h0'
    have hmin_sz : min sz.toNat a.size = sz.toNat := Nat.min_eq_left hsz_a
    let vBase : Vector α (k + 1) := ⟨a.extract 0 sz.toNat, by
      rw [Array.size_extract, hmin_sz, Nat.sub_zero]; omega⟩
    have hsz_sw : (vBase.swap 0 k (Nat.zero_lt_succ k) (Nat.lt_succ_self k)).toArray.size = k + 1 := by
      rw [Vector.size_toArray]
    let vPop : Vector α k := ⟨(vBase.swap 0 k (Nat.zero_lt_succ k) (Nat.lt_succ_self k)).toArray.pop, by
      rw [Array.size_pop, hsz_sw]; omega⟩
    have hcast_eq : ∀ (m : Nat) (hm : m = k + 1) (w : Vector α m) (w' : Vector α (k + 1)),
        w'.toArray = w.toArray → (hm.symm ▸ w : Vector α (k + 1)) = w' := by
      intro m hm; subst hm; intro w w' h
      exact Vector.ext fun j hj => by
        have h1 : j < w'.toArray.size := by rw [w'.size_toArray]; exact hj
        have h2 : j < w.toArray.size := by rw [w.size_toArray]; exact hj
        have hg : ∀ (xs ys : Array α) (hxy : xs = ys) (i : Nat) (hx : i < xs.size) (hy : i < ys.size),
            xs[i]'hx = ys[i]'hy := by intro xs ys hxy; subst hxy; intro _ _ _; rfl
        exact ((@Vector.getElem_toArray _ _ w' j h1).symm.trans
          ((hg w'.toArray w.toArray h j h1 (by rw [← h]; exact h1)).trans (@Vector.getElem_toArray _ _ w j h2))).symm
    have harr_eq : (siftDownGen (ord := ord) vExt (sz - 1) (Nat.le_refl _) hlast_sm x 0 h0').toArray =
        (heapifyDownGen (ord := ord) (vBase.swap 0 k (Nat.zero_lt_succ k) (Nat.lt_succ_self k) |>.pop) ⟨0, h0_lt⟩).toArray := by
      rw [h2]
      have hstep_eq : ∀ (m1 m2 : Nat) (hm12 : m1 = m2) (w1 : Vector α m1) (w2 : Vector α m2)
          (i1 : Fin m1) (i2 : Fin m2),
          (∀ j (hj1 : j < m1) (hj2 : j < m2), w1[j]'hj1 = w2[j]'hj2) →
          i1.1 = i2.1 →
          (heapifyDownGen (ord := ord) w1 i1).toArray = (heapifyDownGen (ord := ord) w2 i2).toArray := by
        intro m1 m2 hm12; subst hm12; intro w1 w2 i1 i2 hw hi
        have hv : w1 = w2 := Vector.ext fun j hj => hw j hj hj
        have hf : i1 = i2 := Fin.ext hi
        rw [hv, hf]
      refine hstep_eq (sz - 1).toNat k hsub_n
        ⟨vExt.toArray.set (0 : USize).toNat x
          (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h0') (vExt.size_toArray.symm ▸ Nat.le_refl _)),
          by simp⟩
        vPop f0 ⟨0, h0_lt⟩ ?_ (by simp [f0])
      intro j hj1 hj2
      have ha1 : a1.toArray.size = n := by simp [a1, Array.uset_eq_set, ha]
      have h0_vext : (0 : USize).toNat < vExt.toArray.size := by
        rw [vExt.size_toArray]; exact USize.lt_iff_toNat_lt.mp h0'
      have hj1_vext : j < vExt.toArray.size := by rw [vExt.size_toArray]; exact hj1
      have hrhs : vPop[j]'hj2 =
          if j = 0 then vBase[k]'(Nat.lt_succ_self k)
          else if j = k then vBase[0]'(Nat.zero_lt_succ k)
          else vBase[j]'(by omega) := by
        change (vBase.swap 0 k (Nat.zero_lt_succ k) (Nat.lt_succ_self k)).toArray.pop[j]'(by
          rw [Array.size_pop, hsz_sw]; omega) = _
        rw [Array.getElem_pop]
        simp only [Vector.getElem_toArray, Vector.getElem_swap]
      rw [hrhs]
      by_cases hj0 : j = 0
      · subst hj0
        rw [ite_eq_left rfl]
        have hj1_set : 0 < (vExt.toArray.set (0 : USize).toNat x h0_vext).size := by
          rw [Array.size_set]; exact h0_vext
        have hlhs0 : (⟨vExt.toArray.set (0 : USize).toNat x h0_vext,
            by simp⟩ : Vector α (sz - 1).toNat)[0]'hj1 = x := by
          change (vExt.toArray.set (0 : USize).toNat x h0_vext)[0]'hj1_set = x
          simp [USize.toNat_zero]
        rw [hlhs0]
        have hrhs0 : vBase[k]'(Nat.lt_succ_self k) = a[k]'(by rw [ha]; omega) := by
          change (a.extract 0 sz.toNat)[k]'(by rw [Array.size_extract, hmin_sz, Nat.sub_zero]; omega) = _
          rw [Array.getElem_extract]; simp
        rw [hrhs0]
        simp [x, Array.uget, hsub_n]
      · rw [ite_eq_right hj0]
        have hj1_set : j < (vExt.toArray.set (0 : USize).toNat x h0_vext).size := by
          rw [Array.size_set]; exact hj1_vext
        have hlhs_ne : (⟨vExt.toArray.set (0 : USize).toNat x h0_vext,
            by simp⟩ : Vector α (sz - 1).toNat)[j]'hj1 =
            (a1.toArray.extract 0 (sz - 1).toNat)[j]'(by rw [hext1_sz]; exact hj1) := by
          change (vExt.toArray.set (0 : USize).toNat x h0_vext)[j]'hj1_set = _
          rw [Array.getElem_set_ne h0_vext hj1_vext (by rw [USize.toNat_zero]; exact Ne.symm hj0)]
        rw [hlhs_ne]
        by_cases hjlast : j = k
        · subst hjlast
          rw [ite_eq_left rfl]
          have hlhs_k : (a1.toArray.extract 0 (sz - 1).toNat)[j]'(by rw [hext1_sz]; exact hj1) =
              a1.toArray[j]'(by rw [ha1]; omega) := by
            simp [Array.getElem_extract, hsub_n]
          rw [hlhs_k]
          have hrhs0 : vBase[0]'(Nat.zero_lt_succ j) = a[0]'(by rw [ha]; omega) := by
            change (a.extract 0 sz.toNat)[0]'(by rw [Array.size_extract, hmin_sz, Nat.sub_zero]; omega) = _
            rw [Array.getElem_extract]
          rw [hrhs0]
          simp [a1, Array.uset_eq_set, ← hsub_n, m]
        · rw [ite_eq_right hjlast]
          have hne_last : (sz - 1).toNat ≠ j := by omega
          have hrhsj : vBase[j]'(by omega) = a[j]'(by rw [ha]; omega) := by
            change (a.extract 0 sz.toNat)[j]'(by rw [Array.size_extract, hmin_sz, Nat.sub_zero]; omega) = _
            rw [Array.getElem_extract]; simp
          rw [hrhsj]
          simp only [a1, Array.uset_eq_set, Array.getElem_extract, Array.getElem_set, Nat.zero_add,
            hne_last, ↓reduceIte]
    have hget_fin : ∀ (xs ys : Array α) (hxy : xs = ys) (i : Nat) (hx : i < xs.size) (hy : i < ys.size),
        xs[i]'hx = ys[i]'hy := by
      intro xs ys hxy; subst hxy; intro i hx hy; rfl
    have hbase_eq : (hk.symm ▸ (⟨v.toArray.extract 0 sz.toNat, by
        rw [Array.size_extract, Nat.min_eq_left (ha.symm ▸ hsz), Nat.sub_zero]⟩ : Vector α sz.toNat) : Vector α (k + 1)) =
        vBase := hcast_eq sz.toNat hk _ vBase rfl
    rw [hbase_eq]
    have h1_arr : idx < (⟨v'.toArray.extract 0 (sz - 1).toNat, by
        rw [Array.size_extract, Nat.min_eq_left (by rw [v'.size_toArray]; exact hlast_n),
          Nat.sub_zero]⟩ : Vector α (sz - 1).toNat).toArray.size := by
      rw [Array.size_extract, Nat.min_eq_left (by rw [v'.size_toArray]; exact hlast_n),
        Nat.sub_zero]
      exact hidx1
    have h2_arr : idx < (⟨(heapifyDownGen (ord := ord) (vBase.swap 0 k (Nat.zero_lt_succ k) (Nat.lt_succ_self k) |>.pop) ⟨0, h0_lt⟩).toArray, by simp⟩ : Vector α k).toArray.size := by
      have hsz_hd := (heapifyDownGen (ord := ord) (vBase.swap 0 k (Nat.zero_lt_succ k) (Nat.lt_succ_self k) |>.pop) ⟨0, h0_lt⟩).size_toArray
      exact Nat.lt_of_lt_of_eq hidx_k hsz_hd.symm
    have hlt_n : idx < n := Nat.lt_of_lt_of_le hidx1 hlast_n
    have hsz_go : (siftDownGen.go (ord := ord) (sz - 1) hlast_n hlast_sm x a1.toArray (by simp [a1, Array.uset_eq_set, ha]) 0 h0').toArray.size = n :=
      (siftDownGen.go (ord := ord) (sz - 1) hlast_n hlast_sm x a1.toArray (by simp [a1, Array.uset_eq_set, ha]) 0 h0').size_toArray
    have hv'_eq : v'.toArray =
        (siftDownGen.go (ord := ord) (sz - 1) hlast_n hlast_sm x a1.toArray (by simp [a1, Array.uset_eq_set, ha]) 0 h0').toArray := by
      dsimp only [v', siftDownGen]
    have hlhs_eq : (⟨v'.toArray.extract 0 (sz - 1).toNat, by
        rw [Array.size_extract, Nat.min_eq_left (by rw [v'.size_toArray]; exact hlast_n),
          Nat.sub_zero]⟩ : Vector α (sz - 1).toNat).toArray[idx]'h1_arr =
        (siftDownGen.go (ord := ord) (sz - 1) hlast_n hlast_sm x a1.toArray (by simp [a1, Array.uset_eq_set, ha]) 0 h0').toArray[idx]'(Nat.lt_of_lt_of_eq hlt_n hsz_go.symm) := by
      change (v'.toArray.extract 0 (sz - 1).toNat)[idx]'h1_arr = _
      rw [Array.getElem_extract]
      simp only [Nat.zero_add]
      exact hget_fin v'.toArray _ hv'_eq idx (by rw [v'.size_toArray]; exact hlt_n) (Nat.lt_of_lt_of_eq hlt_n hsz_go.symm)
    exact hlhs_eq.trans
      ((h1.trans (hget_fin _ _ harr_eq idx _ _)).trans (@Vector.getElem_toArray _ _ _ idx h2_arr))
termination_by sz.toNat
decreasing_by exact USize.lt_iff_toNat_lt.mp tp.2

/-! ## Fallback implementations (for arrays with size `≥ 2 ^ 30`) -/

private def heapifyDownFallback [Ord α] (a : Vector α sz) (i : Fin sz) : Vector α sz :=
  match h : maxChild a i with
  | none => a
  | some j =>
    have : i < j := maxChild_gt h
    if compare a[i] a[j] |>.isLT then
      heapifyDownFallback (a.swap i j) j
    else a
termination_by sz - i
decreasing_by have := maxChild_gt h; omega

private def heapifyUpFallback [Ord α] (a : Vector α sz) (i : Fin sz) : Vector α sz :=
  match i with
  | ⟨0, _⟩ => a
  | ⟨i' + 1, hi⟩ =>
    let j := i' / 2
    if compare a[j] a[i' + 1] |>.isLT then
      heapifyUpFallback (a.swap (i' + 1) j hi (by get_elem_tactic)) ⟨j, by get_elem_tactic⟩
    else a

private def mkHeapFallback [Ord α] (a : Vector α sz) : Vector α sz :=
  loop (sz / 2) a (Nat.div_le_self ..)
where
  loop : (i : Nat) → (a : Vector α sz) → i ≤ sz → Vector α sz
  | 0, a, _ => a
  | i + 1, a, h =>
    let a' := heapifyDownFallback a ⟨i, Nat.lt_of_succ_le h⟩
    loop i a' (Nat.le_trans (Nat.le_succ _) h)

/-- Fast runtime implementation of `BinaryHeap.heapifyDown`. -/
@[specialize]
def heapifyDownFast [Ord α] (a : Vector α sz) (i : Fin sz) : Vector α sz :=
  if hsmall : sz < 2 ^ 30 then
    let szu : USize := USize.ofNatLT sz (usize_lt_of_lt_pow30 hsmall)
    have hsz : szu.toNat = sz := by simp [szu]
    let iu : USize := USize.ofNatLT i.1 (Nat.lt_trans i.2 (usize_lt_of_lt_pow30 hsmall))
    have hi : iu < szu := USize.lt_iff_toNat_lt.mpr (by simp [iu, hsz, i.2])
    let x := a.toArray.uget iu (a.size_toArray.symm ▸ i.2)
    siftDownGen a szu (Nat.le_of_eq hsz) (hsz.symm ▸ hsmall) x iu hi
  else
    heapifyDownFallback a i

/-- Fast runtime implementation of `BinaryHeap.heapifyUp`. -/
@[specialize]
def heapifyUpFast [Ord α] (a : Vector α sz) (i : Fin sz) : Vector α sz :=
  if hsmall : sz < 2 ^ 30 then
    let iu : USize := USize.ofNatLT i.1 (Nat.lt_trans i.2 (usize_lt_of_lt_pow30 hsmall))
    let x := a.toArray.uget iu (a.size_toArray.symm ▸ i.2)
    siftUpGen a hsmall x iu (by simp [iu, i.2])
  else
    heapifyUpFallback a i

/-- Fast runtime implementation of `BinaryHeap.mkHeap`. -/
@[specialize]
def mkHeapFast [Ord α] (a : Vector α sz) : Vector α sz :=
  if hsmall : sz < 2 ^ 30 then
    let szu : USize := USize.ofNatLT sz (usize_lt_of_lt_pow30 hsmall)
    have hsz : szu.toNat = sz := by simp [szu]
    mkHeapLoopFast a szu hsz hsmall (szu >>> 1)
      (USize.le_iff_toNat_le.mpr (by rw [usize_shr1]; exact Nat.div_le_self _ _))
  else
    mkHeapFallback a

private theorem heapifyDown_none [Ord α] {n : Nat} (a : Vector α n) (i : Fin n)
    (h : maxChild a i = none) : heapifyDown a i = a := by
  rw [heapifyDown]
  split
  · rfl
  · rename_i j hj; rw [h] at hj; contradiction

private theorem heapifyDown_some [Ord α] {n : Nat} (a : Vector α n) (i j : Fin n)
    (h : maxChild a i = some j) :
    heapifyDown a i = if (compare a[i] a[j]).isLT then heapifyDown (a.swap i j) j else a := by
  rw [heapifyDown]
  split
  · rename_i hn; rw [h] at hn; contradiction
  · rename_i j' hj
    rw [h] at hj
    have hjj := Option.some.inj hj
    subst hjj
    rfl

private theorem heapifyDownFallback_none [Ord α] {n : Nat} (a : Vector α n) (i : Fin n)
    (h : maxChild a i = none) : heapifyDownFallback a i = a := by
  rw [heapifyDownFallback]
  split
  · rfl
  · rename_i j hj; rw [h] at hj; contradiction

private theorem heapifyDownFallback_some [Ord α] {n : Nat} (a : Vector α n) (i j : Fin n)
    (h : maxChild a i = some j) :
    heapifyDownFallback a i = if (compare a[i] a[j]).isLT then heapifyDownFallback (a.swap i j) j else a := by
  rw [heapifyDownFallback]
  split
  · rename_i hn; rw [h] at hn; contradiction
  · rename_i j' hj
    rw [h] at hj
    have hjj := Option.some.inj hj
    subst hjj
    rfl

private theorem heapifyDown_eq_fallback [Ord α] {sz : Nat} (a : Vector α sz) (i : Fin sz) :
    heapifyDown a i = heapifyDownFallback a i := by
  cases hmc : maxChild a i with
  | none =>
    rw [heapifyDown_none a i hmc, heapifyDownFallback_none a i hmc]
  | some j =>
    have hij : i < j := maxChild_gt hmc
    rw [heapifyDown_some a i j hmc, heapifyDownFallback_some a i j hmc]
    cases hc : compare a[i.1] a[j.1]
    · exact heapifyDown_eq_fallback (a.swap i j) j
    · rfl
    · rfl
termination_by sz - i.1
decreasing_by have := maxChild_gt hmc; omega

private theorem heapifyDown_eq_gen [inst : Ord α] {sz : Nat} (a : Vector α sz) (i : Fin sz) :
    heapifyDown a i = heapifyDownGen (ord := inst) a i := by
  cases hmc : maxChild a i with
  | none =>
    rw [heapifyDown_none a i hmc,
      heapifyDownGen_none (ord := inst) a i (by simpa [maxChild, maxChildGen, Ord.compare] using hmc)]
  | some j =>
    have hij : i < j := maxChild_gt hmc
    rw [heapifyDown_some a i j hmc,
      heapifyDownGen_some (ord := inst) a i j (by simpa [maxChild, maxChildGen, Ord.compare] using hmc)]
    cases hc : compare a[i.1] a[j.1]
    · exact heapifyDown_eq_gen (a.swap i j) j
    · rfl
    · rfl
termination_by sz - i.1
decreasing_by have := maxChild_gt hmc; omega

@[csimp] theorem heapifyDown_eq : @heapifyDown = @heapifyDownFast := by
  apply funext; intro α
  apply funext; intro sz
  apply funext; intro inst
  apply funext; intro a
  apply funext; intro i
  unfold heapifyDownFast
  dsimp only
  split
  · rename_i hsmall
    rw [heapifyDown_eq_gen (inst := inst) a i]
    let szu : USize := USize.ofNatLT sz (usize_lt_of_lt_pow30 hsmall)
    have hsz : szu.toNat = sz := by simp [szu]
    let iu : USize := USize.ofNatLT i.1 (Nat.lt_trans i.2 (usize_lt_of_lt_pow30 hsmall))
    have hi : iu < szu := USize.lt_iff_toNat_lt.mpr (by simp [iu, hsz, i.2])
    rw [siftDownGen_eq_heapifyDownGen (ord := inst) a szu hsz
      (hsz.symm ▸ hsmall) (a.toArray.uget iu (a.size_toArray.symm ▸ i.2)) iu hi]
    have hvec_eq : ∀ (x y : Vector α sz), x.toArray = y.toArray → x = y := by
      intro x y h; cases x; cases y; simp_all
    have hvec : (⟨a.toArray.set iu.toNat (a.toArray.uget iu (a.size_toArray.symm ▸ i.2))
        (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hi) (a.size_toArray.symm ▸ Nat.le_of_eq hsz)),
        by simp⟩ : Vector α sz) = a := by
      apply hvec_eq
      apply Array.ext
      · simp
      · intro k hk1 hk2
        simp only [Vector.getElem_toArray, Array.getElem_set, Array.uget]
        split
        · next h => subst h; rfl
        · rfl
    have hfin : (⟨iu.toNat, hsz ▸ USize.lt_iff_toNat_lt.mp hi⟩ : Fin sz) = i :=
      Fin.ext (by simp [iu])
    rw [hvec]
    exact congrArg (heapifyDownGen (ord := inst) a) hfin
  · exact heapifyDown_eq_fallback a i

private theorem heapifyUp_eq_gen [inst : Ord α] {sz : Nat} (a : Vector α sz) (i : Fin sz) :
    heapifyUp a i = heapifyUpGen (ord := inst) a i := by
  match i with
  | ⟨0, _⟩ => unfold heapifyUp heapifyUpGen; rfl
  | ⟨i' + 1, hi⟩ =>
    unfold heapifyUp heapifyUpGen
    dsimp only
    cases hc : compare a[i' / 2] a[i' + 1]
    · exact heapifyUp_eq_gen (a.swap (i' + 1) (i' / 2) hi (by get_elem_tactic)) ⟨i' / 2, by get_elem_tactic⟩
    · rfl
    · rfl
termination_by i.1
decreasing_by exact Nat.lt_succ_of_le (Nat.div_le_self i' 2)

private theorem heapifyUp_eq_fallback [Ord α] {sz : Nat} (a : Vector α sz) (i : Fin sz) :
    heapifyUp a i = heapifyUpFallback a i := by
  match i with
  | ⟨0, _⟩ => unfold heapifyUp heapifyUpFallback; rfl
  | ⟨i' + 1, hi⟩ =>
    unfold heapifyUp heapifyUpFallback
    dsimp only
    cases hc : compare a[i' / 2] a[i' + 1]
    · exact heapifyUp_eq_fallback (a.swap (i' + 1) (i' / 2) hi (by get_elem_tactic)) ⟨i' / 2, by get_elem_tactic⟩
    · rfl
    · rfl
termination_by i.1
decreasing_by exact Nat.lt_succ_of_le (Nat.div_le_self i' 2)

@[csimp] theorem heapifyUp_eq : @heapifyUp = @heapifyUpFast := by
  apply funext; intro α
  apply funext; intro sz
  apply funext; intro inst
  apply funext; intro a
  apply funext; intro i
  unfold heapifyUpFast
  dsimp only
  split
  · rename_i hsmall
    let iu : USize := USize.ofNatLT i.1 (Nat.lt_trans i.2 (usize_lt_of_lt_pow30 hsmall))
    let x := a.toArray.uget iu (a.size_toArray.symm ▸ i.2)
    unfold siftUpGen
    rw [siftUpGen_go_eq_heapifyUpGen (ord := inst) a.toArray a.size_toArray hsmall x iu
      (by simp [iu, i.2])]
    have hvec_eq : ∀ (x y : Vector α sz), x.toArray = y.toArray → x = y := by
      intro x y h; cases x; cases y; simp_all
    have hvec : (⟨a.toArray.set iu.toNat x (a.size_toArray.symm ▸ (by simp [iu, i.2])), by simp⟩ : Vector α sz) = a := by
      apply hvec_eq
      apply Array.ext
      · simp
      · intro k hk1 hk2
        simp only [Vector.getElem_toArray, Array.getElem_set, x, Array.uget]
        split
        · next h => subst h; rfl
        · rfl
    have hfin : (⟨iu.toNat, by simp [iu, i.2]⟩ : Fin sz) = i := Fin.ext (by simp [iu])
    rw [hvec, ← heapifyUp_eq_gen (inst := inst) a ⟨iu.toNat, by simp [iu, i.2]⟩]
    exact congrArg (heapifyUp (a := a)) hfin
  · exact heapifyUp_eq_fallback a i

private theorem heapifyDown_to_gen [inst : Ord α] {sz : Nat} (hsmall : sz < 2 ^ 30)
    (a : Vector α sz) (i : Fin sz) :
    heapifyDown a i = heapifyDownGen (ord := inst) a i := by
  have h := congrFun (congrFun (congrFun (congrFun (congrFun heapifyDown_eq α) sz) inst) a) i
  unfold heapifyDownFast at h
  dsimp only at h
  rw [dite_eq_left hsmall] at h
  let szu : USize := USize.ofNatLT sz (usize_lt_of_lt_pow30 hsmall)
  have hsz : szu.toNat = sz := by simp [szu]
  let iu : USize := USize.ofNatLT i.1 (Nat.lt_trans i.2 (usize_lt_of_lt_pow30 hsmall))
  have hi : iu < szu := USize.lt_iff_toNat_lt.mpr (by simp [iu, hsz, i.2])
  rw [siftDownGen_eq_heapifyDownGen (ord := inst) a szu hsz (hsz.symm ▸ hsmall)
    (a.toArray.uget iu (a.size_toArray.symm ▸ i.2)) iu hi] at h
  have hvec_eq : ∀ (x y : Vector α sz), x.toArray = y.toArray → x = y := by
    intro x y h; cases x; cases y; simp_all
  have hvec : (⟨a.toArray.set iu.toNat (a.toArray.uget iu (a.size_toArray.symm ▸ i.2))
      (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hi) (a.size_toArray.symm ▸ Nat.le_of_eq hsz)),
      by simp⟩ : Vector α sz) = a := by
    apply hvec_eq
    apply Array.ext
    · simp
    · intro k hk1 hk2
      simp only [Vector.getElem_toArray, Array.getElem_set, Array.uget]
      split
      · next heq => subst heq; rfl
      · rfl
  have hfin : (⟨iu.toNat, hsz ▸ USize.lt_iff_toNat_lt.mp hi⟩ : Fin sz) = i :=
    Fin.ext (by simp [iu])
  rw [hvec] at h
  exact h.trans (congrArg (heapifyDownGen (ord := inst) a) hfin)

@[csimp] theorem mkHeap_eq : @mkHeap = @mkHeapFast := by
  apply funext; intro α
  apply funext; intro sz
  apply funext; intro inst
  apply funext; intro a
  unfold mkHeapFast mkHeap
  dsimp only
  split
  · rename_i hsmall
    let szu : USize := USize.ofNatLT sz (usize_lt_of_lt_pow30 hsmall)
    have hsz : szu.toNat = sz := by simp [szu]
    rw [mkHeapLoopFast_eq_gen (ord := inst) a szu hsz hsmall (szu >>> 1)]
    have hdiv : (szu >>> 1).toNat = sz / 2 := by rw [usize_shr1, hsz]
    have hgen : ∀ (m : Nat) (v : Vector α sz) (hm : m ≤ sz),
        @mkHeap.loop α sz inst m v hm = mkHeapLoopGen (ord := inst) m v hm := by
      intro m
      induction m with
      | zero => intro v hm; rfl
      | succ m ih =>
        intro v hm
        simp only [mkHeap.loop, mkHeapLoopGen]
        rw [← heapifyDown_to_gen (inst := inst) hsmall v ⟨m, Nat.lt_of_succ_le hm⟩]
        exact ih _ _
    have hsz_eq : ∀ (m1 m2 : Nat) (hm12 : m1 = m2) (h1 : m1 ≤ sz) (h2 : m2 ≤ sz),
        @mkHeap.loop α sz inst m1 a h1 = mkHeapLoopGen (ord := inst) m2 a h2 := by
      intro m1 m2 hm12 h1 h2; subst hm12; exact hgen m1 a h1
    exact hsz_eq (sz / 2) (szu >>> 1).toNat hdiv.symm (Nat.div_le_self ..) _
  · rename_i hnot
    have hgen : ∀ (m : Nat) (v : Vector α sz) (hm : m ≤ sz),
        @mkHeap.loop α sz inst m v hm = mkHeapFallback.loop m v hm := by
      intro m
      induction m with
      | zero => intro v hm; rfl
      | succ m ih =>
        intro v hm
        simp only [mkHeap.loop, mkHeapFallback.loop]
        have hhd : heapifyDown v ⟨m, Nat.lt_of_succ_le hm⟩ = heapifyDownFallback v ⟨m, Nat.lt_of_succ_le hm⟩ := by
          have := congrFun (congrFun (congrFun (congrFun (congrFun heapifyDown_eq α) sz) inst) v) ⟨m, Nat.lt_of_succ_le hm⟩
          unfold heapifyDownFast at this
          dsimp only at this
          rw [dite_eq_right hnot] at this
          exact this
        rw [← hhd]
        exact ih _ _
    exact hgen (sz / 2) a (Nat.div_le_self ..)

end Batteries.BinaryHeap.Internal

namespace Batteries.BinaryHeap

/-- `O(1)`. Build a new empty heap. -/
@[inline]
def empty [Ord α] : BinaryHeap α := ⟨#[]⟩

instance [Ord α] : Inhabited (BinaryHeap α) := ⟨empty⟩
instance [Ord α] : EmptyCollection (BinaryHeap α) := ⟨empty⟩
instance [Ord α] : Membership α (BinaryHeap α) where
  mem h x := x ∈ h.arr

theorem mem_def [Ord α] {x : α} {h : BinaryHeap α} : x ∈ h ↔ x ∈ h.arr := Iff.rfl

/-- `O(1)`. Build a one-element heap. -/
@[inline]
def singleton [Ord α] (x : α) : BinaryHeap α := ⟨#[x]⟩

/-- `O(1)`. Get the number of elements in a `BinaryHeap`. -/
@[inline, expose]
def size [Ord α] (heap : BinaryHeap α) : Nat := heap.arr.size

/-- `O(1)`. Get data vector of a `BinaryHeap`. -/
@[inline, expose]
def vector [Ord α] (heap : BinaryHeap α) : Vector α heap.size := ⟨heap.arr, rfl⟩

@[simp] theorem toArray_vector [Ord α] (heap : BinaryHeap α) : heap.vector.toArray = heap.arr :=
  rfl

@[simp] theorem mem_vector [Ord α] {heap : BinaryHeap α} : x ∈ heap.vector ↔ x ∈ heap.arr :=
  (Vector.mem_toArray_iff ..).symm

/-- `O(1)`. Get an element in the heap by index. -/
@[inline]
def get [Ord α] (heap : BinaryHeap α) (i : Fin heap.size) : α := heap.arr[i]'(i.2)

/-- `O(log n)`. Insert an element into a `BinaryHeap`, preserving the max-heap property. -/
@[inline]
def insert [Ord α] (heap : BinaryHeap α) (x : α) : BinaryHeap α where
  arr := heapifyUp (heap.vector.push x) ⟨_, Nat.lt_succ_self _⟩ |>.toArray

@[simp, grind =] theorem size_insert [Ord α] (heap : BinaryHeap α) (x : α) :
    (heap.insert x).size = heap.size + 1 := by
  simp [size, insert]

/-- `O(1)`. Get the maximum element in a `BinaryHeap`. -/
@[inline]
def max [Ord α] (heap : BinaryHeap α) : Option α := heap.arr[0]?

/-- `O(log n)`. Remove the maximum element from a `BinaryHeap`.
Call `max` first to actually retrieve the maximum element. -/
@[inline]
def popMax [Ord α] (heap : BinaryHeap α) : BinaryHeap α :=
  if h0 : heap.size = 0 then heap else
    have hs : heap.size - 1 < heap.size := Nat.pred_lt h0
    have h0 : 0 < heap.size := Nat.zero_lt_of_ne_zero h0
    let v := heap.vector.swap _ _ h0 hs |>.pop
    if h : 0 < heap.size - 1 then
      ⟨heapifyDown v ⟨0, h⟩ |>.toArray⟩
    else
      ⟨v.toArray⟩

@[simp] theorem size_popMax [Ord α] (heap : BinaryHeap α) :
    heap.popMax.size = heap.size - 1 := by
  simp only [popMax, Vector.toArray_pop, Vector.toArray_swap]
  split
  · simp [*]
  · split <;> simp [size]

/-- `O(log n)`. Return and remove the maximum element from a `BinaryHeap`. -/
@[inline]
def extractMax [Ord α] (heap : BinaryHeap α) : Option α × BinaryHeap α :=
  (heap.max, heap.popMax)

@[simp]
theorem max_eq_none_iff [Ord α] {heap : BinaryHeap α} :
    heap.max = none ↔ heap.size = 0 := by
  simp [max, size]

theorem size_pos_of_max [Ord α] {heap : BinaryHeap α} (h : heap.max = some x) :
    0 < heap.size := by
  simp only [max, getElem?_def] at h
  split at h
  · assumption
  · contradiction

/-- `O(log n)`. Equivalent to `extractMax (heap.insert x)`, except that extraction cannot fail. -/
@[inline]
def insertExtractMax [Ord α] (heap : BinaryHeap α) (x : α) : α × BinaryHeap α :=
  match e : heap.max with
  | none => (x, heap)
  | some m =>
    if compare x m |>.isLT then
      let v := heap.vector.set 0 x (size_pos_of_max e)
      (m, ⟨heapifyDown v ⟨0, size_pos_of_max e⟩ |>.toArray⟩)
    else (x, heap)

/-- `O(log n)`. Equivalent to `(heap.max, heap.popMax.insert x)`. -/
@[inline]
def replaceMax [Ord α] (heap : BinaryHeap α) (x : α) : Option α × BinaryHeap α :=
  match e : heap.max with
  | none => (none, ⟨heap.vector.push x |>.toArray⟩)
  | some m =>
    let v := heap.vector.set 0 x (size_pos_of_max e)
    (some m, ⟨heapifyDown v ⟨0, size_pos_of_max e⟩ |>.toArray⟩)

/-- `O(log n)`. Replace the value at index `i` by `x`. Assumes that `x ≤ heap.get i`. -/
@[inline]
def decreaseKey [Ord α] (heap : BinaryHeap α) (i : Fin heap.size) (x : α) : BinaryHeap α where
  arr := heapifyDown (heap.vector.set i x) i |>.toArray

/-- `O(log n)`. Replace the value at index `i` by `x`. Assumes that `heap.get i ≤ x`. -/
@[inline]
def increaseKey [Ord α] (heap : BinaryHeap α) (i : Fin heap.size) (x : α) : BinaryHeap α where
  arr := heapifyUp (heap.vector.set i x) i |>.toArray

/-- `O(n log n)`. Return the contents of `heap` as an array sorted in descending order. -/
def toSortedArray [Ord α] (heap : BinaryHeap α) : Array α :=
  loop heap (.emptyWithCapacity heap.size)
where
  /-- Inner loop for `toSortedArray`. -/
  @[specialize]
  loop (a : BinaryHeap α) (out : Array α) : Array α :=
    match h: a.max with
    | none => out
    | some x =>
      have := size_pos_of_max h; -- termination hint
      loop a.popMax (out.push x)

end Batteries.BinaryHeap

open Batteries in
/-- `O(n)`. Convert an unsorted vector to a `BinaryHeap`. -/
@[inline]
def Vector.toBinaryHeap [Ord α] (v : Vector α n) : Batteries.BinaryHeap α where
  arr := BinaryHeap.mkHeap v |>.toArray

open Batteries in
/-- `O(n)`. Convert an unsorted array to a `BinaryHeap`. -/
@[inline]
def Array.toBinaryHeap [Ord α] (a : Array α) : Batteries.BinaryHeap α where
  arr := BinaryHeap.mkHeap ⟨a, rfl⟩ |>.toArray

/-- `O(n log n)`. Sort an array using a `BinaryHeap`. -/
def Array.heapSort [instOrd : Ord α] (a : Array α) : Array α :=
  letI := instOrd.opposite
  a.toBinaryHeap.toSortedArray

namespace Batteries.BinaryHeap.Internal

private def toSortedArrayFallback [Ord α] (heap : BinaryHeap α) : Array α :=
  loop heap (.emptyWithCapacity heap.size)
where
  loop (a : BinaryHeap α) (out : Array α) : Array α :=
    match h : a.max with
    | none => out
    | some x =>
      have := size_pos_of_max h
      let a' := a.popMax
      loop a' (out.push x)
termination_by a.size
decreasing_by simp [size_popMax]; omega

/-- Fast runtime implementation of `BinaryHeap.toSortedArray`. -/
@[specialize]
def toSortedArrayFast [Ord α] (heap : BinaryHeap α) : Array α :=
  if hsmall : heap.size < 2 ^ 30 then
    if h0 : 0 < heap.size then
      let szu : USize := USize.ofNatLT heap.size (usize_lt_of_lt_pow30 hsmall)
      have hsz : szu.toNat = heap.size := by simp [szu]
      have hpos : 0 < szu := USize.lt_iff_toNat_lt.mpr (by simp [hsz, h0])
      extractSortedGen heap.vector szu (Nat.le_of_eq hsz)
        (hsz.symm ▸ hsmall) hpos (.emptyWithCapacity heap.size)
    else
      .emptyWithCapacity 0
  else
    toSortedArrayFallback heap

/-- Fast runtime implementation of `Array.heapSort` avoiding `Ord.opposite` closure allocation. -/
@[specialize]
def heapSortFast [ord : Ord α] (a : Array α) : Array α :=
  if hsmall : a.size < 2 ^ 30 then
    if h0 : 0 < a.size then
      letI : Ord α := ord.opposite
      let szu : USize := USize.ofNatLT a.size (usize_lt_of_lt_pow30 hsmall)
      have hsz : szu.toNat = a.size := by simp [szu]
      have hpos : 0 < szu := USize.lt_iff_toNat_lt.mpr (by simp [hsz, h0])
      let h := mkHeapLoopFast ⟨a, rfl⟩ szu hsz hsmall (szu >>> 1)
        (USize.le_iff_toNat_le.mpr (by rw [usize_shr1]; exact Nat.div_le_self _ _))
      extractSortedGen h szu (Nat.le_of_eq hsz) hsmall hpos (.emptyWithCapacity a.size)
    else
      .emptyWithCapacity 0
  else
    letI := ord.opposite
    toSortedArrayFallback ⟨(mkHeapFallback ⟨a, rfl⟩).toArray⟩

private theorem toSortedArrayLoopGen_eq_toSortedArray [inst : Ord α] :
    ∀ (n : Nat) (_ : n < 2 ^ 30) (a : BinaryHeap α) (v : Vector α n) (_ : v.toArray = a.arr) (out : Array α),
      toSortedArrayLoopGen (ord := inst) n v out =
        toSortedArray.loop a out := by
  intro n
  induction n with
  | zero =>
    intro _ a v hv out
    have ha : a.size = 0 := by
      have h1 : v.toArray.size = 0 := v.size_toArray
      rw [hv] at h1; exact h1
    have hmax : a.max = none := max_eq_none_iff.mpr ha
    unfold toSortedArray.loop
    split
    · rfl
    · rename_i x hsome; rw [hmax] at hsome; contradiction
  | succ k ih =>
    intro hsmall a v hv out
    have ha : a.size = k + 1 := by
      have h1 : v.toArray.size = k + 1 := v.size_toArray
      rw [hv] at h1; exact h1
    have hpos : 0 < a.size := by omega
    have hmax : a.max = some (v[0]'(Nat.zero_lt_succ k)) := by
      have h0 : (⟨a.arr, ha⟩ : Vector α (k + 1))[0]'(Nat.zero_lt_succ k) = v[0]'(Nat.zero_lt_succ k) := by
        simp [← hv]
      simp only [max, Array.getElem?_eq_getElem hpos, Option.some.injEq]
      exact h0
    unfold toSortedArray.loop
    split
    · rename_i hnone; rw [hmax] at hnone; contradiction
    · rename_i x hsome
      have hx : x = v[0]'(Nat.zero_lt_succ k) := (Option.some.inj (hmax.symm.trans hsome)).symm
      subst hx
      simp only [toSortedArrayLoopGen]
      by_cases hk : 0 < k
      · simp only [hk, ↓reduceDIte]
        have hsz_a : a.arr.size = k + 1 := ha
        have hpop_arr : a.popMax =
            ⟨(heapifyDown ((⟨a.arr, hsz_a⟩ : Vector α (k + 1)).swap 0 k
              (Nat.zero_lt_succ k) (Nat.lt_succ_self k) |>.pop) ⟨0, hk⟩).toArray⟩ := by
          unfold popMax
          have hne : a.size ≠ 0 := by omega
          rw [dite_eq_right hne]
          have hsub : a.size - 1 = k := by omega
          have hpos' : 0 < a.size - 1 := by omega
          rw [dite_eq_left hpos']
          have hvec : (a.vector.swap 0 (a.size - 1) (Nat.zero_lt_of_ne_zero hne) (Nat.pred_lt hne) |>.pop).toArray =
              ((⟨a.arr, hsz_a⟩ : Vector α (k + 1)).swap 0 k (Nat.zero_lt_succ k) (Nat.lt_succ_self k) |>.pop).toArray := by
            apply Array.ext
            · simp [vector]
            · intro idx h1 h2
              simp only [vector, hsub]
              rfl
          have hhd_eq : ∀ (m1 m2 : Nat) (hm : m1 = m2) (h1 : 0 < m1) (h2 : 0 < m2)
              (w1 : Vector α m1) (w2 : Vector α m2),
              w1.toArray = w2.toArray →
              (heapifyDown w1 ⟨0, h1⟩).toArray = (heapifyDown w2 ⟨0, h2⟩).toArray := by
            intro m1 m2 hm; subst hm; intro h1 h2 w1 w2 hw; cases w1; cases w2; simp_all
          rw [hhd_eq (a.size - 1) k hsub hpos' hk _ _ hvec]
        have hv_pop : (heapifyDownGen (ord := inst)
            (v.swap 0 k (Nat.zero_lt_succ k) (Nat.lt_succ_self k) |>.pop) ⟨0, hk⟩).toArray = a.popMax.arr := by
          have hsz_v : v.size = k + 1 := rfl
          have hrhs_arr : a.popMax.arr =
              (heapifyDownGen (ord := inst)
                ((⟨a.arr, hsz_a⟩ : Vector α (k + 1)).swap 0 k (Nat.zero_lt_succ k) (Nat.lt_succ_self k) |>.pop)
                ⟨0, hk⟩).toArray := by
            rw [congrArg BinaryHeap.arr hpop_arr]
            dsimp only
            exact congrArg Vector.toArray
              (heapifyDown_to_gen (inst := inst) (by simp; omega) _ _)
          rw [hrhs_arr]
          apply Array.ext
          · simp
          · intro idx h1 h2
            have hsz1 : (heapifyDownGen (ord := inst)
                (v.swap 0 k (Nat.zero_lt_succ k) (Nat.lt_succ_self k) |>.pop) ⟨0, hk⟩).toArray.size = k :=
              (heapifyDownGen (ord := inst)
                (v.swap 0 k (Nat.zero_lt_succ k) (Nat.lt_succ_self k) |>.pop) ⟨0, hk⟩).size_toArray
            have hsz2 : (heapifyDownGen (ord := inst)
                ((⟨a.arr, hsz_a⟩ : Vector α (k + 1)).swap 0 k (Nat.zero_lt_succ k) (Nat.lt_succ_self k) |>.pop) ⟨0, hk⟩).toArray.size = k :=
              (heapifyDownGen (ord := inst)
                ((⟨a.arr, hsz_a⟩ : Vector α (k + 1)).swap 0 k (Nat.zero_lt_succ k) (Nat.lt_succ_self k) |>.pop) ⟨0, hk⟩).size_toArray
            have hidx1 : idx < v.size := by rw [hsz1] at h1; exact hsz_v.symm ▸ Nat.lt_succ_of_lt h1
            have hidx2 : idx < a.arr.size := by rw [hsz2] at h2; exact hsz_a.symm ▸ Nat.lt_succ_of_lt h2
            have harr_get : ∀ (xs ys : Array α) (hxy : xs = ys) (j : Nat) (hx : j < xs.size) (hy : j < ys.size),
                xs[j]'hx = ys[j]'hy := by intro xs ys hxy; subst hxy; intro j hx hy; rfl
            have hget_v : ∀ (i : Nat) (hi1 : i < v.size) (hi2 : i < a.arr.size), v[i]'hi1 = a.arr[i]'hi2 := by
              intro i hi1 hi2
              exact harr_get v.toArray a.arr hv i (by rw [v.size_toArray]; exact hi1) hi2
            have hget_v0 : v[0]'(Nat.zero_lt_succ k) = a.arr[0]'(by omega) := hget_v 0 _ _
            have hget_vk : v[k]'(Nat.lt_succ_self k) = a.arr[k]'(by omega) := hget_v k _ _
            have hget_vi : v[idx]'hidx1 = a.arr[idx]'hidx2 := hget_v idx hidx1 hidx2
            have hpop_arr_get : ∀ (w : Vector α (k + 1)) (m : Nat) (hm : m = k) (j : Nat) (hj : j < m),
                w.pop.toArray[j]'(by rw [Vector.toArray_pop, Array.size_pop, w.size_toArray]; omega) =
                w[j]'(by omega) := by
              intro w m hm j hj
              subst m
              have hsz_w : w.toArray.size = k + 1 := w.size_toArray
              have hsz_p : w.pop.toArray.size = k := by rw [Vector.toArray_pop, Array.size_pop, hsz_w]; omega
              have h1 : w.pop.toArray[j]'(hsz_p.symm ▸ hj) =
                  w.toArray.pop[j]'(by rw [Array.size_pop, hsz_w]; omega) :=
                harr_get _ _ (Vector.toArray_pop (xs := w)) j _ _
              rw [h1, Array.getElem_pop, Vector.getElem_toArray]
            let w1 : Vector α (k + 1) := v.swap 0 k (Nat.zero_lt_succ k) (Nat.lt_succ_self k)
            let w2 : Vector α (k + 1) := (⟨a.arr, hsz_a⟩ : Vector α (k + 1)).swap 0 k (Nat.zero_lt_succ k) (Nat.lt_succ_self k)
            have hw_eq : w1.pop = w2.pop := by
              apply Vector.ext; intro j hj
              have hget_vj : v[j]'(by omega) = a.arr[j]'(by omega) := hget_v j _ _
              have hj1 : j < w1.pop.toArray.size := by rw [Vector.toArray_pop, Array.size_pop, w1.size_toArray]; omega
              have hj2 : j < w2.pop.toArray.size := by rw [Vector.toArray_pop, Array.size_pop, w2.size_toArray]; omega
              rw [← @Vector.getElem_toArray _ _ w1.pop j hj1, ← @Vector.getElem_toArray _ _ w2.pop j hj2,
                hpop_arr_get w1 _ rfl j hj, hpop_arr_get w2 _ rfl j hj]
              simp only [w1, w2, Vector.getElem_swap, hget_v0, hget_vk, hget_vj]
              rfl
            have hhd_eq : heapifyDownGen (ord := inst) w1.pop ⟨0, hk⟩ =
                heapifyDownGen (ord := inst) w2.pop ⟨0, hk⟩ := by
              rw [hw_eq]
            have harr_eq2 : (heapifyDownGen (ord := inst) w1.pop ⟨0, hk⟩).toArray =
                (heapifyDownGen (ord := inst) w2.pop ⟨0, hk⟩).toArray :=
              congrArg Vector.toArray hhd_eq
            exact harr_get _ _ harr_eq2 idx h1 h2
        exact ih (by omega) a.popMax _ hv_pop (out.push _)
      · simp only [hk, ↓reduceDIte]
        have hk0 : k = 0 := by omega
        subst hk0
        have hpop_sz : a.popMax.size = 0 := by rw [size_popMax, ha]
        have hmax2 : a.popMax.max = none := max_eq_none_iff.mpr hpop_sz
        unfold toSortedArray.loop
        split
        · rfl
        · rename_i y hsome2; rw [hmax2] at hsome2; contradiction

@[csimp] theorem toSortedArray_eq : @toSortedArray = @toSortedArrayFast := by
  apply funext; intro α
  apply funext; intro inst
  apply funext; intro heap
  unfold toSortedArray toSortedArrayFast
  dsimp only
  split
  · rename_i hsmall
    by_cases h0 : 0 < heap.size
    · simp only [h0, ↓reduceDIte]
      let szu : USize := USize.ofNatLT heap.size (usize_lt_of_lt_pow30 hsmall)
      have hsz : szu.toNat = heap.size := by simp [szu]
      have hpos : 0 < szu := USize.lt_iff_toNat_lt.mpr (by simp [hsz, h0])
      have hle : szu.toNat ≤ heap.vector.toArray.size :=
        Nat.le_of_eq (by rw [heap.vector.size_toArray, hsz])
      rw [extractSortedGen_eq_loop (ord := inst) heap.vector szu
        (Nat.le_of_eq hsz) (hsz.symm ▸ hsmall) hpos (.emptyWithCapacity heap.size)]
      exact (@toSortedArrayLoopGen_eq_toSortedArray α inst szu.toNat (hsz.symm ▸ hsmall) heap
        ⟨heap.vector.toArray.extract 0 szu.toNat, by rw [Array.size_extract, Nat.min_eq_left hle, Nat.sub_zero]⟩
        (by
          apply Array.ext
          · rw [Array.size_extract, Nat.min_eq_left hle, Nat.sub_zero]; rfl
          · intro k hk1 hk2
            simp only [Array.getElem_extract, Nat.zero_add]
            rfl)
        (.emptyWithCapacity heap.size)).symm
    · simp only [h0, ↓reduceDIte]
      have hsz0 : heap.size = 0 := Nat.eq_zero_of_not_pos h0
      have hmax : heap.max = none := max_eq_none_iff.mpr hsz0
      unfold toSortedArray.loop
      split
      · simp [Array.emptyWithCapacity]
      · rename_i x hsome; rw [hmax] at hsome; contradiction
  · rename_i hnot
    have hloop : ∀ (n : Nat) (h : BinaryHeap α) (_ : h.size = n) (out : Array α),
        toSortedArray.loop h out = toSortedArrayFallback.loop h out := by
      intro n
      induction n with
      | zero =>
        intro h hn out
        have hmax : h.max = none := max_eq_none_iff.mpr hn
        unfold toSortedArray.loop toSortedArrayFallback.loop
        split
        · rfl
        · rename_i x hsome; rw [hmax] at hsome; contradiction
      | succ k ih =>
        intro h hn out
        unfold toSortedArray.loop toSortedArrayFallback.loop
        split
        · rename_i hnone; rfl
        · rename_i x hsome
          exact ih h.popMax (by simp [size_popMax, hn]) (out.push x)
    exact hloop heap.size heap rfl (.emptyWithCapacity heap.size)

@[csimp] theorem _root_.Array.heapSort_eq : @_root_.Array.heapSort = @heapSortFast := by
  apply funext; intro α
  apply funext; intro inst
  apply funext; intro a
  unfold _root_.Array.heapSort heapSortFast
  dsimp only
  split
  · rename_i hsmall
    by_cases h0 : 0 < a.size
    · simp only [h0, ↓reduceDIte]
      letI : Ord α := inst.opposite
      let szu : USize := USize.ofNatLT a.size (usize_lt_of_lt_pow30 hsmall)
      have hsz : szu.toNat = a.size := by simp [szu]
      have hpos : 0 < szu := USize.lt_iff_toNat_lt.mpr (by simp [hsz, h0])
      let vHeap := mkHeapLoopFast (ord := inst.opposite) ⟨a, rfl⟩ szu hsz hsmall (szu >>> 1)
        (USize.le_iff_toNat_le.mpr (by rw [usize_shr1]; exact Nat.div_le_self _ _))
      let hOpp : BinaryHeap α := ⟨vHeap.toArray⟩
      have hle : szu.toNat ≤ vHeap.toArray.size :=
        Nat.le_of_eq (by rw [vHeap.size_toArray, hsz])
      rw [extractSortedGen_eq_loop (ord := inst.opposite) vHeap szu (Nat.le_of_eq hsz) hsmall hpos]
      rw [toSortedArrayLoopGen_eq_toSortedArray (inst := inst.opposite) szu.toNat hsmall hOpp
        ⟨vHeap.toArray.extract 0 szu.toNat, by rw [Array.size_extract, Nat.min_eq_left hle, Nat.sub_zero]⟩
        (by
          apply Array.ext
          · dsimp only [hOpp]
            rw [Array.size_extract, Nat.min_eq_left hle, Nat.sub_zero, hsz]
            exact vHeap.size_toArray.symm
          · intro k hk1 hk2
            simp only [hOpp, Array.getElem_extract, Nat.zero_add])]
      unfold toSortedArray
      congr 1
      unfold _root_.Array.toBinaryHeap
      congr 1
      have hmk_eq : @mkHeap α a.size inst.opposite (⟨a, rfl⟩ : Vector α a.size) = vHeap := by
        rw [mkHeap_eq]
        unfold mkHeapFast vHeap
        simp only [hsmall, ↓reduceDIte]
        rfl
      rw [hmk_eq]
    · simp only [h0, ↓reduceDIte]
      letI : Ord α := inst.opposite
      have hsz0 : (@_root_.Array.toBinaryHeap α inst.opposite a).size = 0 := by
        simp [size, _root_.Array.toBinaryHeap, Nat.eq_zero_of_not_pos h0]
      have hmax : (@_root_.Array.toBinaryHeap α inst.opposite a).max = none := max_eq_none_iff.mpr hsz0
      unfold toSortedArray toSortedArray.loop
      split
      · simp [Array.emptyWithCapacity]
      · rename_i x hsome; rw [hmax] at hsome; contradiction
  · rename_i hnot
    letI : Ord α := inst.opposite
    have hts : @toSortedArray α inst.opposite (@_root_.Array.toBinaryHeap α inst.opposite a) =
        @toSortedArrayFast α inst.opposite (@_root_.Array.toBinaryHeap α inst.opposite a) :=
      congrFun (congrFun (congrFun toSortedArray_eq α) inst.opposite)
        (@_root_.Array.toBinaryHeap α inst.opposite a)
    have hmk_eq : @mkHeap α a.size inst.opposite (⟨a, rfl⟩ : Vector α a.size) = mkHeapFallback ⟨a, rfl⟩ := by
      have := congrFun (congrFun (congrFun (congrFun mkHeap_eq α) a.size) inst.opposite) ⟨a, rfl⟩
      unfold mkHeapFast at this
      dsimp only at this
      rw [dite_eq_right hnot] at this
      exact this
    change @toSortedArray α inst.opposite (@_root_.Array.toBinaryHeap α inst.opposite a) =
      toSortedArrayFallback ⟨(mkHeapFallback (⟨a, rfl⟩ : Vector α a.size)).toArray⟩
    rw [hts]
    unfold toSortedArrayFast
    rw [dite_eq_right (by simpa [BinaryHeap.size, _root_.Array.toBinaryHeap] using hnot)]
    rw [_root_.Array.toBinaryHeap, hmk_eq]

private def insertFallback [Ord α] (heap : BinaryHeap α) (x : α) : BinaryHeap α :=
  ⟨(heapifyUpFallback (heap.vector.push x) ⟨heap.size, Nat.lt_succ_self _⟩).toArray⟩

private def popMaxFallback [Ord α] (heap : BinaryHeap α) : BinaryHeap α :=
  if h0 : heap.size = 0 then heap else
    have hs : heap.size - 1 < heap.size := Nat.pred_lt h0
    have h0 : 0 < heap.size := Nat.zero_lt_of_ne_zero h0
    let v := heap.vector.swap _ _ h0 hs |>.pop
    if h : 0 < heap.size - 1 then
      ⟨(heapifyDownFallback v ⟨0, h⟩).toArray⟩
    else
      ⟨v.toArray⟩

private def insertExtractMaxFallback [Ord α] (heap : BinaryHeap α) (x : α) : α × BinaryHeap α :=
  match e : heap.max with
  | none => (x, heap)
  | some m =>
    if compare x m |>.isLT then
      let v := heap.vector.set 0 x (size_pos_of_max e)
      (m, ⟨(heapifyDownFallback v ⟨0, size_pos_of_max e⟩).toArray⟩)
    else (x, heap)

private def replaceMaxFallback [Ord α] (heap : BinaryHeap α) (x : α) : Option α × BinaryHeap α :=
  match e : heap.max with
  | none => (none, ⟨heap.vector.push x |>.toArray⟩)
  | some m =>
    let v := heap.vector.set 0 x (size_pos_of_max e)
    (some m, ⟨(heapifyDownFallback v ⟨0, size_pos_of_max e⟩).toArray⟩)

/-- Fast runtime implementation of `BinaryHeap.insert` avoiding readback of `x` and `Fin` boxing. -/
@[inline, specialize]
def insertFast [Ord α] (heap : BinaryHeap α) (x : α) : BinaryHeap α :=
  if hsmall : heap.size + 1 < 2 ^ 30 then
    let szu : USize := USize.ofNatLT heap.size (usize_lt_of_lt_pow30 (by omega))
    let a' := heap.arr.push x
    have ha' : a'.size = heap.size + 1 := Array.size_push ..
    let v' := siftUpGen ⟨a', ha'⟩ hsmall x szu (by simp [szu])
    ⟨v'.toArray⟩
  else
    insertFallback heap x

/-- Fast runtime implementation of `BinaryHeap.popMax` avoiding `Vector.swap`. -/
@[inline, specialize]
def popMaxFast [Ord α] (heap : BinaryHeap α) : BinaryHeap α :=
  if hsmall : heap.size < 2 ^ 30 then
    if h0 : heap.size = 0 then heap
    else if h1 : heap.size = 1 then ⟨#[]⟩
    else
      have hgt1 : 1 < heap.size := by omega
      let szu : USize := USize.ofNatLT heap.size (usize_lt_of_lt_pow30 hsmall)
      have hsz : szu.toNat = heap.size := by simp [szu]
      have hne0 : szu ≠ 0 := fun h => by
        have : szu.toNat = 0 := by rw [h]; rfl
        omega
      have tp := usize_pred_of_small (hsz.symm ▸ hsmall) hne0
      let last : USize := szu - 1
      have hlast_lt : last < szu := tp.2
      have hlast_n : last.toNat < heap.size := hsz ▸ USize.lt_iff_toNat_lt.mp hlast_lt
      have hpos_last : 0 < last := USize.lt_iff_toNat_lt.mpr (by rw [USize.toNat_zero, tp.1, hsz]; omega)
      have hsz_sub : heap.size - 1 = last.toNat := by have : last.toNat = szu.toNat - 1 := tp.1; omega
      let a := heap.arr
      have ha : a.size = heap.size := rfl
      let x := a.uget last (ha.symm ▸ hlast_n)
      let a' := a.pop
      have ha' : a'.size = last.toNat := by
        rw [Array.size_pop, ha]
        dsimp only [last]
        rw [tp.1, hsz]
      have hlast_sm : last.toNat < 2 ^ 30 := by rw [tp.1, hsz]; omega
      let v' := siftDownGen ⟨a', ha'⟩ last (Nat.le_refl _) hlast_sm x 0 hpos_last
      ⟨v'.toArray⟩
  else
    popMaxFallback heap

/-- Fast runtime implementation of `BinaryHeap.extractMax` avoiding `Vector.swap`. -/
@[inline, specialize]
def extractMaxFast [Ord α] (heap : BinaryHeap α) : Option α × BinaryHeap α :=
  (heap.max, popMaxFast heap)

/-- Fast runtime implementation of `BinaryHeap.insertExtractMax` avoiding readback of `x`. -/
@[inline, specialize]
def insertExtractMaxFast [Ord α] (heap : BinaryHeap α) (x : α) : α × BinaryHeap α :=
  if hsmall : heap.size < 2 ^ 30 then
    if h0 : 0 < heap.size then
      let szu : USize := USize.ofNatLT heap.size (usize_lt_of_lt_pow30 hsmall)
      have hsz : szu.toNat = heap.size := by simp [szu]
      let a := heap.arr
      have ha : a.size = heap.size := rfl
      have h0_a : (0 : USize).toNat < a.size := by rw [USize.toNat_zero, ha]; exact h0
      let m := a.uget 0 h0_a
      if (compare x m).isLT then
        let a1 := a.uset 0 x h0_a
        have ha1 : a1.size = heap.size := by simp [a1, Array.uset_eq_set, ha]
        let v' := siftDownGen ⟨a1, ha1⟩ szu (Nat.le_of_eq hsz) (hsz.symm ▸ hsmall) x 0
          (USize.lt_iff_toNat_lt.mpr (by rw [USize.toNat_zero, hsz]; exact h0))
        (m, ⟨v'.toArray⟩)
      else (x, heap)
    else (x, heap)
  else
    insertExtractMaxFallback heap x

/-- Fast runtime implementation of `BinaryHeap.replaceMax` avoiding readback of `x`. -/
@[inline, specialize]
def replaceMaxFast [Ord α] (heap : BinaryHeap α) (x : α) : Option α × BinaryHeap α :=
  if hsmall : heap.size < 2 ^ 30 then
    if h0 : 0 < heap.size then
      let szu : USize := USize.ofNatLT heap.size (usize_lt_of_lt_pow30 hsmall)
      have hsz : szu.toNat = heap.size := by simp [szu]
      let a := heap.arr
      have ha : a.size = heap.size := rfl
      have h0_a : (0 : USize).toNat < a.size := by rw [USize.toNat_zero, ha]; exact h0
      let m := a.uget 0 h0_a
      let a1 := a.uset 0 x h0_a
      have ha1 : a1.size = heap.size := by simp [a1, Array.uset_eq_set, ha]
      let v' := siftDownGen ⟨a1, ha1⟩ szu (Nat.le_of_eq hsz) (hsz.symm ▸ hsmall) x 0
        (USize.lt_iff_toNat_lt.mpr (by rw [USize.toNat_zero, hsz]; exact h0))
      (some m, ⟨v'.toArray⟩)
    else (none, ⟨heap.arr.push x⟩)
  else
    replaceMaxFallback heap x

private theorem heapifyUp_eq_gen_fast [inst : Ord α] {sz : Nat} (a : Vector α sz) (i : Fin sz) :
    heapifyUp a i = heapifyUpGen (ord := inst) a i := by
  match i with
  | ⟨0, _⟩ => unfold heapifyUp heapifyUpGen; rfl
  | ⟨i' + 1, hi⟩ =>
    unfold heapifyUp heapifyUpGen
    dsimp only
    cases hc : compare a[i' / 2] a[i' + 1]
    · exact heapifyUp_eq_gen_fast (a.swap (i' + 1) (i' / 2) hi (by get_elem_tactic)) ⟨i' / 2, by get_elem_tactic⟩
    · rfl
    · rfl
termination_by i.1
decreasing_by exact Nat.lt_succ_of_le (Nat.div_le_self i' 2)

private theorem heapifyUp_eq_fallback' [Ord α] {sz : Nat} (a : Vector α sz) (i : Fin sz) :
    heapifyUp a i = heapifyUpFallback a i := by
  match i with
  | ⟨0, _⟩ => unfold heapifyUp heapifyUpFallback; rfl
  | ⟨i' + 1, hi⟩ =>
    unfold heapifyUp heapifyUpFallback
    dsimp only
    cases hc : compare a[i' / 2] a[i' + 1]
    · exact heapifyUp_eq_fallback' (a.swap (i' + 1) (i' / 2) hi (by get_elem_tactic)) ⟨i' / 2, by get_elem_tactic⟩
    · rfl
    · rfl
termination_by i.1
decreasing_by exact Nat.lt_succ_of_le (Nat.div_le_self i' 2)

@[csimp] theorem insert_eq : @BinaryHeap.insert = @insertFast := by
  apply funext; intro α
  apply funext; intro inst
  apply funext; intro heap
  apply funext; intro x
  unfold insertFast
  dsimp only
  split
  · rename_i hsmall
    let szu : USize := USize.ofNatLT heap.size (usize_lt_of_lt_pow30 (by omega))
    have hsz : szu.toNat = heap.size := by simp [szu]
    let a' := heap.arr.push x
    have ha' : a'.size = heap.size + 1 := Array.size_push ..
    have hvec_eq : ∀ (u w : Vector α (heap.size + 1)), u.toArray = w.toArray → u = w := by
      intro u w h; cases u; cases w; simp_all
    have hv_eq : (⟨a'.set szu.toNat x (by rw [ha']; omega), by rw [Array.size_set, ha']⟩ : Vector α (heap.size + 1)) =
        heap.vector.push x := by
      apply hvec_eq
      apply Array.ext
      · simp [a', vector, ha']
      · intro k hk1 hk2
        dsimp only [a']
        rw [Array.getElem_set]
        have hk2' : k < heap.size + 1 := by
          simpa [vector, BinaryHeap.size] using hk2
        have hpush : (heap.vector.push x)[k]'hk2' =
            if hlt : k < heap.size then heap.vector[k]'hlt else x :=
          Vector.getElem_push hk2'
        rw [Vector.getElem_toArray, hpush, Array.getElem_push]
        split
        · next h =>
          subst h
          have hnot : ¬ szu.toNat < heap.size := by omega
          rw [dite_eq_right hnot]
        · split
          · next hlt =>
            have hlt' : k < heap.size := by
              have : heap.arr.size = heap.size := rfl; omega
            rw [dite_eq_left hlt']
            rfl
          · next hge =>
            have hnot' : ¬ k < heap.size := by
              have : heap.arr.size = heap.size := rfl; omega
            rw [dite_eq_right hnot']
    have hfin : (⟨szu.toNat, by rw [hsz]; exact Nat.lt_succ_self _⟩ : Fin (heap.size + 1)) =
        ⟨heap.size, Nat.lt_succ_self _⟩ := Fin.ext hsz
    change BinaryHeap.mk (heapifyUp (heap.vector.push x) ⟨heap.size, Nat.lt_succ_self _⟩).toArray =
      BinaryHeap.mk (siftUpGen.go (ord := inst) hsmall x a' ha' szu (by simp [szu])).toArray
    congr 1
    rw [siftUpGen_go_eq_heapifyUpGen (ord := inst) a' ha' hsmall x szu (by simp [szu])]
    rw [hv_eq, heapifyUp_eq_gen_fast (inst := inst) (heap.vector.push x) ⟨heap.size, Nat.lt_succ_self _⟩]
    exact congrArg (fun f => (heapifyUpGen (ord := inst) (heap.vector.push x) f).toArray) hfin
  · rename_i hnot
    unfold BinaryHeap.insert insertFallback
    congr 1
    have hvec_eq : ∀ (u w : Vector α (heap.size + 1)), u.toArray = w.toArray → u = w := by
      intro u w h; cases u; cases w; simp_all
    have hv_eq : heap.vector.push x = ⟨heap.arr.push x, Array.size_push ..⟩ := by
      apply hvec_eq; rfl
    rw [hv_eq, heapifyUp_eq_fallback']

@[csimp] theorem popMax_eq : @BinaryHeap.popMax = @popMaxFast := by
  apply funext; intro α
  apply funext; intro inst
  apply funext; intro heap
  unfold popMaxFast
  dsimp only
  split
  · rename_i hsmall
    by_cases h0 : heap.size = 0
    · simp only [h0, ↓reduceDIte]
      unfold BinaryHeap.popMax
      simp [h0]
    · by_cases h1 : heap.size = 1
      · simp only [↓reduceDIte, h1]
        unfold BinaryHeap.popMax
        have hne0 : heap.size ≠ 0 := h0
        simp only [hne0, ↓reduceDIte]
        have hnot_pos : ¬ (0 < heap.size - 1) := by omega
        simp only [hnot_pos, ↓reduceDIte]
        have h1' : 1 ≠ 0 := by decide
        simp only [h1, h1', ↓reduceDIte]
        have harr_sz : heap.arr.size = 1 := h1
        congr 1
        apply Array.ext
        · simp [vector, harr_sz]
        · intro k hk1 hk2; simp [vector, harr_sz] at hk1 hk2
      · simp only [h0, h1, ↓reduceDIte]
        have hgt1 : 1 < heap.size := by omega
        let szu : USize := USize.ofNatLT heap.size (usize_lt_of_lt_pow30 hsmall)
        have hsz : szu.toNat = heap.size := by simp [szu]
        have hne0 : szu ≠ 0 := fun h => by
          have : szu.toNat = 0 := by rw [h]; rfl
          rw [hsz] at this; exact h0 this
        have tp := usize_pred_of_small (hsz.symm ▸ hsmall) hne0
        let last : USize := szu - 1
        have hlast_lt : last < szu := tp.2
        have hlast_n : last.toNat < heap.size := hsz ▸ USize.lt_iff_toNat_lt.mp hlast_lt
        have hpos_last : 0 < last := USize.lt_iff_toNat_lt.mpr (by rw [USize.toNat_zero, tp.1, hsz]; omega)
        have hsz_sub : heap.size - 1 = last.toNat := by
          have h1 : last.toNat = szu.toNat - 1 := tp.1
          omega
        let a := heap.arr
        have ha : a.size = heap.size := rfl
        let x := a.uget last (ha.symm ▸ hlast_n)
        let a' := a.pop
        have ha' : a'.size = last.toNat := by
          rw [Array.size_pop, ha]
          dsimp only [last]
          rw [tp.1, hsz]
        have hlast_sm : last.toNat < 2 ^ 30 := by rw [tp.1, hsz]; omega
        rw [siftDownGen_eq_heapifyDownGen (ord := inst) ⟨a', ha'⟩ last (by rfl) hlast_sm x 0 hpos_last]
        unfold BinaryHeap.popMax
        have hne0' : heap.size ≠ 0 := h0
        have hpos' : 0 < heap.size - 1 := by omega
        simp only [hne0', hpos', ↓reduceDIte]
        congr 1
        have hhd_eq : ∀ (m1 m2 : Nat) (hm : m1 = m2) (h1 : 0 < m1) (h2 : 0 < m2)
            (w1 : Vector α m1) (w2 : Vector α m2),
            w1.toArray = w2.toArray →
            (@heapifyDown α m1 inst w1 ⟨0, h1⟩).toArray = (@heapifyDown α m2 inst w2 ⟨0, h2⟩).toArray := by
          intro m1 m2 hm; subst hm; intro h1 h2 w1 w2 hw; cases w1; cases w2; simp_all
        let a1 := a'.set (0 : USize).toNat x (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hpos_last) (ha'.symm ▸ Nat.le_refl _))
        have ha1 : a1.size = last.toNat := by simp [a1, ha']
        refine (hhd_eq (heap.size - 1) last.toNat hsz_sub hpos' (by omega)
          (heap.vector.swap 0 (heap.size - 1) (Nat.zero_lt_of_ne_zero hne0') (Nat.pred_lt hne0') |>.pop)
          ⟨a1, ha1⟩ ?_).trans ?_
        · apply Array.ext
          · simp [vector, a1, ha', BinaryHeap.size]; exact hsz_sub
          · intro k hk1 hk2
            have hk1' : k < heap.size - 1 := by
              have : (heap.vector.swap 0 (heap.size - 1) (Nat.zero_lt_of_ne_zero hne0') (Nat.pred_lt hne0') |>.pop).toArray.size = heap.size - 1 := by
                simp [vector]; rfl
              omega
            have hswap : (heap.vector.swap 0 (heap.size - 1) (Nat.zero_lt_of_ne_zero hne0') (Nat.pred_lt hne0') |>.pop)[k]'hk1' =
                if k = 0 then heap.vector[heap.size - 1]'(by omega)
                else if k = heap.size - 1 then heap.vector[0]'(by omega)
                else heap.vector[k]'(by omega) := by
              rw [Vector.getElem_pop, Vector.getElem_swap]
            rw [Vector.getElem_toArray, hswap]
            simp only [a1, USize.toNat_zero, Array.getElem_set]
            by_cases hk0 : k = 0
            · subst hk0
              simp only [↓reduceIte]
              change a[heap.size - 1]'(by have := ha; omega) = a[last.toNat]'(by have := ha; omega)
              congr 1
            · simp only [hk0, ↓reduceIte]
              have hne_last : k ≠ heap.size - 1 := by omega
              simp only [hne_last, ↓reduceIte]
              simp only [Ne.symm hk0, ↓reduceIte]
              change a[k]'(by have := ha; omega) = a.pop[k]'(by have : a.pop.size = last.toNat := ha'; omega)
              rw [Array.getElem_pop]
        · rw [heapifyDown_to_gen (inst := inst) hlast_sm]
          have hfin : (⟨(0 : USize).toNat, by rw [USize.toNat_zero]; exact hpos_last⟩ : Fin last.toNat) =
              ⟨0, by omega⟩ := Fin.ext rfl
          exact congrArg (fun f => (heapifyDownGen (ord := inst) ⟨a1, ha1⟩ f).toArray) hfin
  · rename_i hnot
    unfold BinaryHeap.popMax popMaxFallback
    split
    · rfl
    · rename_i h0
      have hs : heap.size - 1 < heap.size := Nat.pred_lt h0
      have h0' : 0 < heap.size := Nat.zero_lt_of_ne_zero h0
      split
      · dsimp only
        congr 1
        congr 1
        exact heapifyDown_eq_fallback (heap.vector.swap 0 (heap.size - 1) h0' hs |>.pop) ⟨0, ‹_›⟩
      · rfl

@[csimp] theorem extractMax_eq : @BinaryHeap.extractMax = @extractMaxFast := by
  apply funext; intro α
  apply funext; intro inst
  apply funext; intro heap
  unfold extractMaxFast BinaryHeap.extractMax
  exact congrArg (heap.max, ·) (congrFun (congrFun (congrFun popMax_eq α) inst) heap)

private theorem heapifyDown_set0_eq [inst : Ord α] (heap : BinaryHeap α)
    (h0 : 0 < heap.size) (x : α)
    (szu : USize) (hsz : szu.toNat = heap.size) (hsm : szu.toNat < 2 ^ 30) :
    (@heapifyDown α (heap.size - 0) inst (heap.vector.set 0 x (by simpa using h0)) ⟨0, by simpa using h0⟩).toArray =
      (siftDownGen (ord := inst)
        ⟨heap.arr.uset 0 x (by rw [USize.toNat_zero]; exact h0), by simp [Array.uset_eq_set]; rfl⟩
        szu (Nat.le_of_eq hsz) hsm x 0
        (USize.lt_iff_toNat_lt.mpr (by rw [USize.toNat_zero, hsz]; exact h0))).toArray := by
  have hpos_szu : (0 : USize) < szu := USize.lt_iff_toNat_lt.mpr (by rw [USize.toNat_zero, hsz]; exact h0)
  have h0_a : (0 : USize).toNat < heap.arr.size := by rw [USize.toNat_zero]; exact h0
  let a1 := heap.arr.uset 0 x h0_a
  have ha1 : a1.size = heap.size := by simp [a1, Array.uset_eq_set]; rfl
  have hsmall : heap.size < 2 ^ 30 := hsz ▸ hsm
  have hhd_eq : ∀ (m1 m2 : Nat) (hm : m1 = m2) (h1 : 0 < m1) (h2 : 0 < m2)
      (w1 : Vector α m1) (w2 : Vector α m2),
      w1.toArray = w2.toArray →
      (@heapifyDown α m1 inst w1 ⟨0, h1⟩).toArray = (@heapifyDown α m2 inst w2 ⟨0, h2⟩).toArray := by
    intro m1 m2 hm; subst hm; intro h1 h2 w1 w2 hw; cases w1; cases w2; simp_all
  have ha1_s : a1.size = szu.toNat := ha1.trans hsz.symm
  refine (hhd_eq (heap.size - 0) szu.toNat (by omega) (by omega) (by rw [hsz]; exact h0)
    (heap.vector.set 0 x (by simpa using h0)) ⟨a1, ha1_s⟩ ?_).trans ?_
  · apply Array.ext
    · simp [vector, a1]
    · intro k hk1 hk2
      have hk1' : k < heap.size := by
        have : (heap.vector.set 0 x (by simpa using h0)).toArray.size = heap.size := by simp [vector]; rfl
        omega
      have hset : (heap.vector.set 0 x (by simpa using h0))[k]'hk1' =
          if (0 : Nat) = k then x else heap.vector[k]'(by omega) :=
        Vector.getElem_set ..
      rw [Vector.getElem_toArray, hset]
      simp only [a1, Array.uset_eq_set, Array.getElem_set, USize.toNat_zero]
      split
      · next hk0 => subst hk0; simp
      · rfl
  · rw [siftDownGen_eq_heapifyDownGen (ord := inst) ⟨a1, ha1⟩ szu (by rw [hsz]) hsm x 0 hpos_szu]
    have hvec_eq : ∀ (u w : Vector α heap.size), u.toArray = w.toArray → u = w := by
      intro u w h; cases u; cases w; simp_all
    have hbase_vec : (⟨a1.set (0 : USize).toNat x (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hpos_szu) (ha1.symm ▸ Nat.le_of_eq (by rw [hsz]))),
        by simp [ha1]⟩ : Vector α heap.size) = ⟨a1, ha1⟩ := by
      apply hvec_eq
      apply Array.ext
      · simp [ha1]
      · intro k hk1 hk2
        simp only [Array.getElem_set, USize.toNat_zero, a1, Array.uset_eq_set]
        split
        · next hk0 => subst hk0; simp
        · rfl
    rw [hbase_vec]
    have hgen_congr : ∀ (n1 n2 : Nat) (he : n1 = n2) (v1 : Vector α n1) (v2 : Vector α n2)
        (f1 : Fin n1) (f2 : Fin n2),
        v1.toArray = v2.toArray → f1.1 = f2.1 →
        (heapifyDownGen (ord := inst) v1 f1).toArray = (heapifyDownGen (ord := inst) v2 f2).toArray := by
      intro n1 n2 he; subst he; intro ⟨u1, hu1⟩ ⟨u2, hu2⟩ ⟨i1, hi1⟩ ⟨i2, hi2⟩ hv hf
      dsimp at hv
      subst hv; subst hf; rfl
    have h0_s : 0 < szu.toNat := by rw [hsz]; exact h0
    exact (congrArg Vector.toArray (heapifyDown_to_gen (inst := inst) hsm ⟨a1, ha1_s⟩ ⟨0, h0_s⟩)).trans
      (hgen_congr szu.toNat heap.size hsz ⟨a1, ha1_s⟩ ⟨a1, ha1⟩
        ⟨0, h0_s⟩ ⟨(0 : USize).toNat, by rw [USize.toNat_zero]; exact h0⟩ rfl USize.toNat_zero.symm)

@[csimp] theorem replaceMax_eq : @BinaryHeap.replaceMax = @replaceMaxFast := by
  apply funext; intro α
  apply funext; intro inst
  apply funext; intro heap
  apply funext; intro x
  unfold replaceMaxFast
  dsimp only
  split
  · rename_i hsmall
    by_cases h0 : 0 < heap.size
    · simp only [h0, ↓reduceDIte]
      have hmax : heap.max = some (heap.arr[0]'h0) := by
        simp [BinaryHeap.max, Array.getElem?_eq_getElem h0]
      unfold BinaryHeap.replaceMax
      split
      · rename_i hnone; rw [hmax] at hnone; contradiction
      · rename_i m hsome
        have hm : m = heap.arr[0]'h0 := Option.some.inj (hsome.symm.trans hmax)
        subst hm
        let szu : USize := USize.ofNatLT heap.size (usize_lt_of_lt_pow30 hsmall)
        have hsz : szu.toNat = heap.size := by simp [szu]
        dsimp only
        exact congrArg (fun b => (some (heap.arr[0]'h0), b))
          (congrArg BinaryHeap.mk (heapifyDown_set0_eq (inst := inst) heap h0 x szu hsz (hsz.symm ▸ hsmall)))
    · simp only [h0, ↓reduceDIte]
      have hmax : heap.max = none := max_eq_none_iff.mpr (Nat.eq_zero_of_not_pos h0)
      unfold BinaryHeap.replaceMax
      split
      · rfl
      · rename_i m hsome; rw [hmax] at hsome; contradiction
  · rename_i hnot
    unfold BinaryHeap.replaceMax replaceMaxFallback
    split
    · rfl
    · rename_i m hsome
      dsimp only
      congr 1
      exact congrArg BinaryHeap.mk (congrArg Vector.toArray
        (heapifyDown_eq_fallback (heap.vector.set 0 x (size_pos_of_max hsome)) ⟨0, size_pos_of_max hsome⟩))

@[csimp] theorem insertExtractMax_eq : @BinaryHeap.insertExtractMax = @insertExtractMaxFast := by
  apply funext; intro α
  apply funext; intro inst
  apply funext; intro heap
  apply funext; intro x
  unfold insertExtractMaxFast
  dsimp only
  split
  · rename_i hsmall
    by_cases h0 : 0 < heap.size
    · simp only [h0, ↓reduceDIte]
      have hmax : heap.max = some (heap.arr[0]'h0) := by
        simp [BinaryHeap.max, Array.getElem?_eq_getElem h0]
      unfold BinaryHeap.insertExtractMax
      split
      · rename_i hnone; rw [hmax] at hnone; contradiction
      · rename_i m hsome
        have hm : m = heap.arr[0]'h0 := Option.some.inj (hsome.symm.trans hmax)
        subst hm
        let szu : USize := USize.ofNatLT heap.size (usize_lt_of_lt_pow30 hsmall)
        have hsz : szu.toNat = heap.size := by simp [szu]
        have huget : heap.arr.uget 0 (by rw [USize.toNat_zero]; exact h0) = heap.arr[0]'h0 := rfl
        dsimp only
        rw [huget]
        cases hlt : (compare x (heap.arr[0]'h0)).isLT
        · simp only [Bool.false_eq_true, ↓reduceIte]
        · simp only [↓reduceIte]
          exact congrArg (fun b => (heap.arr[0]'h0, b))
            (congrArg BinaryHeap.mk (heapifyDown_set0_eq (inst := inst) heap h0 x szu hsz (hsz.symm ▸ hsmall)))
    · simp only [h0, ↓reduceDIte]
      have hmax : heap.max = none := max_eq_none_iff.mpr (Nat.eq_zero_of_not_pos h0)
      unfold BinaryHeap.insertExtractMax
      split
      · rfl
      · rename_i m hsome; rw [hmax] at hsome; contradiction
  · rename_i hnot
    unfold BinaryHeap.insertExtractMax insertExtractMaxFallback
    split
    · rfl
    · rename_i m hsome
      cases hlt : (compare x m).isLT
      · rfl
      · dsimp only
        congr 1
        congr 1
        exact congrArg BinaryHeap.mk (congrArg Vector.toArray
          (heapifyDown_eq_fallback (heap.vector.set 0 x (size_pos_of_max hsome)) ⟨0, size_pos_of_max hsome⟩))

end Batteries.BinaryHeap.Internal
