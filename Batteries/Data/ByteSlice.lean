
/-
Copyright (c) 2021 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro, François G. Dorais
-/
module

public import Std.Data.ByteSlice
import all Std.Data.ByteSlice  -- for unfolding ByteSlice definitions
import Init.Data.ByteArray.Lemmas
import Init.Data.Array.Lemmas
import Init.Data.List.Lemmas
import Init.Omega

namespace ByteSlice

/-- Test whether a byte slice is empty. -/
public protected abbrev isEmpty (s : ByteSlice) := s.start == s.stop

public theorem stop_eq_start_add_size (s : ByteSlice) : s.stop = s.start + s.size := by
  rw [ByteSlice.size, Nat.add_sub_cancel' s.start_le_stop]

/-- Returns the subslice obtained by removing the last element. -/
public abbrev pop (s : ByteSlice) : ByteSlice :=
  s.slice 0 (s.size - 1)

/-- Returns the subslice obtained by removing the first element. -/
public abbrev popFront (s : ByteSlice) : ByteSlice :=
  s.slice 1 s.size

/-- Folds a monadic function over a `ByteSlice` from left to right. -/
@[inline]
public def foldlM [Monad m] (s : ByteSlice) (f : β → UInt8 → m β) (init : β) : m β :=
  s.byteArray.foldlM f init s.start s.stop

/-- Folds a function over a `ByteSlice` from left to right. -/
@[inline]
public def foldl (s : ByteSlice) (f : β → UInt8 → β) (init : β) : β :=
  s.foldlM (m:=Id) f init

/-- Implementation of `forIn` for a `ByteSlice`. -/
@[specialize]
public protected def forIn [Monad m] (s : ByteSlice) (init : β) (f : UInt8 → β → m (ForInStep β)) :
    m β := loop s.size (Nat.le_refl _) init
where
  /-- Inner loop of the `forIn` implementation for `ByteSlice`. -/
  loop (i : Nat) (h : i ≤ s.size) (b : β) : m β := do
    match i, h with
    | 0,   _ => pure b
    | i+1, h =>
      match (← f s[s.size - 1 - i] b) with
      | ForInStep.done b  => pure b
      | ForInStep.yield b => loop i (Nat.le_of_succ_le h) b

public instance [Monad m] : ForIn m ByteSlice UInt8 where
  forIn := ByteSlice.forIn

public instance : Std.Stream ByteSlice UInt8 where
  next? s := s[0]? >>= (·, s.popFront)

public instance : Coe ByteArray ByteSlice where
  coe := ByteArray.toByteSlice

/-! # Lemmas about `ByteSlice` -/

section
variable (s : ByteSlice)

/-- The empty slice has size zero. -/
@[simp] public theorem size_empty : ByteSlice.empty.size = 0 := Nat.sub_self 0
/-- The empty slice converts to the empty byte array. -/
@[simp] public theorem toByteArray_empty : ByteSlice.empty.toByteArray = ByteArray.empty := by
  simp [toByteArray, ByteSlice.empty, start, size, stop, byteArray]
/-- The slice of a whole byte array has the same size as the array. -/
@[simp] public theorem size_ofByteArray (a : ByteArray) : (ByteSlice.ofByteArray a).size = a.size :=
  Nat.sub_zero a.size
/-- Converting a byte array to a full slice and back recovers the array. -/
@[simp] public theorem toByteArray_ofByteArray (a : ByteArray) :
    (ByteSlice.ofByteArray a).toByteArray = a := by
  simp [toByteArray, ByteSlice.ofByteArray, byteArray, start, size, stop]
/-- The data of `s.toByteArray` consists of the bytes from `s.start` up to `s.stop`. -/
public theorem data_toByteArray : s.toByteArray.data = s.byteArray.data.extract s.start s.stop := by
  rw [toByteArray, ← stop_eq_start_add_size, ByteArray.data_extract]
/-- Converting a slice to a byte array preserves its size. -/
@[simp] public theorem size_toByteArray : s.toByteArray.size = s.size := by
  rw [toByteArray, ByteArray.size_extract, ← stop_eq_start_add_size,
    Nat.min_eq_left s.stop_le_size_byteArray, size]
/-- Index `i` in `s` corresponds to index `s.start + i` in the underlying array. -/
public theorem getElem_eq_getElem_byteArray (i : Nat) (h : i < s.size) :
    s[i] = s.byteArray[s.start + i]'(by
      have := s.stop_le_size_byteArray; have := s.stop_eq_start_add_size; omega) := by
  simp [GetElem.getElem, ByteSlice.get]
/-- Converting a slice to a byte array preserves each byte at its index. -/
@[simp] public theorem getElem_toByteArray (i : Nat) (h : i < s.toByteArray.size) :
    s.toByteArray[i] = s[i]'(by rwa [size_toByteArray] at h) := by
  rw [getElem_eq_getElem_byteArray s i]
  simp only [toByteArray, ByteArray.getElem_extract]
/-- Taking a subslice corresponds to `ByteArray.extract` on the slice's bytes. -/
@[simp] public theorem toByteArray_slice (start stop : Nat) :
    (s.slice start stop).toByteArray = s.toByteArray.extract start stop := by
  have hb := s.stop_le_size_byteArray; have hs := s.stop_eq_start_add_size
  have h : s.start + min stop s.size ≤ s.byteArray.size := by omega
  have he : min (s.start + stop) s.stop = s.start + min stop s.size := by omega
  simp only [toByteArray, ← stop_eq_start_add_size, ByteArray.extract_extract, he]
  unfold ByteSlice.slice
  simp only [h, ↓reduceDIte]
  split <;> apply ByteArray.extract_eq_extract_left.mpr <;>
    dsimp only [ByteSlice.start, ByteSlice.stop, byteArray] at * <;> omega
/-- The size of a subslice is `min stop s.size - start`. -/
@[simp] public theorem size_slice (start stop : Nat) :
    (s.slice start stop).size = min stop s.size - start := by
  rw [← size_toByteArray, toByteArray_slice, ByteArray.size_extract, size_toByteArray]
/-- Index `i` in a subslice corresponds to index `start + i` in the original slice. -/
public theorem getElem_slice (start stop i : Nat) (h : i < (s.slice start stop).size) :
    (s.slice start stop)[i] = s[start + i]'(by rw [size_slice] at h; omega) := by
  rw [← getElem_toByteArray (s.slice start stop) i (by simpa using h)]
  simp only [toByteArray_slice, ByteArray.getElem_extract, getElem_toByteArray]

/-! ## Emptiness -/
/-- `isEmpty` tests whether the size of the slice is zero. -/
public theorem isEmpty_eq_beq_size_zero : s.isEmpty = (s.size == 0) := by
  have := s.start_le_stop; apply Bool.eq_iff_iff.mpr
  simp only [ByteSlice.isEmpty, size, beq_iff_eq]; omega
/-- `isEmpty` gives the same result on a slice and its byte array. -/
public theorem isEmpty_eq_toByteArray_isEmpty : s.isEmpty = s.toByteArray.isEmpty := by
  rw [isEmpty_eq_beq_size_zero, ByteArray.isEmpty, size_toByteArray]
/-- A slice is empty if and only if its size is zero. -/
public theorem isEmpty_iff_size_eq_zero : s.isEmpty = true ↔ s.size = 0 := by
  rw [isEmpty_eq_beq_size_zero, beq_iff_eq]
/-- A slice is empty if and only if it converts to the empty byte array. -/
public theorem isEmpty_iff_toByteArray_eq_empty :
    s.isEmpty = true ↔ s.toByteArray = ByteArray.empty := by
  rw [isEmpty_iff_size_eq_zero, ← size_toByteArray, ByteArray.size_eq_zero_iff]
/-- A slice is empty if and only if its list of bytes is empty. -/
public theorem isEmpty_iff_toList_eq_nil : s.isEmpty = true ↔ s.toByteArray.data.toList = [] := by
  rw [isEmpty_iff_size_eq_zero, ← size_toByteArray, ← ByteArray.size_data, ← Array.length_toList,
    List.length_eq_zero_iff]
/-- `isEmpty` returns `true` on the empty slice. -/
public theorem isEmpty_empty : ByteSlice.empty.isEmpty = true := by
  rw [isEmpty_iff_size_eq_zero, size_empty]

/-! ## Removing bytes -/
/-- `pop` retains the prefix of length `s.size - 1`. -/
public theorem toByteArray_pop : s.pop.toByteArray = s.toByteArray.extract 0 (s.size - 1) :=
  toByteArray_slice s 0 (s.size - 1)
/-- Applying `pop` to a slice applies `Array.pop` to its data. -/
public theorem data_toByteArray_pop : s.pop.toByteArray.data = s.toByteArray.data.pop := by
  rw [toByteArray_pop, ByteArray.data_extract, Array.extract_eq_pop]; simp [ByteArray.size_data]
/-- On the list of bytes, `pop` acts as `List.dropLast`. -/
public theorem toList_data_toByteArray_pop :
    s.pop.toByteArray.data.toList = s.toByteArray.data.toList.dropLast := by
  rw [data_toByteArray_pop, Array.toList_pop]
/-- The size of `s.pop` is `s.size - 1`. -/
public theorem size_pop : s.pop.size = s.size - 1 := by rw [pop, size_slice]; omega
/-- `pop` preserves the byte at each remaining index. -/
public theorem getElem_pop (i : Nat) (h : i < s.pop.size) :
    s.pop[i] = s[i]'(by rw [size_pop] at h; omega) := by
  simpa using getElem_slice s 0 (s.size - 1) i h
/-- `popFront` extracts the bytes starting at index one. -/
public theorem toByteArray_popFront : s.popFront.toByteArray = s.toByteArray.extract 1 s.size :=
  toByteArray_slice s 1 s.size
/-- The data of `s.popFront` is the suffix of the data starting at index one. -/
public theorem data_toByteArray_popFront :
    s.popFront.toByteArray.data = s.toByteArray.data.extract 1 s.size := by
  rw [toByteArray_popFront, ByteArray.data_extract]
/-- On the list of bytes, `popFront` acts as `List.tail`. -/
public theorem toList_data_toByteArray_popFront :
    s.popFront.toByteArray.data.toList = s.toByteArray.data.toList.tail := by
  rw [data_toByteArray_popFront, Array.toList_extract, List.extract_eq_take_drop,
    List.take_of_length_le (by simp [ByteArray.size_data]), List.drop_one]
/-- The size of `s.popFront` is `s.size - 1`. -/
public theorem size_popFront : s.popFront.size = s.size - 1 := by rw [popFront, size_slice]; omega
/-- The byte at index `i` after `popFront` was at index `i + 1`. -/
public theorem getElem_popFront (i : Nat) (h : i < s.popFront.size) :
    s.popFront[i] = s[i + 1]'(by rw [size_popFront] at h; omega) := by
  simpa only [Nat.one_add] using getElem_slice s 1 s.size i h

end

/-! ## Left folds -/
section
variable {m : Type u → Type v} [Monad m] {β : Type u} (s : ByteSlice)
variable (f : β → UInt8 → m β) (init : β)
/-- `foldlM` agrees with `List.foldlM` on the slice's bytes. -/
public theorem foldlM_eq_foldlM_toList :
    s.foldlM f init = s.toByteArray.data.toList.foldlM f init := by
  have loop (a : ByteArray) (stop : Nat) (hs : stop ≤ a.size) (i j : Nat)
      (h : j + i = stop) (b : β) :
      ByteArray.foldlM.loop f a stop hs i j b = (a.data.extract j stop).toList.foldlM f b := by
    induction i generalizing j b with
    | zero =>
      have hj : j = stop := by omega
      subst j; rw [ByteArray.foldlM.loop]; simp
    | succ i ih =>
      have hj : j < stop := by omega
      have ha : j < a.data.size := Nat.lt_of_lt_of_le hj hs
      have he : stop - j = stop - (j + 1) + 1 := by omega
      rw [ByteArray.foldlM.loop, dite_eq_left hj, Array.toList_extract, List.extract_eq_take_drop,
        he, ← List.getElem_cons_drop (h := by simpa using ha),
        List.take_succ_cons, List.foldlM_cons]
      apply bind_congr; intro b'
      simpa only [Array.toList_extract, List.extract_eq_take_drop] using ih (j + 1) (by omega) b'
  rw [ByteSlice.foldlM, ByteArray.foldlM]
  simp only [s.stop_le_size_byteArray, ↓reduceDIte]
  rw [loop _ _ _ _ _ (Nat.add_sub_of_le s.start_le_stop), data_toByteArray]
/-- `foldlM` agrees with `ByteArray.foldlM` on the slice's byte array. -/
public theorem foldlM_eq_foldlM_toByteArray : s.foldlM f init = s.toByteArray.foldlM f init := by
  rw [foldlM_eq_foldlM_toList]
  have h := foldlM_eq_foldlM_toList (ByteSlice.ofByteArray s.toByteArray) f init
  rw [toByteArray_ofByteArray] at h; exact h.symm
/-- `foldlM` agrees with `Array.foldlM` on the data of `s.toByteArray`. -/
public theorem foldlM_eq_foldlM_data : s.foldlM f init = s.toByteArray.data.foldlM f init := by
  rw [foldlM_eq_foldlM_toList, ← Array.foldlM_toList]
/-- A monadic left fold over the empty slice returns `pure init`. -/
@[simp] public theorem foldlM_empty : ByteSlice.empty.foldlM f init = pure init := by
  simp [foldlM_eq_foldlM_toList]
end

section
variable {β : Type u} (s : ByteSlice) (f : β → UInt8 → β) (init : β)
/-- `foldl` agrees with `List.foldl` on the slice's bytes. -/
public theorem foldl_eq_foldl_toList : s.foldl f init = s.toByteArray.data.toList.foldl f init := by
  rw [List.foldl_eq_foldlM]; exact foldlM_eq_foldlM_toList (m := Id) s f init
/-- `foldl` agrees with `Array.foldl` on the data of `s.toByteArray`. -/
public theorem foldl_eq_foldl_data : s.foldl f init = s.toByteArray.data.foldl f init := by
  rw [foldl_eq_foldl_toList, Array.foldl_toList]
/-- `foldl` agrees with `ByteArray.foldl` on the slice's byte array. -/
public theorem foldl_eq_foldl_toByteArray : s.foldl f init = s.toByteArray.foldl f init :=
  foldlM_eq_foldlM_toByteArray (m := Id) s f init
/-- A left fold over the empty slice returns its initial value. -/
@[simp] public theorem foldl_empty : ByteSlice.empty.foldl f init = init :=
  foldlM_empty (m := Id) f init
end

/-! ## Iteration -/
variable {m : Type u → Type v} [Monad m] {β : Type u} (s : ByteSlice)
variable (init : β) (f : UInt8 → β → m (ForInStep β))
/-- Iterating over a slice agrees with iterating over its byte array. -/
public theorem forIn_eq_forIn_toByteArray : forIn s init f = forIn s.toByteArray init f := by
  have loop (i : Nat) (hi : i ≤ s.size) (hj : i ≤ s.toByteArray.size) (b : β) :
      ByteSlice.forIn.loop s f i hi b = ByteArray.forIn.loop s.toByteArray f i hj b := by
    induction i generalizing b with
    | zero => rw [ByteSlice.forIn.loop, ByteArray.forIn.loop]
    | succ i ih =>
      rw [ByteSlice.forIn.loop, ByteArray.forIn.loop]
      simp only [getElem_toByteArray, size_toByteArray]
      apply bind_congr; intro step
      cases step with
      | done b => rfl  -- `done` returns `pure b`
      | yield b => exact ih (Nat.le_of_succ_le hi) (Nat.le_of_succ_le hj) b
  have finish (j : Nat) (hj : j ≤ s.toByteArray.size) (h : j = s.size) :
      ByteSlice.forIn.loop s f s.size (Nat.le_refl _) init = ByteArray.forIn.loop
        s.toByteArray f j hj init := by subst h; exact loop s.size (Nat.le_refl _) hj init
  exact finish s.toByteArray.size (Nat.le_refl _) (size_toByteArray s)
/-- Iterating over a slice agrees with iterating over its list of bytes. -/
public theorem forIn_eq_forIn_toList : forIn s init f = forIn s.toByteArray.data.toList init f := by
  have loop (a : ByteArray) (i : Nat) (h : i ≤ a.size) (b : β) :
      ByteArray.forIn.loop a f i h b = forIn (a.data.toList.drop (a.size - i)) b f := by
    induction i generalizing b with
    | zero => rw [ByteArray.forIn.loop, Nat.sub_zero, ← ByteArray.size_data, ← Array.length_toList,
        List.drop_length, List.forIn_nil]
    | succ i ih =>
      have hi : a.size - (i + 1) < a.data.toList.length := by simp [ByteArray.size_data]; omega
      rw [ByteArray.forIn.loop, ← List.getElem_cons_drop hi, Array.getElem_toList,
        ← ByteArray.getElem_eq_getElem_data, List.forIn_cons]
      have h₁ : a.size - (i + 1) = a.size - 1 - i := by omega
      have h₂ : a.size - (i + 1) + 1 = a.size - i := by omega
      rw [h₂]
      simp only [h₁]
      apply bind_congr; intro step
      cases step with
      | done b => rfl  -- `done` returns `pure b`
      | yield b => exact ih (Nat.le_of_succ_le h) b
  rw [forIn_eq_forIn_toByteArray]
  show ByteArray.forIn s.toByteArray init f = _  -- Unfold the array iteration instance.
  rw [ByteArray.forIn, loop]
  simp
/-- Iterating over the empty slice returns `pure init`. -/
@[simp] public theorem forIn_empty : forIn ByteSlice.empty init f = pure init := by
  simp [forIn_eq_forIn_toList]

end ByteSlice
