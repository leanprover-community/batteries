
/-
Copyright (c) 2021 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro, François G. Dorais
-/
module

public import Std.Data.ByteSlice
import all Std.Data.ByteSlice  -- for unfolding `ByteSlice` definitions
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

/-! ### `size`, `getElem`, `toByteArray`, and `slice` -/

@[simp]
public theorem size_empty : ByteSlice.empty.size = 0 := by
  simp [ByteSlice.size, ByteSlice.empty, ByteSlice.start, ByteSlice.stop]

@[simp]
public theorem toByteArray_empty : ByteSlice.empty.toByteArray = ByteArray.empty := by
  simp [ByteSlice.toByteArray, ByteSlice.empty, ByteSlice.start, ByteSlice.size, ByteSlice.stop,
    ByteSlice.byteArray]

@[simp]
public theorem size_ofByteArray (ba : ByteArray) : (ByteSlice.ofByteArray ba).size = ba.size := by
  simp [ByteSlice.size, ByteSlice.ofByteArray, ByteSlice.start, ByteSlice.stop]

@[simp]
public theorem toByteArray_ofByteArray (ba : ByteArray) :
    (ByteSlice.ofByteArray ba).toByteArray = ba := by
  simp [ByteSlice.toByteArray, ByteSlice.ofByteArray, ByteSlice.byteArray, ByteSlice.start,
    ByteSlice.size, ByteSlice.stop]

public theorem data_toByteArray (s : ByteSlice) :
    s.toByteArray.data = s.byteArray.data.extract s.start s.stop := by
  rw [ByteSlice.toByteArray, ← stop_eq_start_add_size, ByteArray.data_extract]

@[simp]
public theorem size_toByteArray (s : ByteSlice) : s.toByteArray.size = s.size := by
  rw [ByteSlice.toByteArray, ByteArray.size_extract, ← stop_eq_start_add_size,
    Nat.min_eq_left s.stop_le_size_byteArray]
  rfl

public theorem getElem_eq_getElem_byteArray (s : ByteSlice) (i : Nat) (h : i < s.size) :
    s[i] = s.byteArray[s.start + i]'(by
      have := s.stop_le_size_byteArray
      have := s.stop_eq_start_add_size
      omega) := by
  rfl

@[simp]
public theorem getElem_toByteArray (s : ByteSlice) (i : Nat) (h : i < s.toByteArray.size) :
    s.toByteArray[i] = s[i]'(size_toByteArray s ▸ h) := by
  simp only [ByteSlice.toByteArray, ByteArray.getElem_extract]
  rfl

@[simp]
public theorem toByteArray_slice (s : ByteSlice) (start stop : Nat) :
    (s.slice start stop).toByteArray = s.toByteArray.extract start stop := by
  have h₂ : s.start + min stop s.size ≤ s.byteArray.size := by
    have := s.stop_le_size_byteArray
    have := s.stop_eq_start_add_size
    omega
  have hstop : min (s.start + stop) s.stop = s.start + min stop s.size := by
    have := s.stop_eq_start_add_size
    omega
  ext1
  rw [data_toByteArray, ByteArray.data_extract, data_toByteArray, Array.extract_extract, hstop]
  unfold ByteSlice.slice
  simp only [h₂, ↓reduceDIte]
  split
  · rename_i h₁
    change s.byteArray.data.extract (s.start + min start s.size) (s.start + min stop s.size) = _
    by_cases hstart : start ≤ s.size
    · rw [Nat.min_eq_left hstart]
    · rw [Array.extract_eq_empty_of_le (by omega), Array.extract_eq_empty_of_le (by omega)]
  · rename_i h₁
    change s.byteArray.data.extract (s.start + min stop s.size) (s.start + min stop s.size) = _
    rw [Array.extract_eq_empty_of_le (Nat.min_le_left _ _),
      Array.extract_eq_empty_of_le (Nat.le_trans (Nat.min_le_left _ _) (by omega))]

@[simp]
public theorem size_slice (s : ByteSlice) (start stop : Nat) :
    (s.slice start stop).size = min stop s.size - start := by
  rw [← size_toByteArray, toByteArray_slice, ByteArray.size_extract, size_toByteArray]

public theorem getElem_slice (s : ByteSlice) (start stop i : Nat)
    (h : i < (s.slice start stop).size) :
    (s.slice start stop)[i] = s[start + i]'(by rw [size_slice] at h; omega) := by
  have h1 : i < (s.slice start stop).toByteArray.size := by simpa using h
  rw [← getElem_toByteArray (s.slice start stop) i h1]
  simp only [toByteArray_slice, ByteArray.getElem_extract, getElem_toByteArray]

/-! ### `isEmpty` -/

public theorem isEmpty_eq_beq_size_zero (s : ByteSlice) : s.isEmpty = (s.size == 0) := by
  have := s.start_le_stop
  apply Bool.eq_iff_iff.mpr
  simp only [ByteSlice.isEmpty, ByteSlice.size, beq_iff_eq]
  omega

public theorem isEmpty_eq_toByteArray_isEmpty (s : ByteSlice) :
    s.isEmpty = s.toByteArray.isEmpty := by
  rw [isEmpty_eq_beq_size_zero, ByteArray.isEmpty, size_toByteArray]

public theorem isEmpty_iff_size_eq_zero (s : ByteSlice) : s.isEmpty = true ↔ s.size = 0 := by
  rw [isEmpty_eq_beq_size_zero, beq_iff_eq]

public theorem isEmpty_iff_toByteArray_eq_empty (s : ByteSlice) :
    s.isEmpty = true ↔ s.toByteArray = ByteArray.empty := by
  rw [isEmpty_iff_size_eq_zero, ← size_toByteArray, ByteArray.size_eq_zero_iff]

public theorem isEmpty_iff_toList_eq_nil (s : ByteSlice) :
    s.isEmpty = true ↔ s.toByteArray.data.toList = [] := by
  rw [isEmpty_iff_size_eq_zero, ← size_toByteArray, ← ByteArray.size_data, ← Array.length_toList,
    List.length_eq_zero_iff]

public theorem isEmpty_empty : ByteSlice.empty.isEmpty = true := by
  simp [ByteSlice.isEmpty, ByteSlice.empty, ByteSlice.start, ByteSlice.stop]

/-! ### `pop` and `popFront` -/

public theorem toByteArray_pop (s : ByteSlice) :
    s.pop.toByteArray = s.toByteArray.extract 0 (s.size - 1) :=
  toByteArray_slice s 0 (s.size - 1)

public theorem data_toByteArray_pop (s : ByteSlice) :
    s.pop.toByteArray.data = s.toByteArray.data.pop := by
  rw [toByteArray_pop, ByteArray.data_extract, Array.extract_eq_pop]
  simp [ByteArray.size_data]

public theorem toList_data_toByteArray_pop (s : ByteSlice) :
    s.pop.toByteArray.data.toList = s.toByteArray.data.toList.dropLast := by
  rw [data_toByteArray_pop, Array.toList_pop]

public theorem size_pop (s : ByteSlice) : s.pop.size = s.size - 1 := by
  rw [pop, size_slice]
  omega

public theorem getElem_pop (s : ByteSlice) (i : Nat) (h : i < s.pop.size) :
    s.pop[i] = s[i]'(by rw [size_pop] at h; omega) := by
  simpa using getElem_slice s 0 (s.size - 1) i h

public theorem toByteArray_popFront (s : ByteSlice) :
    s.popFront.toByteArray = s.toByteArray.extract 1 s.size :=
  toByteArray_slice s 1 s.size

public theorem data_toByteArray_popFront (s : ByteSlice) :
    s.popFront.toByteArray.data = s.toByteArray.data.extract 1 s.size := by
  rw [toByteArray_popFront, ByteArray.data_extract]

public theorem toList_data_toByteArray_popFront (s : ByteSlice) :
    s.popFront.toByteArray.data.toList = s.toByteArray.data.toList.tail := by
  rw [data_toByteArray_popFront, Array.toList_extract, List.extract_eq_take_drop,
    List.take_of_length_le (by simp [ByteArray.size_data]), List.drop_one]

public theorem size_popFront (s : ByteSlice) : s.popFront.size = s.size - 1 := by
  rw [popFront, size_slice]
  omega

public theorem getElem_popFront (s : ByteSlice) (i : Nat) (h : i < s.popFront.size) :
    s.popFront[i] = s[i + 1]'(by rw [size_popFront] at h; omega) := by
  simpa [Nat.add_comm] using getElem_slice s 1 s.size i h

/-! ### `foldlM` and `foldl` -/

private theorem foldlM_loop_eq_list_foldlM [Monad m] (a : ByteArray) (f : β → UInt8 → m β)
    (stop : Nat) (hstop : stop ≤ a.size) (i j : Nat) (hji : j + i = stop) (init : β) :
    ByteArray.foldlM.loop f a stop hstop i j init =
      (a.data.extract j stop).toList.foldlM f init := by
  induction i generalizing j init with
  | zero =>
    have hjeq : j = stop := by omega
    subst hjeq
    rw [ByteArray.foldlM.loop]
    simp
  | succ i ih =>
    have hlt : j < stop := by omega
    rw [ByteArray.foldlM.loop]
    simp only [hlt, ↓reduceDIte]
    have hextract : (a.data.extract j stop).toList =
        a[j]'(Nat.lt_of_lt_of_le hlt hstop) :: (a.data.extract (j + 1) stop).toList := by
      have hlen : j < a.data.size := Nat.lt_of_lt_of_le hlt hstop
      rw [Array.toList_extract, Array.toList_extract, List.extract_eq_take_drop,
        List.extract_eq_take_drop]
      have hsub : stop - j = (stop - (j + 1)) + 1 := by omega
      rw [hsub, ← List.getElem_cons_drop (h := by simpa using hlen), List.take_succ_cons]
      rfl
    rw [hextract, List.foldlM_cons]
    congr 1
    funext b
    exact ih (j + 1) (by omega) b

public theorem foldlM_eq_foldlM_toList [Monad m] (s : ByteSlice) (f : β → UInt8 → m β)
    (init : β) : s.foldlM f init = s.toByteArray.data.toList.foldlM f init := by
  rw [ByteSlice.foldlM, ByteArray.foldlM]
  simp only [s.stop_le_size_byteArray, ↓reduceDIte]
  rw [foldlM_loop_eq_list_foldlM _ _ _ _ _ _ (Nat.add_sub_of_le s.start_le_stop),
    data_toByteArray]

public theorem foldlM_eq_foldlM_toByteArray [Monad m] (s : ByteSlice) (f : β → UInt8 → m β)
    (init : β) : s.foldlM f init = s.toByteArray.foldlM f init := by
  rw [foldlM_eq_foldlM_toList, ByteArray.foldlM]
  simp only [Nat.le_refl, ↓reduceDIte]
  rw [foldlM_loop_eq_list_foldlM _ _ _ _ _ _ (by omega)]
  simp only [← ByteArray.size_data, Array.extract_size]

public theorem foldlM_eq_foldlM_data [Monad m] (s : ByteSlice)
    (f : β → UInt8 → m β) (init : β) : s.foldlM f init = s.toByteArray.data.foldlM f init := by
  rw [foldlM_eq_foldlM_toList, ← Array.foldlM_toList]

@[simp]
public theorem foldlM_empty [Monad m] (f : β → UInt8 → m β) (init : β) :
    ByteSlice.empty.foldlM f init = pure init := by
  rw [foldlM_eq_foldlM_toList, toByteArray_empty]
  rfl

public theorem foldl_eq_foldl_toList (s : ByteSlice) (f : β → UInt8 → β) (init : β) :
    s.foldl f init = s.toByteArray.data.toList.foldl f init := by
  rw [ByteSlice.foldl, foldlM_eq_foldlM_toList]
  generalize s.toByteArray.data.toList = l
  induction l generalizing init with
  | nil => rfl
  | cons a l ih => exact ih (f init a)

public theorem foldl_eq_foldl_data (s : ByteSlice) (f : β → UInt8 → β) (init : β) :
    s.foldl f init = s.toByteArray.data.foldl f init := by
  rw [foldl_eq_foldl_toList, Array.foldl_toList]

public theorem foldl_eq_foldl_toByteArray (s : ByteSlice) (f : β → UInt8 → β) (init : β) :
    s.foldl f init = s.toByteArray.foldl f init := by
  rw [ByteSlice.foldl, ByteArray.foldl, foldlM_eq_foldlM_toByteArray]
  rfl

@[simp]
public theorem foldl_empty (f : β → UInt8 → β) (init : β) :
    ByteSlice.empty.foldl f init = init := by
  rw [foldl_eq_foldl_toList, toByteArray_empty]
  rfl

/-! ### `forIn` -/

private theorem forIn_loop_eq_forIn_toList [Monad m] (s : ByteSlice) (i : Nat) (h : i ≤ s.size)
    (b : β) (f : UInt8 → β → m (ForInStep β)) :
    ByteSlice.forIn.loop s f i h b =
      forIn (s.toByteArray.data.toList.drop (s.size - i)) b f := by
  induction i generalizing b with
  | zero =>
    rw [ByteSlice.forIn.loop]
    have hdrop : s.toByteArray.data.toList.drop (s.size - 0) = [] := by
      simp [Array.length_toList, ByteArray.size_data]
    rw [hdrop]
    rfl
  | succ i ih =>
    rw [ByteSlice.forIn.loop]
    have hidx : s.size - (i + 1) < s.toByteArray.data.toList.length := by
      simp [Array.length_toList, ByteArray.size_data]
      omega
    have hdrop : s.toByteArray.data.toList.drop (s.size - (i + 1)) =
        s[s.size - 1 - i]'(by omega) :: s.toByteArray.data.toList.drop (s.size - i) := by
      have h1 : s.size - (i + 1) = s.size - 1 - i := by omega
      have h2 : s.size - (i + 1) + 1 = s.size - i := by omega
      rw [← List.getElem_cons_drop hidx, h2]
      congr 1
      have h3 : s.size - (i + 1) < s.toByteArray.size := by rw [size_toByteArray]; omega
      rw [Array.getElem_toList, ← ByteArray.getElem_eq_getElem_data, getElem_toByteArray s _ h3]
      congr 1
    rw [hdrop, List.forIn_cons]
    congr 1
    funext step
    cases step with
    | done b => rfl
    | yield b => exact ih (Nat.le_of_succ_le h) b

private theorem byteArray_forIn_loop_eq_forIn_toList [Monad m] (a : ByteArray) (i : Nat)
    (h : i ≤ a.size) (b : β) (f : UInt8 → β → m (ForInStep β)) :
    ByteArray.forIn.loop a f i h b =
      forIn (a.data.toList.drop (a.size - i)) b f := by
  induction i generalizing b with
  | zero =>
    rw [ByteArray.forIn.loop]
    have hdrop : a.data.toList.drop (a.size - 0) = [] := by
      simp [Array.length_toList, ByteArray.size_data]
    rw [hdrop]
    rfl
  | succ i ih =>
    rw [ByteArray.forIn.loop]
    have hidx : a.size - (i + 1) < a.data.toList.length := by
      simp [Array.length_toList, ByteArray.size_data]
      omega
    have hdrop : a.data.toList.drop (a.size - (i + 1)) =
        a[a.size - 1 - i]'(by omega) :: a.data.toList.drop (a.size - i) := by
      have h1 : a.size - (i + 1) = a.size - 1 - i := by omega
      have h2 : a.size - (i + 1) + 1 = a.size - i := by omega
      rw [← List.getElem_cons_drop hidx, h2]
      congr 1
      rw [Array.getElem_toList, ← ByteArray.getElem_eq_getElem_data]
      congr 1
    rw [hdrop, List.forIn_cons]
    dsimp only
    congr 1
    funext step
    cases step with
    | done b => rfl
    | yield b => exact ih (Nat.le_of_succ_le h) b

public theorem forIn_eq_forIn_toList [Monad m] (s : ByteSlice) (init : β)
    (f : UInt8 → β → m (ForInStep β)) :
    forIn s init f = forIn s.toByteArray.data.toList init f := by
  show ByteSlice.forIn s init f = _
  rw [ByteSlice.forIn, forIn_loop_eq_forIn_toList]
  simp

public theorem forIn_eq_forIn_toByteArray [Monad m] (s : ByteSlice) (init : β)
    (f : UInt8 → β → m (ForInStep β)) :
    forIn s init f = forIn s.toByteArray init f := by
  rw [forIn_eq_forIn_toList]
  show _ = ByteArray.forIn s.toByteArray init f
  rw [ByteArray.forIn, byteArray_forIn_loop_eq_forIn_toList]
  simp

@[simp]
public theorem forIn_empty [Monad m] (init : β) (f : UInt8 → β → m (ForInStep β)) :
    forIn ByteSlice.empty init f = pure init := by
  rw [forIn_eq_forIn_toList, toByteArray_empty]
  rfl

end ByteSlice
