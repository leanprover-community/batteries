/-
Copyright (c) 2023 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

/-!
# Lemmas about `ByteArray`
-/

public section

namespace ByteArray

attribute [ext] ByteArray

instance : DecidableEq ByteArray :=
  fun _ _ => decidable_of_decidable_of_iff ByteArray.ext_iff.symm

theorem getElem_eq_data_getElem (a : ByteArray) (h : i < a.size) : a[i] = a.data[i] := rfl

/-! ## uget/uset -/

@[simp] theorem uset_eq_set (a : ByteArray) {i : USize} (h : i.toNat < a.size) (v : UInt8) :
    a.uset i v h = a.set i.toNat v := rfl

/-! ## empty -/

@[simp] theorem data_mkEmpty (cap) : (emptyWithCapacity cap).data = #[] := rfl

/-! ## push -/

@[simp] theorem get_push_eq (a : ByteArray) (x : UInt8) : (a.push x)[a.size] = x :=
  Array.getElem_push_eq ..

theorem get_push_lt (a : ByteArray) (x : UInt8) (i : Nat) (h : i < a.size) :
    (a.push x)[i]'(size_push .. ▸ Nat.lt_succ_of_lt h) = a[i] :=
  Array.getElem_push_lt ..

/-! ## set -/

@[simp] theorem size_set (a : ByteArray) (i : Fin a.size) (v : UInt8) :
    (a.set i v).size = a.size :=
  Array.size_set (h := i.2)

@[simp] theorem get_set_eq (a : ByteArray) (i : Fin a.size) (v : UInt8) : (a.set i v)[i.val] = v :=
  Array.getElem_set_self i.2

theorem get_set_ne (a : ByteArray) (i : Fin a.size) (v : UInt8) (hj : j < a.size) (h : i.val ≠ j) :
    (a.set i v)[j]'(a.size_set .. ▸ hj) = a[j] :=
  Array.getElem_set_ne (h := h) (h' := i.2) ..

theorem set_set (a : ByteArray) (i : Fin a.size) (v v' : UInt8) :
    (a.set i v).set i v' = a.set i v' :=
  ByteArray.ext <| Array.set_set (h := i.2) ..

/-! ## copySlice -/

@[simp] theorem data_copySlice (a i b j len exact) :
  (copySlice a i b j len exact).data = b.data.extract 0 j ++ a.data.extract i (i + len)
    ++ b.data.extract (j + min len (a.data.size - i)) b.data.size := rfl

/-! ## append -/

theorem get_append_left {a b : ByteArray} (hlt : i < a.size)
    (h : i < (a ++ b).size := size_append .. ▸ Nat.lt_of_lt_of_le hlt (Nat.le_add_right ..)) :
    (a ++ b)[i] = a[i] := by
  simp [getElem_eq_data_getElem]; exact Array.getElem_append_left hlt

theorem get_append_right {a b : ByteArray} (hle : a.size ≤ i) (h : i < (a ++ b).size)
    (h' : i - a.size < b.size := Nat.sub_lt_left_of_lt_add hle (size_append .. ▸ h)) :
    (a ++ b)[i] = b[i - a.size] := by
  simp [getElem_eq_data_getElem]; exact Array.getElem_append_right hle

/-! ## extract -/

theorem get_extract_aux {a : ByteArray} {start stop} (h : i < (a.extract start stop).size) :
    start + i < a.size := by
  apply Nat.add_lt_of_lt_sub'; apply Nat.lt_of_lt_of_le h
  rw [size_extract, ← Nat.sub_min_sub_right]; exact Nat.min_le_right ..

@[simp] theorem get_extract {a : ByteArray} {start stop} (h : i < (a.extract start stop).size) :
    (a.extract start stop)[i] = a[start+i]'(get_extract_aux h) := by
  simp [getElem_eq_data_getElem]

/-! ## toList -/

theorem toList_eq_data_toList (a : ByteArray) : a.toList = a.data.toList := by
  suffices ∀ i r, toList.loop a i r = r.reverse ++ a.data.toList.drop i by
    simpa [toList] using this 0 []
  intro i r
  fun_induction ByteArray.toList.loop a i r with
  | case1 i r h ih =>
    rw [ih, List.drop_eq_getElem_cons (i := i) (by simpa using h)]
    simp [get!, getElem!_pos a.data i h]
  | case2 i r h => simpa using h

@[simp] theorem length_toList (a : ByteArray) : a.toList.length = a.size := by
  simp [toList_eq_data_toList]

@[simp] theorem getElem_toList (a : ByteArray) (i : Nat) (h : i < a.toList.length) :
    a.toList[i] = a[i]'(by simpa using h) := by
  simp [toList_eq_data_toList, getElem_eq_data_getElem]

@[simp] theorem toList_push (a : ByteArray) (x : UInt8) :
    (a.push x).toList = a.toList ++ [x] := by
  simp [toList_eq_data_toList]

@[simp] theorem toList_append (a b : ByteArray) : (a ++ b).toList = a.toList ++ b.toList := by
  simp [toList_eq_data_toList]

@[simp] theorem _root_.List.toList_toByteArray (l : List UInt8) : l.toByteArray.toList = l := by
  simp [toList_eq_data_toList]

@[simp] theorem toByteArray_toList (a : ByteArray) : a.toList.toByteArray = a := by
  simp [ByteArray.ext_iff, toList_eq_data_toList]

@[simp] theorem toList_inj {a b : ByteArray} : a.toList = b.toList ↔ a = b := by
  simp [ByteArray.ext_iff, toList_eq_data_toList]

@[simp] theorem toList_eq_nil_iff {a : ByteArray} : a.toList = [] ↔ a = empty := by
  simp [ByteArray.ext_iff, toList_eq_data_toList]

@[simp] theorem toList_extract (a : ByteArray) (i j : Nat) :
    (a.extract i j).toList = a.toList.extract i j := by
  simp [toList_eq_data_toList]

/-! ## ofFn -/

/-- `ofFn f` with `f : Fin n → UInt8` returns the byte array whose `i`th element is `f i`. -/
@[inline] def ofFn (f : Fin n → UInt8) : ByteArray :=
  Fin.foldl n (fun acc i => acc.push (f i)) (emptyWithCapacity n)

@[simp] theorem ofFn_zero (f : Fin 0 → UInt8) : ofFn f = empty := by simp [ofFn]

theorem ofFn_succ (f : Fin (n+1) → UInt8) :
    ofFn f = (ofFn fun i => f i.castSucc).push (f (Fin.last n)) := by
  simp [ofFn, Fin.foldl_succ_last, emptyWithCapacity]

@[simp] theorem data_ofFn (f : Fin n → UInt8) : (ofFn f).data = .ofFn f := by
  induction n with
  | zero => simp
  | succ n ih => simp [ofFn_succ, Array.ofFn_succ, ih, Fin.last]

@[simp] theorem size_ofFn (f : Fin n → UInt8) : (ofFn f).size = n := by
  simp [size]

@[simp] theorem get_ofFn (f : Fin n → UInt8) (i : Fin (ofFn f).size) :
    (ofFn f).get i = f (i.cast (size_ofFn f)) := by
  simp [get, Fin.cast]

@[simp] theorem getElem_ofFn (f : Fin n → UInt8) (i) (h : i < (ofFn f).size) :
    (ofFn f)[i] = f ⟨i, size_ofFn f ▸ h⟩ := get_ofFn f ⟨i, h⟩

@[simp] theorem toList_ofFn (f : Fin n → UInt8) : (ofFn f).toList = List.ofFn f := by
  simp [toList_eq_data_toList]

/-! ## map/mapM -/

/--
Unsafe optimized implementation of `mapM`.

This function is unsafe because it relies on the implementation limit that the size of an array is
always less than `USize.size`.
-/
@[inline]
unsafe def mapMUnsafe [Monad m] (a : ByteArray) (f : UInt8 → m UInt8) : m ByteArray :=
  loop a 0 a.usize
where
  /-- Inner loop for `mapMUnsafe`. -/
  @[specialize]
  loop (a : ByteArray) (k s : USize) := do
    if k < a.usize then
      let x := a.uget k lcProof
      let y ← f x
      let a := a.uset k y lcProof
      loop a (k+1) s
    else pure a

/-- `mapM f a` applies the monadic function `f` to each element of the array. -/
@[implemented_by mapMUnsafe]
def mapM [Monad m] (a : ByteArray) (f : UInt8 → m UInt8) : m ByteArray := do
  let mut r := a
  for i in [0:r.size] do
    r := r.set! i (← f r[i]!)
  return r

/-- `map f a` applies the function `f` to each element of the array. -/
@[inline]
def map (a : ByteArray) (f : UInt8 → UInt8) : ByteArray :=
  mapM (m:=Id) a f

-- proof-specific: The prefix records exactly the bytes already overwritten by mapM.
private theorem forIn_range'_mapM [Monad m] [LawfulMonad m] (f : UInt8 → m UInt8)
    (pre suf : List UInt8) (r : ByteArray) (hr : r.data.toList = pre ++ suf) :
    forIn (List.range' pre.length suf.length 1) r
      (fun i r => do
        let y ← f r[i]!
        pure (.yield (r.set! i y))) =
    (fun ys => ByteArray.mk (pre ++ ys).toArray) <$> suf.mapM f := by
  induction suf generalizing pre r with
  | nil =>
    have hmk : r = ByteArray.mk pre.toArray := by
      apply ByteArray.ext
      apply Array.toList_inj.mp
      simpa using hr
    simp [hmk]
  | cons x xs ih =>
    have hlt : pre.length < r.size := by
      have : r.size = (pre ++ x :: xs).length := by
        rw [ByteArray.size, ← Array.length_toList, hr]
      simp [this]
    have hget : r[pre.length]! = x := by
      rw [getElem!_pos r pre.length hlt, getElem_eq_data_getElem, ← Array.getElem_toList]
      simp [hr]
    have hset (y : UInt8) : (r.set! pre.length y).data.toList = (pre ++ [y]) ++ xs := by
      have : (r.set! pre.length y).data = r.data.setIfInBounds pre.length y := rfl
      rw [this, Array.toList_setIfInBounds, hr]
      simp [List.set_append_right]
    simp only [List.length_cons, List.range'_succ, List.forIn_cons, hget, List.mapM_cons,
      map_eq_pure_bind, bind_assoc, pure_bind]
    congr 1
    funext y
    specialize ih (pre ++ [y]) (r.set! pre.length y) (hset y)
    simp only [List.length_append, List.length_singleton] at ih
    rw [ih]
    simp only [map_eq_pure_bind, List.append_assoc, List.cons_append, List.nil_append]

/-- Mapping over a byte array wraps the result of mapping over its underlying array. -/
theorem mapM_eq_mk_mapM [Monad m] [LawfulMonad m] (a : ByteArray) (f : UInt8 → m UInt8) :
    a.mapM f = ByteArray.mk <$> a.data.mapM f := by
  unfold mapM
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  have h := forIn_range'_mapM (m := m) f [] a.data.toList a (by simp)
  simp only [List.length_nil, Array.length_toList, List.nil_append] at h
  rw [← ByteArray.size_data, h, Array.mapM_eq_mapM_toList, ← comp_map]
  simp only [bind_pure, Function.comp_def]

/-- Taking `data` after `mapM` gives the monadic map of the underlying array. -/
@[simp] theorem data_mapM [Monad m] [LawfulMonad m] (a : ByteArray) (f : UInt8 → m UInt8) :
    ByteArray.data <$> a.mapM f = a.data.mapM f := by
  simp [mapM_eq_mk_mapM]

/-- Mapping a monadic function over the empty byte array returns it without effects. -/
@[simp] theorem mapM_empty [Monad m] [LawfulMonad m] (f : UInt8 → m UInt8) :
    empty.mapM f = pure empty := by
  simp [mapM_eq_mk_mapM]; rfl

/-- The underlying array of `a.map f` is `a.data.map f`. -/
@[simp] theorem data_map (a : ByteArray) (f : UInt8 → UInt8) :
    (a.map f).data = a.data.map f := by
  simp [map, mapM_eq_mk_mapM]; rfl

/-- Mapping a pure function with `mapM` returns the result of `map` without effects. -/
@[simp] theorem mapM_pure [Monad m] [LawfulMonad m] (a : ByteArray) (f : UInt8 → UInt8) :
    a.mapM (fun b => (pure (f b) : m UInt8)) = pure (a.map f) := by
  rw [mapM_eq_mk_mapM, Array.mapM_pure, map_pure, ← data_map]

/-- Mapping preserves the size of a byte array. -/
@[simp] theorem size_map (a : ByteArray) (f : UInt8 → UInt8) : (a.map f).size = a.size := by
  rw [size, data_map, Array.size_map, size]

/-- The byte at index `i` of `a.map f` is `f` applied to the byte at index `i` of `a`. -/
@[simp] theorem getElem_map (a : ByteArray) (f : UInt8 → UInt8) (i : Nat)
    (h : i < (a.map f).size) :
    (a.map f)[i] = f (a[i]'(by rwa [size_map] at h)) := by
  simp [getElem_eq_data_getElem]

/-- Mapping over the empty byte array gives the empty byte array. -/
@[simp] theorem map_empty (f : UInt8 → UInt8) : empty.map f = empty := by
  ext <;> simp

/-- Mapping `id` leaves a byte array unchanged. -/
@[simp] theorem map_id (a : ByteArray) : a.map id = a := by
  ext <;> simp

/-- Mapping `fun b => b` leaves a byte array unchanged. -/
@[simp] theorem map_id' (a : ByteArray) : a.map (fun b => b) = a :=
  map_id a

/-- Two successive maps equal a single map of the composite function. -/
@[simp] theorem map_map (a : ByteArray) (f g : UInt8 → UInt8) :
    (a.map f).map g = a.map (g ∘ f) := by
  ext <;> simp

/-- Mapping after `push` appends the mapped byte to the mapped array. -/
@[simp] theorem map_push (a : ByteArray) (x : UInt8) (f : UInt8 → UInt8) :
    (a.push x).map f = (a.map f).push (f x) := by
  ext <;> simp

/-- Mapping distributes over byte array concatenation. -/
@[simp] theorem map_append (a b : ByteArray) (f : UInt8 → UInt8) :
    (a ++ b).map f = a.map f ++ b.map f := by
  ext <;> simp

/-- Mapping over `ofFn f` composes the map with `f`. -/
@[simp] theorem map_ofFn (f : Fin n → UInt8) (g : UInt8 → UInt8) :
    (ofFn f).map g = ofFn (g ∘ f) := by
  apply ByteArray.ext
  simp [Array.map_ofFn]

@[simp] theorem toList_map (a : ByteArray) (f : UInt8 → UInt8) :
    (a.map f).toList = a.toList.map f := by
  simp [toList_eq_data_toList]
