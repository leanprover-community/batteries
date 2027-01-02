/-
Copyright (c) 2022 Jannis Limperg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jannis Limperg, James Gallicchio, F. G. Dorais
-/
module

public section

instance : Coe String Substring.Raw := ⟨String.toRawSubstring⟩

namespace String

/-- Count the occurrences of a character in a string. -/
def count (s : String) (c : Char) : Nat :=
  s.foldl (fun n d => if d = c then n + 1 else n) 0

private theorem foldl_count_eq (l : List Char) (c : Char) (init : Nat) :
    l.foldl (fun n d => if d = c then n + 1 else n) init = init + l.count c := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.count_cons, beq_iff_eq, ih]
    split <;> omega

theorem count_ofList (l : List Char) (c : Char) : (String.ofList l).count c = l.count c := by
  simpa [count, String.foldl_eq_foldl_toList] using foldl_count_eq l c 0

@[simp] theorem count_empty (c : Char) : "".count c = 0 := by
  simpa using count_ofList [] c

@[simp] theorem count_push (s : String) (c d : Char) :
    (s.push c).count d = s.count d + if c = d then 1 else 0 := by
  rw [← String.ofList_toList (s := s.push c), count_ofList, String.toList_push,
    List.count_append, List.count_cons, List.count_nil, Nat.zero_add]
  simp only [beq_iff_eq]
  have h : s.count d = s.toList.count d := by
    conv => lhs; rw [← String.ofList_toList (s := s)]
    exact count_ofList s.toList d
  rw [h]

@[simp] theorem count_append (s t : String) (c : Char) :
    (s ++ t).count c = s.count c + t.count c := by
  rw [← String.ofList_toList (s := s ++ t), count_ofList, String.toList_append, List.count_append]
  have hs : s.count c = s.toList.count c := by
    conv => lhs; rw [← String.ofList_toList (s := s)]
    exact count_ofList s.toList c
  have ht : t.count c = t.toList.count c := by
    conv => lhs; rw [← String.ofList_toList (s := t)]
    exact count_ofList t.toList c
  rw [hs, ht]

@[simp] theorem count_singleton (c d : Char) :
    (String.singleton c).count d = if c = d then 1 else 0 := by
  rw [← String.ofList_toList (s := String.singleton c), count_ofList, String.toList_singleton,
    List.count_cons, List.count_nil, Nat.zero_add]
  simp only [beq_iff_eq]

theorem count_eq_zero_iff (s : String) (c : Char) : s.count c = 0 ↔ c ∉ s.toList := by
  have h : s.count c = s.toList.count c := by
    conv => lhs; rw [← String.ofList_toList (s := s)]
    exact count_ofList s.toList c
  rw [h, List.count_eq_zero]

theorem count_pos_iff (s : String) (c : Char) : 0 < s.count c ↔ c ∈ s.toList := by
  have h : s.count c = s.toList.count c := by
    conv => lhs; rw [← String.ofList_toList (s := s)]
    exact count_ofList s.toList c
  rw [h, List.count_pos_iff]

theorem count_le_length (s : String) (c : Char) : s.count c ≤ s.length := by
  have h : s.count c = s.toList.count c := by
    conv => lhs; rw [← String.ofList_toList (s := s)]
    exact count_ofList s.toList c
  rw [h, String.length]
  exact List.count_le_length

theorem count_eq_length_iff (s : String) (c : Char) :
    s.count c = s.length ↔ ∀ d ∈ s.toList, d = c := by
  have hcount : s.count c = s.toList.count c := by
    conv => lhs; rw [← String.ofList_toList (s := s)]
    exact count_ofList s.toList c
  rw [hcount, ← String.length_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.count_cons, List.length_cons, List.forall_mem_cons]
    by_cases h : c = a
    · subst h
      simp [ih]
    · simp [Ne.symm h]
      exact Nat.ne_of_lt (Nat.lt_succ_of_le List.count_le_length)

theorem count_le_of_sublist {s₁ s₂ : String} (h : s₁.toList.Sublist s₂.toList) (c : Char) :
    s₁.count c ≤ s₂.count c := by
  have h₁ : s₁.count c = s₁.toList.count c := by
    conv => lhs; rw [← String.ofList_toList (s := s₁)]
    exact count_ofList s₁.toList c
  have h₂ : s₂.count c = s₂.toList.count c := by
    conv => lhs; rw [← String.ofList_toList (s := s₂)]
    exact count_ofList s₂.toList c
  rw [h₁, h₂]
  exact h.count_le c

private def utf8Len : List Char → Nat
  | [] => 0
  | c :: cs => utf8Len cs + c.utf8Size

private theorem utf8Len_append (cs₁ cs₂ : List Char) :
    utf8Len (cs₁ ++ cs₂) = utf8Len cs₁ + utf8Len cs₂ := by
  induction cs₁ with
  | nil => simp [utf8Len]
  | cons c cs ih => simp [utf8Len, ih, Nat.add_right_comm]

private theorem utf8Len_cons_gt (c : Char) (cs : List Char) : utf8Len cs < utf8Len (c :: cs) := by
  simp only [utf8Len]
  exact Nat.lt_add_of_pos_right (Char.utf8Size_pos c)

private theorem utf8ByteSize_ofList (cs : List Char) :
    (String.ofList cs).utf8ByteSize = utf8Len cs := by
  rw [String.utf8ByteSize, String.toByteArray_ofList, List.utf8Encode, ByteArray.size]
  change (List.flatMap String.utf8EncodeChar cs).length = utf8Len cs
  induction cs with
  | nil => simp [utf8Len]
  | cons c cs ih =>
    rw [List.flatMap_cons, List.length_append, String.length_utf8EncodeChar, ih, utf8Len,
      Nat.add_comm]

private theorem utf8GetAux_of_valid (cs cs' : List Char) {i p : Nat} (hp : i + utf8Len cs = p) :
    Pos.Raw.utf8GetAux (cs ++ cs') ⟨i⟩ ⟨p⟩ = cs'.headD default := by
  match cs, cs' with
  | [], [] => rfl
  | [], c :: cs' =>
    simp [← hp, utf8Len, Pos.Raw.utf8GetAux]
  | c :: cs, cs' =>
    simp only [List.cons_append, Pos.Raw.utf8GetAux]
    have hne : (⟨i⟩ : Pos.Raw) ≠ ⟨p⟩ := by
      intro heq
      have : i = p := congrArg Pos.Raw.byteIdx heq
      have hpos : 0 < c.utf8Size := Char.utf8Size_pos c
      simp only [utf8Len] at hp
      omega
    rw [ite_eq_right hne]
    refine utf8GetAux_of_valid cs cs' ?_
    simp only [utf8Len] at hp ⊢
    omega

private def toAsciiByteArrayLoop (s : String) (p : Pos.Raw) (out : ByteArray) : ByteArray :=
  if h : p.atEnd s then out else
  let c := p.get s
  have : utf8ByteSize s - (Pos.Raw.next s p).byteIdx < utf8ByteSize s - p.byteIdx :=
    Nat.sub_lt_sub_left (Nat.lt_of_not_le <| mt decide_eq_true h)
      (Nat.lt_add_of_pos_right (Char.utf8Size_pos _))
  toAsciiByteArrayLoop s (p.next s) (out.push c.toUInt8)
  termination_by utf8ByteSize s - p.byteIdx

/--
Convert a string of assumed-ASCII characters into a byte array.
(If any characters are non-ASCII they will be reduced modulo 256.)

Note: if you just need the underlying `ByteArray` of a non-ASCII string,
use `String.toUTF8`.
-/
def toAsciiByteArray (s : String) : ByteArray :=
  toAsciiByteArrayLoop s 0 ByteArray.empty

private theorem toAsciiByteArrayLoop_eq (cs cs' : List Char) (out : ByteArray) :
    toAsciiByteArrayLoop (String.ofList (cs ++ cs')) ⟨utf8Len cs⟩ out =
      (ByteArray.mk { toList := out.data.toList ++ cs'.map Char.toUInt8 }) := by
  match cs' with
  | [] =>
    rw [toAsciiByteArrayLoop]
    have hEnd : (⟨utf8Len cs⟩ : Pos.Raw).atEnd (String.ofList (cs ++ [])) = true := by
      simp [Pos.Raw.atEnd, utf8ByteSize_ofList]
    rw [dite_eq_left hEnd]
    apply ByteArray.ext
    simp
  | c :: cs' =>
    rw [toAsciiByteArrayLoop]
    have hPos : 0 < c.utf8Size := Char.utf8Size_pos c
    have hEnd : ¬ (⟨utf8Len cs⟩ : Pos.Raw).atEnd (String.ofList (cs ++ c :: cs')) = true := by
      simp only [Pos.Raw.atEnd, utf8ByteSize_ofList, utf8Len_append, utf8Len,
        decide_eq_true_eq]
      omega
    rw [dite_eq_right hEnd]
    have hget : (⟨utf8Len cs⟩ : Pos.Raw).get (String.ofList (cs ++ c :: cs')) = c := by
      simpa [Pos.Raw.get, String.toList_ofList, Nat.zero_add] using
        utf8GetAux_of_valid cs (c :: cs') (Nat.zero_add (utf8Len cs))
    have hnext : (⟨utf8Len cs⟩ : Pos.Raw).next (String.ofList (cs ++ c :: cs')) =
        ⟨utf8Len (cs ++ [c])⟩ := by
      ext
      simp only [Pos.Raw.next, hget, Pos.Raw.byteIdx_add_char, utf8Len_append, utf8Len,
        Nat.zero_add]
    have hcs : cs ++ c :: cs' = (cs ++ [c]) ++ cs' := by simp
    have hterm : utf8ByteSize (String.ofList (cs ++ c :: cs')) -
        ((⟨utf8Len cs⟩ : Pos.Raw).next (String.ofList (cs ++ c :: cs'))).byteIdx <
        utf8ByteSize (String.ofList (cs ++ c :: cs')) - utf8Len cs := by
      rw [hnext, utf8ByteSize_ofList, utf8Len_append, utf8Len_append, utf8Len, utf8Len]
      dsimp only
      change utf8Len cs + (utf8Len cs' + c.utf8Size) - (utf8Len cs + (0 + c.utf8Size)) <
        utf8Len cs + (utf8Len cs' + c.utf8Size) - utf8Len cs
      omega
    simp only [hget]
    rw [hnext]
    have hstep := toAsciiByteArrayLoop_eq (cs ++ [c]) cs' (out.push c.toUInt8)
    rw [hcs]
    exact hstep.trans (ByteArray.ext (by
      apply Array.toList_inj.mp
      simp [ByteArray.data_push, Array.toList_push]))

theorem toAsciiByteArray_ofList (cs : List Char) :
    (String.ofList cs).toAsciiByteArray = (cs.map Char.toUInt8).toByteArray := by
  have h := toAsciiByteArrayLoop_eq [] cs ByteArray.empty
  simp only [List.nil_append, utf8Len] at h
  exact h.trans (ByteArray.ext (by simp [List.data_toByteArray, ByteArray.data_empty]))

@[simp] theorem toAsciiByteArray_empty : "".toAsciiByteArray = ByteArray.empty := by
  simpa using toAsciiByteArray_ofList []

@[simp] theorem data_toAsciiByteArray (s : String) :
    s.toAsciiByteArray.data = (s.toList.map Char.toUInt8).toArray := by
  conv => lhs; rw [← String.ofList_toList (s := s)]
  rw [toAsciiByteArray_ofList, List.data_toByteArray]

@[simp] theorem size_toAsciiByteArray (s : String) : s.toAsciiByteArray.size = s.length := by
  rw [ByteArray.size, data_toAsciiByteArray]
  change (s.toList.map Char.toUInt8).length = s.length
  rw [List.length_map, String.length]

@[simp] theorem toAsciiByteArray_push (s : String) (c : Char) :
    (s.push c).toAsciiByteArray = s.toAsciiByteArray.push c.toUInt8 := by
  apply ByteArray.ext
  simp only [data_toAsciiByteArray, String.toList_push, List.map_append, List.map_singleton,
    ByteArray.data_push]
  apply Array.toList_inj.mp
  simp

@[simp] theorem toAsciiByteArray_append (s t : String) :
    (s ++ t).toAsciiByteArray = s.toAsciiByteArray ++ t.toAsciiByteArray := by
  apply ByteArray.ext
  simp only [data_toAsciiByteArray, String.toList_append, List.map_append, ByteArray.data_append]
  apply Array.toList_inj.mp
  simp

theorem toAsciiByteArray_singleton (c : Char) :
    (String.singleton c).toAsciiByteArray = ByteArray.empty.push c.toUInt8 := by
  apply ByteArray.ext
  simp only [data_toAsciiByteArray, String.toList_singleton, List.map_singleton,
    ByteArray.data_push]
  apply Array.toList_inj.mp
  simp

private theorem byteArray_toList_loop (bs : ByteArray) (i : Nat) (acc : List UInt8)
    (hi : i ≤ bs.size) :
    ByteArray.toList.loop bs i acc = acc.reverseAux (bs.data.toList.drop i) := by
  fun_induction ByteArray.toList.loop bs i acc with
  | case1 i acc h ih =>
    have hdrop : bs.data.toList.drop i = bs.get! i :: bs.data.toList.drop (i + 1) := by
      have hlt : i < bs.data.toList.length := by
        rw [Array.length_toList]; exact h
      rw [List.drop_eq_getElem_cons hlt]
      congr 1
      rw [Array.getElem_toList]
      exact (getElem!_pos bs.data i h).symm
    rw [ih h, hdrop, List.reverseAux_cons]
  | case2 i acc h =>
    have hdrop : bs.data.toList.drop i = [] := by
      rw [List.drop_eq_nil_iff, Array.length_toList]
      change bs.size ≤ i
      omega
    rw [hdrop, List.reverseAux.eq_def]
    cases acc <;> simp

theorem toList_toAsciiByteArray (s : String) :
    s.toAsciiByteArray.toList = s.toList.map Char.toUInt8 := by
  change ByteArray.toList.loop s.toAsciiByteArray 0 [] = _
  rw [byteArray_toList_loop s.toAsciiByteArray 0 [] (Nat.zero_le _)]
  simp [data_toAsciiByteArray]
