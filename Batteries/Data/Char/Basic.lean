/-
Copyright (c) 2022 Jannis Limperg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jannis Limperg, François G. Dorais
-/
module

public import Batteries.Classes.Order

public section

namespace Char

theorem le_antisymm_iff {x y : Char} : x = y ↔ x ≤ y ∧ y ≤ x :=
  Char.ext_iff.trans UInt32.le_antisymm_iff

@[deprecated "use `LawfulOrderOrd`, `IsLinearOrder` and `LawfulOrderLT`" (since := "2026-12-15")]
instance : Std.LawfulOrd Char := .of_transCmp_lawfulEqCmp_lawfulLTCmp_lawfulLECmp

@[simp] theorem toNat_ofNatAux {n : Nat} (h : n.IsValidChar) : toNat (ofNatAux n h) = n := by
  simp [ofNatAux, toNat]

theorem toNat_ofNat (n : Nat) : toNat (ofNat n) = if n.IsValidChar then n else 0 := by
  split
  · simp [ofNat, *]
  · simp [ofNat, toNat, *]

@[simp]
theorem val_ofNat (hn : Nat.IsValidChar n) : (ofNat n).val = UInt32.ofNat n := by
  simp [ofNat, hn, ofNatAux, UInt32.ofNatLT_eq_ofNat]

@[simp]
theorem ofNat_toNat_eq_val {c : Char} : UInt32.ofNat c.toNat = c.val := by
  rw [← toNat_val, UInt32.ofNat_toNat]

/--
Maximum character code point.
(See [unicode scalar value](https://www.unicode.org/glossary/#unicode_scalar_value).)
-/
protected abbrev max := 0x10FFFF

/--
Maximum surrogate code point.
(See [unicode scalar value](https://www.unicode.org/glossary/#unicode_scalar_value).)
-/
protected abbrev maxSurrogate := 0xDFFF

/--
Minimum surrogate code point.
(See [unicode scalar value](https://www.unicode.org/glossary/#unicode_scalar_value).)
-/
protected abbrev minSurrogate := 0xD800

/--
Number of valid character code points.
(See [unicode scalar value](https://www.unicode.org/glossary/#unicode_scalar_value).)
-/
protected abbrev count := Char.max - Char.maxSurrogate + Char.minSurrogate

@[grind .] theorem toNat_le_max (c : Char) : c.toNat ≤ Char.max := by
  match c.isValidChar_val with
  | .inl h => simp only [toNat_val] at h; grind
  | .inr ⟨_, h⟩ => simp only [toNat_val] at h; grind

@[grind .] theorem toNat_not_surrogate (c : Char) :
    ¬(Char.minSurrogate ≤ c.toNat ∧ c.toNat ≤ Char.maxSurrogate) := by
  match c.isValidChar_val with
  | .inl h => simp only [toNat_val] at h; grind
  | .inr ⟨h, _⟩ => simp only [toNat_val] at h; grind

/-- Checks whether a character is in the ASCII range, that is, its code point is less than 128. -/
@[inline, expose, implicit_reducible] def isAscii (c : Char) : Bool := c.val < 128

theorem isAscii_iff_toNat_lt {c : Char} : c.isAscii ↔ c.toNat < 128 := by
  simp [isAscii, UInt32.lt_iff_toNat_lt]

theorem isAscii_of_isUpper {c : Char} (h : c.isUpper) : c.isAscii := by
  simp [isUpper, UInt32.le_iff_toNat_le] at h
  simp [isAscii, UInt32.lt_iff_toNat_lt]; grind

theorem isAscii_of_isLower {c : Char} (h : c.isLower) : c.isAscii := by
  simp [isLower, UInt32.le_iff_toNat_le] at h
  simp [isAscii, UInt32.lt_iff_toNat_lt]; grind

theorem isAscii_of_isAlpha {c : Char} (h : c.isAlpha) : c.isAscii := by
  simp only [isAlpha, Bool.or_eq_true] at h
  exact h.elim isAscii_of_isUpper isAscii_of_isLower

theorem isAscii_of_isDigit {c : Char} (h : c.isDigit) : c.isAscii := by
  simp [isDigit, UInt32.le_iff_toNat_le] at h
  simp [isAscii, UInt32.lt_iff_toNat_lt]; grind

theorem isAscii_of_isAlphanum {c : Char} (h : c.isAlphanum) : c.isAscii := by
  simp only [isAlphanum, Bool.or_eq_true] at h
  exact h.elim isAscii_of_isAlpha isAscii_of_isDigit

theorem isAscii_of_isWhitespace {c : Char} (h : c.isWhitespace) : c.isAscii := by
  simp only [isWhitespace, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((h | h) | h) | h <;> subst h <;> rfl

/-- Returns `true` if `p` returns true for every `Char`. -/
protected def all (p : Char → Bool) : Bool :=
  Nat.all Char.minSurrogate (fun c h₁ => p <| Char.ofNatAux c <| .inl h₁) &&
  Nat.all (Char.max - Char.maxSurrogate) fun c h₂ =>
    p <| Char.ofNatAux (c + (Char.maxSurrogate + 1)) <| .inr (by grind)

private theorem of_all_eq_true_aux (h : Char.all p) (n : Nat) (hn : n.IsValidChar) :
    p (.ofNatAux n hn) := by
  simp only [Char.all, Nat.all_eq_finRange_all, List.all_eq_true, Bool.and_eq_true] at h
  match hn with
  | .inl hn =>
    have := h.1 ⟨n, by grind⟩
    grind
  | .inr ⟨hn, hn'⟩ =>
    have := h.2 ⟨n - (Char.maxSurrogate + 1), by rw [Char.maxSurrogate, Char.max]; grind⟩
    grind

theorem eq_true_of_all_eq_true (h : Char.all p) (c : Char) : p c := by
  have : c.toNat.IsValidChar := c.isValidChar_val
  rw [← c.ofNat_toNat, ofNat, dite_eq_left this]
  exact of_all_eq_true_aux h c.toNat this

theorem exists_eq_false_of_all_eq_false (h : Char.all p = false) :
    ∃ c, p c = false := by
  simp only [Char.all, Nat.all_eq_finRange_all, List.all_eq_false, Bool.and_eq_false_iff] at h
  simp only [Bool.eq_false_iff]
  match h with
  | .inl ⟨⟨n, hn⟩, _, h⟩ => exact ⟨Char.ofNatAux n (.inl hn), h⟩
  | .inr ⟨⟨n, _⟩, _, h⟩ => exact ⟨Char.ofNatAux (n + (Char.maxSurrogate + 1)) (.inr (by grind)), h⟩

theorem all_eq_true_iff_forall_eq_true : Char.all p = true ↔ ∀ c, p c = true := by
  constructor
  · exact eq_true_of_all_eq_true
  · intro h
    cases heq : Char.all p
    · obtain ⟨c, hc⟩ := exists_eq_false_of_all_eq_false heq
      simp [h c] at hc
    · trivial

/-- Returns `true` if `p` returns true for some `Char`. -/
protected def any (p : Char → Bool) : Bool :=
  Nat.any Char.minSurrogate (fun c h₁ => p <| Char.ofNatAux c <| .inl h₁) ||
  Nat.any (Char.max - Char.maxSurrogate) fun c h₂ =>
    p <| Char.ofNatAux (c + Char.maxSurrogate + 1) <| .inr (by grind)

theorem exists_eq_true_of_any_eq_true (h : Char.any p = true) : ∃ c, p c = true := by
  simp only [Char.any, Nat.any_eq_finRange_any, List.any_eq_true, Bool.or_eq_true] at h
  match h with
  | .inl ⟨⟨n, hn⟩, _, h⟩ => exact ⟨Char.ofNatAux n (.inl hn), h⟩
  | .inr ⟨⟨n, _⟩, _, h⟩ => exact ⟨Char.ofNatAux (n + Char.maxSurrogate + 1) (.inr (by grind)), h⟩

private theorem of_any_eq_false_aux (h : Char.any p = false) (n : Nat) (hn : n.IsValidChar) :
    p (.ofNatAux n hn) = false := by
  simp only [Char.any, Nat.any_eq_finRange_any, List.any_eq_false, Bool.or_eq_false_iff] at h
  match hn with
  | .inl hn =>
    have := h.1 ⟨n, hn⟩ (List.mem_finRange _)
    grind
  | .inr ⟨hn, hn'⟩ =>
    have := h.2 ⟨n - (Char.maxSurrogate + 1), by rw [Char.maxSurrogate, Char.max]; grind⟩
      (List.mem_finRange _)
    grind

theorem eq_false_of_any_eq_false (h : Char.any p = false) (c : Char) : p c = false := by
  have : c.toNat.IsValidChar := c.isValidChar_val
  rw [← c.ofNat_toNat, ofNat, dite_eq_left this]
  exact of_any_eq_false_aux h c.toNat this

theorem any_eq_true_iff_exists_eq_true : Char.any p = true ↔ ∃ c, p c = true := by
  constructor
  · exact exists_eq_true_of_any_eq_true
  · intro h
    cases heq : Char.any p
    · obtain ⟨c, hc⟩ := h
      simp [eq_false_of_any_eq_false heq] at hc
    · trivial

instance (P : Char → Prop) [DecidablePred P] : Decidable (∀ c, P c) :=
  match h : Char.all (P ·) with
  | true => isTrue <| fun c => of_decide_eq_true <| eq_true_of_all_eq_true h c
  | false => isFalse <| not_forall_of_exists_not <|
      match exists_eq_false_of_all_eq_false h with
      | ⟨c, hc⟩ => ⟨c, of_decide_eq_false hc⟩

instance (P : Char → Prop) [DecidablePred P] : Decidable (∃ c, P c) :=
  match h : Char.any (P ·) with
  | false => isFalse <| not_exists_of_forall_not <| fun c =>
      of_decide_eq_false <| eq_false_of_any_eq_false h c
  | true => isTrue <|
      match exists_eq_true_of_any_eq_true h with
      | ⟨c, hc⟩ => ⟨c, of_decide_eq_true hc⟩

theorem forall_toNat_lt_iff {n : Nat} {P : Char → Prop} :
    (∀ c : Char, c.toNat < n → P c) ↔ ∀ k, k < n → ∀ h : k.IsValidChar, P (.ofNatAux k h) := by
  constructor
  · intro H k hk h
    exact H _ (by simpa using hk)
  · intro H c hc
    have hv : c.toNat.IsValidChar := c.isValidChar_val
    have := H c.toNat hc hv
    rwa [← ofNat_toNat c, ofNat, dite_eq_left hv]

theorem exists_toNat_lt_iff {n : Nat} {P : Char → Prop} :
    (∃ c : Char, c.toNat < n ∧ P c) ↔ ∃ k, k < n ∧ ∃ h : k.IsValidChar, P (.ofNatAux k h) := by
  constructor
  · intro ⟨c, hc, h⟩
    have hv : c.toNat.IsValidChar := c.isValidChar_val
    refine ⟨c.toNat, hc, hv, ?_⟩
    rwa [← ofNat_toNat c, ofNat, dite_eq_left hv] at h
  · intro ⟨k, hk, h, hP⟩
    exact ⟨_, by simpa using hk, hP⟩

instance (priority := high) decidableBallToNatLT (n : Nat) (P : Char → Prop) [DecidablePred P] :
    Decidable (∀ c : Char, c.toNat < n → P c) :=
  decidable_of_iff _ forall_toNat_lt_iff.symm

instance (priority := high) decidableBallValLT (n : UInt32) (P : Char → Prop) [DecidablePred P] :
    Decidable (∀ c : Char, c.val < n → P c) :=
  decidable_of_iff (∀ c : Char, c.toNat < n.toNat → P c) <| by
    simp only [UInt32.lt_iff_toNat_lt, toNat_val]

instance (priority := high) decidableBexToNatLT (n : Nat) (P : Char → Prop) [DecidablePred P] :
    Decidable (∃ c : Char, c.toNat < n ∧ P c) :=
  decidable_of_iff _ exists_toNat_lt_iff.symm

instance (priority := high) decidableBexValLT (n : UInt32) (P : Char → Prop) [DecidablePred P] :
    Decidable (∃ c : Char, c.val < n ∧ P c) :=
  decidable_of_iff (∃ c : Char, c.toNat < n.toNat ∧ P c) <| by
    simp only [UInt32.lt_iff_toNat_lt, toNat_val]
