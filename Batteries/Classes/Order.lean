/-
Copyright (c) 2022 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro
-/
module

meta import Batteries.Tactic.Alias

import Batteries.Tactic.Init
import Batteries.Tactic.SeqFocus

public section

namespace Ordering

@[simp] theorem isLT_eq_false : ∀ {o : Ordering}, o.isLT = false ↔ o ≠ .lt := by decide
@[simp] theorem isGT_eq_false : ∀ {o : Ordering}, o.isGT = false ↔ o ≠ .gt := by decide

theorem isLE_or_isGE : ∀ {o : Ordering}, o.isLE ∨ o.isGE := by decide

theorem ne_eq_iff_not_isLE_or_not_isGE : ∀ {o : Ordering}, o ≠ .eq ↔ ¬ o.isLE ∨ ¬ o.isGE := by
  decide

theorem eq_eq_iff_ne_lt_and_ne_gt : ∀ {o : Ordering}, o = .eq ↔ o ≠ .lt ∧ o ≠ .gt := by decide
theorem eq_lt_iff_ne_gt_and_ne_eq : ∀ {o : Ordering}, o = .lt ↔ o ≠ .gt ∧ o ≠ .eq := by decide
theorem eq_gt_iff_ne_lt_and_ne_eq : ∀ {o : Ordering}, o = .gt ↔ o ≠ .lt ∧ o ≠ .eq := by decide

theorem ne_eq_iff_eq_lt_or_eq_gt : ∀ {o : Ordering}, o ≠ .eq ↔ o = .lt ∨ o = .gt := by decide
theorem ne_lt_iff_eq_gt_or_eq_eq : ∀ {o : Ordering}, o ≠ .lt ↔ o = .gt ∨ o = .eq := by decide
theorem ne_gt_iff_eq_lt_or_eq_eq : ∀ {o : Ordering}, o ≠ .gt ↔ o = .lt ∨ o = .eq := by decide

theorem eq_swap_iff_eq_gt_iff_eq_lt : ∀ {o₁ o₂ : Ordering},
    o₁ = o₂.swap ↔ (o₁ = .gt ↔ o₂ = .lt) ∧ (o₂ = .gt ↔ o₁ = .lt) := by decide

theorem eq_swap_iff_isGE_eq_isLE : ∀ {o₁ o₂ : Ordering},
    o₁ = o₂.swap ↔ o₁.isGE = o₂.isLE ∧ o₂.isGE = o₁.isLE := by decide

theorem eq_swap_iff_isGE_iff_isLE : ∀ {o₁ o₂ : Ordering},
    o₁ = o₂.swap ↔ (o₁.isGE ↔ o₂.isLE) ∧ (o₂.isGE ↔ o₁.isLE) := by decide

end Ordering

/-! ### Irreflexive, asymmetric and trichotomous relations -/

namespace Std

theorem Irrefl.ne_of_rel {r : α → α → Prop} [Irrefl r] :
    r a b → a ≠ b := fun h₁ h₂ => Irrefl.irrefl b (h₂ ▸ h₁)

theorem Irrefl.not_rel_of_eq {r : α → α → Prop} [Irrefl r] :
    a = b → ¬ r a b := fun h => h ▸ Irrefl.irrefl _

theorem Trichotomous.rel_of_not_rel_swap_of_ne {r : α → α → Prop} [Trichotomous r] :
    ¬ r b a → a ≠ b → r a b := fun h₁ h₂ =>
  Classical.byContradiction (fun h₃ => h₂ (Trichotomous.trichotomous a b h₃ h₁))

theorem Asymm.not_rel_of_rel {r : α → α → Prop} [Asymm r] :
    r a b → ¬ r b a := Asymm.asymm a b

theorem rel_iff_not_rel_swap_and_ne {r : α → α → Prop} [Asymm r] [Trichotomous r] :
    r a b ↔ ¬ r b a ∧ a ≠ b :=
  ⟨fun h => ⟨Asymm.not_rel_of_rel h, Irrefl.ne_of_rel h⟩,
    fun ⟨h₁, h₂⟩ => Trichotomous.rel_of_not_rel_swap_of_ne h₁ h₂⟩

theorem not_rel_iff_not_rel_swap_and_ne {r : α → α → Prop} [Asymm r] [Trichotomous r] :
    ¬ r a b ↔ r b a ∨ a = b :=
  (not_congr rel_iff_not_rel_swap_and_ne).trans
    (by simp only [Classical.not_and_iff_not_or_not, Classical.not_not])

theorem lt_of_not_gt_of_ne [LT α] [Trichotomous (α := α) (· < ·)] {a b : α} :
    ¬ b < a → a ≠ b → a < b :=
  Trichotomous.rel_of_not_rel_swap_of_ne

theorem lt_iff_not_gt_and_ne [LT α] [Asymm (α := α) (· < ·)] [Trichotomous (α := α) (· < ·)]
    {a b : α} : a < b ↔ ¬ b < a ∧ a ≠ b := rel_iff_not_rel_swap_and_ne

theorem not_lt_iff_gt_or_eq [LT α] [Asymm (α := α) (· < ·)] [Trichotomous (α := α) (· < ·)]
    {a b : α} : ¬ a < b ↔ b < a ∨ a = b := not_rel_iff_not_rel_swap_and_ne

end Std

theorem lexOrd_def [Ord α] [Ord β] :
    (lexOrd : Ord (α × β)).compare = compareLex (compareOn (·.1)) (compareOn (·.2)) := rfl

/-- Pull back a comparator by a function `f`, by applying the comparator to both arguments. -/
@[expose, inline] def Ordering.byKey (f : α → β) (cmp : β → β → Ordering) (a b : α) :
    Ordering := cmp (f a) (f b)

theorem Std.OrientedOrd.isGE_of_isLT [Ord α] [Std.OrientedOrd α] {a b : α}
    (h : (compare b a).isLT) : (compare a b).isGE := by
  rw [Std.OrientedOrd.eq_swap]
  simp_all

theorem Ord.compare_opposite [ord : Ord α] :
    ord.opposite.compare x y = ord.compare y x := rfl

namespace Batteries

/-- `TotalBLE le` asserts that `le` has a total order, that is, `le a b ∨ le b a`. -/
abbrev TotalBLE (le : α → α → Bool) : Prop := Std.Total (le · ·)

namespace TotalBLE

variable {le : α → α → Bool} [TotalBLE le] {a b : α}

theorem total : le a b ∨ le b a := Std.Total.total (r := (le · ·)) a b

theorem le_swap_of_not_le (h : ¬ le a b) : le b a :=
  Std.Total.rel_of_not_rel_swap (r := (le · ·)) h

theorem of_eq_true_or_eq_true {le : α → α → Bool} (h : ∀ {a b}, le a b ∨ le b a) :
    TotalBLE le := ⟨fun _ _ => h⟩

end TotalBLE

theorem compareOfLessAndEq_eq_lt {x y : α} [LT α] [Decidable (x < y)] [DecidableEq α] :
    compareOfLessAndEq x y = .lt ↔ x < y := by
  simp [compareOfLessAndEq, apply_ite (· = Ordering.lt)]

theorem compareOfLessAndEq_ne_lt {x y : α} [LT α] [Decidable (x < y)] [DecidableEq α] :
    compareOfLessAndEq x y ≠ .lt ↔ ¬ x < y := not_congr compareOfLessAndEq_eq_lt

theorem compareOfLessAndEq_isGE {x y : α} [LT α] [Decidable (x < y)] [DecidableEq α] :
    (compareOfLessAndEq x y).isGE ↔ ¬ x < y := by
  simp [Ordering.isGE_iff_ne_lt, compareOfLessAndEq_ne_lt]

theorem compareOfLessAndEq_eq_eq {x y : α} [LT α] [Decidable (x < y)] [DecidableEq α]
    [Std.Irrefl (α := α) (· < ·)] : compareOfLessAndEq x y = .eq ↔ x = y := by
  simp [compareOfLessAndEq, apply_ite (· = Ordering.eq)]
  exact Std.Irrefl.not_rel_of_eq

theorem compareOfLessAndEq_ne_eq {x y : α} [LT α] [Decidable (x < y)] [DecidableEq α]
    [Std.Irrefl (α := α) (· < ·)] : compareOfLessAndEq x y ≠ .eq ↔ x ≠ y :=
  not_congr compareOfLessAndEq_eq_eq

theorem compareOfLessAndEq_eq_gt {x y : α} [LT α] [Decidable (x < y)] [DecidableEq α]
    [Std.Asymm (α := α) (· < ·)] [Std.Trichotomous (α := α) (· < ·)] :
    compareOfLessAndEq x y = .gt ↔ y < x := by
  rw [Std.lt_iff_not_gt_and_ne, ne_comm]
  simp [compareOfLessAndEq, apply_ite (· = Ordering.gt)]

theorem compareOfLessAndEq_ne_gt {x y : α} [LT α] [Decidable (x < y)] [DecidableEq α]
    [Std.Asymm (α := α) (· < ·)] [Std.Trichotomous (α := α) (· < ·)] :
    compareOfLessAndEq x y ≠ .gt ↔ ¬ y < x := not_congr compareOfLessAndEq_eq_gt

theorem compareOfLessAndEq_isLE {x y : α} [LT α] [Decidable (x < y)] [DecidableEq α]
    [Std.Asymm (α := α) (· < ·)] [Std.Trichotomous (α := α) (· < ·)] :
    (compareOfLessAndEq x y).isLE ↔ ¬ y < x := by
  simp [Ordering.isLE_iff_ne_gt, compareOfLessAndEq_ne_gt]

end Batteries

/-! Batteries features not in core Std -/

namespace Std

namespace OrientedCmp

theorem le_iff_ge {cmp} [OrientedCmp (α := α) cmp] : cmp x y ≠ .gt ↔ cmp y x ≠ .lt :=
  not_congr OrientedCmp.gt_iff_lt

theorem of_isGE_eq_isLE {cmp} (h : ∀ a b : α, (cmp a b).isGE = (cmp b a).isLE) :
    OrientedCmp cmp where eq_swap := by simp [Ordering.eq_swap_iff_isGE_iff_isLE, h]

end OrientedCmp

namespace TransCmp
variable {cmp} [TransCmp (α := α) cmp]

theorem le_trans : cmp x y ≠ .gt → cmp y z ≠ .gt → cmp x z ≠ .gt := by
  simp only [ne_eq, ← Ordering.isLE_iff_ne_gt]; exact isLE_trans

theorem lt_of_lt_of_le : cmp x y = .lt → cmp y z ≠ .gt → cmp x z = .lt := by
  simp only [ne_eq, ← Ordering.isLE_iff_ne_gt]; exact lt_of_lt_of_isLE

theorem lt_of_le_of_lt : cmp x y ≠ .gt → cmp y z = .lt → cmp x z = .lt := by
  simp only [ne_eq, ← Ordering.isLE_iff_ne_gt]; exact lt_of_isLE_of_lt

theorem ge_trans : cmp x y ≠ .lt → cmp y z ≠ .lt → cmp x z ≠ .lt := by
  simp only [ne_eq, ← Ordering.isGE_iff_ne_lt]; exact isGE_trans

theorem gt_of_gt_of_ge : cmp x y = .gt → cmp y z ≠ .lt → cmp x z = .gt := by
  simp only [ne_eq, ← Ordering.isGE_iff_ne_lt]; exact gt_of_gt_of_isGE

theorem gt_of_ge_of_gt : cmp x y ≠ .lt → cmp y z = .gt → cmp x z = .gt := by
  simp only [ne_eq, ← Ordering.isGE_iff_ne_lt]; exact gt_of_isGE_of_gt

end TransCmp

namespace LawfulEqCmp

alias eq_eq_iff_eq := compare_eq_iff_eq

section Lawful
variable {cmp} [LawfulEqCmp (α := α) cmp]

theorem ne_eq_iff_ne : cmp x y ≠ .eq ↔ x ≠ y := by simp
theorem isEq_iff_eq : (cmp x y).isEq ↔ x = y := by simp
theorem isEq_eq_false_iff : (cmp x y).isEq = false ↔ x ≠ y := by simp
theorem isNe_iff_ne : (cmp x y).isNe ↔ x ≠ y := by simp
theorem isNe_eq_false_iff : (cmp x y).isNe = false ↔ x = y := by simp

theorem isEq_eq [DecidableEq α] : (cmp x y).isEq = decide (x = y) :=
  match h : (cmp x y).isEq with | true | false => by simpa using h

theorem isNe_eq [DecidableEq α] : (cmp x y).isNe = !decide (x = y) :=
  match h : (cmp x y).isNe with | true | false => by simpa using h

end Lawful

theorem of_eq_eq_iff_eq {cmp} (h : ∀ {x y : α}, cmp x y = .eq ↔ x = y) :
    LawfulEqCmp cmp where
  compare_self := h.mpr rfl
  eq_of_compare := h.mp

theorem of_ne_eq_iff_ne {cmp} (h : ∀ {x y : α}, cmp x y ≠ .eq ↔ x ≠ y) :
    LawfulEqCmp cmp := .of_eq_eq_iff_eq <|
  Classical.not_not.symm.trans ((not_congr h).trans Classical.not_not)

theorem of_isEq_iff_eq {cmp} (h : ∀ {x y : α}, (cmp x y).isEq ↔ x = y) :
    LawfulEqCmp cmp := of_eq_eq_iff_eq (Ordering.isEq_iff_eq_eq.symm.trans h)

theorem of_isNe_iff_ne {cmp} (h : ∀ {x y : α}, (cmp x y).isNe ↔ x ≠ y) :
    LawfulEqCmp cmp := .of_ne_eq_iff_ne (Ordering.isNe_iff_ne_eq.symm.trans h)

end LawfulEqCmp

namespace LawfulBEqCmp

variable [BEq α]

alias eq_eq_iff_beq := compare_eq_iff_beq

alias isEq_eq := isEq_compare_eq_beq

theorem isNe_eq {cmp} [LawfulBEqCmp (α := α) cmp] :
    (cmp x y).isNe = (x != y) :=
  match h : (cmp x y).isNe with | true | false => by simpa [bne, eq_eq_iff_beq] using h

theorem of_eq_eq_iff_beq {cmp} (h : ∀ {x y : α}, cmp x y = .eq ↔ x == y) :
    LawfulBEqCmp cmp where
  compare_eq_iff_beq := h

theorem of_ne_eq_iff_bne {cmp} (h : ∀ {x y : α}, cmp x y ≠ .eq ↔ x != y) :
    LawfulBEqCmp cmp := .mk (Classical.not_not.symm.trans ((not_congr h).trans (by simp [bne])))

theorem of_isEq_eq {cmp} (h : ∀ {x y : α}, (cmp x y).isEq = (x == y)) : LawfulBEqCmp cmp :=
  .of_eq_eq_iff_beq (by simp [h.symm])

theorem of_isNe_eq {cmp} (h : ∀ {x y : α}, (cmp x y).isNe = (x != y)) : LawfulBEqCmp cmp :=
  .of_ne_eq_iff_bne (by simp [h.symm])

end LawfulBEqCmp

/-- `LawfulLTCmp cmp` asserts that `cmp x y = .lt` and `x < y` coincide. -/
class LawfulLTCmp [LT α] (cmp : α → α → Ordering) : Prop where
  /-- `cmp x y = .lt` holds iff `x < y` is true. -/
  eq_lt_iff_lt : cmp x y = .lt ↔ x < y

namespace LawfulLTCmp
variable [LT α]

attribute [simp] eq_lt_iff_lt

section Lawful
variable {cmp} [LawfulLTCmp (α := α) cmp]

theorem ne_lt_iff_not_lt : cmp x y ≠ .lt ↔ ¬ x < y := not_congr eq_lt_iff_lt
theorem isLT_iff_lt : (cmp x y).isLT ↔ x < y := by simp
theorem isLT_eq_false_iff : (cmp x y).isLT = false ↔ ¬ x < y := by simp
@[simp low] theorem isGE_iff_not_lt : (cmp x y).isGE ↔ ¬ x < y := by
  simp [Ordering.isGE_iff_ne_lt]
theorem isGE_eq_false_iff : (cmp x y).isGE = false ↔ x < y := by simp

@[simp] theorem isLT_eq [DecidableLT α] : (cmp x y).isLT = decide (x < y) :=
  match h : (cmp x y).isLT with | true | false => by simpa using h

theorem isGE_eq [DecidableLT α] : (cmp x y).isGE = !decide (x < y) :=
  match h : (cmp x y).isGE with | true | false => by simpa [Ordering.isGE_iff_ne_lt] using h

end Lawful

theorem of_eq_lt_iff_lt {cmp} (h : ∀ {x y : α}, cmp x y = .lt ↔ x < y) : LawfulLTCmp cmp := ⟨h⟩
theorem of_ne_lt_iff_not_lt {cmp} (h : ∀ {x y : α}, cmp x y ≠ .lt ↔ ¬ x < y) : LawfulLTCmp cmp :=
  .of_eq_lt_iff_lt <| Classical.not_not.symm.trans ((not_congr h).trans Classical.not_not)

theorem of_isLT_iff_lt {cmp} (h : ∀ {x y : α}, (cmp x y).isLT ↔ x < y) : LawfulLTCmp cmp :=
  .of_eq_lt_iff_lt <| Ordering.isLT_iff_eq_lt.symm.trans h
theorem of_isGE_iff_not_lt {cmp} (h : ∀ {x y : α}, (cmp x y).isGE ↔ ¬ x < y) : LawfulLTCmp cmp :=
  .of_ne_lt_iff_not_lt <| Ordering.isGE_iff_ne_lt.symm.trans h

end LawfulLTCmp

/-- `LawfulGTCmp cmp` asserts that `cmp x y = .gt` and `y < x` coincide. -/
class LawfulGTCmp [LT α] (cmp : α → α → Ordering) : Prop where
  /-- `cmp x y = .gt` holds iff `y < x` is true. -/
  eq_gt_iff_gt : cmp x y = .gt ↔ y < x

namespace LawfulGTCmp
variable [LT α]

attribute [simp] eq_gt_iff_gt

section Lawful
variable {cmp} [LawfulGTCmp (α := α) cmp]

theorem ne_gt_iff_not_gt : cmp x y ≠ .gt ↔ ¬ y < x := by simp

theorem isGT_iff_gt : (cmp x y).isGT ↔ y < x := by simp
theorem isGT_eq_false_iff : (cmp x y).isGT = false ↔ ¬ y < x := by simp
@[simp low] theorem isLE_iff_not_gt : (cmp x y).isLE ↔ ¬ y < x := by simp [Ordering.isLE_iff_ne_gt]
theorem isLE_eq_false_iff : (cmp x y).isLE = false ↔ y < x := by simp

@[simp] theorem isGT_eq [DecidableLT α] : (cmp x y).isGT = decide (y < x) :=
  match h : (cmp x y).isGT with | true | false => by simpa using h

theorem isLE_eq [DecidableLT α] : (cmp x y).isLE = !decide (y < x) :=
  match h : (cmp x y).isLE with | true | false => by simpa [Ordering.isLE_iff_ne_gt] using h

end Lawful

theorem of_eq_gt_iff_gt {cmp} (h : ∀ {x y : α}, cmp x y = .gt ↔ y < x) : LawfulGTCmp cmp := ⟨h⟩
theorem of_ne_gt_iff_not_gt {cmp} (h : ∀ {x y : α}, cmp x y ≠ .gt ↔ ¬ y < x) : LawfulGTCmp cmp :=
  .of_eq_gt_iff_gt <| Classical.not_not.symm.trans ((not_congr h).trans Classical.not_not)

theorem of_isGT_iff_gt {cmp} (h : ∀ {x y : α}, (cmp x y).isGT ↔ y < x) : LawfulGTCmp cmp :=
  .of_eq_gt_iff_gt <| Ordering.isGT_iff_eq_gt.symm.trans h
theorem of_isLE_iff_not_gt {cmp} (h : ∀ {x y : α}, (cmp x y).isLE ↔ ¬ y < x) : LawfulGTCmp cmp :=
  .of_ne_gt_iff_not_gt <| Ordering.isLE_iff_ne_gt.symm.trans h

end LawfulGTCmp

/-- `LawfulStrictOrderCmp cmp` asserts that `cmp` is compatible with `<` in both orientations:
it bundles `LawfulLTCmp cmp` and `LawfulGTCmp cmp`. -/
class LawfulStrictOrderCmp [LT α] (cmp : α → α → Ordering) : Prop
extends LawfulLTCmp cmp, LawfulGTCmp cmp where of_lt_of_gt ::

/-- `LawfulLECmp cmp` asserts that `(cmp x y).isLE` and `x ≤ y` coincide. -/
class LawfulLECmp [LE α] (cmp : α → α → Ordering) : Prop where
  /-- `(cmp x y).isLE` holds iff `x ≤ y` is true. -/
  isLE_iff_le : (cmp x y).isLE ↔ x ≤ y

namespace LawfulLECmp
variable [LE α]

attribute [simp] isLE_iff_le

section Lawful
variable {cmp} [LawfulLECmp (α := α) cmp]

@[simp↓] theorem ne_gt_iff_le : cmp x y ≠ .gt ↔ x ≤ y :=
  Ordering.isLE_iff_ne_gt.symm.trans isLE_iff_le
@[simp low] theorem eq_gt_iff_not_le : cmp x y = .gt ↔ ¬ x ≤ y :=
  Decidable.not_not.symm.trans (not_congr ne_gt_iff_le)
theorem isGT_iff_not_le : (cmp x y).isGT ↔ ¬ x ≤ y := Ordering.isGT_iff_eq_gt.trans eq_gt_iff_not_le
theorem isGT_eq_false_iff : (cmp x y).isGT = false ↔ x ≤ y := by simp
theorem isLE_eq_false_iff : (cmp x y).isLE = false ↔ ¬ x ≤ y := by simp

theorem isGT_eq [DecidableLE α] : (cmp x y).isGT = !decide (x ≤ y) :=
  match h : (cmp x y).isGT with | true | false => by simpa using h

@[simp] theorem isLE_eq [DecidableLE α] : (cmp x y).isLE = decide (x ≤ y) :=
  match h : (cmp x y).isLE with | true | false => by simpa using h

end Lawful

theorem of_isLE_iff_le {cmp} (h : ∀ {x y : α}, (cmp x y).isLE ↔ x ≤ y) :
    LawfulLECmp cmp := ⟨h⟩
theorem of_ne_gt_iff_le {cmp} (h : ∀ {x y : α}, cmp x y ≠ .gt ↔ x ≤ y) : LawfulLECmp cmp :=
  .of_isLE_iff_le <| Ordering.isLE_iff_ne_gt.trans h
theorem of_eq_gt_iff_not_le {cmp} (h : ∀ {x y : α}, cmp x y = .gt ↔ ¬ x ≤ y) : LawfulLECmp cmp :=
  .of_ne_gt_iff_le <| (not_congr h).trans Classical.not_not
theorem of_isGT_iff_not_le {cmp} (h : ∀ {x y : α}, (cmp x y).isGT ↔ ¬ x ≤ y) :
    LawfulLECmp cmp := .of_eq_gt_iff_not_le <| Ordering.isGT_iff_eq_gt.symm.trans h

end LawfulLECmp

/-- `LawfulGECmp cmp` asserts that `(cmp x y).isGE` and `y ≤ x` coincide. -/
class LawfulGECmp [LE α] (cmp : α → α → Ordering) : Prop where
  /-- `(cmp x y).isGE` holds iff `y ≤ x` is true. -/
  isGE_iff_ge : (cmp x y).isGE ↔ y ≤ x

namespace LawfulGECmp
variable [LE α]

attribute [simp] isGE_iff_ge

section Lawful
variable {cmp} [LawfulGECmp (α := α) cmp]

@[simp↓] theorem ne_lt_iff_ge : cmp x y ≠ .lt ↔ y ≤ x :=
  Ordering.isGE_iff_ne_lt.symm.trans isGE_iff_ge
@[simp low] theorem eq_lt_iff_not_ge : cmp x y = .lt ↔ ¬ y ≤ x :=
  Decidable.not_not.symm.trans (not_congr ne_lt_iff_ge)
theorem isLT_iff_not_ge : (cmp x y).isLT ↔ ¬ y ≤ x := Ordering.isLT_iff_eq_lt.trans eq_lt_iff_not_ge
theorem isLT_eq_false_iff : (cmp x y).isLT = false ↔ y ≤ x := by simp
theorem isGE_eq_false_iff : (cmp x y).isGE = false ↔ ¬ y ≤ x := by simp

theorem isLT_eq [DecidableLE α] : (cmp x y).isLT = !decide (y ≤ x) :=
  match h : (cmp x y).isLT with | true | false => by simpa using h

@[simp] theorem isGE_eq [DecidableLE α] : (cmp x y).isGE = decide (y ≤ x) :=
  match h : (cmp x y).isGE with | true | false => by simpa using h

end Lawful

theorem of_isGE_iff_ge {cmp} (h : ∀ {x y : α}, (cmp x y).isGE ↔ y ≤ x) :
    LawfulGECmp cmp := ⟨h⟩
theorem of_ne_lt_iff_ge {cmp} (h : ∀ {x y : α}, cmp x y ≠ .lt ↔ y ≤ x) : LawfulGECmp cmp :=
  .of_isGE_iff_ge <| Ordering.isGE_iff_ne_lt.trans h
theorem of_eq_lt_iff_not_ge {cmp} (h : ∀ {x y : α}, cmp x y = .lt ↔ ¬ y ≤ x) : LawfulGECmp cmp :=
  .of_ne_lt_iff_ge <| (not_congr h).trans Classical.not_not
theorem of_isLT_iff_not_ge {cmp} (h : ∀ {x y : α}, (cmp x y).isLT ↔ ¬ y ≤ x) :
    LawfulGECmp cmp := .of_eq_lt_iff_not_ge <| Ordering.isLT_iff_eq_lt.symm.trans h

end LawfulGECmp

/-! `LawfulOrderCmp` is a core definition, so we write by hands its projections to the mixins
  and its construction from them. If this is upstreamed to core, `LawfulOrderCmp` could be
  redefined in terms of these projections. -/

instance LawfulOrderCmp.toLawfulLECmp [LE α] {cmp} [LawfulOrderCmp (α := α) cmp] :
    LawfulLECmp cmp := .of_isLE_iff_le (@isLE_compare α ⟨cmp⟩ _ _)

instance LawfulOrderCmp.toLawfulGECmp [LE α] {cmp} [LawfulOrderCmp (α := α) cmp] :
    LawfulGECmp cmp := .of_isGE_iff_ge (@isGE_compare α ⟨cmp⟩ _ _)

theorem LawfulOrderCmp.of_le_of_ge [LE α] {cmp} [LawfulLECmp (α := α) cmp] [LawfulGECmp cmp] :
    LawfulOrderCmp cmp :=
  @LawfulOrderOrd.mk α ⟨cmp⟩ _
    (fun _ _ => LawfulLECmp.isLE_iff_le)
    (fun _ _ => LawfulGECmp.isGE_iff_ge)

/-! ### Orientation: each mixin and `OrientedCmp` give the dual mixin -/

instance LawfulLTCmp.toLawfulGTCmp [LT α] {cmp} [LawfulLTCmp (α := α) cmp]
    [OrientedCmp cmp] : LawfulGTCmp cmp :=
  .of_eq_gt_iff_gt <| OrientedCmp.gt_iff_lt.trans LawfulLTCmp.eq_lt_iff_lt

instance LawfulGTCmp.toLawfulLTCmp [LT α] {cmp} [LawfulGTCmp (α := α) cmp]
    [OrientedCmp cmp] : LawfulLTCmp cmp :=
  .of_eq_lt_iff_lt <| OrientedCmp.gt_iff_lt.symm.trans LawfulGTCmp.eq_gt_iff_gt

instance LawfulLECmp.toLawfulGECmp [LE α] {cmp} [LawfulLECmp (α := α) cmp]
    [OrientedCmp cmp] : LawfulGECmp cmp :=
  .of_eq_lt_iff_not_ge <| OrientedCmp.gt_iff_lt.symm.trans LawfulLECmp.eq_gt_iff_not_le

instance LawfulGECmp.toLawfulLECmp [LE α] {cmp} [LawfulGECmp (α := α) cmp]
    [OrientedCmp cmp] : LawfulLECmp cmp :=
  .of_eq_gt_iff_not_le <| OrientedCmp.gt_iff_lt.trans LawfulGECmp.eq_lt_iff_not_ge

/-! ### Two mixins with different values determine the third -/

theorem cmp_eq_eq_iff_not_lt_and_not_gt [LT α] {cmp} [LawfulLTCmp (α := α) cmp]
    [LawfulGTCmp cmp] : cmp x y = .eq ↔ ¬ x < y ∧ ¬ y < x := by
  simp [Ordering.eq_eq_iff_ne_lt_and_ne_gt]

theorem cmp_eq_eq_iff_le_and_ge [LE α] {cmp} [LawfulLECmp (α := α) cmp]
    [LawfulGECmp cmp] : cmp x y = .eq ↔ x ≤ y ∧ y ≤ x := by
  simp [Ordering.eq_eq_iff_ne_lt_and_ne_gt, and_comm]

theorem cmp_eq_eq_iff_le_and_not_lt [LT α] [LE α] {cmp} [LawfulLTCmp (α := α) cmp]
    [LawfulLECmp cmp] : cmp x y = .eq ↔ x ≤ y ∧ ¬ x < y := by
  simp [Ordering.eq_eq_iff_ne_lt_and_ne_gt, and_comm]

theorem cmp_eq_eq_iff_ge_and_not_gt [LT α] [LE α] {cmp} [LawfulGTCmp (α := α) cmp]
    [LawfulGECmp cmp] : cmp x y = .eq ↔ y ≤ x ∧ ¬ y < x := by
  simp [Ordering.eq_eq_iff_ne_lt_and_ne_gt]

theorem cmp_eq_gt_iff_not_lt_and_ne [LT α] {cmp} [LawfulLTCmp (α := α) cmp]
    [LawfulEqCmp cmp] : cmp x y = .gt ↔ ¬ x < y ∧ x ≠ y := by
  simp [Ordering.eq_gt_iff_ne_lt_and_ne_eq]

theorem cmp_eq_gt_iff_ge_and_ne [LE α] {cmp} [LawfulGECmp (α := α) cmp]
    [LawfulEqCmp cmp] : cmp x y = .gt ↔ y ≤ x ∧ x ≠ y := by
  simp [Ordering.eq_gt_iff_ne_lt_and_ne_eq]

theorem cmp_eq_lt_iff_not_gt_and_ne [LT α] {cmp} [LawfulGTCmp (α := α) cmp]
    [LawfulEqCmp cmp] : cmp x y = .lt ↔ ¬ y < x ∧ x ≠ y := by
  simp [Ordering.eq_lt_iff_ne_gt_and_ne_eq]

theorem cmp_eq_lt_iff_le_and_ne [LE α] {cmp} [LawfulLECmp (α := α) cmp]
    [LawfulEqCmp cmp] : cmp x y = .lt ↔ x ≤ y ∧ x ≠ y := by
  simp [Ordering.eq_lt_iff_ne_gt_and_ne_eq]

theorem cmp_ne_eq_iff_lt_or_gt [LT α] {cmp} [LawfulLTCmp (α := α) cmp]
    [LawfulGTCmp cmp] : cmp x y ≠ .eq ↔ x < y ∨ y < x := by
  simp [Ordering.ne_eq_iff_eq_lt_or_eq_gt]

theorem cmp_ne_eq_iff_not_le_or_not_ge [LE α] {cmp} [LawfulLECmp (α := α) cmp]
    [LawfulGECmp cmp] : cmp x y ≠ .eq ↔ ¬ x ≤ y ∨ ¬ y ≤ x := by
  simp [Ordering.ne_eq_iff_eq_lt_or_eq_gt, or_comm]

theorem cmp_ne_eq_iff_not_le_or_lt [LT α] [LE α] {cmp} [LawfulLTCmp (α := α) cmp]
    [LawfulLECmp cmp] : cmp x y ≠ .eq ↔ ¬ x ≤ y ∨ x < y := by
  simp [Ordering.ne_eq_iff_eq_lt_or_eq_gt, or_comm]

theorem cmp_ne_eq_iff_not_ge_or_gt [LT α] [LE α] {cmp} [LawfulGTCmp (α := α) cmp]
    [LawfulGECmp cmp] : cmp x y ≠ .eq ↔ ¬ y ≤ x ∨ y < x := by
  simp [Ordering.ne_eq_iff_eq_lt_or_eq_gt]

theorem cmp_ne_lt_iff_gt_or_eq [LT α] {cmp} [LawfulGTCmp (α := α) cmp]
    [LawfulEqCmp cmp] : cmp x y ≠ .lt ↔ y < x ∨ x = y := by
  simp [Ordering.ne_lt_iff_eq_gt_or_eq_eq]

theorem cmp_ne_lt_iff_not_le_or_eq [LE α] {cmp} [LawfulLECmp (α := α) cmp]
    [LawfulEqCmp cmp] : cmp x y ≠ .lt ↔ ¬ x ≤ y ∨ x = y := by
  simp [Ordering.ne_lt_iff_eq_gt_or_eq_eq]

theorem cmp_ne_gt_iff_lt_or_eq [LT α] {cmp} [LawfulLTCmp (α := α) cmp]
    [LawfulEqCmp cmp] : cmp x y ≠ .gt ↔ x < y ∨ x = y := by
  simp [Ordering.ne_gt_iff_eq_lt_or_eq_eq]

theorem cmp_ne_gt_iff_not_ge_or_eq [LE α] {cmp} [LawfulGECmp (α := α) cmp]
    [LawfulEqCmp cmp] : cmp x y ≠ .gt ↔ ¬ y ≤ x ∨ x = y := by
  simp [Ordering.ne_gt_iff_eq_lt_or_eq_eq]

/-! ### Consequences of `LawfulLTCmp` and `LawfulGTCmp` -/

section LawfulLTCmpGTCmp

variable [LT α] (cmp) [LawfulLTCmp (α := α) cmp] [LawfulGTCmp cmp]

/- Not an instance: with core's `Std.instLawfulOrderOrd_ofOrd` it creates an instance loop.
  If these mixins are upstreamed to core, consider revisiting that instance
  and making this one an instance.-/
theorem OrientedCmp.of_lawfulLTCmp_lawfulGTCmp : OrientedCmp cmp where
  eq_swap := by simp [Ordering.eq_swap_iff_eq_gt_iff_eq_lt]

theorem LawfulEqCmp.of_lawfulLTCmp_lawfulGTCmp_trichotomous [Trichotomous (α := α) (· < ·)] :
    LawfulEqCmp cmp :=
  have := OrientedCmp.of_lawfulLTCmp_lawfulGTCmp cmp
  { eq_of_compare {x y} h :=
      (cmp_eq_eq_iff_not_lt_and_not_gt.mp h).elim (Trichotomous.trichotomous x y) }

theorem TransCmp.of_lawfulLTCmp_lawfulGTCmp_of_trans_not_lt
    [Trans (α := α) (¬ · < ·) (¬ · < ·) (¬ · < ·)] : TransCmp cmp :=
  have := OrientedCmp.of_lawfulLTCmp_lawfulGTCmp cmp
  { isLE_trans := by
      simp only [LawfulGTCmp.isLE_iff_not_gt]
      exact fun h h' => Trans.trans (r := (¬ · < ·)) (s := (¬ · < ·)) h' h }

include cmp in section

theorem Irrefl.of_lawfulLTCmp_lawfulGTCmp : Irrefl (α := α) (· < ·) :=
  have := OrientedCmp.of_lawfulLTCmp_lawfulGTCmp cmp
  { irrefl _ := by simp [← LawfulLTCmp.eq_lt_iff_lt (cmp := cmp), ReflCmp.compare_self] }

theorem Asymm.of_lawfulLTCmp_lawfulGTCmp : Asymm (α := α) (· < ·) :=
  have := OrientedCmp.of_lawfulLTCmp_lawfulGTCmp cmp
  { asymm _ _ := by
      simp only [← LawfulLTCmp.eq_lt_iff_lt (cmp := cmp)]
      exact OrientedCmp.not_lt_of_lt }

theorem Trichotomous.of_lawfulLTCmp_lawfulGTCmp_lawfulEqCmp [LawfulEqCmp cmp] :
    Trichotomous (α := α) (· < ·) :=
  have := OrientedCmp.of_lawfulLTCmp_lawfulGTCmp cmp
  { trichotomous _ _ h h' := by
      rw [← LawfulEqCmp.eq_eq_iff_eq (cmp := cmp)]
      exact cmp_eq_eq_iff_not_lt_and_not_gt.mpr ⟨h, h'⟩ }

end

end LawfulLTCmpGTCmp

/-! ### Consequences of `LawfulLECmp` and `LawfulGECmp` -/

section LawfulLECmpGECmp

variable [LE α] (cmp) [LawfulLECmp (α := α) cmp] [LawfulGECmp cmp]

/- Not an instance: with core's `Std.instLawfulOrderOrd_ofOrd` it creates an instance loop.
  If these mixins are upstreamed to core, consider revisiting that instance
  and making this one an instance.-/
theorem OrientedCmp.of_lawfulLECmp_lawfulGECmp : OrientedCmp cmp where
  eq_swap := by simp [Ordering.eq_swap_iff_isGE_iff_isLE]

theorem LawfulEqCmp.of_lawfulLECmp_lawfulGECmp_antisymm [Antisymm (α := α) (· ≤ ·)] :
    LawfulEqCmp cmp :=
  have := OrientedCmp.of_lawfulLECmp_lawfulGECmp cmp
  { eq_of_compare {x y} h := (cmp_eq_eq_iff_le_and_ge.mp h).elim (Antisymm.antisymm x y) }

instance LawfulBEqCmp.of_lawfulLECmp_lawfulGECmp [BEq α] [LawfulOrderBEq α] :
    LawfulBEqCmp cmp where
  compare_eq_iff_beq {x y} :=
    cmp_eq_eq_iff_le_and_ge.trans (LawfulOrderBEq.beq_iff_le_and_ge x y).symm

theorem TransCmp.of_lawfulLECmp_lawfulGECmp_of_trans_le
    [Trans (α := α) (· ≤ ·) (· ≤ ·) (· ≤ ·)] : TransCmp cmp :=
  have := OrientedCmp.of_lawfulLECmp_lawfulGECmp cmp
  { isLE_trans := by simp only [LawfulLECmp.isLE_iff_le]; exact Trans.trans }

include cmp in section

theorem Total.of_lawfulLECmp_lawfulGECmp : Total (α := α) (· ≤ ·) where
  total x y := by
    rw [← LawfulLECmp.isLE_iff_le (cmp := cmp), ← LawfulGECmp.isGE_iff_ge (cmp := cmp)]
    exact Ordering.isLE_or_isGE

theorem Antisymm.of_lawfulLECmp_lawfulGECmp_lawfulEqCmp [LawfulEqCmp cmp] :
    Antisymm (α := α) (· ≤ ·) where
  antisymm _ _ h h' := by
    rw [← LawfulEqCmp.eq_eq_iff_eq (cmp := cmp)]
    exact cmp_eq_eq_iff_le_and_ge.mpr ⟨h, h'⟩

theorem LawfulOrderBEq.of_lawfulLECmp_lawfulGECmp_lawfulBEqCmp [BEq α] [LawfulBEqCmp cmp] :
    LawfulOrderBEq α where
  beq_iff_le_and_ge _ _ := by
    rw [← LawfulBEqCmp.eq_eq_iff_beq (cmp := cmp), cmp_eq_eq_iff_le_and_ge]

theorem IsLinearPreorder.of_lawfulLECmp_lawfulGECmp_transCmp [TransCmp cmp] :
    IsLinearPreorder α where
  le_refl _ := by
    simp only [← LawfulLECmp.isLE_iff_le (cmp := cmp)]
    exact Ordering.isLE_of_eq_eq ReflCmp.compare_self
  le_trans _ _ _ := by
    simp only [← LawfulLECmp.isLE_iff_le (cmp := cmp)]
    exact TransCmp.isLE_trans
  le_total := (Total.of_lawfulLECmp_lawfulGECmp cmp).total

theorem IsLinearOrder.of_lawfulLECmp_lawfulGECmp_transCmp_lawfulEqCmp [TransCmp cmp]
    [LawfulEqCmp cmp] : IsLinearOrder α :=
  { IsLinearPreorder.of_lawfulLECmp_lawfulGECmp_transCmp cmp with
    le_antisymm := (Antisymm.of_lawfulLECmp_lawfulGECmp_lawfulEqCmp cmp).antisymm }

end

end LawfulLECmpGECmp

/-! ### Relating the strict and non-strict mixins -/

instance LawfulLTCmp.of_lawfulLECmp_lawfulGECmp [LE α] {cmp} [LawfulLECmp (α := α) cmp]
    [LawfulGECmp cmp] [LT α] [LawfulOrderLT α] : LawfulLTCmp cmp where
  eq_lt_iff_lt :=
    have := Total.of_lawfulLECmp_lawfulGECmp cmp
    LawfulGECmp.eq_lt_iff_not_ge.trans Std.not_le

instance LawfulGTCmp.of_lawfulLECmp_lawfulGECmp [LE α] {cmp} [LawfulLECmp (α := α) cmp]
    [LawfulGECmp cmp] [LT α] [LawfulOrderLT α] : LawfulGTCmp cmp where
  eq_gt_iff_gt :=
    have := Total.of_lawfulLECmp_lawfulGECmp cmp
    LawfulLECmp.eq_gt_iff_not_le.trans Std.not_le

instance LawfulStrictOrderCmp.of_lawfulOrderCmp_lawfulOrderLT [LT α] [LE α]
    {cmp} [LawfulOrderCmp (α := α) cmp] [LawfulOrderLT α] :
    LawfulStrictOrderCmp cmp := .of_lt_of_gt

theorem LawfulLECmp.of_lawfulGTCmp_of_lawfulOrderLT_of_total [LT α] [LE α]
    {cmp} [LawfulGTCmp (α := α) cmp] [LawfulOrderLT α] [Total (α := α) (· ≤ ·)] :
    LawfulLECmp cmp := .of_eq_gt_iff_not_le <| LawfulGTCmp.eq_gt_iff_gt.trans Std.not_le.symm

theorem LawfulGECmp.of_lawfulLTCmp_of_lawfulOrderLT_of_total [LT α] [LE α]
    {cmp} [LawfulLTCmp (α := α) cmp] [LawfulOrderLT α] [Total (α := α) (· ≤ ·)] :
    LawfulGECmp cmp := .of_eq_lt_iff_not_ge <| LawfulLTCmp.eq_lt_iff_lt.trans Std.not_le.symm

theorem LawfulOrderLT.of_lawfulLTCmp_lawfulLECmp_lawfulGECmp [LT α] [LE α]
    (cmp : α → α → Ordering) [LawfulLTCmp cmp] [LawfulLECmp cmp] [LawfulGECmp cmp] :
    LawfulOrderLT α where
  lt_iff x y := by
    rw [← LawfulLTCmp.eq_lt_iff_lt (cmp := cmp), ← LawfulGECmp.eq_lt_iff_not_ge (cmp := cmp),
      ← LawfulLECmp.isLE_iff_le (cmp := cmp), iff_and_self]
    exact Ordering.isLE_of_eq_lt

/-! ### `Ord` versions -/

/-- Class for types where `compare x y = .lt` holds iff `x < y`. -/
abbrev LawfulLTOrd (α) [LT α] [Ord α] := LawfulLTCmp (α := α) compare

/-- Class for types where `compare x y = .gt` holds iff `y < x`. -/
abbrev LawfulGTOrd (α) [LT α] [Ord α] := LawfulGTCmp (α := α) compare

/-- Class for types where `(compare x y).isLE` holds iff `x ≤ y`. -/
abbrev LawfulLEOrd (α) [LE α] [Ord α] := LawfulLECmp (α := α) compare

/-- Class for types where `(compare x y).isGE` holds iff `y ≤ x`. -/
abbrev LawfulGEOrd (α) [LE α] [Ord α] := LawfulGECmp (α := α) compare

theorem LawfulOrderOrd.of_le_of_ge [LE α] [Ord α] [LawfulLEOrd α]
    [LawfulGEOrd α] : LawfulOrderOrd α := LawfulOrderCmp.of_le_of_ge

/-- Class for types where the ordering function is compatible with the `LT` in both
orientations. -/
abbrev LawfulStrictOrderOrd (α) [LT α] [Ord α] := LawfulStrictOrderCmp (α := α) compare

theorem LawfulStrictOrderOrd.of_lt_of_gt [LT α] [Ord α] [LawfulLTOrd α]
    [LawfulGTOrd α] : LawfulStrictOrderOrd α := LawfulStrictOrderCmp.of_lt_of_gt

instance LawfulStrictOrderOrd.of_lawfulOrderOrd_lawfulOrderLT [LT α] [LE α] [Ord α]
    [LawfulOrderOrd α] [LawfulOrderLT α] : LawfulStrictOrderOrd α := .of_lt_of_gt

/-! ### `Bool` -/
instance : LawfulLEOrd Bool where isLE_iff_le := by decide
instance : LawfulGEOrd Bool where isGE_iff_ge := by decide
instance : LawfulOrderOrd Bool := LawfulOrderOrd.of_le_of_ge
instance : LawfulOrderLT Bool where lt_iff := by decide
instance : LawfulStrictOrderOrd Bool := .of_lawfulOrderOrd_lawfulOrderLT

/-! ### `compareOfLessAndEq` -/

instance LawfulLTCmp.compareOfLessAndEq_of_lt [LT α] [DecidableLT α] [DecidableEq α] :
    LawfulLTCmp (α := α) (compareOfLessAndEq · ·) :=
  .of_eq_lt_iff_lt Batteries.compareOfLessAndEq_eq_lt

instance LawfulEqCmp.compareOfLessAndEq_of_irrefl [LT α] [DecidableLT α] [DecidableEq α]
    [Irrefl (α := α) (· < ·)] :
    LawfulEqCmp (α := α) (compareOfLessAndEq · ·) :=
  .of_eq_eq_iff_eq Batteries.compareOfLessAndEq_eq_eq

instance LawfulGTCmp.compareOfLessAndEq_of_asymm_of_trichotomous [LT α] [DecidableLT α]
    [DecidableEq α] [Asymm (α := α) (· < ·)] [Trichotomous (α := α) (· < ·)] :
    LawfulGTCmp (α := α) (compareOfLessAndEq · ·) :=
  .of_eq_gt_iff_gt Batteries.compareOfLessAndEq_eq_gt

instance TransCmp.compareOfLessAndEq_of_trans_of_asymm_of_trichotomous [LT α] [DecidableLT α]
    [DecidableEq α] [Trans (α := α) (· < ·) (· < ·) (· < ·)] [Asymm (α := α) (· < ·)]
    [Trichotomous (α := α) (· < ·)] : TransCmp (α := α) (compareOfLessAndEq · ·) :=
  TransOrd.compareOfLessAndEq_of_lt_trans_of_lt_iff Trans.trans fun _ _ =>
    lt_iff_not_gt_and_ne

theorem LawfulLTCmp.eq_compareOfLessAndEq
    [LT α] [DecidableEq α] {cmp} [LawfulEqCmp (α := α) cmp] [LawfulLTCmp cmp]
    (x y : α) [Decidable (x < y)] : cmp x y = compareOfLessAndEq x y := by
  simp only [compareOfLessAndEq, apply_ite (cmp x y = ·), LawfulLTCmp.eq_lt_iff_lt,
    LawfulEqCmp.eq_eq_iff_eq, cmp_eq_gt_iff_not_lt_and_ne, ite_self_left]
  exact And.intro

alias LawfulEqCmp.eq_compareOfLessAndEq := LawfulLTCmp.eq_compareOfLessAndEq

instance LawfulGECmp.compareOfLessAndEq_of_total [LE α] [LT α] [LawfulOrderLT α] [DecidableEq α]
    [DecidableLT α] [Total (α := α) (· ≤ ·)] : LawfulGECmp (α := α) (compareOfLessAndEq · ·) :=
  .of_isGE_iff_ge <| Batteries.compareOfLessAndEq_isGE.trans Std.not_lt

instance LawfulLECmp.compareOfLessAndEq_of_antisymm_of_total [LE α] [LT α] [LawfulOrderLT α]
    [DecidableEq α] [DecidableLT α] [Antisymm fun (x1 x2 : α) => x1 ≤ x2] [Total (α := α) (· ≤ ·)] :
    LawfulLECmp (α := α) (compareOfLessAndEq · ·) :=
  .of_isLE_iff_le <| Batteries.compareOfLessAndEq_isLE.trans Std.not_lt

/-! ### Miscellaneous instances -/

instance : Std.TransCmp fun (_ _ : α) => Ordering.eq where
  eq_swap := rfl
  isLE_trans _ _ := rfl

instance [inst : Std.OrientedCmp cmp] : Std.OrientedCmp (flip cmp) where
  eq_swap := inst.eq_swap

instance [inst : Std.TransCmp cmp] : Std.TransCmp (flip cmp) where
  isLE_trans h1 h2 := inst.isLE_trans h2 h1

instance (f : α → β) (cmp : β → β → Ordering) [Std.OrientedCmp cmp] :
    Std.OrientedCmp (Ordering.byKey f cmp) where
  eq_swap {a b} := Std.OrientedCmp.eq_swap (a := f a) (b := f b)

instance (f : α → β) (cmp : β → β → Ordering) [Std.TransCmp cmp] :
    Std.TransCmp (Ordering.byKey f cmp) where
  isLE_trans h₁ h₂ := Std.TransCmp.isLE_trans (α := β) h₁ h₂

instance [inst₁ : OrientedCmp cmp₁] [inst₂ : OrientedCmp cmp₂] :
    OrientedCmp (compareLex cmp₁ cmp₂) := inferInstance

instance [inst₁ : TransCmp cmp₁] [inst₂ : TransCmp cmp₂] :
    TransCmp (compareLex cmp₁ cmp₂) := inferInstance

instance [Ord β] [OrientedOrd β] (f : α → β) : OrientedCmp (compareOn f) := inferInstance

instance [Ord β] [TransOrd β] (f : α → β) : TransCmp (compareOn f) := inferInstance

theorem OrientedOrd.instOn [ord : Ord β] [OrientedOrd β] (f : α → β) :
    @OrientedOrd _ (ord.on f) := inferInstanceAs (@OrientedCmp _ (compareOn f))

theorem TransOrd.instOn [ord : Ord β] [TransOrd β] (f : α → β) : @TransOrd _ (ord.on f) :=
  inferInstanceAs (@TransCmp _ (compareOn f))

theorem OrientedOrd.instOrdLex' (ord₁ ord₂ : Ord α) [@OrientedOrd _ ord₁]
    [@OrientedOrd _ ord₂] : @OrientedOrd _ (ord₁.lex' ord₂) :=
  inferInstanceAs (OrientedCmp (compareLex ord₁.compare ord₂.compare))

theorem TransOrd.instOrdLex' (ord₁ ord₂ : Ord α) [@TransOrd _ ord₁] [@TransOrd _ ord₂] :
    @TransOrd _ (ord₁.lex' ord₂) :=
  inferInstanceAs (TransCmp (compareLex ord₁.compare ord₂.compare))

/-! ### Deprecated bundles -/

/-- `LawfulBCmp cmp` asserts that the `LE`, `LT`, `BEq` are all coherent with each other
and with `cmp`, describing a strict weak order (a linear order except for antisymmetry). -/
@[deprecated "use `LawfulOrderCmp`, `IsLinearPreorder`, `LawfulOrderLT` and `LawfulOrderBEq`"
  (since := "2026-12-15")]
class LawfulBCmp [LE α] [LT α] [BEq α] (cmp : α → α → Ordering) : Prop extends
  TransCmp cmp, LawfulBEqCmp cmp, LawfulLTCmp cmp, LawfulLECmp cmp

/-- Class for types where the ordering function is compatible with the `LE`, `LT` and `BEq`. -/
@[deprecated "use `LawfulOrderOrd`, `IsLinearPreorder`, `LawfulOrderLT` and `LawfulOrderBEq`"
  (since := "2026-12-15")]
abbrev LawfulBOrd (α) [LE α] [LT α] [BEq α] [Ord α] := LawfulBCmp (α := α) compare

/-- `LawfulCmp cmp` asserts that the `LE`, `LT`, `Eq` are all coherent with each other
and with `cmp`, describing a linear order. -/
@[deprecated "use `LawfulOrderCmp`, `IsLinearOrder` and `LawfulOrderLT`"
  (since := "2026-12-15")]
class LawfulCmp [LE α] [LT α] (cmp : α → α → Ordering) : Prop extends
  TransCmp cmp, LawfulEqCmp cmp, LawfulLTCmp cmp, LawfulLECmp cmp

/-- Class for types where the ordering function is compatible with the `LE`, `LT` and `Eq`. -/
@[deprecated "use `LawfulOrderOrd`, `IsLinearOrder` and `LawfulOrderLT`"
  (since := "2026-12-15")]
abbrev LawfulOrd (α) [LE α] [LT α] [Ord α] := LawfulCmp (α := α) compare

@[deprecated "use `LawfulOrderCmp`, `IsLinearOrder` and `LawfulOrderLT`" (since := "2026-12-15")]
theorem LawfulCmp.of_transCmp_lawfulEqCmp_lawfulLTCmp_lawfulLECmp [LE α] [LT α]
    {cmp} [TransCmp (α := α) cmp] [LawfulEqCmp cmp] [LawfulLTCmp cmp]
    [LawfulLECmp cmp] : LawfulCmp cmp := LawfulCmp.mk

@[deprecated "use `LawfulOrderCmp`, `IsLinearPreorder`, `LawfulOrderLT` and `LawfulOrderBEq`"
  (since := "2026-12-15")]
theorem LawfulBCmp.of_transCmp_lawfulBEqCmp_lawfulLTCmp_lawfulLECmp [LE α] [LT α] [BEq α]
    {cmp} [TransCmp (α := α) cmp] [LawfulBEqCmp cmp] [LawfulLTCmp cmp]
    [LawfulLECmp cmp] : LawfulBCmp cmp := LawfulBCmp.mk

/-! ### Deprecated mixin lemmas -/

@[deprecated LawfulGTCmp.eq_gt_iff_gt +typeChanged (since := "2026-12-15")]
theorem LawfulLTCmp.eq_gt_iff_gt [LT α] {cmp} [LawfulLTCmp (α := α) cmp]
    [OrientedCmp cmp] : cmp x y = .gt ↔ y < x := LawfulGTCmp.eq_gt_iff_gt

@[deprecated LawfulGECmp.isGE_iff_ge +typeChanged (since := "2026-12-15")]
theorem LawfulLECmp.isGE_iff_ge [LE α] {cmp} [LawfulLECmp (α := α) cmp]
    [OrientedCmp cmp] : (cmp x y).isGE ↔ y ≤ x := LawfulGECmp.isGE_iff_ge

@[deprecated LawfulGECmp.ne_lt_iff_ge +typeChanged (since := "2026-12-15")]
theorem LawfulLECmp.ne_lt_iff_ge [LE α] {cmp} [LawfulLECmp (α := α) cmp]
    [OrientedCmp cmp] : cmp x y ≠ .lt ↔ y ≤ x := LawfulGECmp.ne_lt_iff_ge

/-! ### Deprecated `compareOfLessAndEq` factories -/

@[deprecated LawfulEqCmp.compareOfLessAndEq_of_irrefl +typeChanged (since := "2026-12-15")]
theorem ReflCmp.compareOfLessAndEq_of_lt_irrefl [LT α] [DecidableLT α] [DecidableEq α]
    (lt_irrefl : ∀ x : α, ¬ x < x) :
    ReflCmp (α := α) (compareOfLessAndEq · ·) :=
  have : Irrefl (α := α) (· < ·) := ⟨by grind⟩
  inferInstance

@[deprecated LawfulEqCmp.compareOfLessAndEq_of_irrefl +typeChanged (since := "2026-12-15")]
theorem LawfulBEqCmp.compareOfLessAndEq_of_lt_irrefl
    [LT α] [DecidableLT α] [DecidableEq α] [BEq α] [LawfulBEq α]
    (lt_irrefl : ∀ x : α, ¬x < x) :
    LawfulBEqCmp (α := α) (compareOfLessAndEq · ·) :=
  have : Irrefl (α := α) (· < ·) := ⟨by grind⟩
  inferInstance

@[deprecated TransCmp.compareOfLessAndEq_of_trans_of_asymm_of_trichotomous +typeChanged
  (since := "2026-12-15")]
theorem TransCmp.compareOfLessAndEq_of_irrefl_of_trans_of_antisymm
    [LT α] [DecidableLT α] [DecidableEq α]
    (lt_irrefl : ∀ x : α, ¬x < x)
    (lt_trans : ∀ {x y z : α}, x < y → y < z → x < z)
    (lt_antisymm : ∀ {x y : α}, ¬x < y → ¬y < x → x = y) :
    TransCmp (α := α) (compareOfLessAndEq · ·) :=
  have : Trans (α := α) (· < ·) (· < ·) (· < ·) := ⟨lt_trans⟩
  have : Asymm (α := α) (· < ·) := ⟨by grind⟩
  have : Trichotomous (α := α) (· < ·) := ⟨by grind⟩
  inferInstance

@[deprecated TransCmp.compareOfLessAndEq_of_trans_of_asymm_of_trichotomous +typeChanged
  (since := "2026-12-15")]
theorem TransCmp.compareOfLessAndEq_of_irrefl_of_trans_of_not_lt_of_antisymm
    [LT α] [LE α] [DecidableLT α] [DecidableEq α]
    (lt_irrefl : ∀ x : α, ¬x < x)
    (lt_trans : ∀ {x y z : α}, x < y → y < z → x < z)
    (not_lt : ∀ {x y : α}, ¬x < y → y ≤ x)
    (le_antisymm : ∀ {x y : α}, x ≤ y → y ≤ x → x = y) :
    TransCmp (α := α) (compareOfLessAndEq · ·) :=
  have : Trans (α := α) (· < ·) (· < ·) (· < ·) := ⟨lt_trans⟩
  have : Asymm (α := α) (· < ·) := ⟨by grind⟩
  have : Trichotomous (α := α) (· < ·) := ⟨by grind⟩
  inferInstance

@[deprecated LawfulLTCmp.compareOfLessAndEq_of_lt +typeChanged (since := "2026-12-15")]
theorem LawfulLTCmp.compareOfLessAndEq_of_irrefl_of_trans_of_antisymm
    [LT α] [DecidableLT α] [DecidableEq α]
    (_lt_irrefl : ∀ x : α, ¬x < x)
    (_lt_trans : ∀ {x y z : α}, x < y → y < z → x < z)
    (_lt_antisymm : ∀ {x y : α}, ¬x < y → ¬y < x → x = y) :
    LawfulLTCmp (α := α) (compareOfLessAndEq · ·) := inferInstance

@[deprecated LawfulLTCmp.compareOfLessAndEq_of_lt +typeChanged (since := "2026-12-15")]
theorem LawfulLTCmp.compareOfLessAndEq_of_irrefl_of_trans_of_not_lt_of_antisymm
    [LT α] [DecidableLT α] [DecidableEq α] [LE α]
    (_lt_irrefl : ∀ x : α, ¬x < x)
    (_lt_trans : ∀ {x y z : α}, x < y → y < z → x < z)
    (_not_lt : ∀ {x y : α}, ¬x < y → y ≤ x)
    (_le_antisymm : ∀ {x y : α}, x ≤ y → y ≤ x → x = y) :
    LawfulLTCmp (α := α) (compareOfLessAndEq · ·) :=
  .compareOfLessAndEq_of_lt

@[deprecated LawfulGTCmp.compareOfLessAndEq_of_asymm_of_trichotomous +typeChanged
  (since := "2026-12-15")]
theorem LawfulLECmp.compareOfLessAndEq_of_irrefl_of_trans_of_not_lt_of_antisymm
    [LT α] [DecidableLT α] [DecidableEq α] [LE α]
    (lt_irrefl : ∀ x : α, ¬x < x)
    (lt_trans : ∀ {x y z : α}, x < y → y < z → x < z)
    (not_lt : ∀ {x y : α}, ¬x < y ↔ y ≤ x)
    (le_antisymm : ∀ {x y : α}, x ≤ y → y ≤ x → x = y) :
    LawfulLECmp (α := α) (compareOfLessAndEq · ·) :=
  have : Antisymm (α := α) (· ≤ ·) := ⟨by grind⟩
  have : Total (α := α) (· ≤ ·) := ⟨by grind⟩
  have : LawfulOrderLT α := ⟨by grind⟩
  inferInstance

@[deprecated "use the `compareOfLessAndEq` theorems for `LawfulLTCmp`, `LawfulGTCmp`, \
  `LawfulEqCmp` and `TransCmp`" (since := "2026-12-15")]
theorem LawfulCmp.compareOfLessAndEq_of_irrefl_of_trans_of_not_lt_of_antisymm
    [LT α] [LE α] [DecidableLT α] [DecidableEq α]
    (lt_irrefl : ∀ x : α, ¬x < x)
    (lt_trans : ∀ {x y z : α}, x < y → y < z → x < z)
    (not_lt : ∀ {x y : α}, ¬x < y ↔ y ≤ x)
    (le_antisymm : ∀ {x y : α}, x ≤ y → y ≤ x → x = y) :
    LawfulCmp (α := α) (compareOfLessAndEq · ·) :=
  have : Antisymm (α := α) (· ≤ ·) := ⟨by grind⟩
  have : Total (α := α) (· ≤ ·) := ⟨by grind⟩
  have : Trans (α := α) (· < ·) (· < ·) (· < ·) := ⟨by grind⟩
  have : LawfulOrderLT α := ⟨by grind⟩
  LawfulCmp.mk

end Std
