import Batteries.Classes.Order

open Std

/-! Lawful comparator instances for core types. -/

example : LawfulLTOrd Nat := inferInstance
example : LawfulGTOrd Nat := inferInstance
example : LawfulLEOrd Nat := inferInstance
example : LawfulGEOrd Nat := inferInstance
example : LawfulStrictOrderOrd Nat := inferInstance
example : OrientedOrd Nat := inferInstance

example : LawfulStrictOrderOrd Int := inferInstance
example : LawfulStrictOrderOrd Char := inferInstance
example : LawfulStrictOrderOrd UInt8 := inferInstance
example : LawfulStrictOrderOrd UInt16 := inferInstance
example : LawfulStrictOrderOrd UInt32 := inferInstance
example : LawfulStrictOrderOrd UInt64 := inferInstance
example : LawfulStrictOrderOrd USize := inferInstance
example : LawfulStrictOrderOrd String := inferInstance
example : LawfulStrictOrderOrd (Fin 5) := inferInstance
example : LawfulStrictOrderOrd Int8 := inferInstance
example : LawfulStrictOrderOrd (BitVec 8) := inferInstance

example : LawfulLEOrd Bool := inferInstance
example : LawfulGEOrd Bool := inferInstance
example : LawfulOrderOrd Bool := inferInstance
example : LawfulStrictOrderOrd Bool := inferInstance

/-! Routes to `OrientedCmp` and between the mixins. -/

section
variable {α : Type} {cmp : α → α → Ordering}

example [LT α] [LawfulLTCmp cmp] [LawfulGTCmp cmp] : OrientedCmp cmp :=
  .of_lawfulLTCmp_lawfulGTCmp cmp
example [LE α] [LawfulLECmp cmp] [LawfulGECmp cmp] : OrientedCmp cmp :=
  .of_lawfulLECmp_lawfulGECmp cmp
example [LT α] [LawfulStrictOrderCmp cmp] : OrientedCmp cmp := .of_lawfulLTCmp_lawfulGTCmp cmp
example [LE α] [LawfulOrderCmp cmp] : OrientedCmp cmp := .of_lawfulLECmp_lawfulGECmp cmp

example [LT α] [LawfulLTCmp cmp] [OrientedCmp cmp] : LawfulGTCmp cmp := inferInstance
example [LT α] [LawfulGTCmp cmp] [OrientedCmp cmp] : LawfulLTCmp cmp := inferInstance
example [LE α] [LawfulLECmp cmp] [OrientedCmp cmp] : LawfulGECmp cmp := inferInstance
example [LE α] [LawfulGECmp cmp] [OrientedCmp cmp] : LawfulLECmp cmp := inferInstance

example [LE α] [LawfulOrderCmp cmp] : LawfulLECmp cmp := inferInstance
example [LE α] [LawfulOrderCmp cmp] : LawfulGECmp cmp := inferInstance
example [LE α] [LawfulLECmp cmp] [LawfulGECmp cmp] : LawfulOrderCmp cmp :=
  .of_le_of_ge

example [LT α] [LE α] [LawfulOrderCmp cmp] [LawfulOrderLT α] : LawfulStrictOrderCmp cmp :=
  inferInstance

example [LT α] [LawfulLTCmp cmp] [LawfulGTCmp cmp] [Trichotomous (α := α) (· < ·)] :
    LawfulEqCmp cmp := .of_lawfulLTCmp_lawfulGTCmp_trichotomous cmp

example [LE α] [LawfulLECmp cmp] [LawfulGECmp cmp] [Trans (α := α) (· ≤ ·) (· ≤ ·) (· ≤ ·)] :
    TransCmp cmp := .of_lawfulLECmp_lawfulGECmp_of_trans_le cmp

end

/-! Defining instances by field. -/

structure Wrap where
  val : Nat

instance : LE Wrap := ⟨fun a b => a.val ≤ b.val⟩
instance : LT Wrap := ⟨fun a b => a.val < b.val⟩
instance : Ord Wrap := ⟨fun a b => compare a.val b.val⟩

instance : LawfulLEOrd Wrap where isLE_iff_le := Nat.isLE_compare
instance : LawfulGEOrd Wrap where isGE_iff_ge := Nat.isGE_compare
instance : LawfulLTOrd Wrap where eq_lt_iff_lt := Nat.compare_eq_lt
instance : LawfulGTOrd Wrap where eq_gt_iff_gt := Nat.compare_eq_gt

example : OrientedOrd Wrap := .of_lawfulLECmp_lawfulGECmp compare
example : LawfulOrderOrd Wrap := .of_le_of_ge
example : LawfulStrictOrderOrd Wrap := .of_lt_of_gt

/-! `compareOfLessAndEq` -/

example : LawfulLTCmp (α := Nat) (compareOfLessAndEq · ·) := .compareOfLessAndEq_of_lt
example : LawfulGTCmp (α := Nat) (compareOfLessAndEq · ·) :=
  .compareOfLessAndEq_of_asymm_of_trichotomous
example : LawfulEqCmp (α := Nat) (compareOfLessAndEq · ·) := .compareOfLessAndEq_of_irrefl
example : TransCmp (α := Nat) (compareOfLessAndEq · ·) :=
  .compareOfLessAndEq_of_trans_of_asymm_of_trichotomous

/-! `TotalBLE` -/

example : Batteries.TotalBLE (fun a b : Nat => decide (a ≤ b)) :=
  .of_eq_true_or_eq_true (by intro a b; simp; omega)

/-! Migration from the deprecated bundles. -/

set_option linter.deprecated false in
example : LawfulOrd Nat := .of_transCmp_lawfulEqCmp_lawfulLTCmp_lawfulLECmp

set_option linter.deprecated false in
example : LawfulBOrd Nat := .of_transCmp_lawfulBEqCmp_lawfulLTCmp_lawfulLECmp

/-! `simp` normal forms -/

section
variable {α : Type} {cmp : α → α → Ordering} {x y : α}

example [LT α] [LE α] [LawfulLTCmp cmp] [LawfulGTCmp cmp] [LawfulLECmp cmp] [LawfulGECmp cmp] :
    (cmp x y = .lt ↔ x < y) ∧ (cmp x y = .gt ↔ y < x) ∧
    (cmp x y ≠ .lt ↔ y ≤ x) ∧ (cmp x y ≠ .gt ↔ x ≤ y) ∧
    ((cmp x y).isGE ↔ y ≤ x) ∧ ((cmp x y).isLE ↔ x ≤ y) := by
  simp

example [LE α] [LawfulLECmp cmp] [LawfulGECmp cmp] :
    (cmp x y = .lt ↔ ¬ y ≤ x) ∧ (cmp x y = .gt ↔ ¬ x ≤ y) := by
  simp

example [LT α] [LawfulLTCmp cmp] [LawfulGTCmp cmp] :
    (cmp x y ≠ .lt ↔ ¬ x < y) ∧ ((cmp x y).isGE ↔ ¬ x < y) ∧
    ((cmp x y).isLE ↔ ¬ y < x) := by
  simp

end

namespace LEOfOrd

def X := Nat deriving Ord, Std.TransOrd

set_option synthInstance.maxHeartbeats 2000 in
example : let := LE.ofOrd X; Std.LawfulOrderOrd X := by extract_lets; infer_instance

end LEOfOrd
