import Batteries.Data.ByteSlice

/-! # Tests for `ByteSlice` -/

private def sample (i j : Nat) := (⟨#[10, 20, 30, 40, 50]⟩ : ByteArray).toByteSlice i j

#guard (sample 1 4).foldl Array.push #[] == #[20, 30, 40]
#guard (sample 2 5).foldl Array.push #[] == #[30, 40, 50]
#guard (sample 3 5).foldl Array.push #[] == #[40, 50]
#guard (sample 3 3).foldl Array.push #[] == #[]
#guard (sample 2 5).foldlM (m := Option) (fun acc b => some (acc + b.toNat)) 0 == some 120
#guard (sample 3 3).isEmpty
#guard !(sample 1 4).isEmpty
#guard (sample 1 4).pop.toByteArray == ⟨#[20, 30]⟩
#guard (sample 1 4).popFront.toByteArray == ⟨#[30, 40]⟩
#guard Id.run (do
  let mut acc : Array UInt8 := #[]
  for b in sample 2 5 do acc := acc.push b
  pure acc) == #[30, 40, 50]
