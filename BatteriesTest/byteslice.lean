import Batteries.Data.ByteSlice

-- Regression tests for `ByteSlice.foldl` and `ByteSlice.foldlM` on slices with `start > 0`.
private def sampleBytes : ByteArray := ⟨#[10, 20, 30, 40, 50]⟩

#guard (sampleBytes.toByteSlice 1 4).foldl (fun acc b => acc.push b) #[] == #[20, 30, 40]
#guard (sampleBytes.toByteSlice 2 5).foldl (fun acc b => acc.push b) #[] == #[30, 40, 50]
#guard (sampleBytes.toByteSlice 3 5).foldl (fun acc b => acc.push b) #[] == #[40, 50]
#guard (sampleBytes.toByteSlice 3 3).foldl (fun acc b => acc.push b) #[] == #[]

#guard (sampleBytes.toByteSlice 2 5).foldlM (m := Option)
    (fun acc b => some (acc + b.toNat)) 0 == some 120

-- Tests for `isEmpty`, `pop`, `popFront`, and `forIn`.
#guard (sampleBytes.toByteSlice 3 3).isEmpty == true
#guard (sampleBytes.toByteSlice 1 4).isEmpty == false
#guard (sampleBytes.toByteSlice 1 4).pop.toByteArray == ⟨#[20, 30]⟩
#guard (sampleBytes.toByteSlice 1 4).popFront.toByteArray == ⟨#[30, 40]⟩

#guard Id.run (do
    let mut acc : Array UInt8 := #[]
    for b in sampleBytes.toByteSlice 2 5 do
      acc := acc.push b
    pure acc) == #[30, 40, 50]
