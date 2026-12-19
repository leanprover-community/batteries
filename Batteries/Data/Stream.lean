/-
Copyright (c) 2024 François G. Dorais. All rights reserved.
Released under Apache 2. license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public section

namespace Std.Stream

/-- Drop up to `n` values from the stream `s`. -/
@[expose] def drop [Stream σ α] (s : σ) : Nat → σ
  | 0 => s
  | n+1 =>
    match next? s with
    | none => s
    | some (_, s) => drop s n

/-- Read up to `n` values from the stream `s` as a list from first to last. -/
@[expose] def take [Stream σ α] (s : σ) : Nat → List α × σ
  | 0 => ([], s)
  | n+1 =>
    match next? s with
    | none => ([], s)
    | some (a, s) =>
      match take s n with
      | (as, s) => (a :: as, s)

@[simp] theorem fst_take_zero [Stream σ α] (s : σ) :
    (take s 0).fst = [] := rfl

theorem fst_take_succ [Stream σ α] (s : σ) :
    (take s (n+1)).fst = match next? s with
      | none => []
      | some (a, s) => a :: (take s n).fst := by
  simp only [take]; split <;> rfl

@[simp] theorem snd_take_eq_drop [Stream σ α] (s : σ) (n : Nat) :
    (take s n).snd = drop s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [take, drop]
    split <;> simp [ih]

/-- Tail recursive version of `Stream.take`. -/
@[expose] def takeTR [Stream σ α] (s : σ) (n : Nat) : List α × σ :=
  loop s [] n
where
  /-- Inner loop for `Stream.takeTR`. -/
  loop (s : σ) (acc : List α)
    | 0 => (acc.reverse, s)
    | n+1 => match next? s with
      | none => (acc.reverse, s)
      | some (a, s) => loop s (a :: acc) n

theorem fst_takeTR_loop [Stream σ α] (s : σ) (acc : List α) (n : Nat) :
    (takeTR.loop s acc n).fst = acc.reverseAux (take s n).fst := by
  induction n generalizing acc s with
  | zero => rfl
  | succ n ih => simp only [take, takeTR.loop]; split; rfl; simp [ih]

theorem fst_takeTR [Stream σ α] (s : σ) (n : Nat) : (takeTR s n).fst = (take s n).fst :=
  fst_takeTR_loop ..

theorem snd_takeTR_loop [Stream σ α] (s : σ) (acc : List α) (n : Nat) :
    (takeTR.loop s acc n).snd = drop s n := by
  induction n generalizing acc s with
  | zero => rfl
  | succ n ih => simp only [takeTR.loop, drop]; split; rfl; simp [ih]

theorem snd_takeTR [Stream σ α] (s : σ) (n : Nat) :
    (takeTR s n).snd = drop s n := snd_takeTR_loop ..

@[csimp] theorem take_eq_takeTR : @take = @takeTR := by
  funext; ext : 1; rw [fst_takeTR]; rw [snd_takeTR, snd_take_eq_drop]

@[simp] theorem drop_zero [Stream σ α] (s : σ) : drop s 0 = s := rfl

theorem drop_of_next?_eq_none [Stream σ α] {s : σ} (h : next? s = none) (n : Nat) :
    drop s n = s := by
  cases n <;> simp [drop, h]

theorem drop_succ_of_next?_eq_some [Stream σ α] {s t : σ} (h : next? s = some (x, t)) (n : Nat) :
    drop s (n + 1) = drop t n := by
  simp [drop, h]

@[simp] theorem drop_drop [Stream σ α] (s : σ) (m n : Nat) :
    drop (drop s m) n = drop s (m + n) := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    match h : next? s with
    | none => simp [drop_of_next?_eq_none h]
    | some (_, t) =>
      rw [drop_succ_of_next?_eq_some h, ih, Nat.add_right_comm, drop_succ_of_next?_eq_some h]

end Std.Stream

@[simp] theorem List.stream_drop_eq_drop (l : List α) : Std.Stream.drop l n = l.drop n := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    match l with
    | [] => rfl
    | _::_ => simp [Std.Stream.drop, Std.Stream.next?, List.drop_succ_cons, ih]

@[simp] theorem List.stream_take_eq_take_drop (l : List α) :
    Std.Stream.take l n = (l.take n, l.drop n) := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    match l with
    | [] => rfl
    | _::_ => simp [Std.Stream.take, Std.Stream.next?, ih]

theorem Subarray.next?_toList (s : Subarray α) :
    Std.Stream.next? s.toList = (Std.Stream.next? s).map fun (x, t) => (x, t.toList) := by
  have := s.start_le_stop
  have := s.stop_le_array_size
  show Std.Stream.next? s.toList = (if h : s.start < s.stop then _ else none).map _
  split
  · simp only [Option.map_some, Subarray.toList_eq_drop_take]
    rw [List.drop_eq_getElem_cons (by simp; lia)]
    simp only [List.getElem_take, Array.getElem_toList]
    rfl
  · have : s.toList = [] := by rw [Subarray.toList_eq_drop_take]; simp; lia
    rw [this]; rfl

theorem Subarray.stop_of_next?_eq_some {s t : Subarray α}
    (h : Std.Stream.next? s = some (x, t)) : t.stop = s.stop := by
  revert h
  show (if h : s.start < s.stop then _ else none) = _ → _
  split
  · intro h; cases h; rfl
  · nofun

@[deprecated _root_.List.stream_drop_eq_drop (since := "2026-12-13")]
theorem Std.List.stream_drop_eq_drop (l : List α) : Std.Stream.drop l n = l.drop n :=
  _root_.List.stream_drop_eq_drop l

@[deprecated _root_.List.stream_take_eq_take_drop (since := "2026-12-13")]
theorem Std.List.stream_take_eq_take_drop (l : List α) :
    Std.Stream.take l n = (l.take n, l.drop n) :=
  _root_.List.stream_take_eq_take_drop l
