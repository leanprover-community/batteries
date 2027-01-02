import Batteries.Data.DArray

open Batteries

def foo : DArray 3 fun | 0 => String | 1 => Nat | 2 => Array Nat :=
  .mk fun | 0 => "foo" | 1 => 42 | 2 => #[4, 2]

def bar := foo.fset 0 "bar"

#guard foo.get 0 == "foo"
#guard foo.get 1 == 42
#guard foo.get 2 == #[4, 2]

#guard (foo.fset 1 1).get 0 == "foo"
#guard (foo.fset 1 1).get 1 == 1
#guard (foo.fset 1 1).get 2 == #[4, 2]

#guard bar.get 0 == "bar"
#guard (bar.fset 0 (foo.get 0)).get 0 == "foo"
#guard ((bar.fset 0 "baz").fset 1 1).get 0 == "baz"
#guard ((bar.fset 0 "baz").fset 0 "foo").get 0 == "foo"
#guard ((bar.fset 0 "foo").fset 0 "baz").get 0 == "baz"

def Batteries.DArray.head (a : DArray (n+1) α) : α 0 :=
  a.casesMk fun f => f 0

#guard foo.head == "foo"
#guard bar.head == "bar"

-- Case analysis must go through the array representation, also after updates.
#guard (foo.fset 0 "baz").head == "baz"
#guard foo.casesMk (motive := fun _ => Bool) fun f => f 1 == 42

example (a : DArray n α) : .mk a.fget = a := by
  cases a with
  | mk f => rfl

-- There is no constructor to match on and no projection: the compiler would take the underlying
-- function as the representation.
/-- error: -/
#guard_msgs (substring := true) in
def badMatch (a : DArray 1 fun _ => Nat) : Nat := match a with | .mk f => f 0

/-- error: -/
#guard_msgs (substring := true) in
def badAnon (a : DArray 1 fun _ => Nat) : Nat := let ⟨f⟩ := a; f 0

/-- error: -/
#guard_msgs (substring := true) in
def badProj (a : DArray 1 fun _ => Nat) : Nat := a.1 0

-- Items with unboxed types
def scalars : DArray 4 fun | 0 => UInt64 | 1 => Float | 2 => Bool | 3 => UInt8 :=
  .mk fun | 0 => 0xFFFFFFFFFFFFFFFF | 1 => 1.5 | 2 => true | 3 => 255

#guard scalars.head == 0xFFFFFFFFFFFFFFFF
#guard scalars.fget 1 == 1.5
#guard scalars.fget 2
#guard (scalars.fset 0 7).head == 7
#guard (scalars.modify 1 fun (x : Float) => x + 1).fget 1 == 2.5
#guard scalars.copy.fget 3 == 255

-- `push` and `pop`
#guard (foo.push "qux").get 3 == "qux"
#guard (foo.push "qux").get 1 == 42
#guard (foo.push "qux").fget 3 == "qux"
#guard (foo.push "qux").pop.get 0 == "foo"
#guard ((foo.push "qux").push (7 : Nat)).get 4 == 7
#guard ((foo.push "qux").push (7 : Nat)).pop.pop.get 1 == 42
#guard (foo.push (2.5 : Float)).get 3 == 2.5
#guard (foo.push (9 : UInt64)).get 3 == 9
#guard ((foo.push "qux").modify 1 (· + 1)).get 1 == 43
#guard ((foo.push "qux").fset 3 "baz").get 3 == "baz"

-- `set` proves the bound when the value is named
#guard (foo.set 0 (v := "baz")).get 0 == "baz"
#guard (foo.set 0 (by decide) "baz").get 0 == "baz"

example (a : DArray n α) (h : i < n) (x : α ⟨i, h⟩) : (a.set i (v := x)).get i = x := by
  simp [DArray.get]

/-! ### Folds and maps -/

abbrev Data (n : Nat) : Type _ := DArray (n+1) fun | 0 => String | ⟨_+1,_⟩ => Nat

def Data.sum (a : Data n) : String × Nat := Id.run do
  let mut r := ("", 0)
  for ⟨i, x⟩ in a do
    match i, x with
    | 0, x => r := (x, r.snd)
    | ⟨_+1,_⟩, x => r := ⟨r.fst, r.snd+x⟩
  return r

def test : Data 2 :=
  .mk fun | 0 => "foo" | 1 => 4 | 2 => 2

#guard test.sum == ("foo", 6)

def nums : DArray 4 fun _ => Nat := .mk fun i => i.val + 1

def noNums : DArray 0 fun _ => Nat := .mk nofun

#guard nums.foldl (fun l _ x => l ++ [x]) [] == [1, 2, 3, 4]
#guard nums.foldr (fun x l => x :: l) [] == [1, 2, 3, 4]
#guard noNums.foldl (fun l _ x => l ++ [x]) [] == []
#guard noNums.foldr (fun x l => x :: l) [] == []

-- The order of effects
def step (s x : Nat) : StateM (List Nat) Nat := do
  modify (· ++ [x])
  return s + x

#guard Id.run ((nums.foldlM (fun s _ x => step s x) 0).run []) == (10, [1, 2, 3, 4])
#guard Id.run ((nums.foldrM (fun x s => step s x) 0).run []) == (10, [4, 3, 2, 1])
#guard nums.foldlM (m := Option) (fun s _ x => if x < 3 then some (s + x) else none) 0 == none
#guard nums.foldrM (m := Option) (fun x s => if x < 9 then some (s + x) else none) 0 == some 10

-- The index and the item type agree
#guard foo.foldl (fun l i _ => l ++ [i.val]) [] == [0, 1, 2]
#guard foo.foldr (fun {i} _ l => l ++ [i.val]) [] == [2, 1, 0]

-- `break` and `return` stop the iteration
def visited (a : DArray n fun _ => Nat) (stop : Nat) : List Nat := Id.run do
  let mut l := []
  for ⟨_, x⟩ in a do
    l := l ++ [x]
    if x = stop then break
  return l

#guard visited nums 2 == [1, 2]
#guard visited nums 9 == [1, 2, 3, 4]

#guard (nums.map fun x => x * 2).amap id == #[2, 4, 6, 8]
#guard nums.amap (fun {i} x => (i.val, x)) == #[(0, 1), (1, 2), (2, 3), (3, 4)]
#guard (nums.map (β := fun _ => Float) fun x => x.toFloat).fget 2 == 3
#guard nums.amap (fun x => x.toUInt64) == #[1, 2, 3, 4]
#guard nums.amap (fun x => x.toFloat) == #[1, 2, 3, 4]
#guard (nums.map (β := fun _ => UInt64) (·.toUInt64)).foldl (fun s _ x => s + x) (0 : UInt64) == 10
#guard noNums.amap id == #[]
