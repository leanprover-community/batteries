import Batteries.Classes.Cast
import Batteries.Data.List.Basic

/-!
Code examples from Batteries docstrings that are not covered by other tests.
-/

namespace DocExamples

/-! `library_note «coercion into rings»` in `Batteries.Classes.Cast` -/

section
variable {R : Type _}

instance [NatCast R] : CoeTail Nat R where coe := Nat.cast
instance [NatCast R] : CoeHTCT Nat R where coe := Nat.cast
end

/-! `List.after` -/

example : [0, 1, 2, 3].after (· == 1) = [2, 3] := rfl
example : [0, 1, 2, 3].dropWhile (· != 1) = [1, 2, 3] := rfl

end DocExamples
