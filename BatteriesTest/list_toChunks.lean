import Batteries.Data.List.Basic

-- Regression coverage for issue #2100: `toChunks` must evaluate and unfold
-- in downstream modules that import only its public interface.
example : [1, 2, 3].toChunks 2 = [[1, 2], [3]] := by decide
example : [1, 2, 3].toChunks 2 = [[1, 2], [3]] := rfl
example : [1, 2, 3].toChunks 2 = [[1, 2], [3]] := by simp [List.toChunks]

#guard ([1, 2, 3, 4, 5].toChunks 2) = [[1, 2], [3, 4], [5]]
#guard ([1, 2, 3, 4].toChunks 2) = [[1, 2], [3, 4]]
#guard ([1, 2, 3].toChunks 1) = [[1], [2], [3]]
#guard ([1, 2, 3].toChunks 0) = [[1, 2, 3]]
#guard (([] : List Nat).toChunks 4) = []
