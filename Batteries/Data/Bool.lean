/-
Copyright (c) 2026 Chad Sharp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chad Sharp
-/
module

public section

/-!
This file contains `WellFoundedRelation` instances `Bool`.

They are provided as defs rather than instances, despite WellFoundedRelation being a class, as we
provide versions for both < and >. If you need instances, you may use the WellFoundedLT and
WellFoundedGT classes available in Mathlib.
-/

/-- Boolean '<' is well founded -/
@[implicit_reducible]
def Bool.lt_wfRel : WellFoundedRelation Bool where
  Rel := (· < ·)
  wellFounded := ⟨fun
    | false => ⟨false, nofun⟩
    | true => ⟨true, fun | false, _ => ⟨false, nofun⟩⟩⟩

/-- Boolean '>' is well founded -/
@[implicit_reducible]
def Bool.gt_wfRel : WellFoundedRelation Bool where
  Rel := (· > ·)
  wellFounded := ⟨fun
    | true => ⟨true, nofun⟩
    | false => ⟨false, fun | true, _ => ⟨true, nofun⟩⟩⟩
