/-
Copyright (c) 2022 Jannis Limperg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jannis Limperg
-/
module

public import Lean.Expr

public section

namespace Lean.Literal

instance : Ord Literal where
  compare
    | natVal n₁, natVal n₂ => compare n₁ n₂
    | strVal s₁, strVal s₂ => compare s₁ s₂
    | byteArrayVal b₁, byteArrayVal b₂ => compare b₁ b₂
    | natVal _, _ => .lt
    | strVal _, natVal _ => .gt
    | strVal _, byteArrayVal _ => .lt
    | byteArrayVal _, _ => .gt
