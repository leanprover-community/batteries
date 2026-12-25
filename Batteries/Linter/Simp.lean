/-
Copyright (c) 2020 Gabriel Ebner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Ebner
-/
module

public meta import Lean.Meta.DiscrTree.Util
public meta import Lean.Meta.Tactic.Simp.Main
import all Lean.Meta.Tactic.Simp.SimpTheorems
public meta import Batteries.Linter.Basic
public meta import Batteries.Util.LibraryNote
import Lean.Meta.Tactic.Simp.Types
import Batteries.Tactic.Alias

public meta section
open Lean Meta

namespace Batteries.Linter

/-!
# Linter for simplification lemmas

This files defines several linters that prevent common mistakes when declaring simp lemmas:

 * `simpNF` checks that the left-hand side of a simp lemma is not simplified by a different lemma.
 * `simpComm` checks that commutativity lemmas are not marked as simplification lemmas.
-/

/-- The data associated to a simp theorem. -/
structure SimpTheoremInfo where
  /-- The hypotheses of the theorem -/
  hyps : Array Expr
  /-- The thing to replace -/
  lhs : Expr
  /-- The result of replacement -/
  rhs : Expr

/-- Is this hypothesis a condition that might turn into a `simp` side-goal?
i.e. is it a proposition that isn't marked as instance implicit? -/
def isCondition (h : Expr) : MetaM Bool := do
  let ldecl ← h.fvarId!.getDecl
  if ldecl.binderInfo.isInstImplicit then return false
  isProp ldecl.type

/-- Runs the continuation on all the simp theorems encoded in the given type. -/
def withSimpTheoremInfos (ty : Expr) (k : SimpTheoremInfo → MetaM α) : MetaM (Array α) :=
  withReducible do
    let e ← preprocess (← mkSorry ty true) ty (inv := false) (isGlobal := true)
    e.toArray.mapM fun (_, ty') => do
      forallTelescopeReducing ty' fun hyps eq => do
        let some (_, lhs, rhs) := eq.eq? | throwError "not an equality {eq}"
        k { hyps, lhs, rhs }

/-- When true, the `simpNF` linter sets `backward.isDefEq.respectTransparency true` when
comparing expressions in `isSimpEq`. This is stricter and will flag more simp lemmas as
not in simp-normal form, in particular those where the left-hand side is not in normal form
up to reducible defeq (e.g. lemmas involving type synonyms or bundled carrier types).

Defaults to `false` to preserve the historical linter behavior, which uses
`backward.isDefEq.respectTransparency false` to avoid false positives when `simp`/`dsimp`
changes implicit arguments by unfolding carrier types in bundled structures.

To find simp lemmas that fail with the stricter check, use:
```
set_option linter.simpNF.respectTransparency true in
#lint only simpNF
```
-/
register_option linter.simpNF.respectTransparency : Bool := {
  defValue := false
  descr := "if true, the simpNF linter uses backward.isDefEq.respectTransparency when \
    comparing expressions (catches more defeq abuse, but may produce false positives)"
}

/-- Checks whether two expressions are equal for the simplifier. That is,
they are reducibly-definitional equal, and they have the same head symbol. -/
def isSimpEq (a b : Expr) (whnfFirst := true) : MetaM Bool := withReducible do
  let a ← if whnfFirst then whnf a else pure a
  let b ← if whnfFirst then whnf b else pure b
  if a.getAppFn.constName? != b.getAppFn.constName? then return false
  -- By default we use the old `isDefEq` behavior that does not respect transparency when
  -- checking implicit arguments. Without this, `simp`/`dsimp` changes to implicit arguments
  -- (e.g. unfolding carrier types) would cause false positives.
  -- Set `linter.simpNF.respectTransparency` to `true` to use the stricter behavior,
  -- which catches simp lemmas that rely on defeq abuse through type synonyms.
  let rt := linter.simpNF.respectTransparency.get (← getOptions)
  withOptions (fun opts => opts.setBool `backward.isDefEq.respectTransparency rt) do
    isDefEq a b

/-- Constructs a message from all the simp theorems encoded in the given type. -/
def checkAllSimpTheoremInfos (ty : Expr) (k : SimpTheoremInfo → MetaM (Option MessageData)) :
    MetaM (Option MessageData) := do
  let errors :=
    (← withSimpTheoremInfos ty fun i => do (← k i).mapM addMessageContextFull).filterMap id
  if errors.isEmpty then
    return none
  return MessageData.joinSep errors.toList Format.line

/-- Returns true if this is a `@[simp]` declaration. -/
def isSimpTheorem (declName : Name) : MetaM Bool := do
  pure $ (← getSimpTheorems).lemmaNames.contains (.decl declName)

open Lean.Meta.DiscrTree in
/-- Returns the list of elements in the discrimination tree. -/
@[deprecated Lean.Meta.DiscrTree.values (since := "2026-08-25")]
partial def _root_.Lean.Meta.DiscrTree.elements (d : DiscrTree α) : Array α :=
  d.values

/-- Add message `msg` to any errors thrown inside `k`. -/
def decorateError (msg : MessageData) (k : MetaM α) : MetaM α := do
  try k catch e => throw (.error e.getRef m!"{msg}\n{e.toMessageData}")

/-- Render the list of simp lemmas. -/
def formatLemmas (usedSimps : Simp.UsedSimps) (simpName : String) (higherOrder : Option Bool) :
    MetaM MessageData := do
  let mut args := if higherOrder == none then #[] else #[m!"*"]
  let env ← getEnv
  for (thm, _) in usedSimps.map.toArray.qsort (·.2 < ·.2) do
    if let .decl declName := thm then
      if env.contains declName && declName != ``eq_self then
        args := args.push m! "{← mkConstWithFreshMVarLevels declName}"
  let contextual? := if higherOrder == some true then " +contextual" else ""
  return m!"{simpName}{contextual?} only {args.toList}"

/-- A linter for simp lemmas whose lhs is not in simp-normal form, and which hence never fire. -/
@[env_linter] def simpNF : Linter where
  noErrorsFound := "All left-hand sides of simp lemmas are in simp-normal form."
  errorsFound := "SOME SIMP LEMMAS ARE NOT IN SIMP-NORMAL FORM.
Please change the lemma to make sure their left-hand sides are in simp normal form.
To learn about simp normal forms, see
https://leanprover-community.github.io/extras/simp.html#simp-normal-form
and https://lean-lang.org/doc/reference/latest/The-Simplifier/Simp-Normal-Forms/."
  test := fun declName => do
    unless ← isSimpTheorem declName do return none
    -- Prime `eqnsExt`: it's a non-persistent extension, so after an import
    -- it stays empty until something calls `getEqnsFor?` for the parent of
    -- an equational theorem. This ensures `recordSimpTheorem` and
    -- `isEqnThm?` behave consistently in both in-file and imported contexts.
    discard <| getEqnsFor? declName.getPrefix
    withConfig Elab.Term.setElabConfig do
      checkAllSimpTheoremInfos (← getConstInfo declName).type fun { lhs, rhs, hyps, .. } => do
        -- we use `simp [*]` so that simp lemmas with hypotheses apply to themselves
        -- higher order simp lemmas need `simp +contextual [*]` to be able to apply to themselves
        let mut simpTheorems ← getSimpTheorems
        let mut higherOrder := false
        for h in hyps do
          if ← isCondition h then
            simpTheorems ← simpTheorems.add (.fvar h.fvarId!) #[] h
            if !higherOrder then
              higherOrder ← forallTelescope (← inferType h) fun hyps _ => hyps.anyM isCondition
        let ctx ← Simp.mkContext (config := { contextual := higherOrder })
          (simpTheorems := #[simpTheorems]) (congrTheorems := ← getSimpCongrTheorems)
        let isRfl ← isRflTheorem declName
        let simplify (e : Expr) (ctx : Simp.Context) (stats : Simp.Stats := {}) :
            MetaM (Simp.Result × Simp.Stats) := do
          if !isRfl then
            simp e ctx (stats := stats)
          else
            let (e, s) ← dsimp e ctx (stats := stats)
            return (Simp.Result.mk e .none .true, s)
        let ({ expr := lhs', proof? := prf1, .. }, prf1Stats) ←
          decorateError "simplify fails on left-hand side:" <| simplify lhs ctx
        -- For an equational theorem `decl.eq_1`, treat `decl` as self-use, too:
        -- `recordSimpTheorem` collapses `foo.eq_N` to `foo`.
        let used := prf1Stats.usedTheorems.map
        if used.contains (.decl declName) ||
           (← isEqnThm? declName).any (used.contains <| .decl ·) then return none
        let ({ expr := rhs', .. }, stats) ←
          decorateError "simplify fails on right-hand side:" <| simplify rhs ctx prf1Stats
        let lhs'EqRhs' ← isSimpEq lhs' rhs' (whnfFirst := false)
        let lhsInNF ← isSimpEq lhs' lhs
        let simpName := if !isRfl then "simp" else "dsimp"
        if lhs'EqRhs' then
          if prf1.isNone then return none -- TODO: FP rewriting foo.eq_2 using `simp only [foo]`
          return m!"\
            {simpName} can prove this:\
            \n  by {← formatLemmas stats.usedTheorems simpName higherOrder}\
            \nOne of the lemmas above could be a duplicate.\
            \nIf that's not the case try reordering lemmas or adding @[priority]."
        else if ¬ lhsInNF then
          let (lhs, lhs') ← addPPExplicitToExposeDiff lhs lhs'
          return m!"\
            Left-hand side simplifies from{indentD lhs}\
            \nto{indentD lhs'}\
            \nusing{indentD <| ← formatLemmas prf1Stats.usedTheorems simpName higherOrder}\
            \nTry to change the left-hand side to the simplified term!"
        else if lhs == lhs' then
          let lhsType ← inferType lhs
          let mut hints := m!""
          for h in hyps do
            let ldecl ← h.fvarId!.getDecl
            let mut name := ldecl.userName
            if name.hasMacroScopes then
              name := sanitizeName name |>.run' { options := ← getOptions }
            if ← isProp ldecl.type then
              -- improve the error message if the hypothesis isn't in `simp` normal form
              let ({ expr := hType', .. }, stats) ←
                decorateError m!"simplify fails on hypothesis ({name} : {ldecl.type}):" <|
                  simplify ldecl.type (← Simp.Context.mkDefault)
              unless ← isSimpEq hType' ldecl.type do
                let (hType', ldecl_type) ← addPPExplicitToExposeDiff hType' ldecl.type
                hints := hints ++ m!"\
                  \nThe simp lemma may be invalid because hypothesis {name} simplifies from{
                      indentD ldecl_type}\
                  \nto{indentD hType'}\
                  \nusing{indentD <| ← formatLemmas stats.usedTheorems simpName none}\
                  \nTry to change the hypothesis to the simplified term!"
            else
              -- improve the error message if the argument can't be filled in by `simp`
              if !ldecl.binderInfo.isInstImplicit &&
                  !lhs.containsFVar h.fvarId! && !lhsType.containsFVar h.fvarId! then
                hints := hints ++ m!"\
                  \nThe simp lemma is invalid because the value of argument\
                  \n  {name} : {ldecl.type}\
                  \ncannot be inferred by `simp`."
          return m!"\
            Left-hand side does not simplify, when using the simp lemma on itself.
            \nThis usually means that it will never apply.{hints}\n"
        else
          return none

library_note «simp-normal form» /--
This note gives you some tips to debug any errors that the simp-normal form linter raises.

The reason that a lemma was considered faulty is because its left-hand side is not in simp-normal
form.
These lemmas are hence never used by the simplifier.

This linter gives you a list of other simp lemmas: look at them!

Here are some tips depending on the error raised by the linter:

  1. 'the left-hand side reduces to XYZ':
     you should probably use XYZ as the left-hand side.

  2. 'simp can prove this':
     This typically means that lemma is a duplicate, or is shadowed by another lemma:

     2a. Always put more general lemmas after specific ones:
      ```
      @[simp] lemma zero_add_zero : 0 + 0 = 0 := rfl
      @[simp] lemma add_zero : x + 0 = x := rfl
      ```

      And not the other way around!  The simplifier always picks the last matching lemma.

     2b. You can also use `@[priority]` instead of moving simp-lemmas around in the file.

      Tip: the default priority is 1000.
      Use `@[priority 1100]` instead of moving a lemma down,
      and `@[priority 900]` instead of moving a lemma up.

     2c. Conditional simp lemmas are tried last. If they are shadowed
         just remove the `simp` attribute.

     2d. If two lemmas are duplicates, the linter will complain about the first one.
         Try to fix the second one instead!
         (You can find it among the other simp lemmas the linter prints out!)

  3. '`try_for` tactic failed, timeout':
     This typically means that there is a loop of simp lemmas.
     Try to apply `squeeze_simp` to the right-hand side (removing this lemma from the simp set) to see
     what lemmas might be causing the loop.

     Another trick is to `set_option trace.simplify.rewrite true` and
     then apply `try_for 10000 { simp }` to the right-hand side.  You will
     see a periodic sequence of lemma applications in the trace message.
-/

private def Expr.eqOrIff? : Expr → Option (Expr × Expr)
  | .app (.app (.app (.const ``Eq _) _) lhs) rhs
  | .app (.app (.const ``Iff _) lhs) rhs
    => (lhs, rhs)
  | _ => none

/-- A linter for commutativity lemmas that are marked simp. -/
@[env_linter] def simpComm : Linter where
  noErrorsFound := "No commutativity lemma is marked simp."
  errorsFound := "COMMUTATIVITY LEMMA IS SIMP.
Some commutativity lemmas are simp lemmas:"
  test := fun declName => withSimpGlobalConfig do withReducible do
    unless ← isSimpTheorem declName do return none
    let ty := (← getConstInfo declName).type
    forallTelescopeReducing ty fun _ ty' => do
    let some (lhs, rhs) := ty'.eqOrIff? | return none
    unless lhs.getAppFn.constName? == rhs.getAppFn.constName? do return none
    let (_, _, ty') ← forallMetaTelescopeReducing ty
    let some (lhs', rhs') := ty'.eqOrIff? | return none
    unless ← isDefEq rhs lhs' do return none
    unless ← withNewMCtxDepth (isDefEq rhs lhs') do return none
    -- make sure that the discrimination tree will actually find this match (see #69)
    if (← (← DiscrTree.empty.insert rhs ()).getMatch lhs').isEmpty then
      return none
    -- ensure that the second application makes progress:
    if ← isDefEq lhs' rhs' then return none
    pure m!"should not be marked simp"

end Batteries.Linter

/-! Deprecated aliases for the former `Batteries.Tactic.Lint` namespace. -/

namespace Batteries.Tactic.Lint

/-- Deprecated alias of `Batteries.Linter.SimpTheoremInfo`. -/
@[deprecated Batteries.Linter.SimpTheoremInfo (since := "2026-10-10")]
abbrev SimpTheoremInfo := Batteries.Linter.SimpTheoremInfo

@[deprecated (since := "2026-10-10")]
alias SimpTheoremInfo.mk := Batteries.Linter.SimpTheoremInfo.mk
@[deprecated (since := "2026-10-10")]
alias SimpTheoremInfo.hyps := Batteries.Linter.SimpTheoremInfo.hyps
@[deprecated (since := "2026-10-10")]
alias SimpTheoremInfo.lhs := Batteries.Linter.SimpTheoremInfo.lhs
@[deprecated (since := "2026-10-10")]
alias SimpTheoremInfo.rhs := Batteries.Linter.SimpTheoremInfo.rhs
@[deprecated (since := "2026-10-10")]
alias isCondition := Batteries.Linter.isCondition
@[deprecated (since := "2026-10-10")]
alias withSimpTheoremInfos := Batteries.Linter.withSimpTheoremInfos
@[deprecated (since := "2026-10-10")]
alias checkAllSimpTheoremInfos := Batteries.Linter.checkAllSimpTheoremInfos
@[deprecated (since := "2026-10-10")]
alias isSimpTheorem := Batteries.Linter.isSimpTheorem
@[deprecated (since := "2026-10-10")]
alias isSimpEq := Batteries.Linter.isSimpEq
@[deprecated (since := "2026-10-10")]
alias decorateError := Batteries.Linter.decorateError
@[deprecated (since := "2026-10-10")]
alias formatLemmas := Batteries.Linter.formatLemmas
@[deprecated (since := "2026-10-10")]
alias linter.simpNF.respectTransparency := Batteries.Linter.linter.simpNF.respectTransparency
@[deprecated (since := "2026-10-10")]
alias simpNF := Batteries.Linter.simpNF
@[deprecated (since := "2026-10-10")]
alias simpComm := Batteries.Linter.simpComm

end Batteries.Tactic.Lint
