/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core (2026-11-30). Copied from the small checker
0.3.2's `checker/Checker/Check.lean` at 65a990d (`piCount`, `fieldType`,
`projGuard`, `atParams`, `structInfo`, `judgeProj`, 252-345) and
`checker/Checker/Core.lean` (`usesVar`, 228-245; `decided`, 253-255),
written over the proved core's own functions (`infer`, `whnf`, `sortOf`,
`inst`, `instL`, `stuck?`), of whose results it takes only the term
(`.1`), and the proved core's capped level comparisons (`leC`, `eqC`,
`eqD`: 0.3.2's `le`, `eq`, `eqD`).

Plain code, read by no theorem: it judges a projection the reader's
rewrite stopped at (`Checker.Translate.ProjFault`), and only ever
rejects or declines (its last step is a decline); it accepts nothing,
adds nothing to the environment and no line to the report.
-/
import ProvedCore.Check

namespace ProvedCore

open Fragment

namespace Proj

/-- `Expr.usesVar i e` (`Scope.lean`), with a tick per node and the depth
bound (0.3.2's `usesVarGo`). -/
def usesVarGo : Nat → Nat → Expr → CM Bool
  | 0, _, _ => outOfDepth
  | d + 1, i, e => do
    tick
    match e with
    | .bvar j => pure (j == i)
    | .sort _ => pure false
    | .const .. => pure false
    | .app f a => if ← usesVarGo d i f then pure true else usesVarGo d i a
    | .lam A b => if ← usesVarGo d i A then pure true else usesVarGo d (i + 1) b
    | .pi A B => if ← usesVarGo d i A then pure true else usesVarGo d (i + 1) B
    | .letE T v b =>
      if ← usesVarGo d i T then pure true
      else if ← usesVarGo d i v then pure true
      else usesVarGo d (i + 1) b

def usesVar (i : Nat) (e : Expr) : CM Bool := usesVarGo termDepth i e

/-- A level comparison whose `false` would reject: `none` (above the
level procedure's cap) is a decline (0.3.2's `decided`). -/
def decided : Option Bool → CM Bool
  | some b => pure b
  | none => decline levelCapWhy

/-- Count the leading syntactic Π binders of a term. -/
def piCount : Expr → Nat
  | .pi _ B => piCount B + 1
  | _ => 0

/-- The type of field `idx` of a constructor whose type is `cty`, at the
parameters `params`: `none` when the type is not a syntactic Π
telescope that long, or anything after one of the fields before `idx`
(another field or the result) depends on it. -/
def fieldType (cty : Expr) (params : List Expr) (idx : Nat) : CM (Option Expr) := do
  let mut t := cty
  for a in params do
    match t with
    | .pi _ B => t := (← inst B a).1
    | _ => return none
  for _ in [0:idx] do
    match t with
    | .pi _ B =>
      if ← usesVar 0 B then return none
      t := (← inst B (.sort .zero)).1
    | _ => return none
  match t with
  | .pi A _ => return some A
  | _ => return none

/-- **Lean's projection guard** (`infer_proj`), out of a proof: walking
the constructor's field telescope (at the structure's parameters) up to
the projected field, no field that a later field's type depends on may
be data. A data field so used rejects; a field whose sort depends on a
universe parameter, or a telescope that is not syntactic, declines. -/
def projGuard (env : PEnv) : Nat → List Expr → Nat → Expr → CM Unit
  | 0, _, _, _ => outOfDepth
  | _ + 1, _, 0, _ => pure ()
  | d + 1, Γ, i + 1, .pi A B => do
    if ← usesVar 0 B then
      let v := (← sortOf env fuel Γ A).1
      if ProvedCore.Level.leC (.succ .zero) v then
        reject "a data field that a later field depends on, before the projected field, projected out of a proof (Lean's infer_proj)"
      unless ProvedCore.Level.eqC v .zero do
        decline "projection guard: whether an earlier field is data depends on a universe parameter"
    projGuard env d (A :: Γ) i B
  | _ + 1, _, _ + 1, _ => decline "projection guard: the constructor's type is not a syntactic Π telescope"

/-- The constructor's type at the structure's parameters. -/
def atParams : Expr → List Expr → CM (Option Expr)
  | t, [] => pure (some t)
  | .pi _ B, a :: as => do atParams (← inst B a).1 as
  | _, _ :: _ => pure none

/-- A type former's parameter count and constructors: an accepted
block's from its specification (`ConstKind.induct`), a declined one's
from its record. -/
def structInfo : ConstInfo → Role → Option (Nat × List Name)
  | ⟨_, _, .induct np _ ctors _⟩, _ => some (np, ctors)
  | _, .assumedType _ np _ ctors => some (np, ctors)
  | _, _ => none

/-- **Lean's projection rule**, for a projection the rewrite could not
build: the structure's inferred type reduces to a structure-like
inductive type named as the projection names it, the field is in range,
and a field projected out of a proof is a proposition. It only ever
rejects or declines; it accepts nothing. -/
def judgeProj (env : PEnv) (pf : Checker.Translate.ProjFault) : CM Unit := do
  if pf.ctx.any (·.value.isSome) then decline "a projection under a let-bound variable"
  let Γ := pf.ctx.map (·.type)
  let st := (← whnf env fuel Γ (← infer env fuel Γ pf.struct).1).1
  let notInductive : CM Unit := match stuck? env st with
    | some w => decline w
    | none => reject "the structure's type is not an inductive type"
  match spine st with
  | (.const I ls, args) =>
    match env.role? I with
    | some ⟨ci, role, _⟩ =>
      match structInfo ci role with
      | some (np, ctors) =>
        unless I == pf.typeName do
          reject s!"the projection names {pf.typeName}; the structure's type is {I}"
        let [cn] := ctors | reject s!"{I} does not have exactly one constructor"
        unless piCount ci.type == np && args.length == np do
          decline s!"a projection out of {I}, which has indices or is not fully applied"
        let some ⟨cci, _, _⟩ := env.role? cn | decline s!"{cn} is not stored"
        if pf.idx + np ≥ piCount cci.type then reject s!"projection {pf.idx} out of range for {I}"
        let us := (← sortOf env fuel Γ st).1
        -- the guard runs before `fieldType`, which gives up on exactly the
        -- depended-on fields among which the guard finds its rejects;
        -- three-valued: past the level procedure's cap it declines
        if ← decided (ProvedCore.Level.eqD us .zero) then
          let some fields ← atParams (← instL cci.lparams ls cci.type).1 args |
            decline s!"a projection the rewrite could not build: {pf.reason}"
          projGuard env termDepth Γ pf.idx fields
        let some fi ← fieldType (← instL cci.lparams ls cci.type).1 args pf.idx |
          decline s!"a projection the rewrite could not build: {pf.reason}"
        let uf := (← sortOf env fuel Γ fi).1
        if ProvedCore.Level.eqC us .zero && ProvedCore.Level.leC (.succ .zero) uf then
          reject s!"a field of {I} that is not a proposition, projected out of a proof"
        decline s!"a projection the rewrite could not build: {pf.reason}"
      | none => notInductive
    | none => notInductive
  | _ => notInductive

end Proj

end ProvedCore
