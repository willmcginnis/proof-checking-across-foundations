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

variable {E : Env}

namespace Proj

/-- `Expr.usesVar i e` (`Scope.lean`), with a tick per node and the depth
bound (0.3.2's `usesVarGo`). -/
def usesVarGo : Nat → Nat → Tm → CM E Bool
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

def usesVar (i : Nat) (e : Tm) : CM E Bool := usesVarGo termDepth i e

/-- A level comparison whose `false` would reject: `none` (above the
level procedure's cap) is a decline (0.3.2's `decided`). -/
def decided : Option Bool → CM E Bool
  | some b => pure b
  | none => decline levelCapWhy

/-- Count the leading syntactic Π binders of a term. -/
def piCount (t : Tm) : Nat := go t 0
where
  /-- With the ones counted so far (0.9.1: no stack for a deep type). -/
  go : Tm → Nat → Nat
    | .pi _ B, n => go B (n + 1)
    | _, n => n

/-- The type of field `idx` of a constructor whose type is `cty`, at the
parameters `params`: `none` when the type is not a syntactic Π
telescope that long, or anything after one of the fields before `idx`
(another field or the result) depends on it. -/
def fieldType (cty : Tm) (params : List Tm) (idx : Nat) : CM E (Option Tm) := do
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
def projGuard (env : PEnv) : Nat → Ctx → Nat → Tm → CM env.env Unit
  | 0, _, _, _ => outOfDepth
  | _ + 1, _, 0, _ => pure ()
  | d + 1, Γ, i + 1, .pi A B => do
    if ← usesVar 0 B then
      let v := (← sortOf env fuel Γ A).1
      chargeLevels v.l (.succ .zero)
      if ProvedCore.Level.leC (.succ .zero) v.l then
        reject "a data field that a later field depends on, before the projected field, projected out of a proof (Lean's infer_proj)"
      unless ProvedCore.Level.eqC v.l .zero do
        decline "projection guard: whether an earlier field is data depends on a universe parameter"
    projGuard env d (.cons A Γ) i B
  | _ + 1, _, _ + 1, _ => decline "projection guard: the constructor's type is not a syntactic Π telescope"

/-- The constructor's type at the structure's parameters. -/
def atParams : Tm → List Tm → CM E (Option Tm)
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
def judgeProj (env : PEnv) (pf : Checker.Translate.ProjFault) : CM env.env Unit := do
  if pf.ctx.any (·.value.isSome) then decline "a projection under a let-bound variable"
  let Γ := (toCtx env.pool (pf.ctx.map (·.type))).1
  let st := (← whnf env fuel Γ (← infer env fuel Γ (toTm env.pool pf.struct).1).1).1
  let notInductive : CM env.env Unit := match stuck? env st with
    | some w => decline w
    | none => reject "the structure's type is not an inductive type"
  match Tm.spine st with
  | (.const I ls, args) =>
    match env.role? I with
    | some en =>
      match structInfo en.info en.role with
      | some (np, ctors) =>
        unless I == pf.typeName do
          reject s!"the projection names {pf.typeName}; the structure's type is {I}"
        let [cn] := ctors | reject s!"{I} does not have exactly one constructor"
        unless piCount en.ty == np && args.length == np do
          decline s!"a projection out of {I}, which has indices or is not fully applied"
        let some cen := env.role? cn | decline s!"{cn} is not stored"
        if pf.idx + np ≥ piCount cen.ty then reject s!"projection {pf.idx} out of range for {I}"
        let us := (← sortOf env fuel Γ st).1
        -- the guard runs before `fieldType`, which gives up on exactly the
        -- depended-on fields among which the guard finds its rejects;
        -- three-valued: past the level procedure's cap it declines
        chargeLevels us.l .zero
        if ← decided (ProvedCore.Level.eqD us.l .zero) then
          let some fields ← atParams (← instL cen.info.lparams ls cen.ty).1 args |
            decline s!"a projection the rewrite could not build: {pf.reason}"
          projGuard env termDepth Γ pf.idx fields
        let some fi ← fieldType (← instL cen.info.lparams ls cen.ty).1 args pf.idx |
          decline s!"a projection the rewrite could not build: {pf.reason}"
        let uf := (← sortOf env fuel Γ fi).1
        chargeLevels uf.l (.succ .zero)
        if ProvedCore.Level.eqC us.l .zero && ProvedCore.Level.leC (.succ .zero) uf.l then
          reject s!"a field of {I} that is not a proposition, projected out of a proof"
        decline s!"a projection the rewrite could not build: {pf.reason}"
      | none => notInductive
    | none => notInductive
  | _ => notInductive

end Proj

end ProvedCore
