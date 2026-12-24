/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the link package bounded-fragment/link/ 0.8.0. New: a test that the texts of
`BoundedFragment/Axioms/LeansOwn.lean` are what Lean declares.
-/
import Lean
import BoundedFragment.Axioms.LeansOwn

/-!
# The written-out `propext`, `Iff` and `Eq` are those of the Lean that builds this file

The constants are read from the environment of the running Lean, turned into the fragment's terms, and compared with what con-leche generates
from `iffSpec` and `eqSpec`, and with `propextTy`: types, level parameters, and the recursors' rules. A difference is an error, so this file
then does not compile. (A test: it says nothing of other versions of Lean. An export's own constants are compared by the check itself.)
-/

open Lean Meta Elab Command

namespace BoundedFragmentLinkTests.LeansOwnTests

def level : Lean.Level → Except String Fragment.Level
  | .zero => pure .zero
  | .succ l => return .succ (← level l)
  | .max a b => return .max (← level a) (← level b)
  | .imax a b => return .imax (← level a) (← level b)
  | .param n => pure (.param (toString n))
  | .mvar _ => throw "a level metavariable"

def expr : Lean.Expr → Except String Fragment.Expr
  | .bvar i => pure (.bvar i)
  | .sort l => return .sort (← level l)
  | .const n ls => return .const (toString n) (← ls.mapM level)
  | .app f a => return .app (← expr f) (← expr a)
  | .lam _ A b _ => return .lam (← expr A) (← expr b)
  | .forallE _ A b _ => return .pi (← expr A) (← expr b)
  | .mdata _ e => expr e
  | _ => throw "a term with no counterpart"

/-- The differences between a constant of Lean's and a stored one: level parameters, type, rules. -/
def differences (env : Environment) (n : Lean.Name) (ci : Fragment.ConstInfo) : Except String (List String) := do
  let some c := env.find? n | throw s!"Lean has no {n}"
  let ty ← expr c.type
  let mut out := []
  if c.levelParams.map toString ≠ ci.lparams then out := s!"{n}: level parameters {c.levelParams}" :: out
  if ty ≠ ci.type then out := s!"{n}: the type" :: out
  match c, ci.kind with
  | .recInfo r, .recursor nP nM nm nI rules =>
    if (r.numParams, r.numMotives, r.numMinors, r.numIndices) ≠ (nP, nM, nm, nI) then out := s!"{n}: the telescope" :: out
    let rs ← r.rules.mapM fun x => return (toString x.ctor, x.nfields, ← expr x.rhs)
    if rs ≠ rules.map fun x => (x.ctor, x.nfields, x.rhs) then out := s!"{n}: the rules" :: out
    if rules.any (·.k) ≠ r.k then out := s!"{n}: K" :: out
  | .ctorInfo r, .ctor i nP nf => if (toString r.induct, r.numParams, r.numFields) ≠ (i, nP, nf) then out := s!"{n}: the constructor" :: out
  | .inductInfo r, .induct nP nI cs _ =>
    if (r.numParams, r.numIndices, r.ctors.map toString) ≠ (nP, nI, cs) then out := s!"{n}: the type former" :: out
  | .axiomInfo _, .assumed => pure ()
  | _, _ => out := s!"{n}: another kind of constant" :: out
  pure out

/-- What is stored for `propext` and the blocks it speaks of, with the names of level parameters Lean gives. -/
def written : List (Lean.Name × Fragment.ConstInfo) :=
  let I := BoundedFragment.iffSpec "u"
  let Q := BoundedFragment.eqSpec "u_1" "u"
  [(``Iff, I.indInfo), (``Iff.rec, I.recInfo), (``Eq, Q.indInfo), (``Eq.rec, Q.recInfo), (``propext, ⟨[], BoundedFragment.propextTy, .assumed⟩)] ++
    I.ctors.map (fun c => (``Iff.intro, I.ctorInfo c)) ++ Q.ctors.map (fun c => (``Eq.refl, Q.ctorInfo c))

def check (xs : List (Lean.Name × Fragment.ConstInfo)) : CommandElabM Nat := do
  let env ← getEnv
  let mut n := 0
  for (c, ci) in xs do
    match differences env c ci with
    | .ok [] => n := n + 1
    | .ok ds => logInfo m!"differs: {ds}"
    | .error e => throwError e
  pure n

run_cmd do
  let n ← check written
  unless n = 7 ∧ written.length = 7 do throwError "only {n} of {written.length} constants are Lean's"
  -- the comparison can fail: three wrong texts, three differences
  let I := BoundedFragment.iffSpec "u"
  let wrong : List (Lean.Name × Fragment.ConstInfo) := [(``Iff.rec, { I.recInfo with type := I.indType }), (``Eq, I.indInfo),
    (``propext, ⟨[], .pi (.sort .zero) (.bvar 0), .assumed⟩)]
  let m ← check wrong
  unless m = 0 do throwError "the comparison passed a wrong text"
  logInfo "propext, Iff and Eq are written out as this Lean declares them (7 constants)"

end BoundedFragmentLinkTests.LeansOwnTests
