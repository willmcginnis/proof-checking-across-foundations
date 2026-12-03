import Star9Cert.PropLift
import DerivCert.Cert

/-!
# Star9Cert.Cert (star9-certificates)

The ✱9 certificate format (`Step9`, `Entry9`, frozen by the design record) and the boolean checker
`check9`.

A line of an entry is a formula and its context (the real variables it is asserted under), both
computed from the step: axiom instances and `prop` have context `[]`; `ex1 φ x` has `[x]`;
`ex2 φ x y` has `[x, y]`; `mp i j q` appends the two premises' contexts; `gen i φ z` removes every
copy of `z` from line `i`'s context; `lem k σ` maps the cited entry's `vars` by `σ`. A line
reference looks only at the lines computed so far, and `lem k` only at the ✱9 entries before this
one, so a reference to the line itself, a later line or a later entry finds nothing.

Every side condition is its own named `Bool` definition (`bodyOk`, `eigenOk`, `genLineOk`,
`mpLineOk`, `substOk`, `propHypsOk`, `lastGoalOk`, `lastCtxOk`, and the `[]` row of `lastCheck9`
for an entry with no lines), so that a mock checker can relax exactly one of them.

`check9` is not part of what a reader must trust: `check9_sound` (Sound.lean) is about every
library it accepts.
-/

namespace Star9Cert

open DerivCert (lookup optBind boolOf lastD)

inductive Step9 where
  | taut  (p : Mx)
  | add   (p q : Mx)
  | perm  (p q : Mx)
  | assoc (p q r : Mx)
  | sum   (p q r : Mx)
  | ex1   (φ : Fm) (x : Nat)
  | ex2   (φ : Fm) (x y : Nat)
  | mp    (i j : Nat) (q : Fm)           -- earlier lines: minor i, major j = (line i).imp q
  | gen   (i : Nat) (φ : Fm) (z : Nat)   -- earlier line i = φ.inst z
  | lem   (k : Nat) (σ : SubstD)         -- ✱9 entry k (< this entry's index) under σ
  | prop  (k : Nat) (σ : List Mx)        -- libP entry k, no premises, letter i ↦ σ.getD i (.lt i)

structure Entry9 where
  name  : String           -- for reading only; check9 ignores it
  vars  : List Nat         -- the statement's real variables (fv names), [] for most
  goal  : Fm
  steps : List Step9

/-! ## Side conditions, each its own `Bool` -/

/-- `ex1`, `ex2`, `gen`: the body has no dangling index other than 0 (`φ.lcAt 1`). -/
def bodyOk (φ : Fm) : Bool := φ.lcAt 1

/-- `gen`: the eigenvariable `z` occurs nowhere in the body. -/
def eigenOk (φ : Fm) (z : Nat) : Bool := !(φ.hasFv z)

/-- `gen`: the cited line is the body at `z`. -/
def genLineOk (l φ : Fm) (z : Nat) : Bool := Fm.beq l (φ.inst z)

/-- `mp`: the major premise is the minor premise implying `q`. -/
def mpLineOk (minor major q : Fm) : Bool := Fm.beq major (minor.imp q)

/-- Every matrix of the list has `lcAt k`. -/
def allLc (k : Nat) : List Mx → Bool
  | [] => true
  | m :: l => m.lcAt k && allLc k l

/-- `lem`: the substitution is well formed (every listed proposition image `lcAt 0`, every
listed function image `lcAt 1`; unlisted images are the identity's, which are). -/
def substOk (σ : SubstD) : Bool := allLc 0 σ.props && allLc 1 σ.funs

/-- `prop`: the cited propositional entry has no premises. -/
def propHypsOk (e : DerivCert.Entry) : Bool :=
  match e.hyps with
  | [] => true
  | _ :: _ => false

/-- The last line is the goal. -/
def lastGoalOk (goal l : Fm) : Bool := Fm.beq l goal

/-- Every name of the list is in `vars`. -/
def allMemB (vars : List Nat) : List Nat → Bool
  | [] => true
  | x :: l => memB x vars && allMemB vars l

/-- The last line's context is inside the entry's `vars`. -/
def lastCtxOk (vars ctx : List Nat) : Bool := allMemB vars ctx

/-- The list with every copy of `z` removed. -/
def removeNat (z : Nat) : List Nat → List Nat
  | [] => []
  | n :: l => cond (Nat.beq n z) (removeNat z l) (n :: removeNat z l)

/-! ## Lines -/

/-- The line (formula and context) a step proves, from the propositional library `libP`, the
earlier ✱9 entries `prev` and the earlier lines `lines` of this entry; `none` if the step is
wrong. -/
def stepLine9 (libP : List DerivCert.Entry) (prev : List Entry9) (lines : List (Fm × List Nat)) :
    Step9 → Option (Fm × List Nat)
  | .taut p => some (.el (Mx.imp (.or p p) p), [])
  | .add p q => some (.el (Mx.imp q (.or p q)), [])
  | .perm p q => some (.el (Mx.imp (.or p q) (.or q p)), [])
  | .assoc p q r => some (.el (Mx.imp (.or p (.or q r)) (.or q (.or p r))), [])
  | .sum p q r => some (.el (Mx.imp (Mx.imp q r) (Mx.imp (.or p q) (.or p r))), [])
  | .ex1 φ x => cond (bodyOk φ) (some ((φ.inst x).imp (.ex φ), [x])) none
  | .ex2 φ x y => cond (bodyOk φ) (some (((φ.inst x).or (φ.inst y)).imp (.ex φ), [x, y])) none
  | .mp i j q => optBind (lookup lines i) (fun a => optBind (lookup lines j) (fun b =>
      cond (mpLineOk a.1 b.1 q) (some (q, a.2 ++ b.2)) none))
  | .gen i φ z => optBind (lookup lines i) (fun a =>
      cond (bodyOk φ && eigenOk φ z && genLineOk a.1 φ z) (some (.all φ, removeNat z a.2)) none)
  | .lem k σ => optBind (lookup prev k) (fun e =>
      cond (substOk σ) (some (e.goal.subst σ.toSubst, e.vars.map σ.toSubst.vars)) none)
  | .prop k σ => optBind (lookup libP k) (fun e =>
      cond (propHypsOk e) (some (.el (propInst σ e.goal), [])) none)

/-- All lines of an entry, in order, appended to `lines`; `none` at the first wrong line. -/
def runLines9 (libP : List DerivCert.Entry) (prev : List Entry9) :
    List (Fm × List Nat) → List Step9 → Option (List (Fm × List Nat))
  | lines, [] => some lines
  | lines, s :: rest => optBind (stepLine9 libP prev lines s) (fun f => runLines9 libP prev (lines ++ [f]) rest)

/-- The last line is the goal and its context is inside `vars`; `false` for no lines (an entry
with no steps). -/
def lastCheck9 (goal : Fm) (vars : List Nat) : List (Fm × List Nat) → Bool
  | [] => false
  | a :: l => lastGoalOk goal (lastD a l).1 && lastCtxOk vars (lastD a l).2

/-- One entry, given exactly the earlier ✱9 entries: every line computes, there is at least one,
the last is the goal and its context is inside the entry's `vars`. -/
def checkEntry9 (libP : List DerivCert.Entry) (prev : List Entry9) (e : Entry9) : Bool :=
  boolOf (runLines9 libP prev [] e.steps) (lastCheck9 e.goal e.vars)

/-- Each entry checked with exactly the entries before it as `prev`. -/
def checkFrom9 (libP : List DerivCert.Entry) (prev : List Entry9) : List Entry9 → Bool
  | [] => true
  | e :: rest => checkEntry9 libP prev e && checkFrom9 libP (prev ++ [e]) rest

/-- The ✱9 library check, over the propositional library `libP`. -/
def check9 (libP : List DerivCert.Entry) (lib9 : List Entry9) : Bool := checkFrom9 libP [] lib9

end Star9Cert
