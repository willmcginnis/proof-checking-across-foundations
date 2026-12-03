import Star9CertTests.Lib

/-!
# Star9CertTests.Mocks (star9-certificates)

Deliberately WRONG checkers for the ✱9 must-fail fixtures (the method of the core's
`DerivCertTests/Mocks.lean`, adopted after a review found fixtures rejected for a second
reason besides their defect were found). A must-fail fixture whose defect is the only thing wrong
with it is accepted by the checker with just that defect's check relaxed, while `check9` rejects
it: each fixture in `MustFail/` states which mock accepts it, by kernel evaluation, in a theorem
before the declaration that must fail, and so does its twin.

`checkP P libP lib` is `check9` (Cert.lean) written over the parts `P`, one part per named check of
Cert.lean: `bodyOk`, `eigenOk`, `genLineOk`, `mpLineOk`, `substOk`, `propHypsOk`, `lastGoalOk`,
`lastCtxOk`, the `[]` row of `lastCheck9` (`emptyOk`), and the two lookups (`prop k` in `libP`,
`lem k` in the earlier entries). `strict` is `check9`'s own parts; each other `Parts` value
replaces exactly one of them:

- `bodyAny`: `lcAt 1` of a body (`ex1`, `ex2`, `gen`) not tested;
- `eigenAny`: the eigenvariable condition of `gen` not tested;
- `genLineAny`: `gen`'s cited line not compared with the body at `z`;
- `mpAny`: `mp`'s major premise not compared with the minor premise implying `q`;
- `substAny`: a `lem` substitution's well-formedness not tested;
- `propFirst`: `prop k` past the end of `libP` gives `libP`'s first entry;
- `propHypsAny`: a `prop` entry's premises not tested;
- `lemFirst`: `lem k` past the earlier entries gives the first entry;
- `lemAnywhere`: `lem k` is looked up in the whole library (a later entry, or the entry itself);
- `lastAnyGoal`: the last line not compared with the goal;
- `lastCtxAny`: the last line's context not compared with the entry's `vars`;
- `lastEmptyOk`: an entry with no lines is accepted.

`checkAssign9 ws libP lib` relaxes the order of lines instead: given an assignment `ws` (one list of
lines per entry, a line being a formula and its context), it accepts when every line equals what
its step computes (by `stepLine9`, unchanged) from the WHOLE assignment, so a reference to a later
line or to the line itself is resolved from it, and the last line passes `lastCheck9`;
`honestWit9` is the assignment `check9` computes.

The controls at the end show each mock accepts the honest test library `lib9T` (so an acceptance is
not vacuous) and still rejects a library with a defect outside its relaxation (so it relaxes only
its own check). Nothing here is trusted or used by the core; `check9` and `check9_sound` are
untouched.
-/

namespace Star9CertTests.Mocks
open Star9Cert Star9CertTests
open DerivCert (lookup optBind boolOf lastD)

/-- the parts of `check9` a mock may replace -/
structure Parts where
  bodyOk     : Fm → Bool
  eigenOk    : Fm → Nat → Bool
  genLineOk  : Fm → Fm → Nat → Bool          -- the cited line, the body, z
  mpLineOk   : Fm → Fm → Fm → Bool           -- minor, major, q
  substOk    : SubstD → Bool
  propAt     : List DerivCert.Entry → Nat → Option DerivCert.Entry
  propHypsOk : DerivCert.Entry → Bool
  lemAt      : List Entry9 → List Entry9 → Nat → Option Entry9   -- the earlier entries, the whole library, k
  lastGoalOk : Fm → Fm → Bool                -- the goal, the last line
  lastCtxOk  : List Nat → List Nat → Bool    -- vars, the last line's context
  emptyOk    : Bool                          -- the verdict on an entry with no lines

/-- `stepLine9` over the parts -/
def stepLineP (P : Parts) (libP : List DerivCert.Entry) (all prev : List Entry9)
    (lines : List (Fm × List Nat)) : Step9 → Option (Fm × List Nat)
  | .taut p => some (.el (Mx.imp (.or p p) p), [])
  | .add p q => some (.el (Mx.imp q (.or p q)), [])
  | .perm p q => some (.el (Mx.imp (.or p q) (.or q p)), [])
  | .assoc p q r => some (.el (Mx.imp (.or p (.or q r)) (.or q (.or p r))), [])
  | .sum p q r => some (.el (Mx.imp (Mx.imp q r) (Mx.imp (.or p q) (.or p r))), [])
  | .ex1 φ x => cond (P.bodyOk φ) (some ((φ.inst x).imp (.ex φ), [x])) none
  | .ex2 φ x y => cond (P.bodyOk φ) (some (((φ.inst x).or (φ.inst y)).imp (.ex φ), [x, y])) none
  | .mp i j q => optBind (lookup lines i) (fun a => optBind (lookup lines j) (fun b =>
      cond (P.mpLineOk a.1 b.1 q) (some (q, a.2 ++ b.2)) none))
  | .gen i φ z => optBind (lookup lines i) (fun a =>
      cond (P.bodyOk φ && P.eigenOk φ z && P.genLineOk a.1 φ z) (some (.all φ, removeNat z a.2)) none)
  | .lem k σ => optBind (P.lemAt prev all k) (fun e =>
      cond (P.substOk σ) (some (e.goal.subst σ.toSubst, e.vars.map σ.toSubst.vars)) none)
  | .prop k σ => optBind (P.propAt libP k) (fun e =>
      cond (P.propHypsOk e) (some (.el (propInst σ e.goal), [])) none)

/-- `runLines9` over the parts -/
def runLinesP (P : Parts) (libP : List DerivCert.Entry) (all prev : List Entry9) :
    List (Fm × List Nat) → List Step9 → Option (List (Fm × List Nat))
  | lines, [] => some lines
  | lines, s :: rest => optBind (stepLineP P libP all prev lines s) (fun f => runLinesP P libP all prev (lines ++ [f]) rest)

/-- `lastCheck9` over the parts -/
def lastCheckP (P : Parts) (goal : Fm) (vars : List Nat) : List (Fm × List Nat) → Bool
  | [] => P.emptyOk
  | a :: l => P.lastGoalOk goal (lastD a l).1 && P.lastCtxOk vars (lastD a l).2

/-- `checkFrom9` over the parts -/
def checkFromP (P : Parts) (libP : List DerivCert.Entry) (all prev : List Entry9) : List Entry9 → Bool
  | [] => true
  | e :: rest => boolOf (runLinesP P libP all prev [] e.steps) (lastCheckP P e.goal e.vars)
      && checkFromP P libP all (prev ++ [e]) rest

/-- `check9` over the parts -/
def checkP (P : Parts) (libP : List DerivCert.Entry) (lib : List Entry9) : Bool := checkFromP P libP lib [] lib

/-- `check9`'s own parts -/
def strict : Parts :=
  { bodyOk := bodyOk, eigenOk := eigenOk, genLineOk := genLineOk, mpLineOk := mpLineOk,
    substOk := substOk, propAt := lookup, propHypsOk := propHypsOk,
    lemAt := fun prev _ k => lookup prev k, lastGoalOk := lastGoalOk, lastCtxOk := lastCtxOk,
    emptyOk := false }

/-- the first `some` of two -/
def firstSome {β : Type} : Option β → Option β → Option β
  | some b, _ => some b
  | none, o => o

def bodyAny : Parts := { strict with bodyOk := fun _ => true }
def eigenAny : Parts := { strict with eigenOk := fun _ _ => true }
def genLineAny : Parts := { strict with genLineOk := fun _ _ _ => true }
def mpAny : Parts := { strict with mpLineOk := fun _ _ _ => true }
def substAny : Parts := { strict with substOk := fun _ => true }
def propFirst : Parts := { strict with propAt := fun l k => firstSome (lookup l k) (lookup l 0) }
def propHypsAny : Parts := { strict with propHypsOk := fun _ => true }
def lemFirst : Parts := { strict with lemAt := fun prev _ k => firstSome (lookup prev k) (lookup prev 0) }
def lemAnywhere : Parts := { strict with lemAt := fun _ all k => lookup all k }
def lastAnyGoal : Parts := { strict with lastGoalOk := fun _ _ => true }
def lastCtxAny : Parts := { strict with lastCtxOk := fun _ _ => true }
def lastEmptyOk : Parts := { strict with emptyOk := true }

/-! ## The order of lines relaxed, given an assignment -/

/-- two lists of names equal, element for element -/
def natListBeq : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: l, b :: m => Nat.beq a b && natListBeq l m

/-- two lines (formula and context) equal -/
def lineBeq (a b : Fm × List Nat) : Bool := Fm.beq a.1 b.1 && natListBeq a.2 b.2

/-- every line equals what its step computes from the whole assignment `w` -/
def linesHold9 (libP : List DerivCert.Entry) (prev : List Entry9) (w : List (Fm × List Nat)) :
    List Step9 → List (Fm × List Nat) → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | s :: ss, f :: fs => boolOf (stepLine9 libP prev w s) (fun g => lineBeq g f) && linesHold9 libP prev w ss fs

def checkAssignFrom9 (libP : List DerivCert.Entry) (prev : List Entry9) :
    List (List (Fm × List Nat)) → List Entry9 → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | w :: ws, e :: rest => (linesHold9 libP prev w e.steps w && lastCheck9 e.goal e.vars w)
      && checkAssignFrom9 libP (prev ++ [e]) ws rest

/-- the library check with every entry's lines given by the assignment `ws` -/
def checkAssign9 (ws : List (List (Fm × List Nat))) (libP : List DerivCert.Entry) (lib : List Entry9) : Bool :=
  checkAssignFrom9 libP [] ws lib

def optGetD {β : Type} : Option β → β → β
  | some b, _ => b
  | none, d => d

/-- the lines `check9` computes for each entry (the empty list for an entry it rejects) -/
def honestWitFrom9 (libP : List DerivCert.Entry) (prev : List Entry9) : List Entry9 → List (List (Fm × List Nat))
  | [] => []
  | e :: rest => optGetD (runLines9 libP prev [] e.steps) [] :: honestWitFrom9 libP (prev ++ [e]) rest

def honestWit9 (libP : List DerivCert.Entry) (lib : List Entry9) : List (List (Fm × List Nat)) :=
  honestWitFrom9 libP [] lib

/-! ## Controls -/

/-- a library with a wrong goal (entry 1's certificate, the goal `(x) . φx`) -/
def ctlWrongGoal : List Entry9 := [{ e1 with goal := .all (.el (.ap 0 (.bv 0))) }]
/-- a library whose `mp` line does not compute (the minor premise at 1, the major at 0); its last
line, were it computed, would be the goal -/
def ctlBadMp : List Entry9 :=
  [{ e2 with steps := [.prop 1 [.ap 0 (.fv 1)], .ex1 selfImp 0, .mp 0 1 (.ex selfImp)] }]

theorem strict_positive : checkP strict DerivCert.lib lib9T = true := by decide +kernel
theorem strict_negative : checkP strict DerivCert.lib ctlWrongGoal = false := by decide +kernel
theorem bodyAny_positive : checkP bodyAny DerivCert.lib lib9T = true := by decide +kernel
theorem bodyAny_negative : checkP bodyAny DerivCert.lib ctlWrongGoal = false := by decide +kernel
theorem eigenAny_positive : checkP eigenAny DerivCert.lib lib9T = true := by decide +kernel
theorem eigenAny_negative : checkP eigenAny DerivCert.lib ctlWrongGoal = false := by decide +kernel
theorem genLineAny_positive : checkP genLineAny DerivCert.lib lib9T = true := by decide +kernel
theorem genLineAny_negative : checkP genLineAny DerivCert.lib ctlWrongGoal = false := by decide +kernel
theorem mpAny_positive : checkP mpAny DerivCert.lib lib9T = true := by decide +kernel
theorem mpAny_negative : checkP mpAny DerivCert.lib ctlWrongGoal = false := by decide +kernel
theorem substAny_positive : checkP substAny DerivCert.lib lib9T = true := by decide +kernel
theorem substAny_negative : checkP substAny DerivCert.lib ctlWrongGoal = false := by decide +kernel
theorem propFirst_positive : checkP propFirst DerivCert.lib lib9T = true := by decide +kernel
theorem propFirst_negative : checkP propFirst DerivCert.lib ctlWrongGoal = false := by decide +kernel
theorem propHypsAny_positive : checkP propHypsAny DerivCert.lib lib9T = true := by decide +kernel
theorem propHypsAny_negative : checkP propHypsAny DerivCert.lib ctlWrongGoal = false := by decide +kernel
theorem lemFirst_positive : checkP lemFirst DerivCert.lib lib9T = true := by decide +kernel
theorem lemFirst_negative : checkP lemFirst DerivCert.lib ctlWrongGoal = false := by decide +kernel
theorem lemAnywhere_positive : checkP lemAnywhere DerivCert.lib lib9T = true := by decide +kernel
theorem lemAnywhere_negative : checkP lemAnywhere DerivCert.lib ctlWrongGoal = false := by decide +kernel
theorem lastAnyGoal_positive : checkP lastAnyGoal DerivCert.lib lib9T = true := by decide +kernel
theorem lastAnyGoal_negative : checkP lastAnyGoal DerivCert.lib ctlBadMp = false := by decide +kernel
theorem lastCtxAny_positive : checkP lastCtxAny DerivCert.lib lib9T = true := by decide +kernel
theorem lastCtxAny_negative : checkP lastCtxAny DerivCert.lib ctlWrongGoal = false := by decide +kernel
theorem lastEmptyOk_positive : checkP lastEmptyOk DerivCert.lib lib9T = true := by decide +kernel
theorem lastEmptyOk_negative : checkP lastEmptyOk DerivCert.lib ctlWrongGoal = false := by decide +kernel
theorem assign_positive : checkAssign9 (honestWit9 DerivCert.lib lib9T) DerivCert.lib lib9T = true := by
  decide +kernel
/-- an assignment whose one line is not what its step computes (entry 0's `ex1` line given with
the context `[]` in place of `[0]`) -/
theorem assign_negative : checkAssign9 [[(e0.goal, [])]] DerivCert.lib [e0] = false := by decide +kernel

/-! ## `checkP strict` is `check9`

Proved for every `libP` and `lib` by structural induction, one step of each definition at a time,
with no axiom: stated pointwise, since equality of the two functions themselves would need funext
(and so `Quot.sound`). The `bind` congruences below stand in for funext under `optBind`/`boolOf`. -/

theorem optBind_congr {β γ : Type} : ∀ (o : Option β) (f g : β → Option γ), (∀ b, f b = g b) →
    optBind o f = optBind o g
  | none, _, _, _ => rfl
  | some b, _, _, h => h b

theorem boolOf_congr {β : Type} : ∀ (o : Option β) (f g : β → Bool), (∀ b, f b = g b) →
    boolOf o f = boolOf o g
  | none, _, _, _ => rfl
  | some b, _, _, h => h b

theorem stepLineP_strict (libP : List DerivCert.Entry) (all prev : List Entry9)
    (lines : List (Fm × List Nat)) :
    ∀ s : Step9, stepLineP strict libP all prev lines s = stepLine9 libP prev lines s
  | .taut _ => rfl
  | .add _ _ => rfl
  | .perm _ _ => rfl
  | .assoc _ _ _ => rfl
  | .sum _ _ _ => rfl
  | .ex1 _ _ => rfl
  | .ex2 _ _ _ => rfl
  | .mp _ _ _ => rfl
  | .gen _ _ _ => rfl
  | .lem _ _ => rfl
  | .prop _ _ => rfl

theorem runLinesP_strict (libP : List DerivCert.Entry) (all prev : List Entry9) :
    ∀ (lines : List (Fm × List Nat)) (ss : List Step9),
      runLinesP strict libP all prev lines ss = runLines9 libP prev lines ss
  | _, [] => rfl
  | lines, s :: rest =>
    (congrArg (fun o => optBind o (fun f => runLinesP strict libP all prev (lines ++ [f]) rest))
        (stepLineP_strict libP all prev lines s)).trans
      (optBind_congr (stepLine9 libP prev lines s)
        (fun f => runLinesP strict libP all prev (lines ++ [f]) rest) (fun f => runLines9 libP prev (lines ++ [f]) rest)
        (fun f => runLinesP_strict libP all prev (lines ++ [f]) rest))

theorem lastCheckP_strict (goal : Fm) (vars : List Nat) :
    ∀ l : List (Fm × List Nat), lastCheckP strict goal vars l = lastCheck9 goal vars l
  | [] => rfl
  | _ :: _ => rfl

theorem checkFromP_strict (libP : List DerivCert.Entry) (all : List Entry9) :
    ∀ (prev lib : List Entry9), checkFromP strict libP all prev lib = checkFrom9 libP prev lib
  | _, [] => rfl
  | prev, e :: rest =>
    have h1 : boolOf (runLinesP strict libP all prev [] e.steps) (lastCheckP strict e.goal e.vars)
        = checkEntry9 libP prev e :=
      (congrArg (fun o => boolOf o (lastCheckP strict e.goal e.vars))
          (runLinesP_strict libP all prev [] e.steps)).trans
        (boolOf_congr (runLines9 libP prev [] e.steps) (lastCheckP strict e.goal e.vars) (lastCheck9 e.goal e.vars)
          (lastCheckP_strict e.goal e.vars))
    have h2 := checkFromP_strict libP all (prev ++ [e]) rest
    show (boolOf (runLinesP strict libP all prev [] e.steps) (lastCheckP strict e.goal e.vars)
          && checkFromP strict libP all (prev ++ [e]) rest)
        = (checkEntry9 libP prev e && checkFrom9 libP (prev ++ [e]) rest) from
      (congrArg (fun x => x && checkFromP strict libP all (prev ++ [e]) rest) h1).trans
        (congrArg (fun y => checkEntry9 libP prev e && y) h2)

/-- the strict mock is the checker: `checkP strict libP lib = check9 libP lib` for every `libP`, `lib` -/
theorem checkP_strict (libP : List DerivCert.Entry) (lib : List Entry9) :
    checkP strict libP lib = check9 libP lib :=
  checkFromP_strict libP lib [] lib

end Star9CertTests.Mocks
