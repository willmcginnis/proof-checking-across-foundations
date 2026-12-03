import DerivCertTests.Lib

/-!
# DerivCertTests.Mocks (derivation-certificates)

Deliberately WRONG checkers, each `check` with one of its checks relaxed (a review found that
five must-fail fixtures were rejected for a second reason besides the
defect they were written for). A must-fail fixture whose defect is the only thing wrong with it is
accepted by the checker with just that defect's check relaxed, while `check` rejects it: each
fixture in `MustFail/` that has such a mock states which one accepts it, by kernel evaluation, in a theorem before the
declaration that must fail (as `ForwardMock.lean`, the first such mock, does for `ForwardMp`).

`checkP P` is `check` (Cert.lean) written over the parts `P`: the lookup of a `hyp`, the lookup of a
`lem`'s entry, the result of `mp`, the comparison of a `lem`'s premise at a position, and the
last-line test. `strict` is `check`'s own parts; each other `Parts` value replaces one of them:

- `hypFirst`: `hyp k` past the entry's premises gives the first premise;
- `lemFirst`: `lem k` past the earlier entries gives the first entry;
- `lemAnywhere`: `lem k` is looked up in the whole library (a later entry, or the entry itself);
- `mpAnyMinor`: `mp` gives the implication's consequent without comparing the minor premise;
- `premSkip n`: a `lem`'s premise at position `n` (0-based) is not compared with its line;
- `lastAnyGoal`: an entry with at least one line is accepted whatever its last line is;
- `lastEmptyOk`: an entry with no lines is accepted.

`checkAssign ws lib` relaxes the order of lines instead: given an assignment `ws` (one list of
formulas per entry, one formula per line), it accepts when every line equals what its step computes
from the WHOLE assignment (a reference to a later line or to the line itself resolved from it) and
the last line is the goal; `honestWit` is the assignment `check` computes.

The controls below show each mock accepts the honest test library (so an acceptance is not
vacuous) and still rejects a library with a defect outside its relaxation (so it relaxes only its
own check). Nothing here is trusted or used by the core; `check` and `check_sound` are untouched.
-/

namespace DerivCertTests.Mocks
open DerivCert

/-- the parts of `check` a mock may replace -/
structure Parts where
  hypAt  : List (Formula Nat) → Nat → Option (Formula Nat)
  lemAt  : List Entry → List Entry → Nat → Option Entry   -- the earlier entries, the whole library, k
  mpRes  : Formula Nat → Formula Nat → Option (Formula Nat) -- minor premise, implication
  premOk : Nat → Formula Nat → Formula Nat → Bool          -- position, the line, the instantiated premise
  lastOk : Formula Nat → List (Formula Nat) → Bool         -- the goal, the lines

/-- `matchPrems` over the parts, the position counted from `n` -/
def matchPremsP (P : Parts) (lines : List (Formula Nat)) : Nat → List Nat → List (Formula Nat) → Bool
  | _, [], [] => true
  | _, [], _ :: _ => false
  | _, _ :: _, [] => false
  | n, i :: is, h :: hs => boolOf (lookup lines i) (fun f => P.premOk n f h && matchPremsP P lines (n + 1) is hs)

/-- `stepLine` over the parts -/
def stepLineP (P : Parts) (all prev : List Entry) (hyps : List (Formula Nat)) (lines : List (Formula Nat)) :
    Step → Option (Formula Nat)
  | .taut p => some (Formula.imp (.or p p) p)
  | .add p q => some (Formula.imp q (.or p q))
  | .perm p q => some (Formula.imp (.or p q) (.or q p))
  | .assoc p q r => some (Formula.imp (.or p (.or q r)) (.or q (.or p r)))
  | .sum p q r => some (Formula.imp (Formula.imp q r) (Formula.imp (.or p q) (.or p r)))
  | .mp i j => optBind (lookup lines i) (fun a => optBind (lookup lines j) (fun g => P.mpRes a g))
  | .hyp k => P.hypAt hyps k
  | .lem k σ prems => optBind (P.lemAt prev all k) (fun e =>
      cond (matchPremsP P lines 0 prems (e.hyps.map (Formula.subst (instOf σ))))
        (some (e.goal.subst (instOf σ))) none)

/-- `runLines` over the parts -/
def runLinesP (P : Parts) (all prev : List Entry) (hyps : List (Formula Nat)) :
    List (Formula Nat) → List Step → Option (List (Formula Nat))
  | lines, [] => some lines
  | lines, s :: rest => optBind (stepLineP P all prev hyps lines s) (fun f => runLinesP P all prev hyps (lines ++ [f]) rest)

/-- `checkFrom` over the parts -/
def checkFromP (P : Parts) (all : List Entry) (prev : List Entry) : List Entry → Bool
  | [] => true
  | e :: rest => boolOf (runLinesP P all prev e.hyps [] e.steps) (P.lastOk e.goal) && checkFromP P all (prev ++ [e]) rest

/-- `check` over the parts -/
def checkP (P : Parts) (lib : List Entry) : Bool := checkFromP P lib [] lib

/-- `check`'s own parts -/
def strict : Parts :=
  { hypAt := lookup, lemAt := fun prev _ k => lookup prev k, mpRes := mpResult,
    premOk := fun _ f h => Formula.beq f h, lastOk := lastCheck }

/-- the first `some` of two -/
def firstSome {β : Type} : Option β → Option β → Option β
  | some b, _ => some b
  | none, o => o

/-- the consequent `b` of `.or (.neg _) b` (an implication), whatever its antecedent -/
def negThen : Formula Nat → Formula Nat → Option (Formula Nat)
  | .var _, _ => none
  | .neg _, b => some b
  | .or _ _, _ => none

def consequent : Formula Nat → Option (Formula Nat)
  | .var _ => none
  | .neg _ => none
  | .or x b => negThen x b

def nonEmpty : List (Formula Nat) → Bool
  | [] => false
  | _ :: _ => true

def emptyOrLast (g : Formula Nat) : List (Formula Nat) → Bool
  | [] => true
  | a :: l => Formula.beq (lastD a l) g

def hypFirst : Parts := { strict with hypAt := fun hs k => firstSome (lookup hs k) (lookup hs 0) }
def lemFirst : Parts := { strict with lemAt := fun prev _ k => firstSome (lookup prev k) (lookup prev 0) }
def lemAnywhere : Parts := { strict with lemAt := fun _ all k => lookup all k }
def mpAnyMinor : Parts := { strict with mpRes := fun _ g => consequent g }
def premSkip (n0 : Nat) : Parts := { strict with premOk := fun n f h => Nat.beq n n0 || Formula.beq f h }
def lastAnyGoal : Parts := { strict with lastOk := fun _ l => nonEmpty l }
def lastEmptyOk : Parts := { strict with lastOk := emptyOrLast }

/-! ## The order of lines relaxed, given an assignment -/

/-- every line equals what its step computes from the whole assignment `w` -/
def linesHold (prev : List Entry) (hyps : List (Formula Nat)) (w : List (Formula Nat)) :
    List Step → List (Formula Nat) → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | s :: ss, f :: fs => boolOf (stepLine prev hyps w s) (fun g => Formula.beq g f) && linesHold prev hyps w ss fs

def checkAssignFrom (prev : List Entry) : List (List (Formula Nat)) → List Entry → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | w :: ws, e :: rest => (linesHold prev e.hyps w e.steps w && lastCheck e.goal w) && checkAssignFrom (prev ++ [e]) ws rest

/-- the library check with every entry's lines given by the assignment `ws` -/
def checkAssign (ws : List (List (Formula Nat))) (lib : List Entry) : Bool := checkAssignFrom [] ws lib

def optGetD {β : Type} : Option β → β → β
  | some b, _ => b
  | none, d => d

/-- the lines `check` computes for each entry (the empty list for an entry it rejects) -/
def honestWitFrom (prev : List Entry) : List Entry → List (List (Formula Nat))
  | [] => []
  | e :: rest => optGetD (runLines prev e.hyps [] e.steps) [] :: honestWitFrom (prev ++ [e]) rest

def honestWit (lib : List Entry) : List (List (Formula Nat)) := honestWitFrom [] lib

/-! ## Controls -/

/-- a library with a wrong goal (✱2·02 with `p` and `q` exchanged in the goal only) -/
def ctlWrongGoal : List Entry := [{ e_t2_02 with goal := Formula.imp (.var 0) (Formula.imp (.var 1) (.var 0)) }]
/-- a library asking for a premise `syl` does not have, on a line that is used -/
def ctlHypUsed : List Entry := [e_t2_01, e_t2_02, e_t2_04, e_t2_05,
  { e_syl with steps := [.hyp 0, .hyp 2, .lem 3 [.var 0, .var 1, .var 2] [], .mp 1 2, .mp 0 3] }]

theorem strict_positive : checkP strict testLib = true := by decide +kernel
theorem strict_negative : checkP strict ctlWrongGoal = false := by decide +kernel
theorem hypFirst_positive : checkP hypFirst testLib = true := by decide +kernel
theorem hypFirst_negative : checkP hypFirst ctlWrongGoal = false := by decide +kernel
theorem lemFirst_positive : checkP lemFirst testLib = true := by decide +kernel
theorem lemFirst_negative : checkP lemFirst ctlWrongGoal = false := by decide +kernel
theorem lemAnywhere_positive : checkP lemAnywhere testLib = true := by decide +kernel
theorem lemAnywhere_negative : checkP lemAnywhere ctlWrongGoal = false := by decide +kernel
theorem mpAnyMinor_positive : checkP mpAnyMinor testLib = true := by decide +kernel
theorem mpAnyMinor_negative : checkP mpAnyMinor ctlWrongGoal = false := by decide +kernel
theorem premSkip0_positive : checkP (premSkip 0) testLib = true := by decide +kernel
theorem premSkip0_negative : checkP (premSkip 0) ctlWrongGoal = false := by decide +kernel
theorem premSkip1_positive : checkP (premSkip 1) testLib = true := by decide +kernel
theorem premSkip1_negative : checkP (premSkip 1) ctlWrongGoal = false := by decide +kernel
theorem lastAnyGoal_positive : checkP lastAnyGoal testLib = true := by decide +kernel
theorem lastAnyGoal_negative : checkP lastAnyGoal ctlHypUsed = false := by decide +kernel
theorem lastEmptyOk_positive : checkP lastEmptyOk testLib = true := by decide +kernel
theorem lastEmptyOk_negative : checkP lastEmptyOk ctlWrongGoal = false := by decide +kernel
theorem assign_positive : checkAssign (honestWit testLib) testLib = true := by decide +kernel
/-- an assignment whose one line is not what its step computes (✱2·02's `add` line given as `var 0`) -/
theorem assign_negative : checkAssign [[.var 0]] [e_t2_02] = false := by decide +kernel

end DerivCertTests.Mocks
