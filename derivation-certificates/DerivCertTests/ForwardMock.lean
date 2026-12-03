import DerivCertTests.Lib

/-!
# DerivCertTests.ForwardMock (derivation-certificates)

A deliberately WRONG checker, `checkFwd`, used by one control only:
it is `check` with the order of lines ignored. A line reference `i` (of `mp` or of a
`lem`'s premise lines) may name any line of the entry, earlier, the line itself or later: the
lines are given formulas by passes (each line computed by `stepLine` against the previous pass's
lines, all of them; the first pass starts from `hole` everywhere), and an entry is accepted when,
after `steps.length + 1` passes, no line is a `hole`, one more pass changes nothing (every line is
what its step computes from all the lines), and the last line is the goal.

So `checkFwd lib = true` for a library that `check` rejects shows that resolving its references
regardless of their direction is all it would take to accept it: a must-fail fixture for a forward
reference that `checkFwd` accepts has no defect besides that reference (Controls.lean
`ctl_forwardMp_onlyDefect`, MustFail/ForwardMp.lean `lib_fwd`). `fwd_positive` shows the mock
accepts the honest test library, so its acceptance is not vacuous.

Nothing here is trusted or used by the core; `check` and `check_sound` are untouched.
-/

namespace DerivCertTests.ForwardMock
open DerivCert

/-- the formula standing for a line no pass has computed yet (no fixture uses letter 1000) -/
def hole : Formula Nat := .var 1000

/-- a computed line, or `hole` -/
def orHole : Option (Formula Nat) → Formula Nat
  | none => hole
  | some f => f

/-- one pass: every step's line computed against `all`, the previous pass's lines, later lines
included (the defect this mock has on purpose) -/
def pass (prev : List Entry) (hyps : List (Formula Nat)) (all : List (Formula Nat)) :
    List Step → List (Formula Nat)
  | [] => []
  | s :: rest => orHole (stepLine prev hyps all s) :: pass prev hyps all rest

/-- `n` passes from `ls` -/
def passes (prev : List Entry) (hyps : List (Formula Nat)) (steps : List Step) :
    Nat → List (Formula Nat) → List (Formula Nat)
  | 0, ls => ls
  | n + 1, ls => passes prev hyps steps n (pass prev hyps ls steps)

/-- two lists of lines equal, line for line -/
def linesEq : List (Formula Nat) → List (Formula Nat) → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: l, b :: m => Formula.beq a b && linesEq l m

/-- no line is a `hole` -/
def noHole : List (Formula Nat) → Bool
  | [] => true
  | a :: l => !(Formula.beq a hole) && noHole l

/-- one entry, references in any direction: a fixed point with no hole whose last line is the goal -/
def checkEntryFwd (prev : List Entry) (e : Entry) : Bool :=
  let ls := passes prev e.hyps e.steps (e.steps.length + 1) (e.steps.map (fun _ => hole))
  noHole ls && linesEq (pass prev e.hyps ls e.steps) ls && lastCheck e.goal ls

/-- each entry with exactly the entries before it, as `checkFrom` -/
def checkFromFwd (prev : List Entry) : List Entry → Bool
  | [] => true
  | e :: rest => checkEntryFwd prev e && checkFromFwd (prev ++ [e]) rest

/-- the library check, references in any direction -/
def checkFwd (lib : List Entry) : Bool := checkFromFwd [] lib

/-- the mock accepts the honest test library -/
theorem fwd_positive : checkFwd testLib = true := by decide +kernel

/-- and, like `check`, rejects a line whose step computes nothing in any order: `syl` with line 3
`mp 9 9` (no line 9), used by nothing after it -/
theorem fwd_negative : checkFwd [e_t2_01, e_t2_02, e_t2_04, e_t2_05,
    { e_syl with steps := [.hyp 0, .hyp 1, .lem 3 [.var 0, .var 1, .var 2] [], .mp 9 9, .mp 1 2, .mp 0 4] }]
    = false := by decide +kernel

end DerivCertTests.ForwardMock
