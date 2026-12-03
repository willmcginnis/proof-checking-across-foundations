import Star9CertTests.Mocks

/-!
# Star9CertTests.Controls (star9-certificates)

Negative controls: each library is the accepted test library `lib9T` (Lib.lean) with one entry
appended (index 6) that has one defect, and a theorem that `check9` rejects it, by kernel
evaluation. Where cheap, the defect's twin (the same entry without the defect) is shown accepted.

Each control also has a theorem `ctl_X_onlyDefect` that the mock checker with
only that defect's check relaxed (Mocks.lean) accepts the same library, so the rejection is that
defect's and no other's; `bad_lemMissing` and `bad_propRange` now put the bad lookup on a line
nothing uses (in 0.1.0 the wrong lookup's line was also the last line, so a checker that resolved
it would still have rejected the goal: two defects). The must-fail pairs of `MustFail/` are the
per-defect fixtures judged by the build script's harness.
-/

namespace Star9CertTests
open Star9Cert

/-- the body `¬φx ∨ φ7`: `gen` at 7 would bind a variable that occurs in it -/
def eigenBody : Fm := .el (.or (.neg (.ap 0 (.bv 0))) (.ap 0 (.fv 7)))

/-- (1) eigenvariable condition violated: `gen 0 eigenBody 7` with 7 free in the body (line 0 is
`eigenBody.inst 7`, the body is `lcAt 1`; only `eigenOk` fails) -/
def bad_eigen : Entry9 where
  name := "bad.eigen"
  vars := []
  goal := .all eigenBody
  steps := [.prop 1 [.ap 0 (.fv 7)], .gen 0 eigenBody 7]
theorem ctl_eigen : check9 DerivCert.lib (lib9T ++ [bad_eigen]) = false := by decide +kernel

/-- (2) `lcAt 1` violated at `ex1`: the body `φ(bv 1)` has a dangling index 1 -/
def bad_lcEx1 : Entry9 where
  name := "bad.lcEx1"
  vars := [0]
  goal := ((Fm.el (.ap 0 (.bv 1))).inst 0).imp (.ex (.el (.ap 0 (.bv 1))))
  steps := [.ex1 (.el (.ap 0 (.bv 1))) 0]
theorem ctl_lcEx1 : check9 DerivCert.lib (lib9T ++ [bad_lcEx1]) = false := by decide +kernel

/-- the body `ψ(bv 1) ⊃ (φx ∨ ψ(bv 1))`, with a dangling index 1 -/
def lcGenBody : Fm := .el (.or (.neg (.ap 1 (.bv 1))) (.or (.ap 0 (.bv 0)) (.ap 1 (.bv 1))))

/-- (3) `lcAt 1` violated at `gen`: line 0 (an `add` instance) is `lcGenBody.inst 7`, 7 does not
occur in the body; only `bodyOk` fails -/
def bad_lcGen : Entry9 where
  name := "bad.lcGen"
  vars := []
  goal := .all lcGenBody
  steps := [.add (.ap 0 (.fv 7)) (.ap 1 (.bv 1)), .gen 0 lcGenBody 7]
theorem ctl_lcGen : check9 DerivCert.lib (lib9T ++ [bad_lcGen]) = false := by decide +kernel

/-- a substitution whose function image `φ(bv 1)` has a dangling index 1 (not `lcAt 1`) -/
def danglingImageσ : SubstD := ⟨[], [.ap 0 (.bv 1)], []⟩

/-- (4) a `lem` substitution that is not well formed (a
well-formedness control, not a capture control): entry 1 under
`ap 0 ↦ φ(bv 1)`. Entry 1's goal has one binder, so the image's index 1 stays dangling in the
result; it is not captured. `substOk` (every function image `lcAt 1`) is what would rule capture
out in a goal with more binders. The goal is what the line would be, so only `substOk` fails. -/
def bad_substImage : Entry9 where
  name := "bad.substImage"
  vars := []
  goal := e1.goal.subst danglingImageσ.toSubst
  steps := [.lem 1 danglingImageσ]
theorem ctl_substImage : check9 DerivCert.lib (lib9T ++ [bad_substImage]) = false := by decide +kernel

/-- the body `φx ∨ ¬φx` -/
def exMidBody : Fm := .el (.or (.ap 0 (.bv 0)) (.neg (.ap 0 (.bv 0))))

/-- (5) an undeclared real variable: `(∃x) . φx ∨ ¬φx` from ✱2·11 at `φ0`, ✱9·1 at
0 and modus ponens; the last line's context is `[0]`, the entry declares none -/
def bad_undeclared : Entry9 where
  name := "bad.undeclared"
  vars := []
  goal := .ex exMidBody
  steps := [.prop 3 [.ap 0 (.fv 0)], .ex1 exMidBody 0, .mp 0 1 (.ex exMidBody)]
theorem ctl_undeclared : check9 DerivCert.lib (lib9T ++ [bad_undeclared]) = false := by decide +kernel
/-- its twin, with 0 declared, is accepted -/
theorem ok_undeclaredTwin : check9 DerivCert.lib (lib9T ++ [{ bad_undeclared with vars := [0] }]) = true := by
  decide +kernel

/-- (6) a forward `mp` reference: line 1 cites line 2; line 3 repeats it correctly, so the last
line is the goal -/
def bad_forwardMp : Entry9 where
  name := "bad.forwardMp"
  vars := [0]
  goal := .ex selfImp
  steps := [.prop 1 [.ap 0 (.fv 0)], .mp 0 2 (.ex selfImp), .ex1 selfImp 0, .mp 0 2 (.ex selfImp)]
theorem ctl_forwardMp : check9 DerivCert.lib (lib9T ++ [bad_forwardMp]) = false := by decide +kernel

/-- (7) `lem` to the entry itself (index 6, not an earlier entry) -/
def bad_lemSelf : Entry9 where
  name := "bad.lemSelf"
  vars := []
  goal := .all selfImp
  steps := [.lem 6 ⟨[], [], []⟩]
theorem ctl_lemSelf : check9 DerivCert.lib (lib9T ++ [bad_lemSelf]) = false := by decide +kernel

/-- (8) `lem` to a missing entry, on a line nothing uses (line 1 proves the goal) -/
def bad_lemMissing : Entry9 where
  name := "bad.lemMissing"
  vars := []
  goal := .all selfImp
  steps := [.lem 99 ⟨[], [], []⟩, .lem 1 ⟨[], [], []⟩]
theorem ctl_lemMissing : check9 DerivCert.lib (lib9T ++ [bad_lemMissing]) = false := by decide +kernel
/-- the twin of (7) and (8), citing entry 1, is accepted -/
theorem ok_lemTwin : check9 DerivCert.lib (lib9T ++ [{ bad_lemSelf with steps := [.lem 1 ⟨[], [], []⟩] }]) = true := by
  decide +kernel

/-- (9) `prop` to an index past `libP`, on a line nothing uses (line 1 proves the goal) -/
def bad_propRange : Entry9 where
  name := "bad.propRange"
  vars := []
  goal := .el (selfImpAt 0)
  steps := [.prop 100000 [], .prop 1 [.ap 0 (.fv 0)]]
theorem ctl_propRange : check9 DerivCert.lib (lib9T ++ [bad_propRange]) = false := by decide +kernel

/-- (10) `prop` to an entry with premises: `DerivCert.lib` entry 17, `PM.andE1h` (`p ∧ q ⊢ p`) -/
def bad_propPremises : Entry9 where
  name := "bad.propPremises"
  vars := []
  goal := .el (.ap 0 (.fv 0))
  steps := [.prop 17 [.ap 0 (.fv 0), .lt 1]]
theorem ctl_propPremises : check9 DerivCert.lib (lib9T ++ [bad_propPremises]) = false := by decide +kernel

/-- (11) a wrong goal: entry 2's certificate with the goal `(∃x).φx` -/
def bad_wrongGoal : Entry9 := { e2 with name := "bad.wrongGoal", goal := .ex (.el (.ap 0 (.bv 0))) }
theorem ctl_wrongGoal : check9 DerivCert.lib (lib9T ++ [bad_wrongGoal]) = false := by decide +kernel

/-- (12) no steps -/
def bad_empty : Entry9 := { e1 with name := "bad.empty", steps := [] }
theorem ctl_empty : check9 DerivCert.lib (lib9T ++ [bad_empty]) = false := by decide +kernel

/-- (13) `mp` whose major premise is not the minor premise implying `q` (line 0 is at 1, line 1 at 0) -/
def bad_mpMinor : Entry9 where
  name := "bad.mpMinor"
  vars := [0]
  goal := .ex selfImp
  steps := [.prop 1 [.ap 0 (.fv 1)], .ex1 selfImp 0, .mp 0 1 (.ex selfImp)]
theorem ctl_mpMinor : check9 DerivCert.lib (lib9T ++ [bad_mpMinor]) = false := by decide +kernel

/-- (14) `gen` whose cited line is not the body at `z` (line 0 is at 7, `z` is 8) -/
def bad_genLine : Entry9 where
  name := "bad.genLine"
  vars := []
  goal := .all selfImp
  steps := [.prop 1 [.ap 0 (.fv 7)], .gen 0 selfImp 8]
theorem ctl_genLine : check9 DerivCert.lib (lib9T ++ [bad_genLine]) = false := by decide +kernel

/-! ## Each control's defect is its only one (0.2.0): the mock with that check relaxed accepts it -/

open Mocks in
theorem ctl_eigen_onlyDefect : checkP eigenAny DerivCert.lib (lib9T ++ [bad_eigen]) = true := by decide +kernel
open Mocks in
theorem ctl_lcEx1_onlyDefect : checkP bodyAny DerivCert.lib (lib9T ++ [bad_lcEx1]) = true := by decide +kernel
open Mocks in
theorem ctl_lcGen_onlyDefect : checkP bodyAny DerivCert.lib (lib9T ++ [bad_lcGen]) = true := by decide +kernel
open Mocks in
theorem ctl_substImage_onlyDefect : checkP substAny DerivCert.lib (lib9T ++ [bad_substImage]) = true := by decide +kernel
open Mocks in
theorem ctl_undeclared_onlyDefect : checkP lastCtxAny DerivCert.lib (lib9T ++ [bad_undeclared]) = true := by
  decide +kernel
-- the forward reference resolved from the whole assignment: every line checks
open Mocks in
theorem ctl_forwardMp_onlyDefect : checkAssign9 (honestWit9 DerivCert.lib lib9T ++
    [[(.el (selfImpAt 0), []), (.ex selfImp, [0]), ((selfImp.inst 0).imp (.ex selfImp), [0]), (.ex selfImp, [0])]])
    DerivCert.lib (lib9T ++ [bad_forwardMp]) = true := by decide +kernel
open Mocks in
theorem ctl_lemSelf_onlyDefect : checkP lemAnywhere DerivCert.lib (lib9T ++ [bad_lemSelf]) = true := by decide +kernel
open Mocks in
theorem ctl_lemMissing_onlyDefect : checkP lemFirst DerivCert.lib (lib9T ++ [bad_lemMissing]) = true := by
  decide +kernel
open Mocks in
theorem ctl_propRange_onlyDefect : checkP propFirst DerivCert.lib (lib9T ++ [bad_propRange]) = true := by
  decide +kernel
open Mocks in
theorem ctl_propPremises_onlyDefect : checkP propHypsAny DerivCert.lib (lib9T ++ [bad_propPremises]) = true := by
  decide +kernel
open Mocks in
theorem ctl_wrongGoal_onlyDefect : checkP lastAnyGoal DerivCert.lib (lib9T ++ [bad_wrongGoal]) = true := by
  decide +kernel
open Mocks in
theorem ctl_empty_onlyDefect : checkP lastEmptyOk DerivCert.lib (lib9T ++ [bad_empty]) = true := by decide +kernel
open Mocks in
theorem ctl_mpMinor_onlyDefect : checkP mpAny DerivCert.lib (lib9T ++ [bad_mpMinor]) = true := by decide +kernel
open Mocks in
theorem ctl_genLine_onlyDefect : checkP genLineAny DerivCert.lib (lib9T ++ [bad_genLine]) = true := by decide +kernel

end Star9CertTests
