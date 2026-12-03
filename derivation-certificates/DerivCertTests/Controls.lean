import DerivCertTests.Lib
import DerivCertTests.ForwardMock

/-!
# DerivCertTests.Controls (derivation-certificates)

Negative controls: libraries with one defect each, and for each a
theorem that `check` rejects it, by kernel evaluation. Each defect is next to a library `check`
accepts (the twins of `MustFail/`, which assert the opposite and must not compile). Not here: a
schema entry carrying `hyps` (`check` accepts a valid rule whatever its subject class; that is
the schema/rule gate, in `LibraryCheck.lean`).
-/

namespace DerivCertTests
open DerivCert

/-- (1) a corrupted axiom instance: ✱2·02's `add (¬p) q` with `q` changed to `p` -/
def bad_corruptAxiom : List Entry :=
  [e_t2_01, { e_t2_02 with steps := [.add (.neg (.var 0)) (.var 0)] }]
theorem ctl_corruptAxiom : check bad_corruptAxiom = false := by decide +kernel

/-- (2) a wrong goal: ✱2·02 with `p` and `q` exchanged in the goal only -/
def bad_wrongGoal : List Entry :=
  [{ e_t2_02 with goal := Formula.imp (.var 0) (Formula.imp (.var 1) (.var 0)) }]
theorem ctl_wrongGoal : check bad_wrongGoal = false := by decide +kernel

/-- (3) a forward reference: `syl`'s line 3 is `mp 0 4` (line 4 comes later).
The last line is `mp 0 4` as well, so with the reference resolved every line
checks and the last is the goal: until 0.1.0 the last line was `mp 1 2`, not the goal, so a checker
that resolved the forward reference still rejected the library. The twin (MustFail/ForwardMpTwin.lean)
differs in line 3 only, `mp 1 2`. -/
def bad_forwardMp : List Entry :=
  [e_t2_01, e_t2_02, e_t2_04, e_t2_05,
   { e_syl with steps := [.hyp 0, .hyp 1, .lem 3 [.var 0, .var 1, .var 2] [], .mp 0 4, .mp 1 2, .mp 0 4] }]
theorem ctl_forwardMp : check bad_forwardMp = false := by decide +kernel
/-- (3, 0.1.1) the forward reference is the fixture's only defect:
a checker that resolves references in any direction (ForwardMock.lean) accepts it -/
theorem ctl_forwardMp_onlyDefect : ForwardMock.checkFwd bad_forwardMp = true := by decide +kernel

/-- (3b) a reference to the line itself: `syl`'s line 3 is `mp 1 3` -/
def bad_selfMp : List Entry :=
  [e_t2_01, e_t2_02, e_t2_04, e_t2_05,
   { e_syl with steps := [.hyp 0, .hyp 1, .lem 3 [.var 0, .var 1, .var 2] [], .mp 1 3, .mp 0 3] }]
theorem ctl_selfMp : check bad_selfMp = false := by decide +kernel

/-- (4) `hyp` out of range: `syl` has two premises, line 1 asks for premise 2 -/
def bad_hypRange : List Entry :=
  [e_t2_01, e_t2_02, e_t2_04, e_t2_05,
   { e_syl with steps := [.hyp 0, .hyp 2, .lem 3 [.var 0, .var 1, .var 2] [], .mp 1 2, .mp 0 3] }]
theorem ctl_hypRange : check bad_hypRange = false := by decide +kernel

/-- (5) `lem` to a later entry: ✱2·06 at index 3 refers to ✱2·05 at index 4 -/
def bad_lemLater : List Entry :=
  [e_t2_01, e_t2_02, e_t2_04,
   { e_t2_06 with steps := [.lem 4 [.var 0, .var 1, .var 2] [],
       .lem 2 [.or (.neg (.var 1)) (.var 2), .or (.neg (.var 0)) (.var 1), .or (.neg (.var 0)) (.var 2)] [],
       .mp 0 1] },
   e_t2_05]
theorem ctl_lemLater : check bad_lemLater = false := by decide +kernel

/-- (5b) `lem` to the entry itself: ✱2·06 at index 4 as `lem 4` -/
def bad_lemSelf : List Entry :=
  [e_t2_01, e_t2_02, e_t2_04, e_t2_05, { e_t2_06 with steps := [.lem 4 [] []] }]
theorem ctl_lemSelf : check bad_lemSelf = false := by decide +kernel

/-- (5c) `lem` to a missing index -/
def bad_lemMissing : List Entry :=
  [e_t2_01, e_t2_02, e_t2_04, e_t2_05, e_t2_06, { e_t2_06_id with steps := [.lem 99 [] []] }]
theorem ctl_lemMissing : check bad_lemMissing = false := by decide +kernel

/-- (6) `lem` with a wrong substitution: ✱2·06's first line with `p` and `q` exchanged -/
def bad_lemSigma : List Entry :=
  [e_t2_01, e_t2_02, e_t2_04, e_t2_05,
   { e_t2_06 with steps := [.lem 3 [.var 1, .var 0, .var 2] [],
       .lem 2 [.or (.neg (.var 1)) (.var 2), .or (.neg (.var 0)) (.var 1), .or (.neg (.var 0)) (.var 2)] [],
       .mp 0 1] }]
theorem ctl_lemSigma : check bad_lemSigma = false := by decide +kernel

/-- (7) `lem` whose premise lines do not match: `sylMid`'s last line with premise lines swapped -/
def bad_lemPremsOrder : List Entry :=
  [e_t2_01, e_t2_02, e_t2_04, e_t2_05, e_t2_06, e_syl,
   { e_sylMid with steps := [.hyp 0, .hyp 1, .lem 4 [.var 3, .var 1, .var 2] [], .mp 1 2,
       .lem 5 [.var 0, Formula.imp (.var 1) (.var 2), Formula.imp (.var 3) (.var 2)] [3, 0]] }]
theorem ctl_lemPremsOrder : check bad_lemPremsOrder = false := by decide +kernel

/-- (7b) `lem` with too few premise lines -/
def bad_lemPremsCount : List Entry :=
  [e_t2_01, e_t2_02, e_t2_04, e_t2_05, e_t2_06, e_syl,
   { e_sylMid with steps := [.hyp 0, .hyp 1, .lem 4 [.var 3, .var 1, .var 2] [], .mp 1 2,
       .lem 5 [.var 0, Formula.imp (.var 1) (.var 2), Formula.imp (.var 3) (.var 2)] [0]] }]
theorem ctl_lemPremsCount : check bad_lemPremsCount = false := by decide +kernel

/-- (8) `mp` whose minor premise does not match the antecedent: `syl`'s last line `mp 1 3` -/
def bad_mpMinor : List Entry :=
  [e_t2_01, e_t2_02, e_t2_04, e_t2_05,
   { e_syl with steps := [.hyp 0, .hyp 1, .lem 3 [.var 0, .var 1, .var 2] [], .mp 1 2, .mp 1 3] }]
theorem ctl_mpMinor : check bad_mpMinor = false := by decide +kernel

/-- (9) an entry with no premises claiming `var 0` (a non-theorem: `not_deriv_var`) -/
def bad_var0 : List Entry :=
  [e_t2_01, { name := "bad.var0", hyps := [], goal := .var 0, steps := [.taut (.var 0)] }]
theorem ctl_var0 : check bad_var0 = false := by decide +kernel

/-- (10) an empty step list -/
def bad_noSteps : List Entry :=
  [{ e_t2_01 with steps := [] }]
theorem ctl_noSteps : check bad_noSteps = false := by decide +kernel

/-- the positive side: the library the controls were cut from -/
theorem ctl_positive : check testLib = true := by decide +kernel

end DerivCertTests
