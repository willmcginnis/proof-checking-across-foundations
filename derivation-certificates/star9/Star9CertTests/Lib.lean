import Star9Cert
import DerivCert.LibraryCheck

/-!
# Star9CertTests.Lib (star9-certificates)

A small hand-written ✱9 library over `libP := DerivCert.lib` (checked once, by
`DerivCert.lib_check`; not re-checked here), exercising every kind of step: an axiom instance
(`add`), `prop` (citing `DerivCert.lib` entry 1, `PM.t2_08`: `p ⊃ p`), `ex1`, `ex2`, `mp`, `gen`
and `lem` (one with a function letter sent to `lt 0 ∨ φ(bv 0)`, one with proposition, function
and variable letters all substituted). Then `check9 … = true` by kernel evaluation and a closed
theorem per entry through `check9_sound_get`.

Letters: function letters `ap 0`, `ap 1`; proposition letters `lt k`; real variables `fv n`.
`φ₀ := el (¬ap 0 (bv 0) ∨ ap 0 (bv 0))` is the body "φx ⊃ φx".
-/

namespace Star9CertTests
open Star9Cert

/-- the body `φx ⊃ φx` (the printed `⊃` between elementary propositions is `¬a ∨ b`) -/
def selfImp : Fm := .el (.or (.neg (.ap 0 (.bv 0))) (.ap 0 (.bv 0)))

/-- the matrix `φx ⊃ φx` at a real variable `n` -/
def selfImpAt (n : Nat) : Mx := .or (.neg (.ap 0 (.fv n))) (.ap 0 (.fv n))

/-- 0: ✱9·1 at a declared variable: `φ0 ⊃ (∃x).φx`, real variable 0 -/
def e0 : Entry9 where
  name := "t.ex1"
  vars := [0]
  goal := ((Fm.el (.ap 0 (.bv 0))).inst 0).imp (.ex (.el (.ap 0 (.bv 0))))
  steps := [.ex1 (.el (.ap 0 (.bv 0))) 0]

/-- 1: `(x) . φx ⊃ φx`: ✱2·08 at `φ7` (`prop`), then ✱9·13 at the eigenvariable 7 -/
def e1 : Entry9 where
  name := "t.gen"
  vars := []
  goal := .all selfImp
  steps := [
    .prop 1 [.ap 0 (.fv 7)],      -- 0: φ7 ⊃ φ7, context []
    .gen 0 selfImp 7               -- 1: (x) . φx ⊃ φx, context []
  ]

/-- 2: `(∃x) . φx ⊃ φx` at a declared variable 0: `prop`, `ex1`, `mp` -/
def e2 : Entry9 where
  name := "t.ex1mp"
  vars := [0]
  goal := .ex selfImp
  steps := [
    .prop 1 [.ap 0 (.fv 0)],       -- 0: φ0 ⊃ φ0, context []
    .ex1 selfImp 0,                -- 1: (φ0 ⊃ φ0) ⊃ (∃x).(φx ⊃ φx), context [0]
    .mp 0 1 (.ex selfImp)          -- 2: (∃x).(φx ⊃ φx), context [0]
  ]

/-- 3: the same through ✱9·11 at variables 0 and 1: `prop`, an axiom (`add`), `mp`, `ex2`, `mp` -/
def e3 : Entry9 where
  name := "t.ex2"
  vars := [0, 1]
  goal := .ex selfImp
  steps := [
    .prop 1 [.ap 0 (.fv 1)],                         -- 0: φ1 ⊃ φ1, context []
    .add (selfImpAt 0) (selfImpAt 1),                -- 1: (φ1 ⊃ φ1) ⊃ ((φ0 ⊃ φ0) ∨ (φ1 ⊃ φ1)), context []
    .mp 0 1 (.el (.or (selfImpAt 0) (selfImpAt 1))), -- 2: (φ0 ⊃ φ0) ∨ (φ1 ⊃ φ1), context []
    .ex2 selfImp 0 1,                                -- 3: that ⊃ (∃x).(φx ⊃ φx), context [0, 1]
    .mp 2 3 (.ex selfImp)                            -- 4: (∃x).(φx ⊃ φx), context [0, 1]
  ]

/-- the function image `lt 0 ∨ φ(bv 0)` for letter `ap 0` -/
def orImage : Mx := .or (.lt 0) (.ap 0 (.bv 0))

/-- 4: entry 1 with `ap 0 ↦ lt 0 ∨ φ(bv 0)`: `(x) . (p ∨ φx) ⊃ (p ∨ φx)` -/
def e4 : Entry9 where
  name := "t.lemFun"
  vars := []
  goal := .all (.el (.or (.neg orImage) orImage))
  steps := [.lem 1 ⟨[], [orImage], []⟩]

/-- 5: entry 0 with `lt 0 ↦ lt 4` (unused there), `ap 0 ↦ ¬ap 1 (bv 0)`, variable `0 ↦ 6` -/
def e5 : Entry9 where
  name := "t.lemAll"
  vars := [6]
  goal := ((Fm.el (.neg (.ap 1 (.bv 0)))).inst 6).imp (.ex (.el (.neg (.ap 1 (.bv 0)))))
  steps := [.lem 0 ⟨[.lt 4], [.neg (.ap 1 (.bv 0))], [6]⟩]

def lib9T : List Entry9 := [e0, e1, e2, e3, e4, e5]

/-- The test library is accepted, by kernel evaluation. -/
theorem lib9T_check : check9 DerivCert.lib lib9T = true := by decide +kernel

/-! ## Closed theorems, one per entry, through `check9_sound_get` -/

theorem closed_e0 : Deriv9 [0] (((Fm.el (.ap 0 (.bv 0))).inst 0).imp (.ex (.el (.ap 0 (.bv 0))))) :=
  Entry9.closed (check9_sound_get DerivCert.lib_check lib9T_check 0 (by decide))

theorem closed_e1 : Deriv9 [] (.all (.el (.or (.neg (.ap 0 (.bv 0))) (.ap 0 (.bv 0))))) :=
  Entry9.closed (check9_sound_get DerivCert.lib_check lib9T_check 1 (by decide))

theorem closed_e2 : Deriv9 [0] (.ex (.el (.or (.neg (.ap 0 (.bv 0))) (.ap 0 (.bv 0))))) :=
  Entry9.closed (check9_sound_get DerivCert.lib_check lib9T_check 2 (by decide))

theorem closed_e3 : Deriv9 [0, 1] (.ex (.el (.or (.neg (.ap 0 (.bv 0))) (.ap 0 (.bv 0))))) :=
  Entry9.closed (check9_sound_get DerivCert.lib_check lib9T_check 3 (by decide))

theorem closed_e4 :
    Deriv9 [] (.all (.el (.or (.neg (.or (.lt 0) (.ap 0 (.bv 0)))) (.or (.lt 0) (.ap 0 (.bv 0)))))) :=
  Entry9.closed (check9_sound_get DerivCert.lib_check lib9T_check 4 (by decide))

theorem closed_e5 :
    Deriv9 [6] (((Fm.el (.neg (.ap 1 (.bv 0)))).inst 6).imp (.ex (.el (.neg (.ap 1 (.bv 0)))))) :=
  Entry9.closed (check9_sound_get DerivCert.lib_check lib9T_check 5 (by decide))

/-- The goals computed by `inst`/`imp` above, written out (kernel evaluation): ✱9·1 at 0 is
`¬φ0 ∨ (∃x).φx`, the printed reading's disjunction with an existential on the right. -/
theorem e0_goal_written : Fm.beq e0.goal (.ex (.el (.or (.neg (.ap 0 (.fv 0))) (.ap 0 (.bv 0))))) = true := by
  decide +kernel

end Star9CertTests
