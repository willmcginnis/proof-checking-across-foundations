-- (The core modules only, not the root `DerivCert`, so that the generated
-- library's `DerivCert.lib` is not in scope here and in the must-fail files, which define their own `lib`)
import DerivCert.Formula
import DerivCert.Deriv
import DerivCert.Cert
import DerivCert.Sound
import DerivCert.Semantics

/-!
# DerivCertTests.Lib (derivation-certificates)

A small hand-written library, from the subject at pin 6b95af9 (`PM/Statements.lean`,
`PM/Replay.lean`, `PM/Derived.lean`): ✱2·01, ✱2·02, ✱2·04, ✱2·05, ✱2·06, the rules `syl` and
`sylMid`, and ✱2·06 once more through a `lem` with the empty substitution. Letters: `p q r` of
the subject are `var 0, var 1, var 2`; `sylMid`'s `a x y z` are `var 0 … var 3`.

The subject's statements and proofs (quoted):
```
def s2_01 (p : F) : F := (F.imp (F.imp p (.neg p)) (.neg p))
def s2_02 (p : F) (q : F) : F := (F.imp q (F.imp p q))
def s2_04 (p : F) (q : F) (r : F) : F := (F.imp (F.imp p (F.imp q r)) (F.imp q (F.imp p r)))
def s2_05 (p : F) (q : F) (r : F) : F := (F.imp (F.imp q r) (F.imp (F.imp p q) (F.imp p r)))
def s2_06 (p : F) (q : F) (r : F) : F := (F.imp (F.imp p q) (F.imp (F.imp q r) (F.imp p r)))
theorem t2_01 (p : F) : Thm (s2_01 p) := (Thm.taut (.neg p))
theorem t2_02 (p : F) (q : F) : Thm (s2_02 p q) := (Thm.add (.neg p) q)
theorem t2_04 (p : F) (q : F) (r : F) : Thm (s2_04 p q r) := (Thm.assoc (.neg p) (.neg q) r)
theorem t2_05 (p : F) (q : F) (r : F) : Thm (s2_05 p q r) := (Thm.sum (.neg p) q r)
theorem t2_06 (p : F) (q : F) (r : F) : Thm (s2_06 p q r) :=
  (Thm.mp (t2_05 p q r) (t2_04 (.or (.neg q) r) (.or (.neg p) q) (.or (.neg p) r)))
theorem syl {a b c : F} (h1 : Thm (imp a b)) (h2 : Thm (imp b c)) : Thm (imp a c) :=
  Thm.mp h1 (Thm.mp h2 (t2_05 a b c))
theorem sylMid {a x y z : F} (h : Thm (imp a (imp x y))) (hz : Thm (imp z x)) :
    Thm (imp a (imp z y)) :=
  syl h (Thm.mp hz (t2_06 z x y))
```
-/

namespace DerivCertTests
open DerivCert

def e_t2_01 : Entry :=
  { name := "PM.t2_01", hyps := []
    goal := Formula.imp (Formula.imp (.var 0) (.neg (.var 0))) (.neg (.var 0))
    steps := [.taut (.neg (.var 0))] }

def e_t2_02 : Entry :=
  { name := "PM.t2_02", hyps := []
    goal := Formula.imp (.var 1) (Formula.imp (.var 0) (.var 1))
    steps := [.add (.neg (.var 0)) (.var 1)] }

def e_t2_04 : Entry :=
  { name := "PM.t2_04", hyps := []
    goal := Formula.imp (Formula.imp (.var 0) (Formula.imp (.var 1) (.var 2)))
              (Formula.imp (.var 1) (Formula.imp (.var 0) (.var 2)))
    steps := [.assoc (.neg (.var 0)) (.neg (.var 1)) (.var 2)] }

def e_t2_05 : Entry :=
  { name := "PM.t2_05", hyps := []
    goal := Formula.imp (Formula.imp (.var 1) (.var 2))
              (Formula.imp (Formula.imp (.var 0) (.var 1)) (Formula.imp (.var 0) (.var 2)))
    steps := [.sum (.neg (.var 0)) (.var 1) (.var 2)] }

/-- lines: 0 `lem` t2_05 [p,q,r]; 1 `lem` t2_04 [q⊃r, p⊃q, p⊃r] (as the subject writes them,
`.or (.neg q) r` …); 2 `mp 0 1`. -/
def e_t2_06 : Entry :=
  { name := "PM.t2_06", hyps := []
    goal := Formula.imp (Formula.imp (.var 0) (.var 1))
              (Formula.imp (Formula.imp (.var 1) (.var 2)) (Formula.imp (.var 0) (.var 2)))
    steps := [.lem 3 [.var 0, .var 1, .var 2] [],
              .lem 2 [.or (.neg (.var 1)) (.var 2), .or (.neg (.var 0)) (.var 1), .or (.neg (.var 0)) (.var 2)] [],
              .mp 0 1] }

/-- lines: 0 `hyp 0`; 1 `hyp 1`; 2 `lem` t2_05 [a,b,c]; 3 `mp 1 2`; 4 `mp 0 3`. -/
def e_syl : Entry :=
  { name := "PM.syl", hyps := [Formula.imp (.var 0) (.var 1), Formula.imp (.var 1) (.var 2)]
    goal := Formula.imp (.var 0) (.var 2)
    steps := [.hyp 0, .hyp 1, .lem 3 [.var 0, .var 1, .var 2] [], .mp 1 2, .mp 0 3] }

/-- lines: 0 `hyp 0`; 1 `hyp 1`; 2 `lem` t2_06 [z,x,y]; 3 `mp 1 2`; 4 `lem` syl [a, x⊃y, z⊃y]
with premise lines [0, 3]. -/
def e_sylMid : Entry :=
  { name := "PM.sylMid"
    hyps := [Formula.imp (.var 0) (Formula.imp (.var 1) (.var 2)), Formula.imp (.var 3) (.var 1)]
    goal := Formula.imp (.var 0) (Formula.imp (.var 3) (.var 2))
    steps := [.hyp 0, .hyp 1, .lem 4 [.var 3, .var 1, .var 2] [], .mp 1 2,
              .lem 5 [.var 0, Formula.imp (.var 1) (.var 2), Formula.imp (.var 3) (.var 2)] [0, 3]] }

/-- ✱2·06 again, as one `lem` with the empty substitution (every letter stays itself). -/
def e_t2_06_id : Entry :=
  { name := "test.t2_06_id", hyps := []
    goal := Formula.imp (Formula.imp (.var 0) (.var 1))
              (Formula.imp (Formula.imp (.var 1) (.var 2)) (Formula.imp (.var 0) (.var 2)))
    steps := [.lem 4 [] []] }

def testLib : List Entry := [e_t2_01, e_t2_02, e_t2_04, e_t2_05, e_t2_06, e_syl, e_sylMid, e_t2_06_id]

theorem testLib_check : check testLib = true := by decide +kernel

theorem testLib_valid {α : Type} : ∀ e ∈ testLib, e.Valid α := check_sound testLib_check

/-! ## Closed theorems, one per entry: the pattern the generator follows

Each statement writes the formula out with `Formula.imp` etc. over explicit binders
`p q r : Formula α`; the proof is `check_sound_get` at the entry's index, the substitution
`sigmaOf [p, q, r] p` (binder order; the first binder as the unused default) and the premises as
`allDeriv_mem σ _ (And.intro h₁ (And.intro h₂ True.intro))` (`True.intro` for a schema).

What elaboration needed (Lean 4.36.0, measured by this file compiling, build script 0.1.0):
- `hi` as plain `(by decide)` works: the elaborator evaluates `i < testLib.length` (the list's
  spine only); `decide +kernel` was not needed there.
- no `show` and no type ascription: the application `check_sound_get h i hi σ prem` unfolds
  `Entry.Valid` to expose the `∀ σ`, and its result type `Deriv ((testLib[i]).goal.subst σ)` is
  accepted against the written-out statement by definitional unfolding (`testLib[i]`, `.goal`,
  `Formula.subst`, `sigmaOf`, `listGetD`).
- the premises as `allDeriv_mem _ _ (And.intro … True.intro)`, the list argument `_` inferred
  from the expected type. The anonymous constructor `⟨h₁, h₂, trivial⟩` was not tried (it reads
  the expected type with reducible unfolding only, and `AllDeriv` is not reducible).
- a wrong statement or a wrong premise is a type error (MustFail/ClosedWrongStatement.lean,
  MustFail/ClosedWrongPremise.lean, and MustFail/ClosedVar0.lean, a closed theorem claiming
  `Deriv p` for every `p` from a library whose check passes); a library that does not check makes
  `decide +kernel` fail (MustFail/Var0.lean).
-/

theorem c_t2_01 {α : Type} (p : Formula α) :
    Deriv (Formula.imp (Formula.imp p (.neg p)) (.neg p)) :=
  check_sound_get testLib_check 0 (by decide) (sigmaOf [p] p) (allDeriv_mem _ _ True.intro)

theorem c_t2_02 {α : Type} (p q : Formula α) :
    Deriv (Formula.imp q (Formula.imp p q)) :=
  check_sound_get testLib_check 1 (by decide) (sigmaOf [p, q] p) (allDeriv_mem _ _ True.intro)

theorem c_t2_04 {α : Type} (p q r : Formula α) :
    Deriv (Formula.imp (Formula.imp p (Formula.imp q r)) (Formula.imp q (Formula.imp p r))) :=
  check_sound_get testLib_check 2 (by decide) (sigmaOf [p, q, r] p) (allDeriv_mem _ _ True.intro)

theorem c_t2_05 {α : Type} (p q r : Formula α) :
    Deriv (Formula.imp (Formula.imp q r) (Formula.imp (Formula.imp p q) (Formula.imp p r))) :=
  check_sound_get testLib_check 3 (by decide) (sigmaOf [p, q, r] p) (allDeriv_mem _ _ True.intro)

theorem c_t2_06 {α : Type} (p q r : Formula α) :
    Deriv (Formula.imp (Formula.imp p q) (Formula.imp (Formula.imp q r) (Formula.imp p r))) :=
  check_sound_get testLib_check 4 (by decide) (sigmaOf [p, q, r] p) (allDeriv_mem _ _ True.intro)

theorem c_syl {α : Type} (p q r : Formula α)
    (h1 : Deriv (Formula.imp p q)) (h2 : Deriv (Formula.imp q r)) :
    Deriv (Formula.imp p r) :=
  check_sound_get testLib_check 5 (by decide) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ (And.intro h1 (And.intro h2 True.intro)))

theorem c_sylMid {α : Type} (a x y z : Formula α)
    (h : Deriv (Formula.imp a (Formula.imp x y))) (hz : Deriv (Formula.imp z x)) :
    Deriv (Formula.imp a (Formula.imp z y)) :=
  check_sound_get testLib_check 6 (by decide) (sigmaOf [a, x, y, z] a)
    (allDeriv_mem _ _ (And.intro h (And.intro hz True.intro)))

theorem c_t2_06_id {α : Type} (p q r : Formula α) :
    Deriv (Formula.imp (Formula.imp p q) (Formula.imp (Formula.imp q r) (Formula.imp p r))) :=
  check_sound_get testLib_check 7 (by decide) (sigmaOf [p, q, r] p) (allDeriv_mem _ _ True.intro)

/-! ## The closed theorems at the subject's two atom types -/

example (p q r : Formula Nat) : Deriv (Formula.imp (Formula.imp p q) (Formula.imp (Formula.imp q r) (Formula.imp p r))) :=
  c_t2_06 p q r
example (p q r : Formula String) : Deriv (Formula.imp (Formula.imp p q) (Formula.imp (Formula.imp q r) (Formula.imp p r))) :=
  c_t2_06 p q r

/-! ## Unit tests of the core's pieces (kernel evaluation) -/

example : Formula.beq (Formula.imp (.var 0) (.var 1)) (.or (.neg (.var 0)) (.var 1)) = true := by decide +kernel
example : Formula.beq (Formula.imp (.var 0) (.var 1)) (Formula.imp (.var 1) (.var 0)) = false := by decide +kernel
example : Formula.beq (.var 3) (.neg (.var 3)) = false := by decide +kernel
example : instOf [.var 5] 0 = .var 5 := rfl
example : instOf [.var 5] 1 = .var 1 := rfl
example : checkEntry [] e_t2_02 = true := by decide +kernel
-- an entry checked against a `prev` missing what it refers to fails
example : checkEntry [e_t2_01] e_t2_06 = false := by decide +kernel
-- not_deriv_var at the subject's two atom types
example : ¬ Deriv (Formula.var (0 : Nat)) := not_deriv_var 0
example : ¬ Deriv (Formula.var "p") := not_deriv_var "p"
-- Deriv.subst: the closed ✱2·02 at letters, substituted
example : Deriv ((Formula.imp (.var 1) (Formula.imp (.var 0) (.var 1))).subst (fun i => Formula.var (i + 7))) :=
  Deriv.subst _ (c_t2_02 (Formula.var 0) (Formula.var 1))

end DerivCertTests
