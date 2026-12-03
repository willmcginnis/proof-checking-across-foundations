import Star9Cert
import Star9CertTests.Lib

/-!
# Star9CertTests.Scope (star9-certificates)

Well-scopedness of certificate entries, checked for the 28 entries of `lib9` (added after a
review). Nothing here is used by the core: `check9`, `Deriv9` and `check9_sound` are unchanged,
and `check9` does NOT test scope (it accepts, for example, a goal with a real variable outside the
entry's `vars`, `MustFail/LcGenTwin.lean`, and a `taut` step at a matrix with a dangling index,
`MustFail/ScopeLc.lean`). What `check9_sound` and the fidelity package's `link` give for such
entries is stated in the design record (not published); this
file adds a separate, decidable test and proves the library passes it.

An entry `e` is well scoped when, with `Γ := e.vars ++ (the eigenvariables z of e's gen steps)`:

- its goal has no dangling bound index (`lcAt 0`) and every real variable of the goal is in
  `e.vars` (the declared context; eigenvariables do not count here);
- every formula and matrix a step carries has no dangling bound index at its own level (axiom
  matrices, `mp`'s `q` and `prop`'s images at level 0; the bodies of `ex1`, `ex2`, `gen` at level
  1; a `lem` substitution's proposition images at 0 and function images at 1), and every real
  variable in it, and every variable a step names (`ex1`'s `x`, `ex2`'s `x`, `y`, `gen`'s `z`, a
  `lem` substitution's variable images), is in `Γ`;
- every line the entry's steps compute (`runLines9`, unchanged, over `libP` and the entries
  before it) has no dangling bound index and every real variable of it in `Γ`; an entry whose
  lines do not compute is not well scoped.

Arity needs no test: in `Mx` a proposition letter is `lt k` (no argument) and a function letter is
`ap k t` (exactly one), and the two are separate namespaces in `Subst` and in the fidelity
package's `Rho`, so no letter can be applied at two arities.

`libScopedP P` is the test over parts `P`: `strict` tests both the real variables (`fvOk`) and the
bound indices (`lcOk`); the two mocks relax one each (`fvAny`, `lcAny`), so that each must-fail
fixture `MustFail/ScopeFv.lean`, `MustFail/ScopeLc.lean` is shown to fail for its one defect.
-/

namespace Star9CertTests.Scope
open Star9Cert
open DerivCert (boolOf)

/-- the two tests of the scope check; a mock turns one off -/
structure Parts where
  fvOk : Bool   -- test that every real variable is in scope
  lcOk : Bool   -- test that no bound index dangles

def strict : Parts := ⟨true, true⟩
def fvAny : Parts := { strict with fvOk := false }
def lcAny : Parts := { strict with lcOk := false }

/-- `n` is in scope `Γ` (or the variable test is off) -/
def inScope (P : Parts) (Γ : List Nat) (n : Nat) : Bool := !P.fvOk || memB n Γ

def tmOk (P : Parts) (Γ : List Nat) (k : Nat) : Tm → Bool
  | .fv n => inScope P Γ n
  | .bv i => !P.lcOk || Nat.blt i k

def mxOk (P : Parts) (Γ : List Nat) (k : Nat) : Mx → Bool
  | .lt _ => true
  | .ap _ t => tmOk P Γ k t
  | .neg a => mxOk P Γ k a
  | .or a b => mxOk P Γ k a && mxOk P Γ k b

def fmOk (P : Parts) (Γ : List Nat) : Nat → Fm → Bool
  | k, .el m => mxOk P Γ k m
  | k, .all φ => fmOk P Γ (k + 1) φ
  | k, .ex φ => fmOk P Γ (k + 1) φ

def mxsOk (P : Parts) (Γ : List Nat) (k : Nat) : List Mx → Bool
  | [] => true
  | m :: l => mxOk P Γ k m && mxsOk P Γ k l

def namesOk (P : Parts) (Γ : List Nat) : List Nat → Bool
  | [] => true
  | n :: l => inScope P Γ n && namesOk P Γ l

/-- the eigenvariable a step binds, if it is a `gen` -/
def stepGen : Step9 → List Nat
  | .taut _ => []
  | .add _ _ => []
  | .perm _ _ => []
  | .assoc _ _ _ => []
  | .sum _ _ _ => []
  | .ex1 _ _ => []
  | .ex2 _ _ _ => []
  | .mp _ _ _ => []
  | .gen _ _ z => [z]
  | .lem _ _ => []
  | .prop _ _ => []

/-- the eigenvariables of the steps -/
def genVars : List Step9 → List Nat
  | [] => []
  | s :: l => stepGen s ++ genVars l

/-- what a step carries is well scoped in `Γ` -/
def stepOk (P : Parts) (Γ : List Nat) : Step9 → Bool
  | .taut p => mxOk P Γ 0 p
  | .add p q => mxOk P Γ 0 p && mxOk P Γ 0 q
  | .perm p q => mxOk P Γ 0 p && mxOk P Γ 0 q
  | .assoc p q r => mxOk P Γ 0 p && mxOk P Γ 0 q && mxOk P Γ 0 r
  | .sum p q r => mxOk P Γ 0 p && mxOk P Γ 0 q && mxOk P Γ 0 r
  | .ex1 φ x => fmOk P Γ 1 φ && inScope P Γ x
  | .ex2 φ x y => fmOk P Γ 1 φ && inScope P Γ x && inScope P Γ y
  | .mp _ _ q => fmOk P Γ 0 q
  | .gen _ φ z => fmOk P Γ 1 φ && inScope P Γ z
  | .lem _ σ => mxsOk P Γ 0 σ.props && mxsOk P Γ 1 σ.funs && namesOk P Γ σ.vars
  | .prop _ σ => mxsOk P Γ 0 σ

def stepsOk (P : Parts) (Γ : List Nat) : List Step9 → Bool
  | [] => true
  | s :: l => stepOk P Γ s && stepsOk P Γ l

/-- every computed line is well scoped in `Γ` -/
def linesOk (P : Parts) (Γ : List Nat) : List (Fm × List Nat) → Bool
  | [] => true
  | a :: l => fmOk P Γ 0 a.1 && linesOk P Γ l

/-- one entry, given the propositional library and the ✱9 entries before it -/
def entryScoped (P : Parts) (libP : List DerivCert.Entry) (prev : List Entry9) (e : Entry9) : Bool :=
  fmOk P e.vars 0 e.goal && stepsOk P (e.vars ++ genVars e.steps) e.steps &&
    boolOf (runLines9 libP prev [] e.steps) (linesOk P (e.vars ++ genVars e.steps))

def scopedFrom (P : Parts) (libP : List DerivCert.Entry) (prev : List Entry9) : List Entry9 → Bool
  | [] => true
  | e :: rest => entryScoped P libP prev e && scopedFrom P libP (prev ++ [e]) rest

/-- the scope test over parts `P` (`libScopedP strict` is the test; the others are mocks) -/
def libScopedP (P : Parts) (libP : List DerivCert.Entry) (lib : List Entry9) : Bool := scopedFrom P libP [] lib

/-- the scope test -/
def libScoped (libP : List DerivCert.Entry) (lib : List Entry9) : Bool := libScopedP strict libP lib

/-- **All 28 entries of `lib9` are well scoped**: each goal has no dangling bound index and its real
variables are among the entry's `vars`; every step's data and every computed line has no dangling
bound index and its real variables among `vars` and the entry's eigenvariables. -/
theorem lib9_scoped : libScoped libP lib9 = true := by decide +kernel

/-! ## Controls on the test itself -/

/-- an entry `check9` accepts with a real variable (9) outside its `vars` (as `MustFail/ScopeFv.lean`) -/
def undeclaredFv : Entry9 where
  name := "scope.fv"
  vars := []
  goal := .all (.el (.or (.neg (.ap 1 (.fv 9))) (.or (.ap 0 (.bv 0)) (.ap 1 (.fv 9)))))
  steps := [.add (.ap 0 (.fv 7)) (.ap 1 (.fv 9)),
    .gen 0 (.el (.or (.neg (.ap 1 (.fv 9))) (.or (.ap 0 (.bv 0)) (.ap 1 (.fv 9))))) 7]

/-- an entry `check9` accepts with a dangling bound index (as `MustFail/ScopeLc.lean`) -/
def danglingIndex : Entry9 where
  name := "scope.lc"
  vars := []
  goal := .el (Mx.imp (.or (.ap 0 (.bv 0)) (.ap 0 (.bv 0))) (.ap 0 (.bv 0)))
  steps := [.taut (.ap 0 (.bv 0))]

theorem undeclaredFv_checks : check9 DerivCert.lib [undeclaredFv] = true := by decide +kernel
theorem danglingIndex_checks : check9 DerivCert.lib [danglingIndex] = true := by decide +kernel
theorem undeclaredFv_rejected : libScoped DerivCert.lib [undeclaredFv] = false := by decide +kernel
theorem danglingIndex_rejected : libScoped DerivCert.lib [danglingIndex] = false := by decide +kernel
-- each mock relaxes its own test only: it accepts the fixture with that defect, and still rejects
-- the fixture with the other one
theorem fvAny_accepts : libScopedP fvAny DerivCert.lib [undeclaredFv] = true := by decide +kernel
theorem fvAny_rejects : libScopedP fvAny DerivCert.lib [danglingIndex] = false := by decide +kernel
theorem lcAny_accepts : libScopedP lcAny DerivCert.lib [danglingIndex] = true := by decide +kernel
theorem lcAny_rejects : libScopedP lcAny DerivCert.lib [undeclaredFv] = false := by decide +kernel
-- the honest test library `lib9T` (Lib.lean) is well scoped too (a positive control off `lib9`)
theorem lib9T_scoped : libScoped DerivCert.lib lib9T = true := by decide +kernel

end Star9CertTests.Scope
