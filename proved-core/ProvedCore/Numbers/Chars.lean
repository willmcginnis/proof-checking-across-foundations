/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.9.0 (2026-12-23): arithmetic, characters and strings by con-leche's rules.
-/
import ProvedCore.Numbers.Ops

/-!
# Characters: `Char.ofNat n` at a valid code, by the fragment's rules

A string literal is `String.ofList` of a list of `Char.ofNat n` (`Strings.lean`), and `Char.ofNat n` first decides
whether `n` is a valid code: `n < 0xD800`, or `0xDFFF < n` and `n < 0x110000`. The decision is a chain of `Nat.ble`
on numbers up to 1,114,112. `charOfNat_red`: for every valid `n`, `Char.ofNat n` head-reduces to the character with that
code (`Char.mk` of it, with the validity proof the chain builds). `natLe_red`, `natLt_red`: the same for `Nat.decLe` and
`Nat.decLt` on any two numbers, both answers.
-/

namespace ProvedCore.Numbers

open Fragment hiding Infer Red DefEq DefEqLams DefEqIn
open Sw

variable [Switch]

variable {env : Env} {Γ : List Expr}

/-! ## The terms -/

abbrev fTrue : Expr := .const "Bool.true" []
abbrev fFalse : Expr := .const "Bool.false" []
/-- `a ≤ b`, `a < b` on numbers, as the library writes them. -/
abbrev leE (a b : Expr) : Expr := app4 (.const "LE.le" [.zero]) cNat (.const "instLENat" []) a b
abbrev ltE (a b : Expr) : Expr := app4 (.const "LT.lt" [.zero]) cNat (.const "instLTNat" []) a b
abbrev eqBool (a b : Expr) : Expr := app3 (.const "Eq" [L1]) cBool a b
abbrev isTrueE (P h : Expr) : Expr := app2 (.const "Decidable.isTrue" []) P h
abbrev isFalseE (P h : Expr) : Expr := app2 (.const "Decidable.isFalse" []) P h
abbrev notE (P : Expr) : Expr := .app (.const "Not" []) P
abbrev andE (P Q : Expr) : Expr := app2 (.const "And" []) P Q
abbrev orE (P Q : Expr) : Expr := app2 (.const "Or" []) P Q
/-- The literal `n` where the library writes `n : Nat`. -/
abbrev ofNatE (n : Nat) : Expr := app3 (.const "OfNat.ofNat" [.zero]) cNat (numLit n) (.app (.const "instOfNatNat" []) (numLit n))

/-! ## What the environment must hold -/

structure DecOk (env : Env) : Prop extends BleOk env where
  bind : IsInd env "Bool" boolIPs 0 boolSort
  btrue : IsConst env "Bool.true" boolIPs boolC1T
  bfalse : IsConst env "Bool.false" boolIPs boolC0T
  brecr : IsRec env "Bool.rec" boolRPs boolRT 0 2 [("Bool.false", 0, boolR0), ("Bool.true", 0, boolR1)]
  bcases : IsDef env "Bool.casesOn" boolCasesPs boolCasesV
  bdm : IsDef env "Bool.decEq.match_1" boolDecEqMatchPs boolDecEqMatchV
  bd : IsDef env "Bool.decEq" boolDecEqPs boolDecEqV
  bdi : IsDef env "instDecidableEqBool" instDecEqBoolPs instDecEqBoolV
  dind : IsInd env "Decidable" decIPs 1 decSort
  dfalse : IsConst env "Decidable.isFalse" decIPs decC0T
  dtrue : IsConst env "Decidable.isTrue" decIPs decC1T
  drecr : IsRec env "Decidable.rec" decRPs decRT 1 2 [("Decidable.isFalse", 1, decR0), ("Decidable.isTrue", 1, decR1)]
  dcases : IsDef env "Decidable.casesOn" decCasesPs decCasesV
  dite : IsDef env "dite" ditePs diteV
  leInd : IsInd env "LE" leIPs 1 leSort
  leMk : IsConst env "LE.mk" leIPs leC0T
  leRec : IsRec env "LE.rec" leRPs leRT 1 1 [("LE.mk", 1, leR0)]
  leLe : IsDef env "LE.le" leLePs leLeV
  leInst : IsDef env "instLENat" instLENatPs instLENatV
  ltInd : IsInd env "LT" ltIPs 1 ltSort
  ltMk : IsConst env "LT.mk" ltIPs ltC0T
  ltRec : IsRec env "LT.rec" ltRPs ltRT 1 1 [("LT.mk", 1, ltR0)]
  ltLt : IsDef env "LT.lt" ltLtPs ltLtV
  ltInst : IsDef env "instLTNat" instLTNatPs instLTNatV
  natLt : IsDef env "Nat.lt" natLtPs natLtV
  decLe : IsDef env "Nat.decLe" decLePs decLeV
  decLt : IsDef env "Nat.decLt" decLtPs decLtV

structure CharOk (env : Env) : Prop extends DecOk env, MulOk env where
  dm : IsDef env "instDecidableAnd.match_1" decAndMatchPs decAndMatchV
  dand : IsDef env "instDecidableAnd" decAndPs decAndV
  dor : IsDef env "instDecidableOr" decOrPs decOrV
  valid : IsDef env "Nat.isValidChar" isValidCharPs isValidCharV
  aux : IsDef env "Char.ofNatAux" charOfNatAuxPs charOfNatAuxV
  char : IsDef env "Char.ofNat" charOfNatPs charOfNatV

/-! ## Truth values -/

abbrev boolCases (l : Level) (M b f t : Expr) : Expr := app4 (.const "Bool.casesOn" [l]) M b f t

theorem boolCases_red (h : DecOk env) {l : Level} {M b f t : Expr} {v : Bool} (hb : ERed env Γ b (boolE v)) :
    ERed env Γ (boolCases l M b f t) (if v then t else f) := by
  refine .trans (h.bcases.red [l] rfl [M, b, f, t] (r := app4 (.const "Bool.rec" [l]) M f t b)
    (by inst_eq [boolCasesV, boolCasesPs])) ?_
  cases v
  · refine IsRec.red (us := [l]) (usI := []) (usj := []) (ps' := []) (mids := [M, f, t]) (mps := []) (fs := [])
      (rhs := boolR0) (nf := 0) h.brecr h.bind h.bfalse (by simp) rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide)
      (bM := .app (M.liftN 1) (.bvar 0)) ?_ ?_ ?_ ?_ hb ?_ ?_
    · inst_simp [boolRT, boolRPs, Expr.piResidual]
    · intro φ; simp [boolSort, boolIPs, Level.subst]
    · intro φ; rfl
    · rfl
    · intro o p hp; simp at hp
    · inst_simp [boolR0]
  · refine IsRec.red (us := [l]) (usI := []) (usj := []) (ps' := []) (mids := [M, f, t]) (mps := []) (fs := [])
      (rhs := boolR1) (nf := 0) h.brecr h.bind h.btrue (by simp) rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide)
      (bM := .app (M.liftN 1) (.bvar 0)) ?_ ?_ ?_ ?_ hb ?_ ?_
    · inst_simp [boolRT, boolRPs, Expr.piResidual]
    · intro φ; simp [boolSort, boolIPs, Level.subst]
    · intro φ; rfl
    · rfl
    · intro o p hp; simp at hp
    · inst_simp [boolR1]

/-! ## Decisions -/

/-- `D`, a decision of `P`, head-reduces to `isTrue` or `isFalse` with the proof `p`, of `P` or something equal to it. -/
def IsDec (env : Env) (Γ : List Expr) (D P : Expr) (v : Bool) (p : Expr) : Prop :=
  ∃ P', ERed env Γ D (if v then isTrueE P' p else isFalseE P' p) ∧ EEq env Γ P' P

theorem IsDec.red {D D' P p : Expr} {v : Bool} (h : ERed env Γ D D') : IsDec env Γ D' P v p → IsDec env Γ D P v p :=
  fun ⟨P', h1, h2⟩ => ⟨P', h.trans h1, h2⟩

theorem decRec_red (h : DecOk env) {l : Level} {P M D f t p : Expr} {v : Bool} (hD : IsDec env Γ D P v p) :
    ERed env Γ (app5 (.const "Decidable.rec" [l]) P M f t D) (.app (if v then t else f) p) := by
  obtain ⟨P', h1, h2⟩ := hD
  have hs : ∀ φ, 1 ≤ Level.eval φ (decSort.subst decIPs []) := by intro φ; simp [decSort, decIPs, Level.subst]
  cases v
  · refine IsRec.red (us := [l]) (usI := []) (usj := []) (ps' := [P]) (mids := [M, f, t]) (mps := [P']) (fs := [p])
      (rhs := decR0) (nf := 1) h.drecr h.dind h.dfalse (by simp) rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide)
      (bM := .app (M.liftN 1) (.bvar 0)) ?_ hs ?_ ?_ h1 ?_ ?_
    · inst_simp [decRT, decRPs, Expr.piResidual]
    · intro φ; rfl
    · inst_simp [decC0T, decIPs, Expr.piResidual]
    · intro o q hq; simp at hq; subst hq; exact h2 o
    · inst_eq [decR0, decRPs]
  · refine IsRec.red (us := [l]) (usI := []) (usj := []) (ps' := [P]) (mids := [M, f, t]) (mps := [P']) (fs := [p])
      (rhs := decR1) (nf := 1) h.drecr h.dind h.dtrue (by simp) rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide)
      (bM := .app (M.liftN 1) (.bvar 0)) ?_ hs ?_ ?_ h1 ?_ ?_
    · inst_simp [decRT, decRPs, Expr.piResidual]
    · intro φ; rfl
    · inst_simp [decC1T, decIPs, Expr.piResidual]
    · intro o q hq; simp at hq; subst hq; exact h2 o
    · inst_eq [decR1, decRPs]

abbrev decCases (l : Level) (P M D f t : Expr) : Expr := app5 (.const "Decidable.casesOn" [l]) P M D f t

theorem decCases_red (h : DecOk env) {l : Level} {P M D f t p : Expr} {v : Bool} (hD : IsDec env Γ D P v p) :
    ERed env Γ (decCases l P M D f t) (.app (if v then t else f) p) := by
  refine .trans (h.dcases.red [l] rfl [P, M, D, f, t] (by inst_eq [decCasesV, decCasesPs])) ?_
  refine .trans (decRec_red h hD) ?_
  cases v <;> exact ered_beta [_] _ (by inst_eq [])

theorem dite_red (h : DecOk env) {A P D t f p : Expr} {v : Bool} (hD : IsDec env Γ D P v p) :
    ERed env Γ (app5 (.const "dite" [L1]) A P D t f) (.app (if v then t else f) p) :=
  .trans (h.dite.red [L1] rfl [A, P, D, t, f] (r := decCases L1 P (.lam (.app (.const "Decidable" []) P) (A.liftN 1)) D f t)
    (by inst_eq [diteV, ditePs])) (decCases_red h hD)

/-- The proof `Bool.decEq` gives that a truth value is `true`, or that it is not. -/
def boolProof : Bool → Expr
  | true => app2 (.const "rfl" [L1]) cBool fTrue
  | false => .lam (eqBool fFalse fTrue) (app4 (.const "Bool.noConfusion" [.zero]) (.const "False" []) fFalse fTrue (.bvar 0))

theorem decEqTrue (h : DecOk env) {b : Expr} {v : Bool} (hb : ERed env Γ b (boolE v)) :
    IsDec env Γ (app2 (.const "instDecidableEqBool" []) b fTrue) (eqBool b fTrue) v (boolProof v) := by
  refine ⟨eqBool (boolE v) fTrue, ?_, fun o => .app (.app .refl (.symm (.redL (hb o) .refl))) .refl⟩
  refine .trans (h.bdi.red [] rfl [b, fTrue] (r := app2 (.const "Bool.decEq" []) b fTrue) (by inst_eq [instDecEqBoolV])) ?_
  refine .trans (h.bd.red [] rfl [b, fTrue] (by inst_eq [boolDecEqV])) ?_
  refine .trans (h.bdm.red [L1] rfl [_, _, _, _, _, _, _] (by inst_eq [boolDecEqMatchV, boolDecEqMatchPs])) ?_
  refine .trans (boolCases_red h hb) ?_
  cases v
  · exact .trans (boolCases_red h (v := true) .refl) (ered_beta [_] _ (by inst_eq [boolE, boolProof]))
  · exact .trans (boolCases_red h (v := true) .refl) (ered_beta [_] _ (by inst_eq [boolE, boolProof]))

/-- The proof `Nat.decLe a b` gives. -/
def leProof (a b : Expr) (v : Bool) : Expr :=
  app3 (.const (if v then "Nat.le_of_ble_eq_true" else "Nat.not_le_of_not_ble_eq_true") []) a b (boolProof v)

/-- `Nat.decLe` at two numbers. -/
theorem natLe_red (h : DecOk env) {a b : Expr} {m n : Nat} (ha : IsNum env Γ a m) (hb : IsNum env Γ b n) :
    IsDec env Γ (app2 (.const "Nat.decLe" []) a b) (leE a b) (Nat.ble m n) (leProof a b (Nat.ble m n)) := by
  refine ⟨leE a b, ?_, fun _ => .refl⟩
  refine .trans (h.decLe.red [] rfl [a, b] (by inst_eq [decLeV])) ?_
  refine .trans (dite_red h (decEqTrue h (ble_red h.toBleOk ha hb))) ?_
  cases Nat.ble m n <;> exact ered_beta [_] _ (by inst_eq [leProof, boolProof])

/-- The type of a relation on numbers. -/
abbrev relTy : Expr := .pi cNat (.pi cNat (.sort .zero))

/-- `a ≤ b` unfolds to `Nat.le a b`. -/
theorem leE_red (h : DecOk env) (a b : Expr) : ERed env Γ (leE a b) (app2 (.const "Nat.le" []) a b) := by
  refine .trans (h.leLe.red [.zero] rfl [_, _, _, _] (by inst_eq [leLeV, leLePs])) ?_
  refine ERed.app (ERed.app ?_ a) b
  refine .trans (b := app4 (.const "LE.rec" [.imax L1 (.imax L1 L1), .zero]) cNat
      (.lam (.app (.const "LE" [.zero]) cNat) relTy) (.lam relTy (.bvar 0)) (.const "instLENat" [])) .refl ?_
  refine .trans (IsRec.red (us := [.imax L1 (.imax L1 L1), .zero]) (usI := [.zero]) (usj := [.zero]) (ps' := [cNat])
    (mids := [.lam (.app (.const "LE" [.zero]) cNat) relTy, .lam relTy (.bvar 0)])
    (mps := [cNat]) (fs := [.const "Nat.le" []]) (rhs := leR0) (nf := 1) h.leRec h.leInd h.leMk (by simp) rfl rfl rfl
    rfl rfl rfl rfl (by decide) (by decide) (bM := .app (.lam (.app (.const "LE" [.zero]) cNat) relTy) (.bvar 0))
    ?_ ?_ ?_ ?_ (h.leInst.red [] rfl [] (by inst_eq [instLENatV])) ?_
    (r := .app (.lam relTy (.bvar 0)) (.const "Nat.le" [])) ?_) (ered_beta [_] _ (by inst_eq []))
  · inst_eq [leRT, leRPs, Expr.piResidual]
  · intro φ; simp [leSort, leIPs, Level.subst, Level.lookupLevel]
  · intro φ; simp
  · inst_simp [leC0T, leIPs, Expr.piResidual]
  · intro o p hp; simp at hp; subst hp; exact .refl
  · inst_eq [leR0, leRPs]

/-- `a < b` unfolds to `Nat.le (a + 1) b`. -/
theorem ltE_red (h : DecOk env) (a b : Expr) : ERed env Γ (ltE a b) (app2 (.const "Nat.le" []) (cS a) b) := by
  refine .trans (h.ltLt.red [.zero] rfl [_, _, _, _] (by inst_eq [ltLtV, ltLtPs])) ?_
  refine .trans (b := app2 (.const "Nat.lt" []) a b) (ERed.app (ERed.app ?_ a) b)
    (h.natLt.red [] rfl [a, b] (by inst_eq [natLtV]))
  refine .trans (b := app4 (.const "LT.rec" [.imax L1 (.imax L1 L1), .zero]) cNat
      (.lam (.app (.const "LT" [.zero]) cNat) relTy) (.lam relTy (.bvar 0)) (.const "instLTNat" [])) .refl ?_
  refine .trans (IsRec.red (us := [.imax L1 (.imax L1 L1), .zero]) (usI := [.zero]) (usj := [.zero]) (ps' := [cNat])
    (mids := [.lam (.app (.const "LT" [.zero]) cNat) relTy, .lam relTy (.bvar 0)])
    (mps := [cNat]) (fs := [.const "Nat.lt" []]) (rhs := ltR0) (nf := 1) h.ltRec h.ltInd h.ltMk (by simp) rfl rfl rfl
    rfl rfl rfl rfl (by decide) (by decide) (bM := .app (.lam (.app (.const "LT" [.zero]) cNat) relTy) (.bvar 0))
    ?_ ?_ ?_ ?_ (h.ltInst.red [] rfl [] (by inst_eq [instLTNatV])) ?_
    (r := .app (.lam relTy (.bvar 0)) (.const "Nat.lt" [])) ?_) (ered_beta [_] _ (by inst_eq []))
  · inst_eq [ltRT, ltRPs, Expr.piResidual]
  · intro φ; simp [ltSort, ltIPs, Level.subst, Level.lookupLevel]
  · intro φ; simp
  · inst_simp [ltC0T, ltIPs, Expr.piResidual]
  · intro o p hp; simp at hp; subst hp; exact .refl
  · inst_eq [ltR0, ltRPs]

/-- `Nat.decLt` at two numbers. -/
theorem natLt_red (h : DecOk env) {a b : Expr} {m n : Nat} (ha : IsNum env Γ a m) (hb : IsNum env Γ b n) :
    IsDec env Γ (app2 (.const "Nat.decLt" []) a b) (ltE a b) (Nat.ble (m + 1) n) (leProof (cS a) b (Nat.ble (m + 1) n)) := by
  refine .red (h.decLt.red [] rfl [a, b] (by inst_eq [decLtV])) ?_
  obtain ⟨P', h1, h2⟩ := natLe_red h (.succ .refl ha : IsNum env Γ (cS a) (m + 1)) hb
  refine ⟨leE (cS a) b, ?_, EEq.redL (leE_red h _ _) (EEq.redR (ltE_red h _ _) fun _ => .refl)⟩
  refine .trans (h.decLe.red [] rfl [cS a, b] (by inst_eq [decLeV])) ?_
  refine .trans (dite_red h (decEqTrue h (ble_red h.toBleOk (.succ .refl ha : IsNum env Γ (cS a) (m + 1)) hb))) ?_
  cases Nat.ble (m + 1) n <;> exact ered_beta [_] _ (by inst_eq [leProof, boolProof])

/-! ## `And`, `Or` of decisions -/

theorem decMatch_red (h : CharOk env) {P M D t f p : Expr} {v : Bool} (hD : IsDec env Γ D P v p) :
    ERed env Γ (app5 (.const "instDecidableAnd.match_1" [L1]) P M D t f) (.app (if v then t else f) p) := by
  refine .trans (h.dm.red [L1] rfl [P, M, D, t, f] (by inst_eq [decAndMatchV, decAndMatchPs])) ?_
  refine .trans (decCases_red h.toDecOk hD) ?_
  cases v <;> exact ered_beta [_] _ (by inst_eq [])

theorem decAnd_red (h : CharOk env) {P Q D₁ D₂ p q : Expr} (h₁ : IsDec env Γ D₁ P true p) (h₂ : IsDec env Γ D₂ Q true q) :
    IsDec env Γ (app4 (.const "instDecidableAnd" []) P Q D₁ D₂) (andE P Q) true (app4 (.const "And.intro" []) P Q p q) := by
  refine ⟨andE P Q, ?_, fun _ => .refl⟩
  refine .trans (h.dand.red [] rfl [P, Q, D₁, D₂] (by inst_eq [decAndV])) ?_
  refine .trans (decMatch_red h h₁) (.trans (ered_beta [_] _ (by inst_eq [])) ?_)
  exact .trans (decMatch_red h h₂) (ered_beta [_] _ (by inst_eq []))

theorem decOr_left (h : CharOk env) {P Q D₁ D₂ p : Expr} (h₁ : IsDec env Γ D₁ P true p) :
    IsDec env Γ (app4 (.const "instDecidableOr" []) P Q D₁ D₂) (orE P Q) true (app3 (.const "Or.inl" []) P Q p) := by
  refine ⟨orE P Q, ?_, fun _ => .refl⟩
  refine .trans (h.dor.red [] rfl [P, Q, D₁, D₂] (by inst_eq [decOrV])) ?_
  exact .trans (decMatch_red h h₁) (ered_beta [_] _ (by inst_eq []))

theorem decOr_right (h : CharOk env) {P Q D₁ D₂ p q : Expr} (h₁ : IsDec env Γ D₁ P false p)
    (h₂ : IsDec env Γ D₂ Q true q) :
    IsDec env Γ (app4 (.const "instDecidableOr" []) P Q D₁ D₂) (orE P Q) true (app3 (.const "Or.inr" []) P Q q) := by
  refine ⟨orE P Q, ?_, fun _ => .refl⟩
  refine .trans (h.dor.red [] rfl [P, Q, D₁, D₂] (by inst_eq [decOrV])) ?_
  refine .trans (decMatch_red h h₁) (.trans (ered_beta [_] _ (by inst_eq [])) ?_)
  exact .trans (decMatch_red h h₂) (ered_beta [_] _ (by inst_eq []))

/-! ## Characters -/

theorem succChain_num : ∀ n, IsNum env Γ (succChain n) n
  | 0 => .zero .refl
  | n + 1 => .succ .refl (succChain_num n)

omit [Switch] in
theorem succChain_inst (a : Expr) (k : Nat) : ∀ n, (succChain n).inst a k = succChain n
  | 0 => rfl
  | n + 1 => by simp only [succChain, Expr.inst_app, Expr.inst_const, succChain_inst a k n]

omit [Switch] in
theorem succChain_instL (ps : List Name) (ls : List Level) : ∀ n, (succChain n).instL ps ls = succChain n
  | 0 => rfl
  | n + 1 => by simp only [succChain, Expr.instL_app, Expr.instL_const, List.map_nil, succChain_instL ps ls n]

omit [Switch] in
/-- A literal's term is closed. -/
theorem numLit_inst (a : Expr) (k n : Nat) : (numLit n).inst a k = numLit n := by
  rw [numLit]
  split
  · simp only [Expr.inst_app, Expr.inst_const, succChain_inst, numLit_inst a k (n / 257)]
  · exact succChain_inst a k n
termination_by n
decreasing_by omega

omit [Switch] in
theorem numLit_instL (ps : List Name) (ls : List Level) (n : Nat) : (numLit n).instL ps ls = numLit n := by
  rw [numLit]
  split
  · simp only [Expr.instL_app, Expr.instL_const, List.map_nil, succChain_instL, numLit_instL ps ls (n / 257)]
  · exact succChain_instL ps ls n
termination_by n
decreasing_by omega

/-- The reader's term for the literal `n` stands for `n`. -/
theorem numLit_num (h : MulOk env) (n : Nat) : IsNum env Γ (numLit n) n := by
  rw [numLit]
  split
  · have ih := numLit_num h (n / 257)
    have := add_num (Γ := Γ) h.toAddOk (mul_num h (succChain_num 257) ih) (succChain_num (n % 257))
    rwa [Nat.div_add_mod] at this
  · exact succChain_num n
termination_by n
decreasing_by omega

theorem ofNatE_num (h : MulOk env) (n : Nat) : IsNum env Γ (ofNatE n) n :=
  .red (ofNat_red h.toOfNatOk _) (numLit_num h n)

/-- The two ways a code is valid, as the library writes them. -/
abbrev lowE (a : Expr) : Expr := ltE a (ofNatE 55296)
abbrev highE (a : Expr) : Expr := andE (ltE (ofNatE 57343) a) (ltE a (ofNatE 1114112))

/-- The proof of validity that `Char.ofNat a` builds, for a term `a` that stands for `n`. -/
def validProof (a : Expr) (n : Nat) : Expr :=
  if n < 55296 then app3 (.const "Or.inl" []) (lowE a) (highE a) (leProof (cS a) (ofNatE 55296) true)
  else app3 (.const "Or.inr" []) (lowE a) (highE a)
    (app4 (.const "And.intro" []) (ltE (ofNatE 57343) a) (ltE a (ofNatE 1114112))
      (leProof (cS (ofNatE 57343)) a true) (leProof (cS a) (ofNatE 1114112) true))

/-- The character with the code `a`, given a proof `p` that it is valid: `Char.ofNatAux a p` unfolded. -/
abbrev charE (a p : Expr) : Expr :=
  app2 (.const "Char.mk" []) (.app (.const "UInt32.ofBitVec" []) (app3 (.const "BitVec.ofNatLT" []) (ofNatE 32) a
    (app2 (.const "Char.ofNatAux._private_1" []) a p))) p

/-- **For every valid code `n`** (`n < 0xD800`, or `0xDFFF < n` and `n < 0x110000`) and every term `a` that stands for it,
`Char.ofNat a` head-reduces to the character with code `a`. -/
theorem charOfNat_red (h : CharOk env) {a : Expr} {n : Nat} (ha : IsNum env Γ a n) (hv : n.isValidChar) :
    ERed env Γ (.app (.const "Char.ofNat" []) a) (charE a (validProof a n)) := by
  have hm := h.toMulOk
  have hd := h.toDecOk
  have low := natLt_red hd ha (ofNatE_num hm 55296)
  have key : IsDec env Γ (app4 (.const "instDecidableOr" []) (lowE a) (highE a)
      (app2 (.const "Nat.decLt" []) a (ofNatE 55296))
      (app4 (.const "instDecidableAnd" []) (ltE (ofNatE 57343) a) (ltE a (ofNatE 1114112))
        (app2 (.const "Nat.decLt" []) (ofNatE 57343) a) (app2 (.const "Nat.decLt" []) a (ofNatE 1114112))))
      (orE (lowE a) (highE a)) true (validProof a n) := by
    unfold validProof
    split
    · next hn =>
      rw [Nat.ble_eq_true_of_le (by omega : n + 1 ≤ 55296)] at low
      exact decOr_left h low
    · next hn =>
      have hv' : 57343 < n ∧ n < 1114112 := by
        rcases hv with hv | hv
        · exact absurd hv hn
        · exact hv
      have e : Nat.ble (n + 1) 55296 = false := by
        rw [Bool.eq_false_iff]; intro hb; have := Nat.le_of_ble_eq_true hb; omega
      have h1 := natLt_red hd (ofNatE_num hm 57343) ha
      have h2 := natLt_red hd ha (ofNatE_num hm 1114112)
      rw [Nat.ble_eq_true_of_le (by omega : 57343 + 1 ≤ n)] at h1
      rw [Nat.ble_eq_true_of_le (by omega : n + 1 ≤ 1114112)] at h2
      rw [e] at low
      exact decOr_right h low (decAnd_red h h1 h2)
  obtain ⟨P', k1, k2⟩ := key
  have key' : IsDec env Γ _ (.app (.const "Nat.isValidChar" []) a) true (validProof a n) :=
    ⟨P', k1, EEq.redR (h.valid.red [] rfl [a] (by inst_eq [isValidCharV, numLit_inst, numLit_instL])) k2⟩
  refine .trans (h.char.red [] rfl [a] (by inst_eq [charOfNatV, numLit_inst, numLit_instL])) ?_
  refine .trans (dite_red hd key') ?_
  refine .trans (ered_beta [_] _ (by inst_eq [])) ?_
  exact h.aux.red [] rfl [a, validProof a n] (by inst_eq [charOfNatAuxV, numLit_inst, numLit_instL])

end ProvedCore.Numbers
