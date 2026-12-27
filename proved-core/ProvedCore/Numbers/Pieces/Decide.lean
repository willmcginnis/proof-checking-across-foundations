/-
SPDX-License-Identifier: MIT OR Apache-2.0
Shared by the files on eight operations on numbers, `Nat.div` to `Nat.xor`.
-/
import ProvedCore.Numbers.Chars
import ProvedCore.Numbers.Pieces.Stored

/-!
# Decisions, in Lean 4.34.1's library and in Lean 4.36.0's

`Nat.div`, `Nat.mod`, `Nat.gcd` and `Nat.bitwise` are the same terms in both versions. What they decide with is not: in
Lean 4.34.1 `Decidable P` has the constructors `isTrue` and `isFalse`; in Lean 4.36.0 it is a structure, a truth value and a
proof that it reflects `P`. **This file is the only place where the two versions differ.** `LeansVersion` says which one an
environment has; what it stores is `LeOk` (for `≤` and `<`), `IteOk` (and `if … then … else` without the proof), `EqOk` (and
`=` on `Nat` and `Bool`), `DecideOk` (and `Decidable.decide`), each with the one before it in it.

What the theorems on the operations use, for either version:

* `dite_le`, `dite_lt`, `dite_natEq`, `dite_boolEq`, `ite_le`, `ite_boolEq`: `dite`/`ite` on a decision of the library
  reduces to the branch that ordinary arithmetic chooses (`dite` with some proof, which nothing looks at);
* `decide_natEq`, `decide_boolEq`: `Decidable.decide` of one reduces to its truth value;
* `boolRec_red`: `Bool.rec` at a truth value.
-/

namespace ProvedCore.Numbers

open Fragment

variable [Switch]

variable {env : Env} {Γ : List Expr}

/-- The two versions of Lean's library that this package knows. -/
inductive LeansVersion
  | v4_34_1
  | v4_36_0

/-! ## What the environment must hold -/

/-- `Bool`, its constructors and its recursor. -/
structure BoolOk (env : Env) : Prop where
  bind : IsInd env "Bool" boolIPs 0 boolSort
  btrue : IsConst env "Bool.true" boolIPs boolC1T
  bfalse : IsConst env "Bool.false" boolIPs boolC0T
  brecr : IsRec env "Bool.rec" boolRPs boolRT 0 2 [("Bool.false", 0, boolR0), ("Bool.true", 0, boolR1)]

/-- `≤` and `<` on `Nat`, down to `Nat.le`. -/
structure OrderOk (env : Env) : Prop where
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

/-- Lean 4.36.0's decisions of `≤` and `<` on `Nat`. (Lean 4.34.1's: `DecOk`, Chars.lean.) -/
structure DecOk36 (env : Env) : Prop extends BleOk env, BoolOk env, OrderOk env where
  bcases : IsDef env "Bool.casesOn" boolCasesPs boolCasesV
  dind : IsInd env "Decidable" dec36IPs 1 dec36Sort
  dmk : IsConst env "Decidable.intro" dec36IPs dec36C0T
  drecr : IsRec env "Decidable.rec" dec36RPs dec36RT 1 1 [("Decidable.intro", 2, dec36R0)]
  decide : IsDef env "Decidable.decide" decide36Ps decide36V
  dite : IsDef env "dite" dite36Ps dite36V
  decLe : IsDef env "Nat.decLe" decLe36Ps decLe36V
  decLt : IsDef env "Nat.decLt" decLtPs decLtV

structure IteOk34 (env : Env) : Prop extends DecOk env where
  ite : IsDef env "ite" itePs iteV
structure IteOk36 (env : Env) : Prop extends DecOk36 env where
  ite : IsDef env "ite" ite36Ps ite36V

structure EqOk34 (env : Env) : Prop extends IteOk34 env, BeqOk env where
  nem : IsDef env "Nat.decEq.match_1" natDecEqMatchPs natDecEqMatchV
  ne : IsDef env "Nat.decEq" natDecEqPs natDecEqV
  nei : IsDef env "instDecidableEqNat" instDecEqNatPs instDecEqNatV
structure EqOk36 (env : Env) : Prop extends IteOk36 env, BeqOk env where
  ne : IsDef env "Nat.decEq" natDecEq36Ps natDecEq36V
  nei : IsDef env "instDecidableEqNat" instDecEqNatPs instDecEqNatV
  bnot : IsDef env "Bool.not" boolNotPs boolNotV
  bandm : IsDef env "Bool.Internal.and.match_1" boolAndMatch36Ps boolAndMatch36V
  bbeq : IsDef env "Bool.beq" boolBeq36Ps boolBeq36V
  bd : IsDef env "Bool.decEq" boolDecEq36Ps boolDecEq36V
  bdi : IsDef env "instDecidableEqBool" instDecEqBoolPs instDecEqBoolV

structure DecideOk34 (env : Env) : Prop extends EqOk34 env where
  decide : IsDef env "Decidable.decide" decidePs decideV

/-- **What deciding `≤` and `<` on `Nat` reads**, of the version `w`: `dite`, `Nat.decLe`, `Nat.decLt` and what they unfold to. -/
def LeOk : LeansVersion → Env → Prop
  | .v4_34_1 => DecOk
  | .v4_36_0 => DecOk36
/-- `LeOk`, and `ite`. -/
def IteOk : LeansVersion → Env → Prop
  | .v4_34_1 => IteOk34
  | .v4_36_0 => IteOk36
/-- `IteOk`, and the decisions of `=` on `Nat` and on `Bool`. -/
def EqOk : LeansVersion → Env → Prop
  | .v4_34_1 => EqOk34
  | .v4_36_0 => EqOk36
/-- `EqOk`, and `Decidable.decide` (in Lean 4.36.0 a part of the rest). -/
def DecideOk : LeansVersion → Env → Prop
  | .v4_34_1 => DecideOk34
  | .v4_36_0 => EqOk36

variable {w : LeansVersion}

omit [Switch] in
theorem IteOk.le (h : IteOk w env) : LeOk w env := match w, h with
  | .v4_34_1, h => IteOk34.toDecOk h
  | .v4_36_0, h => IteOk36.toDecOk36 h
omit [Switch] in
theorem EqOk.ite (h : EqOk w env) : IteOk w env := match w, h with
  | .v4_34_1, h => EqOk34.toIteOk34 h
  | .v4_36_0, h => EqOk36.toIteOk36 h
omit [Switch] in
theorem EqOk.beq (h : EqOk w env) : BeqOk env := match w, h with
  | .v4_34_1, h => EqOk34.toBeqOk h
  | .v4_36_0, h => EqOk36.toBeqOk h
omit [Switch] in
theorem DecideOk.eq (h : DecideOk w env) : EqOk w env := match w, h with
  | .v4_34_1, h => DecideOk34.toEqOk34 h
  | .v4_36_0, h => h
omit [Switch] in
theorem LeOk.bool (h : LeOk w env) : BoolOk env := match w, h with
  | .v4_34_1, h => ⟨DecOk.bind h, DecOk.btrue h, DecOk.bfalse h, DecOk.brecr h⟩
  | .v4_36_0, h => DecOk36.toBoolOk h

/-! ## `Bool.rec`, `Bool.casesOn` -/

theorem boolRec_red (h : BoolOk env) {l : Level} {M f t b : Expr} {v : Bool} (hb : ERed env Γ b (boolE v)) :
    ERed env Γ (app4 (.const "Bool.rec" [l]) M f t b) (if v then t else f) := by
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

/-! ## Lean 4.36.0's decisions -/

/-- `D`, a decision of `P`, head-reduces to `Decidable.intro P' b q` with `P'` equal to `P` and `b` the truth value `v`. -/
def IsDec36 (env : Env) (Γ : List Expr) (D P : Expr) (v : Bool) : Prop :=
  ∃ P' b q, ERed env Γ D (app3 (.const "Decidable.intro" []) P' b q) ∧ EEq env Γ P' P ∧ ERed env Γ b (boolE v)

theorem decide36_red (h : DecOk36 env) {P D : Expr} {v : Bool} (hD : IsDec36 env Γ D P v) :
    ERed env Γ (app2 (.const "Decidable.decide" []) P D) (boolE v) := by
  obtain ⟨P', b, q, h1, h2, h3⟩ := hD
  refine .trans (h.decide.red [] rfl [P, D] (by inst_eq [decide36V])) ?_
  refine .trans (IsRec.red (us := [L1]) (usI := []) (usj := []) (ps' := [P])
    (mids := [.lam (.app (.const "Decidable" []) P) cBool,
      .lam cBool (.lam (app2 (.const "Bool.Reflects" []) (.bvar 0) (P.liftN 1)) (.bvar 1))])
    (mps := [P']) (fs := [b, q]) (rhs := dec36R0) (nf := 2) h.drecr h.dind h.dmk (by simp) rfl rfl rfl rfl rfl rfl rfl
    (by decide) (by decide) (bM := .app (.lam (.app (.const "Decidable" []) (P.liftN 1)) cBool) (.bvar 0)) ?_ ?_ ?_ ?_ h1 ?_ rfl) ?_
  · inst_simp [dec36RT, dec36RPs, Expr.piResidual]
  · intro φ; simp [dec36Sort, dec36IPs, Level.subst]
  · intro φ; rfl
  · inst_simp [dec36C0T, dec36IPs, Expr.piResidual]
  · intro o r hr; simp at hr; subst hr; exact h2 o
  · refine .trans (b := b) ?_ h3
    exact fun o => by
      have := @red_betaApp _ o env Γ [b, q] (.lam cBool (.lam (app2 (.const "Bool.Reflects" []) (.bvar 0) (P.liftN 1)) (.bvar 1)))
      simpa [dec36R0, dec36RPs, betaApp_lam, betaApp_nil, betaApp_const, betaApp_app, inst_lift, liftN_zero] using this

theorem dite36_red (h : DecOk36 env) {A P D t f : Expr} {v : Bool} (hD : IsDec36 env Γ D P v) :
    ∃ p, ERed env Γ (app5 (.const "dite" [L1]) A P D t f) (.app (if v then t else f) p) := by
  refine ⟨app2 (.const "Decidable.reflects_decide" []) P D, ?_⟩
  refine .trans (h.dite.red [L1] rfl [A, P, D, t, f] (by inst_eq [dite36V, dite36Ps])) ?_
  refine .trans (ERed.app (h.bcases.red [L1] rfl [_, _, _, _] (by inst_eq [boolCasesV, boolCasesPs])) _) ?_
  exact ERed.app (boolRec_red h.toBoolOk (decide36_red h hD)) _

theorem natLe36 (h : DecOk36 env) {a b : Expr} {m n : Nat} (ha : IsNum env Γ a m) (hb : IsNum env Γ b n) :
    IsDec36 env Γ (app2 (.const "Nat.decLe" []) a b) (leE a b) (Nat.ble m n) :=
  ⟨_, _, _, h.decLe.red [] rfl [a, b] (r := app3 (.const "Decidable.intro" []) (leE a b) (app2 (.const "Nat.ble" []) a b)
    (app2 (.const "Nat.decLe._proof_1" []) a b)) (by inst_eq [decLe36V]), fun _ => .refl, ble_red h.toBleOk ha hb⟩

/-- As `leE_red` (Chars.lean), of either version. -/
theorem leE_red' (h : OrderOk env) (a b : Expr) : ERed env Γ (leE a b) (app2 (.const "Nat.le" []) a b) := by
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

/-- As `ltE_red` (Chars.lean), of either version. -/
theorem ltE_red' (h : OrderOk env) (a b : Expr) : ERed env Γ (ltE a b) (app2 (.const "Nat.le" []) (cS a) b) := by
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

theorem natLt36 (h : DecOk36 env) {a b : Expr} {m n : Nat} (ha : IsNum env Γ a m) (hb : IsNum env Γ b n) :
    IsDec36 env Γ (app2 (.const "Nat.decLt" []) a b) (ltE a b) (Nat.ble (m + 1) n) := by
  refine ⟨leE (cS a) b, app2 (.const "Nat.ble" []) (cS a) b, app2 (.const "Nat.decLe._proof_1" []) (cS a) b, ?_,
    EEq.redL (leE_red' h.toOrderOk _ _) (EEq.redR (ltE_red' h.toOrderOk _ _) fun _ => .refl),
    ble_red h.toBleOk (.succ .refl ha) hb⟩
  refine .trans (h.decLt.red [] rfl [a, b] (r := app2 (.const "Nat.decLe" []) (cS a) b) (by inst_eq [decLtV])) ?_
  exact h.decLe.red [] rfl [cS a, b] (by inst_eq [decLe36V])

/-- `x = y` on `Nat`, as the library writes it. -/
abbrev eqNat (a b : Expr) : Expr := app3 (.const "Eq" [L1]) cNat a b

theorem natEq36 (h : EqOk36 env) {a b : Expr} {m n : Nat} (ha : IsNum env Γ a m) (hb : IsNum env Γ b n) :
    IsDec36 env Γ (app2 (.const "instDecidableEqNat" []) a b) (eqNat a b) (Nat.beq m n) := by
  refine ⟨eqNat a b, app2 (.const "Nat.beq" []) a b, app2 (.const "Nat.decEq._proof_1" []) a b, ?_, fun _ => .refl,
    beq_red h.toBeqOk ha hb⟩
  refine .trans (h.nei.red [] rfl [a, b] (r := app2 (.const "Nat.decEq" []) a b) (by inst_eq [instDecEqNatV])) ?_
  exact h.ne.red [] rfl [a, b] (by inst_eq [natDecEq36V])

/-- `Bool.not` at a truth value, in either version. -/
theorem boolNot_red (h : BoolOk env) (hn : IsDef env "Bool.not" boolNotPs boolNotV) {x : Expr} {u : Bool}
    (hx : ERed env Γ x (boolE u)) : ERed env Γ (.app (.const "Bool.not" []) x) (boolE (!u)) := by
  refine .trans (hn.red [] rfl [x] (by inst_eq [boolNotV])) ?_
  refine .trans (boolRec_red h hx) ?_
  cases u <;> exact .refl

theorem boolEq36 (h : EqOk36 env) {x y : Expr} {u v : Bool} (hx : ERed env Γ x (boolE u)) (hy : ERed env Γ y (boolE v)) :
    IsDec36 env Γ (app2 (.const "instDecidableEqBool" []) x y) (eqBool x y) (u == v) := by
  refine ⟨eqBool x y, app2 (.const "Bool.beq" []) x y, app2 (.const "Bool.decEq._proof_1" []) x y, ?_, fun _ => .refl, ?_⟩
  · refine .trans (h.bdi.red [] rfl [x, y] (r := app2 (.const "Bool.decEq" []) x y) (by inst_eq [instDecEqBoolV])) ?_
    exact h.bd.red [] rfl [x, y] (by inst_eq [boolDecEq36V])
  · refine .trans (h.bbeq.red [] rfl [x, y] (by inst_eq [boolBeq36V])) ?_
    refine .trans (h.bandm.red [L1] rfl [_, _, _, _] (by inst_eq [boolAndMatch36V, boolAndMatch36Ps])) ?_
    refine .trans (h.bcases.red [L1] rfl [_, _, _, _] (by inst_eq [boolCasesV, boolCasesPs])) ?_
    refine .trans (boolRec_red h.toBoolOk hy) ?_
    cases v
    · refine .trans (ered_beta [_] _ (r := .app (.const "Bool.not" []) x) (by inst_eq [])) ?_
      have := boolNot_red h.toBoolOk h.bnot hx
      cases u <;> exact this
    · refine .trans (ered_beta [_] _ (r := x) (by inst_eq [])) ?_
      cases u <;> exact hx

/-! ## Lean 4.34.1's decisions, beside Chars.lean -/

theorem ite34_red (h : IteOk34 env) {A P D t f p : Expr} {v : Bool} (hD : IsDec env Γ D P v p) :
    ERed env Γ (app5 (.const "ite" [L1]) A P D t f) (if v then t else f) := by
  refine .trans (h.ite.red [L1] rfl [A, P, D, t, f] (r := decCases L1 P (.lam (.app (.const "Decidable" []) P) (A.liftN 1)) D
    (.lam (notE P) (f.liftN 1)) (.lam P (t.liftN 1))) (by inst_eq [iteV, itePs])) ?_
  refine .trans (decCases_red h.toDecOk hD) ?_
  cases v <;> exact ered_beta [_] _ (by inst_eq [])

/-- The proof that `Nat.decEq a b` gives. -/
def natEqProof (a b : Expr) (v : Bool) : Expr :=
  app3 (.const (if v then "Nat.eq_of_beq_eq_true" else "Nat.ne_of_beq_eq_false") []) a b
    (app2 (.const "Eq.refl" [L1]) cBool (app2 (.const "Nat.beq" []) a b))

theorem natEq34 (h : EqOk34 env) {a b : Expr} {m n : Nat} (ha : IsNum env Γ a m) (hb : IsNum env Γ b n) :
    ∃ p, IsDec env Γ (app2 (.const "instDecidableEqNat" []) a b) (eqNat a b) (Nat.beq m n) p := by
  refine ⟨natEqProof a b (Nat.beq m n), eqNat a b, ?_, fun _ => .refl⟩
  refine .trans (h.nei.red [] rfl [a, b] (r := app2 (.const "Nat.decEq" []) a b) (by inst_eq [instDecEqNatV])) ?_
  refine .trans (h.ne.red [] rfl [a, b] (by inst_eq [natDecEqV])) ?_
  refine .trans (h.nem.red [L1] rfl [_, _, _, _] (by inst_eq [natDecEqMatchV, natDecEqMatchPs])) ?_
  refine .trans (ERed.app (ered_beta [_] _ (by inst_eq [])) _) ?_
  refine .trans (ERed.app (boolCases_red h.toDecOk (beq_red h.toBeqOk ha hb)) _) ?_
  cases Nat.beq m n <;> exact ered_beta [_] _ (by inst_eq [natEqProof])

/-- The proof that `Bool.decEq` gives. -/
def boolEqProof (u v : Bool) : Expr :=
  if u == v then app2 (.const "rfl" [L1]) cBool (boolE u)
  else .lam (eqBool (boolE u) (boolE v)) (app4 (.const "Bool.noConfusion" [.zero]) (.const "False" []) (boolE u) (boolE v) (.bvar 0))

theorem boolEq34 (h : DecOk env) {x y : Expr} {u v : Bool} (hx : ERed env Γ x (boolE u)) (hy : ERed env Γ y (boolE v)) :
    ∃ p, IsDec env Γ (app2 (.const "instDecidableEqBool" []) x y) (eqBool x y) (u == v) p := by
  refine ⟨boolEqProof u v, eqBool (boolE u) (boolE v), ?_,
    fun o => .app (.app .refl (.symm (.redL (hx o) .refl))) (.symm (.redL (hy o) .refl))⟩
  refine .trans (h.bdi.red [] rfl [x, y] (r := app2 (.const "Bool.decEq" []) x y) (by inst_eq [instDecEqBoolV])) ?_
  refine .trans (h.bd.red [] rfl [x, y] (by inst_eq [boolDecEqV])) ?_
  refine .trans (h.bdm.red [L1] rfl [_, _, _, _, _, _, _] (by inst_eq [boolDecEqMatchV, boolDecEqMatchPs])) ?_
  refine .trans (boolCases_red h hx) ?_
  cases u <;> refine .trans (boolCases_red h hy) ?_ <;> cases v <;>
    exact ered_beta [_] _ (by inst_eq [boolE, boolEqProof])

/-! ## For either version -/

theorem dite_le (h : LeOk w env) {A t f a b : Expr} {m n : Nat} (ha : IsNum env Γ a m) (hb : IsNum env Γ b n) :
    ∃ p, ERed env Γ (app5 (.const "dite" [L1]) A (leE a b) (app2 (.const "Nat.decLe" []) a b) t f)
      (.app (if m ≤ n then t else f) p) := by
  have e : (if m ≤ n then t else f) = if Nat.ble m n then t else f := by simp
  rw [e]
  match w, h with
  | .v4_34_1, h => exact ⟨_, dite_red h (natLe_red h ha hb)⟩
  | .v4_36_0, h => exact dite36_red h (natLe36 h ha hb)

theorem dite_lt (h : LeOk w env) {A t f a b : Expr} {m n : Nat} (ha : IsNum env Γ a m) (hb : IsNum env Γ b n) :
    ∃ p, ERed env Γ (app5 (.const "dite" [L1]) A (ltE a b) (app2 (.const "Nat.decLt" []) a b) t f)
      (.app (if m < n then t else f) p) := by
  have e : (if m < n then t else f) = if Nat.ble (m + 1) n then t else f := by simp [Nat.succ_le_iff]
  rw [e]
  match w, h with
  | .v4_34_1, h => exact ⟨_, dite_red h (natLt_red h ha hb)⟩
  | .v4_36_0, h => exact dite36_red h (natLt36 h ha hb)

theorem dite_natEq (h : EqOk w env) {A t f a b : Expr} {m n : Nat} (ha : IsNum env Γ a m) (hb : IsNum env Γ b n) :
    ∃ p, ERed env Γ (app5 (.const "dite" [L1]) A (eqNat a b) (app2 (.const "instDecidableEqNat" []) a b) t f)
      (.app (if m = n then t else f) p) := by
  have e : (if m = n then t else f) = if Nat.beq m n then t else f := by simp
  rw [e]
  match w, h with
  | .v4_34_1, h => obtain ⟨p, hp⟩ := natEq34 h ha hb; exact ⟨p, dite_red (EqOk34.toIteOk34 h).toDecOk hp⟩
  | .v4_36_0, h => exact dite36_red (EqOk36.toIteOk36 h).toDecOk36 (natEq36 h ha hb)

theorem dite_boolEq (h : EqOk w env) {A t f x y : Expr} {u v : Bool} (hx : ERed env Γ x (boolE u))
    (hy : ERed env Γ y (boolE v)) :
    ∃ p, ERed env Γ (app5 (.const "dite" [L1]) A (eqBool x y) (app2 (.const "instDecidableEqBool" []) x y) t f)
      (.app (if u = v then t else f) p) := by
  have e : (if u = v then t else f) = if (u == v) then t else f := by simp
  rw [e]
  match w, h with
  | .v4_34_1, h => obtain ⟨p, hp⟩ := boolEq34 (EqOk34.toIteOk34 h).toDecOk hx hy; exact ⟨p, dite_red (EqOk34.toIteOk34 h).toDecOk hp⟩
  | .v4_36_0, h => exact dite36_red (EqOk36.toIteOk36 h).toDecOk36 (boolEq36 h hx hy)

/-- In Lean 4.36.0 `ite` is `dite` with two branches that do not look at the proof. -/
theorem ite36_red (h : IteOk36 env) {A P D t f : Expr} {v : Bool} (hD : IsDec36 env Γ D P v) :
    ERed env Γ (app5 (.const "ite" [L1]) A P D t f) (if v then t else f) := by
  refine .trans (h.ite.red [L1] rfl [A, P, D, t, f] (r := app5 (.const "dite" [L1]) A P D (.lam P (t.liftN 1))
    (.lam (notE P) (f.liftN 1))) (by inst_eq [ite36V, ite36Ps])) ?_
  obtain ⟨p, hp⟩ := dite36_red h.toDecOk36 (A := A) (t := .lam P (t.liftN 1)) (f := .lam (notE P) (f.liftN 1)) hD
  refine .trans hp ?_
  cases v <;> exact ered_beta [_] _ (by inst_eq [])

theorem ite_le (h : IteOk w env) {A t f a b : Expr} {m n : Nat} (ha : IsNum env Γ a m) (hb : IsNum env Γ b n) :
    ERed env Γ (app5 (.const "ite" [L1]) A (leE a b) (app2 (.const "Nat.decLe" []) a b) t f) (if m ≤ n then t else f) := by
  have e : (if m ≤ n then t else f) = if Nat.ble m n then t else f := by simp
  rw [e]
  match w, h with
  | .v4_34_1, h => exact ite34_red h (natLe_red (IteOk34.toDecOk h) ha hb)
  | .v4_36_0, h => exact ite36_red h (natLe36 (IteOk36.toDecOk36 h) ha hb)

theorem ite_boolEq (h : EqOk w env) {A t f x y : Expr} {u v : Bool} (hx : ERed env Γ x (boolE u))
    (hy : ERed env Γ y (boolE v)) :
    ERed env Γ (app5 (.const "ite" [L1]) A (eqBool x y) (app2 (.const "instDecidableEqBool" []) x y) t f)
      (if u = v then t else f) := by
  have e : (if u = v then t else f) = if (u == v) then t else f := by simp
  rw [e]
  match w, h with
  | .v4_34_1, h => obtain ⟨p, hp⟩ := boolEq34 (EqOk34.toIteOk34 h).toDecOk hx hy; exact ite34_red (EqOk34.toIteOk34 h) hp
  | .v4_36_0, h => exact ite36_red (EqOk36.toIteOk36 h) (boolEq36 h hx hy)

theorem decide34_red (h : DecideOk34 env) {P D p : Expr} {v : Bool} (hD : IsDec env Γ D P v p) :
    ERed env Γ (app2 (.const "Decidable.decide" []) P D) (boolE v) := by
  refine .trans (h.decide.red [] rfl [P, D] (by inst_eq [decideV])) ?_
  refine .trans (decCases_red h.toDecOk hD) ?_
  cases v <;> exact ered_beta [_] _ (by inst_eq [boolE])

theorem decide_natEq (h : DecideOk w env) {a b : Expr} {m n : Nat} (ha : IsNum env Γ a m) (hb : IsNum env Γ b n) :
    ERed env Γ (app2 (.const "Decidable.decide" []) (eqNat a b) (app2 (.const "instDecidableEqNat" []) a b))
      (boolE (decide (m = n))) := by
  have e : decide (m = n) = Nat.beq m n := by rw [Bool.eq_iff_iff]; simp
  rw [e]
  match w, h with
  | .v4_34_1, h => obtain ⟨p, hp⟩ := natEq34 (DecideOk34.toEqOk34 h) ha hb; exact decide34_red h hp
  | .v4_36_0, h => exact decide36_red (EqOk36.toIteOk36 h).toDecOk36 (natEq36 h ha hb)

theorem decide_boolEq (h : DecideOk w env) {x y : Expr} {u v : Bool} (hx : ERed env Γ x (boolE u))
    (hy : ERed env Γ y (boolE v)) :
    ERed env Γ (app2 (.const "Decidable.decide" []) (eqBool x y) (app2 (.const "instDecidableEqBool" []) x y))
      (boolE (u == v)) := by
  match w, h with
  | .v4_34_1, h => obtain ⟨p, hp⟩ := boolEq34 (DecideOk34.toEqOk34 h).toDecOk hx hy; exact decide34_red h hp
  | .v4_36_0, h => exact decide36_red (EqOk36.toIteOk36 h).toDecOk36 (boolEq36 h hx hy)

end ProvedCore.Numbers
