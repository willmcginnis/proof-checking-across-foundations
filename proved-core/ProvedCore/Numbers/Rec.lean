/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.9.0 (2026-12-23): arithmetic, characters and strings by con-leche's rules.
-/
import ProvedCore.Numbers.Steps
import ProvedCore.Numbers.Stored

/-!
# Structural recursion on `Nat`, one step of it, by the fragment's rules

Lean compiles a structural recursion to `Nat.brecOn`: a `Nat.rec` that carries the value at `n` and, in a tuple
(`PProd`), everything below. These lemmas say what one step costs: a number of head reductions that does not depend
on the number, and four definitional comparisons of types that do not depend on it either.
-/

namespace ProvedCore.Numbers

open Fragment hiding Infer Red DefEq DefEqLams DefEqIn
open Sw

variable [Switch]

/-! ## Names for the terms -/

abbrev cNat : Expr := .const "Nat" []
abbrev cZ : Expr := .const "Nat.zero" []
abbrev cS (a : Expr) : Expr := .app (.const "Nat.succ" []) a
abbrev app2 (f a b : Expr) : Expr := .app (.app f a) b
abbrev app3 (f a b c : Expr) : Expr := .app (.app (.app f a) b) c
abbrev app4 (f a b c d : Expr) : Expr := .app (.app (.app (.app f a) b) c) d
abbrev app5 (f a b c d e : Expr) : Expr := .app (.app (.app (.app (.app f a) b) c) d) e
abbrev L1 : Level := .succ .zero
/-- The level of the tuple that holds the values below, at a motive in `Type`. -/
abbrev Lm : Level := .max L1 L1

abbrev natRec (l : Level) (M z s n : Expr) : Expr := app4 (.const "Nat.rec" [l]) M z s n
abbrev pprodRec (l u v : Level) (P Q M m x : Expr) : Expr := app5 (.const "PProd.rec" [l, u, v]) P Q M m x
abbrev pmk (P Q p q : Expr) : Expr := app4 (.const "PProd.mk" [L1, Lm]) P Q p q
abbrev pprod (P Q : Expr) : Expr := app2 (.const "PProd" [L1, Lm]) P Q
abbrev below (M n : Expr) : Expr := app2 (.const "Nat.below" [L1]) M n
abbrev punit : Expr := .const "PUnit" [Lm]
abbrev unit : Expr := .const "PUnit.unit" [Lm]

/-- `Nat.below M n` unfolded. -/
abbrev belowR (M n : Expr) : Expr :=
  natRec (.succ Lm) (.lam cNat (.sort Lm)) punit
    (.lam cNat (.lam (.sort Lm) (pprod (.app (M.liftN 2) (.bvar 1)) (.bvar 0)))) n

/-- `Nat.brecOn.go M n F` unfolded: the value at `n` and everything below. -/
abbrev goR (M F n : Expr) : Expr :=
  natRec Lm (.lam cNat (pprod (.app (M.liftN 1) (.bvar 0)) (below (M.liftN 1) (.bvar 0))))
    (pmk (.app M cZ) punit (app2 F cZ unit) unit)
    (.lam cNat (.lam (pprod (.app (M.liftN 1) (.bvar 0)) (below (M.liftN 1) (.bvar 0)))
      (pmk (.app (M.liftN 2) (cS (.bvar 1))) (pprod (.app (M.liftN 2) (.bvar 1)) (below (M.liftN 2) (.bvar 1)))
        (app2 (F.liftN 2) (cS (.bvar 1)) (.bvar 0)) (.bvar 0)))) n

/-! ## What the environment must hold -/

/-- What the lemmas ask of `Nat`, its two constructors and its recursor, compared with what Lean's library stores (`Stored.lean`). -/
structure NatOk (env : Env) : Prop where
  ind : IsInd env "Nat" natIPs 0 natSort
  zero : IsConst env "Nat.zero" natIPs natC0T
  succ : IsConst env "Nat.succ" natIPs natC1T
  recr : IsRec env "Nat.rec" natRPs natRT 0 2 [("Nat.zero", 0, natR0), ("Nat.succ", 1, natR1)]

/-- `Nat`, the tuple `PProd` and `Nat.brecOn`: what a structural recursion on `Nat` compiles to. -/
structure RecOk (env : Env) : Prop extends NatOk env where
  pind : IsInd env "PProd" pprodIPs 2 pprodSort
  pmk : IsConst env "PProd.mk" pprodIPs pprodC0T
  prec : IsRec env "PProd.rec" pprodRPs pprodRT 2 1 [("PProd.mk", 2, pprodR0)]
  below : IsDef env "Nat.below" belowPs belowV
  go : IsDef env "Nat.brecOn.go" brecOnGoPs brecOnGoV
  brec : IsDef env "Nat.brecOn" brecOnPs brecOnV

/-- Unfold instantiations of a stored term at given arguments. -/
macro "inst_simp" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [betaApp_lam, betaApp_nil, betaApp_const, betaApp_app, inst_lift, Level.subst,
      Level.lookupLevel, List.lookup, liftN_zero, $ls,*])

/-- `inst_simp`, then `rfl` for what is left (a result still to be named). -/
macro "inst_eq" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (inst_simp [$ls,*]; try rfl))

variable {env : Env} {Γ : List Expr}

/-! ## `Nat.rec` -/

theorem natRec_zero (h : NatOk env) {l : Level} {M z s n : Expr} (hn : ERed env Γ n cZ) :
    ERed env Γ (natRec l M z s n) z := by
  refine IsRec.red (us := [l]) (usI := []) (usj := []) (ps' := []) (mids := [M, z, s]) (mps := []) (fs := [])
    (rhs := natR0) (nf := 0) h.recr h.ind h.zero (by simp) rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide)
    (bM := .app (M.liftN 1) (.bvar 0)) ?_ ?_ ?_ ?_ hn ?_ ?_
  · inst_simp [natRT, natRPs, Expr.piResidual]
  · intro φ; simp [natSort, natIPs, Level.subst]
  · intro φ; rfl
  · rfl
  · intro o p hp; simp at hp
  · inst_simp [natR0]

theorem natRec_succ (h : NatOk env) {l : Level} {M z s n a : Expr} (hn : ERed env Γ n (cS a)) :
    ERed env Γ (natRec l M z s n) (app2 s a (natRec l M z s a)) := by
  refine IsRec.red (us := [l]) (usI := []) (usj := []) (ps' := []) (mids := [M, z, s]) (mps := []) (fs := [a])
    (rhs := natR1) (nf := 1) h.recr h.ind h.succ (by simp) rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide)
    (bM := .app (M.liftN 1) (.bvar 0)) ?_ ?_ ?_ ?_ hn ?_ ?_
  · inst_simp [natRT, natRPs, Expr.piResidual]
  · intro φ; simp [natSort, natIPs, Level.subst]
  · intro φ; rfl
  · rfl
  · intro o p hp; simp at hp
  · inst_simp [natR1, natRPs]

/-! ## The first component of a tuple -/

/-- `PProd.rec` with the projection to the first component as its minor premise. -/
theorem fst_red (h : RecOk env) {l u v : Level} {P Q M A B x P' Q' p q : Expr}
    (hu : ∀ φ, Level.eval φ u = 1) (hv : ∀ φ, Level.eval φ v = 1)
    (hx : ERed env Γ x (pmk P' Q' p q)) (hP : EEq env Γ P' P) (hQ : EEq env Γ Q' Q) :
    ERed env Γ (pprodRec l u v P Q M (.lam A (.lam B (.bvar 1))) x) p := by
  have key : ERed env Γ (pprodRec l u v P Q M (.lam A (.lam B (.bvar 1))) x)
      (app2 (.lam A (.lam B (.bvar 1))) p q) := by
    refine IsRec.red (us := [l, u, v]) (usI := [u, v]) (usj := [L1, Lm]) (ps' := [P, Q])
      (mids := [M, .lam A (.lam B (.bvar 1))]) (mps := [P', Q']) (fs := [p, q])
      (rhs := pprodR0) (nf := 2) h.prec h.pind h.pmk (by simp) rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide)
      (bM := .app (M.liftN 1) (.bvar 0)) ?_ ?_ ?_ ?_ hx ?_ ?_
    · inst_simp [pprodRT, pprodRPs, Expr.piResidual]
    · intro φ
      have := hu φ; have := hv φ
      simp [pprodSort, pprodIPs, Level.subst, Level.lookupLevel, List.lookup]
      omega
    · intro φ; simp [hu φ, hv φ]
    · inst_simp [pprodC0T, pprodIPs, Expr.piResidual]
    · intro o p hp
      simp at hp
      rcases hp with rfl | rfl
      · exact hP o
      · exact hQ o
    · inst_simp [pprodR0, pprodRPs]
  exact .trans key (ered_beta [p, q] _ (by inst_simp []))

/-! ## `Nat.below` -/

theorem below_red (h : RecOk env) (M n : Expr) : ERed env Γ (below M n) (belowR M n) :=
  h.below.red [L1] rfl [M, n] (by inst_simp [belowV, belowPs])

theorem belowR_zero (h : RecOk env) {M n : Expr} (hn : ERed env Γ n cZ) :
    ERed env Γ (belowR M n) punit := natRec_zero h.toNatOk hn

theorem belowR_succ (h : RecOk env) {M n a : Expr} (hn : ERed env Γ n (cS a)) :
    ERed env Γ (belowR M n) (pprod (.app M a) (belowR M a)) := by
  refine .trans (natRec_succ h.toNatOk hn) ?_
  exact ered_beta [a, belowR M a] _ (by inst_simp [])

/-! ## The value at a number, taken out of the tuple -/

/-- `Q` is the type of everything below `n`: `Nat.below M n`, or its unfolding. -/
abbrev IsBelow (env : Env) (Γ : List Expr) (M n Q : Expr) : Prop := ERed env Γ Q (belowR M n)

theorem goR_zero (h : RecOk env) {l u v : Level} {P Q M A B F n Mt x : Expr}
    (hu : ∀ φ, Level.eval φ u = 1) (hv : ∀ φ, Level.eval φ v = 1)
    (hx : ERed env Γ x (goR M F n)) (hP : P = .app M n) (hQ : IsBelow env Γ M n Q) (hn : ERed env Γ n cZ) :
    ERed env Γ (pprodRec l u v P Q Mt (.lam A (.lam B (.bvar 1))) x) (app2 F cZ unit) := by
  subst hP
  refine fst_red h hu hv (.trans hx (natRec_zero h.toNatOk hn)) ?_ ?_
  · exact fun o => .app .refl (.symm (.redL (hn o) .refl))
  · exact EEq.redR (hQ.trans (belowR_zero h hn)) fun _ => .refl

theorem goR_succ (h : RecOk env) {l u v : Level} {P Q M A B F n a Mt x : Expr}
    (hu : ∀ φ, Level.eval φ u = 1) (hv : ∀ φ, Level.eval φ v = 1)
    (hx : ERed env Γ x (goR M F n)) (hP : P = .app M n) (hQ : IsBelow env Γ M n Q) (hn : ERed env Γ n (cS a)) :
    ERed env Γ (pprodRec l u v P Q Mt (.lam A (.lam B (.bvar 1))) x) (app2 F (cS a) (goR M F a)) := by
  subst hP
  have hgo : ERed env Γ (goR M F n) (pmk (.app M (cS a)) (pprod (.app M a) (below M a))
      (app2 F (cS a) (goR M F a)) (goR M F a)) := by
    refine .trans (natRec_succ h.toNatOk hn) ?_
    exact ered_beta [a, goR M F a] _ (by inst_simp [])
  refine fst_red h hu hv (.trans hx hgo) ?_ ?_
  · exact fun o => .app .refl (.symm (.redL (hn o) .refl))
  · exact EEq.redR (hQ.trans (belowR_succ h hn)) fun o => .app .refl (.redL (below_red h M a o) .refl)

/-! ## `Nat.brecOn` -/

theorem brecOn_zero (h : RecOk env) {M n F : Expr} (hn : ERed env Γ n cZ) :
    ERed env Γ (app3 (.const "Nat.brecOn" [L1]) M n F) (app2 F cZ unit) := by
  refine .trans (h.brec.red [L1] rfl [M, n, F] (by inst_eq [brecOnV, brecOnPs])) ?_
  exact goR_zero h (by simp) (by simp)
    (h.go.red [L1] rfl [M, n, F] (by inst_simp [brecOnGoV, brecOnGoPs])) rfl (below_red h M n) hn

theorem brecOn_succ (h : RecOk env) {M n F a : Expr} (hn : ERed env Γ n (cS a)) :
    ERed env Γ (app3 (.const "Nat.brecOn" [L1]) M n F) (app2 F (cS a) (goR M F a)) := by
  refine .trans (h.brec.red [L1] rfl [M, n, F] (by inst_eq [brecOnV, brecOnPs])) ?_
  exact goR_succ h (by simp) (by simp)
    (h.go.red [L1] rfl [M, n, F] (by inst_simp [brecOnGoV, brecOnGoPs])) rfl (below_red h M n) hn

end ProvedCore.Numbers
