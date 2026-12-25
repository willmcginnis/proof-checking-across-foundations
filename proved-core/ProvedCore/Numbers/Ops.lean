/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.9.0 (2026-12-23): arithmetic, characters and strings by con-leche's rules.
-/
import ProvedCore.Numbers.Rec

/-!
# The operations on numbers of any size, by the fragment's rules

`IsNum env Γ t n`: the term `t` head-reduces to `n` constructors, layer by layer. A numeral of a file, a `Nat.succ`
chain, a sum of numerals: all are `IsNum`, at the number they stand for. Then, by induction on the number, for all
numbers: `Nat.ble`, `Nat.beq` reduce to the constructor of `Bool` that ordinary arithmetic gives, and `Nat.add`,
`Nat.mul`, `Nat.sub`, `Nat.pred` of `IsNum` terms are `IsNum` at the number ordinary arithmetic gives.
-/

namespace ProvedCore.Numbers

open Fragment hiding Infer Red DefEq DefEqLams DefEqIn
open Sw

variable [Switch]

variable {env : Env} {Γ : List Expr}

/-- `t` head-reduces to a `Nat.succ` of something that does, `n` times, and then to `Nat.zero`. -/
inductive IsNum (env : Env) (Γ : List Expr) : Expr → Nat → Prop
  | zero {t : Expr} : ERed env Γ t cZ → IsNum env Γ t 0
  | succ {t a : Expr} {n : Nat} : ERed env Γ t (cS a) → IsNum env Γ a n → IsNum env Γ t (n + 1)

theorem IsNum.red {t t' : Expr} {n : Nat} (h : ERed env Γ t t') : IsNum env Γ t' n → IsNum env Γ t n
  | .zero h' => .zero (h.trans h')
  | .succ h' hn => .succ (h.trans h') hn

/-- **Two terms that stand for one number are definitionally equal.** -/
theorem IsNum.defEq {a : Expr} {n : Nat} (ha : IsNum env Γ a n) : ∀ {b : Expr}, IsNum env Γ b n → EEq env Γ a b := by
  induction ha with
  | zero ha => intro b hb; cases hb with
    | zero hb => exact .redL ha (.redR hb fun _ => .refl)
  | succ ha _ ih => intro b hb; cases hb with
    | succ hb hn => exact .redL ha (.redR hb fun o => .app .refl (ih hn o))

/-- The constructor of `Bool` for a truth value. -/
def boolE (b : Bool) : Expr := .const (if b then "Bool.true" else "Bool.false") []

/-- The motive of a two-argument operation's recursion: `fun _ : Nat => Nat → C`. -/
abbrev motC (C : Expr) : Expr := .lam cNat (.pi cNat C)

/-- The recursive call, as the compiled definitions write it: the first component of the tuple of values below. -/
abbrev recCall (C a x : Expr) : Expr :=
  pprodRec (.imax L1 L1) L1 Lm (.app (motC C) a) (belowR (motC C) a)
    (.lam (pprod (.app (motC C) a) (belowR (motC C) a)) (.app (motC C) (a.liftN 1)))
    (.lam (.app (motC C) a) (.lam (belowR (motC C) (a.liftN 1)) (.bvar 1))) x

theorem recCall_zero (h : RecOk env) {C F a : Expr} (ha : ERed env Γ a cZ) :
    ERed env Γ (recCall C a (goR (motC C) F a)) (app2 F cZ unit) :=
  goR_zero h (by simp) (by simp) .refl rfl .refl ha

theorem recCall_succ (h : RecOk env) {C F a a' : Expr} (ha : ERed env Γ a (cS a')) :
    ERed env Γ (recCall C a (goR (motC C) F a)) (app2 F (cS a') (goR (motC C) F a')) :=
  goR_succ h (by simp) (by simp) .refl rfl .refl ha

theorem ERed.app {f f' : Expr} (h : ERed env Γ f f') (a : Expr) : ERed env Γ (.app f a) (.app f' a) :=
  fun o => .appFn (h o)

/-! ## `Nat.casesOn` and the compiled matches -/

abbrev casesOn (l : Level) (M n z s : Expr) : Expr := app4 (.const "Nat.casesOn" [l]) M n z s

/-- `Nat.casesOn`, stored. -/
structure CasesOk (env : Env) : Prop extends RecOk env where
  cases : IsDef env "Nat.casesOn" casesOnPs casesOnV

theorem casesOn_red (h : CasesOk env) (l : Level) (M n z s : Expr) :
    ERed env Γ (casesOn l M n z s)
      (natRec l M z (.lam cNat (.lam (.app (M.liftN 1) (.bvar 0)) (.app (s.liftN 2) (.bvar 1)))) n) :=
  h.cases.red [l] rfl [M, n, z, s] (by inst_eq [casesOnV, casesOnPs])

theorem casesOn_zero (h : CasesOk env) {l : Level} {M n z s : Expr} (hn : ERed env Γ n cZ) :
    ERed env Γ (casesOn l M n z s) z :=
  .trans (casesOn_red h l M n z s) (natRec_zero h.toNatOk hn)

theorem casesOn_succ (h : CasesOk env) {l : Level} {M n z s a : Expr} (hn : ERed env Γ n (cS a)) :
    ERed env Γ (casesOn l M n z s) (.app s a) :=
  .trans (casesOn_red h l M n z s) (.trans (natRec_succ h.toNatOk hn) (ered_beta [a, _] _ (by inst_simp [])))

/-! ## `Nat.ble` -/

structure BleOk (env : Env) : Prop extends CasesOk env where
  bm : IsDef env "Nat.ble.match_1" bleMatchPs bleMatchV
  bf : IsDef env "Nat.ble._f" bleFPs bleFV
  b : IsDef env "Nat.ble" blePs bleV

abbrev cBool : Expr := .const "Bool" []

theorem bleF_zero (h : BleOk env) {a x b : Expr} (ha : ERed env Γ a cZ) :
    ERed env Γ (app3 (.const "Nat.ble._f" []) a x b) (boolE true) := by
  refine .trans (h.bf.red [] rfl [a, x, b] (by inst_eq [bleFV])) ?_
  refine .trans (ERed.app (h.bm.red [L1] rfl [_, _, _, _, _, _] (by inst_eq [bleMatchV, bleMatchPs])) _) ?_
  refine .trans (ERed.app (casesOn_zero h.toCasesOk ha) _) ?_
  exact ered_beta [_, _] _ (by inst_simp [boolE])

theorem bleF_succ_zero (h : BleOk env) {a a' x b : Expr} (ha : ERed env Γ a (cS a')) (hb : ERed env Γ b cZ) :
    ERed env Γ (app3 (.const "Nat.ble._f" []) a x b) (boolE false) := by
  refine .trans (h.bf.red [] rfl [a, x, b] (by inst_eq [bleFV])) ?_
  refine .trans (ERed.app (h.bm.red [L1] rfl [_, _, _, _, _, _] (by inst_eq [bleMatchV, bleMatchPs])) _) ?_
  refine .trans (ERed.app (casesOn_succ h.toCasesOk ha) _) ?_
  refine .trans (ERed.app (ered_beta [_] _ (by inst_eq [])) _) ?_
  refine .trans (ERed.app (casesOn_zero h.toCasesOk hb) _) ?_
  exact ered_beta [_, _] _ (by inst_simp [boolE])

theorem bleF_succ_succ (h : BleOk env) {a a' x b b' : Expr} (ha : ERed env Γ a (cS a'))
    (hb : ERed env Γ b (cS b')) :
    ERed env Γ (app3 (.const "Nat.ble._f" []) a x b) (.app (recCall cBool a' x) b') := by
  refine .trans (h.bf.red [] rfl [a, x, b] (by inst_eq [bleFV])) ?_
  refine .trans (ERed.app (h.bm.red [L1] rfl [_, _, _, _, _, _] (by inst_eq [bleMatchV, bleMatchPs])) _) ?_
  refine .trans (ERed.app (casesOn_succ h.toCasesOk ha) _) ?_
  refine .trans (ERed.app (ered_beta [_] _ (by inst_eq [])) _) ?_
  refine .trans (ERed.app (casesOn_succ h.toCasesOk hb) _) ?_
  refine .trans (ERed.app (ered_beta [_] _ (by inst_eq [])) _) ?_
  exact ered_beta [_, _, _] _ (by inst_eq [])

/-- `X` head-reduces to the value of the recursion (step function `F`, motive `Nat → C`) at `a`, whichever constructor
`a` reduces to. The recursive call and `Nat.brecOn` itself both do; the inductions below are about any such `X`. -/
structure Reaches (env : Env) (Γ : List Expr) (C F a X : Expr) : Prop where
  zero : ERed env Γ a cZ → ERed env Γ X (app2 F cZ unit)
  succ : ∀ a', ERed env Γ a (cS a') → ERed env Γ X (app2 F (cS a') (goR (motC C) F a'))

theorem Reaches.recCall (h : RecOk env) (C F a : Expr) : Reaches env Γ C F a (recCall C a (goR (motC C) F a)) :=
  ⟨recCall_zero h, fun _ => recCall_succ h⟩

theorem Reaches.brecOn (h : RecOk env) (C F a : Expr) :
    Reaches env Γ C F a (app3 (.const "Nat.brecOn" [L1]) (motC C) a F) :=
  ⟨brecOn_zero h, fun _ => brecOn_succ h⟩

theorem ble_reaches (h : BleOk env) {a : Expr} {m : Nat} (ha : IsNum env Γ a m) :
    ∀ {X b : Expr} {n : Nat}, Reaches env Γ cBool (.const "Nat.ble._f" []) a X → IsNum env Γ b n →
      ERed env Γ (.app X b) (boolE (Nat.ble m n)) := by
  induction ha with
  | zero ha =>
    intro X b n hX hb
    refine .trans (ERed.app (hX.zero ha) b) (.trans (bleF_zero h .refl) ?_)
    cases n <;> exact .refl
  | @succ a a' m ha _ ih =>
    intro X b n hX hb
    refine .trans (ERed.app (hX.succ _ ha) b) ?_
    cases hb with
    | zero hb => exact bleF_succ_zero h .refl hb
    | succ hb hn => exact .trans (bleF_succ_succ h .refl hb) (ih (Reaches.recCall h.toRecOk _ _ _) hn)

/-- **The main lemma.** For all natural numbers `m` and `n`, and all terms `a` and `b` that stand for them: `Nat.ble a b`
head-reduces, by the fragment's rules, to the constructor of `Bool` that ordinary arithmetic gives. -/
theorem ble_red (h : BleOk env) {a b : Expr} {m n : Nat} (ha : IsNum env Γ a m) (hb : IsNum env Γ b n) :
    ERed env Γ (app2 (.const "Nat.ble" []) a b) (boolE (Nat.ble m n)) :=
  .trans (h.b.red [] rfl [a, b] (by inst_eq [bleV])) (ble_reaches h ha (Reaches.brecOn h.toRecOk _ _ _) hb)

/-! ## `Nat.beq` -/

structure BeqOk (env : Env) : Prop extends CasesOk env where
  qm : IsDef env "Nat.beq.match_1" beqMatchPs beqMatchV
  qf : IsDef env "Nat.beq._f" beqFPs beqFV
  q : IsDef env "Nat.beq" beqPs beqV

theorem beqF_zero_zero (h : BeqOk env) {a x b : Expr} (ha : ERed env Γ a cZ) (hb : ERed env Γ b cZ) :
    ERed env Γ (app3 (.const "Nat.beq._f" []) a x b) (boolE true) := by
  refine .trans (h.qf.red [] rfl [a, x, b] (by inst_eq [beqFV])) ?_
  refine .trans (ERed.app (h.qm.red [L1] rfl [_, _, _, _, _, _, _] (by inst_eq [beqMatchV, beqMatchPs])) _) ?_
  refine .trans (ERed.app (casesOn_zero h.toCasesOk ha) _) ?_
  refine .trans (ERed.app (casesOn_zero h.toCasesOk hb) _) ?_
  exact ered_beta [_, _] _ (by inst_simp [boolE])

theorem beqF_zero_succ (h : BeqOk env) {a x b b' : Expr} (ha : ERed env Γ a cZ) (hb : ERed env Γ b (cS b')) :
    ERed env Γ (app3 (.const "Nat.beq._f" []) a x b) (boolE false) := by
  refine .trans (h.qf.red [] rfl [a, x, b] (by inst_eq [beqFV])) ?_
  refine .trans (ERed.app (h.qm.red [L1] rfl [_, _, _, _, _, _, _] (by inst_eq [beqMatchV, beqMatchPs])) _) ?_
  refine .trans (ERed.app (casesOn_zero h.toCasesOk ha) _) ?_
  refine .trans (ERed.app (casesOn_succ h.toCasesOk hb) _) ?_
  refine .trans (ERed.app (ered_beta [_] _ (by inst_eq [])) _) ?_
  exact ered_beta [_, _] _ (by inst_simp [boolE])

theorem beqF_succ_zero (h : BeqOk env) {a a' x b : Expr} (ha : ERed env Γ a (cS a')) (hb : ERed env Γ b cZ) :
    ERed env Γ (app3 (.const "Nat.beq._f" []) a x b) (boolE false) := by
  refine .trans (h.qf.red [] rfl [a, x, b] (by inst_eq [beqFV])) ?_
  refine .trans (ERed.app (h.qm.red [L1] rfl [_, _, _, _, _, _, _] (by inst_eq [beqMatchV, beqMatchPs])) _) ?_
  refine .trans (ERed.app (casesOn_succ h.toCasesOk ha) _) ?_
  refine .trans (ERed.app (ered_beta [_] _ (by inst_eq [])) _) ?_
  refine .trans (ERed.app (casesOn_zero h.toCasesOk hb) _) ?_
  exact ered_beta [_, _] _ (by inst_simp [boolE])

theorem beqF_succ_succ (h : BeqOk env) {a a' x b b' : Expr} (ha : ERed env Γ a (cS a'))
    (hb : ERed env Γ b (cS b')) :
    ERed env Γ (app3 (.const "Nat.beq._f" []) a x b) (.app (recCall cBool a' x) b') := by
  refine .trans (h.qf.red [] rfl [a, x, b] (by inst_eq [beqFV])) ?_
  refine .trans (ERed.app (h.qm.red [L1] rfl [_, _, _, _, _, _, _] (by inst_eq [beqMatchV, beqMatchPs])) _) ?_
  refine .trans (ERed.app (casesOn_succ h.toCasesOk ha) _) ?_
  refine .trans (ERed.app (ered_beta [_] _ (by inst_eq [])) _) ?_
  refine .trans (ERed.app (casesOn_succ h.toCasesOk hb) _) ?_
  refine .trans (ERed.app (ered_beta [_] _ (by inst_eq [])) _) ?_
  exact ered_beta [_, _, _] _ (by inst_simp [])

theorem beq_reaches (h : BeqOk env) {a : Expr} {m : Nat} (ha : IsNum env Γ a m) :
    ∀ {X b : Expr} {n : Nat}, Reaches env Γ cBool (.const "Nat.beq._f" []) a X → IsNum env Γ b n →
      ERed env Γ (.app X b) (boolE (Nat.beq m n)) := by
  induction ha with
  | zero ha =>
    intro X b n hX hb
    refine .trans (ERed.app (hX.zero ha) b) ?_
    cases hb with
    | zero hb => exact beqF_zero_zero h .refl hb
    | succ hb _ => exact beqF_zero_succ h .refl hb
  | @succ a a' m ha _ ih =>
    intro X b n hX hb
    refine .trans (ERed.app (hX.succ _ ha) b) ?_
    cases hb with
    | zero hb => exact beqF_succ_zero h .refl hb
    | succ hb hn => exact .trans (beqF_succ_succ h .refl hb) (ih (Reaches.recCall h.toRecOk _ _ _) hn)

theorem beq_red (h : BeqOk env) {a b : Expr} {m n : Nat} (ha : IsNum env Γ a m) (hb : IsNum env Γ b n) :
    ERed env Γ (app2 (.const "Nat.beq" []) a b) (boolE (Nat.beq m n)) :=
  .trans (h.q.red [] rfl [a, b] (by inst_eq [beqV])) (beq_reaches h ha (Reaches.brecOn h.toRecOk _ _ _) hb)

/-! ## `Nat.add` -/

structure AddOk (env : Env) : Prop extends CasesOk env where
  am : IsDef env "Nat.add.match_1" addMatchPs addMatchV
  af : IsDef env "Nat.add._f" addFPs addFV
  a : IsDef env "Nat.add" addPs addV

theorem addF_zero (h : AddOk env) {b x a : Expr} (hb : ERed env Γ b cZ) :
    ERed env Γ (app3 (.const "Nat.add._f" []) b x a) a := by
  refine .trans (h.af.red [] rfl [b, x, a] (by inst_eq [addFV])) ?_
  refine .trans (ERed.app (h.am.red [L1] rfl [_, _, _, _, _] (by inst_eq [addMatchV, addMatchPs])) _) ?_
  refine .trans (ERed.app (casesOn_zero h.toCasesOk hb) _) ?_
  exact ered_beta [_, _] _ (by inst_simp [])

theorem addF_succ (h : AddOk env) {b b' x a : Expr} (hb : ERed env Γ b (cS b')) :
    ERed env Γ (app3 (.const "Nat.add._f" []) b x a) (cS (.app (recCall cNat b' x) a)) := by
  refine .trans (h.af.red [] rfl [b, x, a] (by inst_eq [addFV])) ?_
  refine .trans (ERed.app (h.am.red [L1] rfl [_, _, _, _, _] (by inst_eq [addMatchV, addMatchPs])) _) ?_
  refine .trans (ERed.app (casesOn_succ h.toCasesOk hb) _) ?_
  refine .trans (ERed.app (ered_beta [_] _ (by inst_eq [])) _) ?_
  exact ered_beta [_, _, _] _ (by inst_simp [])

theorem add_reaches (h : AddOk env) {b : Expr} {n : Nat} (hb : IsNum env Γ b n) :
    ∀ {X a : Expr} {m : Nat}, Reaches env Γ cNat (.const "Nat.add._f" []) b X → IsNum env Γ a m →
      IsNum env Γ (.app X a) (m + n) := by
  induction hb with
  | zero hb => intro X a m hX ha; exact .red (.trans (ERed.app (hX.zero hb) a) (addF_zero h .refl)) ha
  | @succ b b' n hb _ ih =>
    intro X a m hX ha
    exact .succ (.trans (ERed.app (hX.succ _ hb) a) (addF_succ h .refl)) (ih (Reaches.recCall h.toRecOk _ _ _) ha)

theorem add_num (h : AddOk env) {a b : Expr} {m n : Nat} (ha : IsNum env Γ a m) (hb : IsNum env Γ b n) :
    IsNum env Γ (app2 (.const "Nat.add" []) a b) (m + n) :=
  .red (h.a.red [] rfl [a, b] (by inst_eq [addV])) (add_reaches h hb (Reaches.brecOn h.toRecOk _ _ _) ha)

/-! ## `OfNat.ofNat Nat x (instOfNatNat x)`: how the library writes the numeral `x` -/

structure OfNatOk (env : Env) : Prop where
  oind : IsInd env "OfNat" ofNatCIPs 2 ofNatCSort
  omk : IsConst env "OfNat.mk" ofNatCIPs ofNatCC0T
  orec : IsRec env "OfNat.rec" ofNatCRPs ofNatCRT 2 1 [("OfNat.mk", 1, ofNatCR0)]
  o : IsDef env "OfNat.ofNat" ofNatPs ofNatV
  oi : IsDef env "instOfNatNat" instOfNatNatPs instOfNatNatV

/-- `OfNat.ofNat Nat x (instOfNatNat y)` is `y`, when `x` and `y` are definitionally equal. -/
theorem ofNat_red' (h : OfNatOk env) {x y : Expr} (hxy : EEq env Γ y x) :
    ERed env Γ (app3 (.const "OfNat.ofNat" [.zero]) cNat x (.app (.const "instOfNatNat" []) y)) y := by
  refine .trans (h.o.red [.zero] rfl [_, _, _] (by inst_eq [ofNatV, ofNatPs])) ?_
  refine .trans (IsRec.red (us := [L1, .zero]) (usI := [.zero]) (usj := [.zero]) (ps' := [cNat, x])
    (mids := [_, .lam cNat (.bvar 0)]) (mps := [cNat, y]) (fs := [y]) (rhs := ofNatCR0) (nf := 1) h.orec h.oind h.omk
    (by simp) rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide)
    (bM := .app (Expr.liftN 1 (.lam (app2 (.const "OfNat" [.zero]) cNat x) cNat)) (.bvar 0)) ?_ ?_ ?_ ?_
    (h.oi.red [] rfl [y] (by inst_eq [instOfNatNatV])) ?_ rfl) ?_
  · inst_simp [ofNatCRT, ofNatCRPs, Expr.piResidual]
  · intro φ; simp [ofNatCSort, ofNatCIPs, Level.subst, Level.lookupLevel]
  · intro φ; simp
  · inst_simp [ofNatCC0T, ofNatCIPs, Expr.piResidual]
  · intro o p hp
    simp at hp
    rcases hp with rfl | rfl
    · exact .refl
    · exact hxy o
  · refine .trans (b := .app (.lam cNat (.bvar 0)) y) (by inst_simp [ofNatCR0, ofNatCRPs]; exact .refl) (ered_beta [y] _ (by inst_simp []))

theorem ofNat_red (h : OfNatOk env) (x : Expr) :
    ERed env Γ (app3 (.const "OfNat.ofNat" [.zero]) cNat x (.app (.const "instOfNatNat" []) x)) x :=
  ofNat_red' h fun _ => .refl

theorem ofNat_num (h : OfNatOk env) {x y : Expr} {n : Nat} (hx : IsNum env Γ x n) (hy : IsNum env Γ y n) :
    IsNum env Γ (app3 (.const "OfNat.ofNat" [.zero]) cNat x (.app (.const "instOfNatNat" []) y)) n :=
  .red (ofNat_red' h (hy.defEq hx)) hy

/-! ## `Nat.mul` -/

structure MulOk (env : Env) : Prop extends AddOk env, OfNatOk env where
  mm : IsDef env "Nat.mul.match_1" mulMatchPs mulMatchV
  mf : IsDef env "Nat.mul._f" mulFPs mulFV
  m : IsDef env "Nat.mul" mulPs mulV

theorem mulF_zero (h : MulOk env) {b x a : Expr} (hb : ERed env Γ b cZ) :
    ERed env Γ (app3 (.const "Nat.mul._f" []) b x a) cZ := by
  refine .trans (h.mf.red [] rfl [b, x, a] (by inst_eq [mulFV])) ?_
  refine .trans (ERed.app (h.mm.red [L1] rfl [_, _, _, _, _] (by inst_eq [mulMatchV, mulMatchPs])) _) ?_
  refine .trans (ERed.app (casesOn_zero h.toCasesOk hb) _) ?_
  exact .trans (ered_beta [_, _] _ (by inst_eq [])) (ofNat_red h.toOfNatOk cZ)

theorem mulF_succ (h : MulOk env) {b b' x a : Expr} (hb : ERed env Γ b (cS b')) :
    ERed env Γ (app3 (.const "Nat.mul._f" []) b x a)
      (app2 (.const "Nat.add" []) (.app (recCall cNat b' x) a) a) := by
  refine .trans (h.mf.red [] rfl [b, x, a] (by inst_eq [mulFV])) ?_
  refine .trans (ERed.app (h.mm.red [L1] rfl [_, _, _, _, _] (by inst_eq [mulMatchV, mulMatchPs])) _) ?_
  refine .trans (ERed.app (casesOn_succ h.toCasesOk hb) _) ?_
  refine .trans (ERed.app (ered_beta [_] _ (by inst_eq [])) _) ?_
  exact ered_beta [_, _, _] _ (by inst_simp [])

theorem mul_reaches (h : MulOk env) {b : Expr} {n : Nat} (hb : IsNum env Γ b n) :
    ∀ {X a : Expr} {m : Nat}, Reaches env Γ cNat (.const "Nat.mul._f" []) b X → IsNum env Γ a m →
      IsNum env Γ (.app X a) (m * n) := by
  induction hb with
  | zero hb => intro X a m hX _; exact .zero (.trans (ERed.app (hX.zero hb) a) (mulF_zero h .refl))
  | @succ b b' n hb _ ih =>
    intro X a m hX ha
    exact .red (.trans (ERed.app (hX.succ _ hb) a) (mulF_succ h .refl))
      (add_num h.toAddOk (ih (Reaches.recCall h.toRecOk _ _ _) ha) ha)

theorem mul_num (h : MulOk env) {a b : Expr} {m n : Nat} (ha : IsNum env Γ a m) (hb : IsNum env Γ b n) :
    IsNum env Γ (app2 (.const "Nat.mul" []) a b) (m * n) :=
  .red (h.m.red [] rfl [a, b] (by inst_eq [mulV])) (mul_reaches h hb (Reaches.brecOn h.toRecOk _ _ _) ha)

/-! ## `Nat.pred` and `Nat.sub` -/

structure PredOk (env : Env) : Prop extends CasesOk env, OfNatOk env where
  em : IsDef env "Nat.pow.match_1" powMatchPs powMatchV
  e : IsDef env "Nat.pred" predPs predV

theorem pred_num (h : PredOk env) {a : Expr} {m : Nat} (ha : IsNum env Γ a m) :
    IsNum env Γ (.app (.const "Nat.pred" []) a) (m - 1) := by
  refine .red (h.e.red [] rfl [a] (by inst_eq [predV])) ?_
  refine .red (h.em.red [L1] rfl [_, _, _, _] (by inst_eq [powMatchV, powMatchPs])) ?_
  cases ha with
  | zero ha =>
    refine .zero (.trans (casesOn_zero h.toCasesOk ha) ?_)
    exact .trans (ered_beta [_] _ (by inst_eq [])) (ofNat_red h.toOfNatOk cZ)
  | succ ha hn =>
    refine .red (casesOn_succ h.toCasesOk ha) (.red (ered_beta [_] _ (by inst_eq [])) ?_)
    exact .red (ered_beta [_] _ (by inst_simp [])) hn

structure SubOk (env : Env) : Prop extends PredOk env where
  sm : IsDef env "Nat.mul.match_1" mulMatchPs mulMatchV
  sf : IsDef env "Nat.sub._f" subFPs subFV
  s : IsDef env "Nat.sub" subPs subV

theorem subF_zero (h : SubOk env) {b x a : Expr} (hb : ERed env Γ b cZ) :
    ERed env Γ (app3 (.const "Nat.sub._f" []) b x a) a := by
  refine .trans (h.sf.red [] rfl [b, x, a] (by inst_eq [subFV])) ?_
  refine .trans (ERed.app (h.sm.red [L1] rfl [_, _, _, _, _] (by inst_eq [mulMatchV, mulMatchPs])) _) ?_
  refine .trans (ERed.app (casesOn_zero h.toCasesOk hb) _) ?_
  exact ered_beta [_, _] _ (by inst_simp [])

theorem subF_succ (h : SubOk env) {b b' x a : Expr} (hb : ERed env Γ b (cS b')) :
    ERed env Γ (app3 (.const "Nat.sub._f" []) b x a)
      (.app (.const "Nat.pred" []) (.app (recCall cNat b' x) a)) := by
  refine .trans (h.sf.red [] rfl [b, x, a] (by inst_eq [subFV])) ?_
  refine .trans (ERed.app (h.sm.red [L1] rfl [_, _, _, _, _] (by inst_eq [mulMatchV, mulMatchPs])) _) ?_
  refine .trans (ERed.app (casesOn_succ h.toCasesOk hb) _) ?_
  refine .trans (ERed.app (ered_beta [_] _ (by inst_eq [])) _) ?_
  exact ered_beta [_, _, _] _ (by inst_simp [])

theorem sub_reaches (h : SubOk env) {b : Expr} {n : Nat} (hb : IsNum env Γ b n) :
    ∀ {X a : Expr} {m : Nat}, Reaches env Γ cNat (.const "Nat.sub._f" []) b X → IsNum env Γ a m →
      IsNum env Γ (.app X a) (m - n) := by
  induction hb with
  | zero hb => intro X a m hX ha; exact .red (.trans (ERed.app (hX.zero hb) a) (subF_zero h .refl)) ha
  | @succ b b' n hb _ ih =>
    intro X a m hX ha
    exact .red (.trans (ERed.app (hX.succ _ hb) a) (subF_succ h .refl))
      (pred_num h.toPredOk (ih (Reaches.recCall h.toRecOk _ _ _) ha))

theorem sub_num (h : SubOk env) {a b : Expr} {m n : Nat} (ha : IsNum env Γ a m) (hb : IsNum env Γ b n) :
    IsNum env Γ (app2 (.const "Nat.sub" []) a b) (m - n) :=
  .red (h.s.red [] rfl [a, b] (by inst_eq [subV])) (sub_reaches h hb (Reaches.brecOn h.toRecOk _ _ _) ha)

/-! ## `Nat.pow`: a recursion with no further argument -/

abbrev motN : Expr := .lam cNat cNat

/-- The recursive call of `Nat.pow`, as the compiled definition writes it. -/
abbrev recCallN (a x : Expr) : Expr :=
  pprodRec L1 L1 Lm (.app motN a) (belowR motN a)
    (.lam (pprod (.app motN a) (belowR motN a)) (.app motN (a.liftN 1)))
    (.lam (.app motN a) (.lam (belowR motN (a.liftN 1)) (.bvar 1))) x

structure PowOk (env : Env) : Prop extends MulOk env where
  wm : IsDef env "Nat.pow.match_1" powMatchPs powMatchV
  wf : IsDef env "Nat.pow._f" powFPs powFV
  w : IsDef env "Nat.pow" powPs powV

theorem powF_zero (h : PowOk env) {m n x : Expr} (hn : ERed env Γ n cZ) :
    ERed env Γ (app3 (.const "Nat.pow._f" []) m n x) (cS cZ) := by
  refine .trans (h.wf.red [] rfl [m, n, x] (by inst_eq [powFV])) ?_
  refine .trans (ERed.app (h.wm.red [L1] rfl [_, _, _, _] (by inst_eq [powMatchV, powMatchPs])) _) ?_
  refine .trans (ERed.app (casesOn_zero h.toCasesOk hn) _) ?_
  exact .trans (ered_beta [_, _] _ (by inst_eq [])) (ofNat_red h.toOfNatOk (cS cZ))

theorem powF_succ (h : PowOk env) {m n n' x : Expr} (hn : ERed env Γ n (cS n')) :
    ERed env Γ (app3 (.const "Nat.pow._f" []) m n x) (app2 (.const "Nat.mul" []) (recCallN n' x) m) := by
  refine .trans (h.wf.red [] rfl [m, n, x] (by inst_eq [powFV])) ?_
  refine .trans (ERed.app (h.wm.red [L1] rfl [_, _, _, _] (by inst_eq [powMatchV, powMatchPs])) _) ?_
  refine .trans (ERed.app (casesOn_succ h.toCasesOk hn) _) ?_
  refine .trans (ERed.app (ered_beta [_] _ (by inst_eq [])) _) ?_
  exact ered_beta [_, _] _ (by inst_eq [])

theorem pow_reaches (h : PowOk env) {b M : Expr} {n m : Nat} (hM : IsNum env Γ M m) (hb : IsNum env Γ b n) :
    ∀ {X : Expr}, (ERed env Γ b cZ → ERed env Γ X (app2 (.app (.const "Nat.pow._f" []) M) cZ unit)) →
      (∀ b', ERed env Γ b (cS b') → ERed env Γ X
        (app2 (.app (.const "Nat.pow._f" []) M) (cS b') (goR motN (.app (.const "Nat.pow._f" []) M) b'))) →
      IsNum env Γ X (m ^ n) := by
  induction hb with
  | zero hb => intro X h0 _; exact .red (.trans (h0 hb) (powF_zero h .refl)) (.succ .refl (.zero .refl))
  | @succ b b' n hb _ ih =>
    intro X _ h1
    exact .red (.trans (h1 _ hb) (powF_succ h .refl)) (mul_num h.toMulOk
      (ih (goR_zero h.toRecOk (by simp) (by simp) .refl rfl .refl)
        fun _ => goR_succ h.toRecOk (by simp) (by simp) .refl rfl .refl) hM)

theorem pow_num (h : PowOk env) {a b : Expr} {m n : Nat} (ha : IsNum env Γ a m) (hb : IsNum env Γ b n) :
    IsNum env Γ (app2 (.const "Nat.pow" []) a b) (m ^ n) :=
  .red (h.w.red [] rfl [a, b] (by inst_eq [powV]))
    (pow_reaches h ha hb (brecOn_zero h.toRecOk) fun _ => brecOn_succ h.toRecOk)

end ProvedCore.Numbers
