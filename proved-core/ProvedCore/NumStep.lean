/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.9.0 (2026-12-23): arithmetic (`Numbers/`) on the core's terms, budget and reduction.
-/
import ProvedCore.Reduce

/-!
# Arithmetic for the core

`Numbers/Eval.lean` computes with numerals and returns con-leche's derivation of what it finds, for any type of terms and
any monad with a work budget. Here are the core's: its terms (`Tm`), its budget (`MemoSt.left`, and `num_tick_eq`: the
core's own `tick` is a charge of one by it), and its head reduction, in two halves, since an operation has to be met after
β, ζ and ι and before its definition is unfolded.

* `numRed`: `Nat.ble a b` or `Nat.beq a b` at two numbers, reduced to `Bool.true` or `Bool.false`. `whnfCore` asks it,
  after its table and before the ordinary rules.
* `numCmp`: two terms compared as numbers. `defEqRaw` asks it, after both sides are reduced and are not the same term,
  and before a definition is unfolded.

**Only where the facts hold.** Both read `PEnv.num`, which holds an operation only with a proof of what its theorem asks of the environment (`NumEnv.checkAll`: selected facts about the
stored constants, for a definition its level parameters and its body, compared with recorded ones). An operation that fails is no operation here: its applications go the ordinary
way.

**What may not be lost.** Arithmetic is tried, on at most `numCap` ticks, and when it runs out of them or of depth the
ordinary rules follow, as before 0.9.0. Such an attempt is counted (`MemoSt.lost`), and `whnfCore` and `whnf` keep no reduct
that was worked out around one. (0.19.0) The same holds of all that is only tried (`MemoSt.cuts`). Two more bounds are not of
that kind: a term that takes more than `numNodes` nodes or `numFuel` head reductions to read, or a number that would be too large, is *not
read as a number*, now or at any other time; the ordinary reduct is then the answer and is kept.
-/

namespace ProvedCore

open Fragment hiding Infer Red DefEq DefEqLams DefEqIn
open Sw

variable [Switch]

/-- The core's work budget, as `Numbers/Eval.lean` charges it. -/
def numBudget {E : Env} : Numbers.Budget (MemoSt E) Fail where
  left := MemoSt.left
  spend s k := { s with left := s.left - k }
  spent := .limit "budget: the work budget for this declaration ran out"
  left_spend _ _ := rfl

/-- The core's own `tick` is a charge of one by it. -/
theorem num_tick_eq {E : Env} : (tick : CM E Unit) = numBudget.charge 1 := by
  funext s
  match s with
  | { left := 0, .. } => rfl
  | { left := _ + 1, .. } => rfl

/-- Has a list at most three places? One look, however long it is. -/
def atMostThree {α : Type} : List α → Bool
  | _ :: _ :: _ :: _ :: _ => false
  | _ => true

/-! ### The recursive call of an operation (0.19.0) -/

def lev1 : {u : Lev // u.l = Numbers.L1} := Lev.ofLevel _
def levM : {u : Lev // u.l = Numbers.Lm} := Lev.ofLevel _
def levI : {u : Lev // u.l = .imax Numbers.L1 Numbers.L1} := Lev.ofLevel _
def levS : {u : Lev // u.l = .succ Numbers.Lm} := Lev.ofLevel _

/-- What does not depend on the number under in such a call: `fun _ : Nat => Nat → Nat`; -/
def motHead : Tm := .lam (.const "Nat" []) (.pi (.const "Nat" []) (.const "Nat" []))

/-- the recursor under `Nat.below`, but for its number; -/
def belowHead (mot : Tm) : Tm :=
  let nat : Tm := .const "Nat" []
  .app (.app (.app (.const "Nat.rec" [levS.1]) (.lam nat (.sort levM.1))) (.const "PUnit" [levM.1])) (.lam nat (.lam (.sort levM.1) (.app (.app (.const "PProd" [lev1.1, levM.1]) (.app mot (.bvar 1))) (.bvar 0))))

/-- and the recursion with the step function `F`, but for its number. -/
def goHead (F : Name) : Tm :=
  let nat : Tm := .const "Nat" []
  let ls : List Lev := [lev1.1, levM.1]
  let mot : Tm := motHead
  let pp (P Q : Tm) : Tm := .app (.app (.const "PProd" ls) P) Q
  let mk (P Q p q : Tm) : Tm := .app (.app (.app (.app (.const "PProd.mk" ls) P) Q) p) q
  let below (n : Tm) : Tm := .app (.app (.const "Nat.below" [lev1.1]) mot) n
  let unit : Tm := .const "PUnit.unit" [levM.1]
  let zero : Tm := .const "Nat.zero" []
  let succ (n : Tm) : Tm := .app (.const "Nat.succ" []) n
  .app (.app (.app (.const "Nat.rec" [levM.1]) (.lam nat (pp (.app mot (.bvar 0)) (below (.bvar 0)))))
    (mk (.app mot zero) (.const "PUnit" [levM.1]) (.app (.app (.const F []) zero) unit) unit))
    (.lam nat (.lam (pp (.app mot (.bvar 0)) (below (.bvar 0)))
      (mk (.app mot (succ (.bvar 1))) (pp (.app mot (.bvar 1)) (below (.bvar 1))) (.app (.app (.const F []) (succ (.bvar 1))) (.bvar 0)) (.bvar 0))))

/-! Each made once. -/
def belowOnce : {t : Tm // t = belowHead motHead} := ⟨belowHead motHead, rfl⟩
def goAdd : {t : Tm // t = goHead "Nat.add._f"} := ⟨goHead "Nat.add._f", rfl⟩
def goMul : {t : Tm // t = goHead "Nat.mul._f"} := ⟨goHead "Nat.mul._f", rfl⟩
def goSub : {t : Tm // t = goHead "Nat.sub._f"} := ⟨goHead "Nat.sub._f", rfl⟩
def goOnce (F : Name) : {t : Tm // t = goHead F} :=
  if h : F = "Nat.add._f" then ⟨goAdd.1, by rw [h]; exact goAdd.2⟩
  else if h : F = "Nat.mul._f" then ⟨goMul.1, by rw [h]; exact goMul.2⟩
  else if h : F = "Nat.sub._f" then ⟨goSub.1, by rw [h]; exact goSub.2⟩
  else ⟨goHead F, rfl⟩

/-- `Numbers.recCall cNat b (goR (motC cNat) F b)` as the core's term, for a closed `b`: what the reduction of an operation leaves for the call at the number under. -/
def mkRecCall (F : Name) (b : Tm) (hb : b.loose = 0) : {t : Tm // t.toExpr = Numbers.recCall Numbers.cNat b.toExpr (Numbers.goR (Numbers.motC Numbers.cNat) (.const F []) b.toExpr)} :=
  let ty : Tm := .app motHead b
  let belowR : Tm := .app belowOnce.1 b
  ⟨.app (.app (.app (.app (.app (.const "PProd.rec" [levI.1, lev1.1, levM.1]) ty) belowR) (.lam (.app (.app (.const "PProd" [lev1.1, levM.1]) ty) belowR) ty)) (.lam ty (.lam belowR (.bvar 1)))) (.app (goOnce F).1 b), by
    have h1 : b.toExpr.liftN 1 = b.toExpr := Tm.liftN_loose 1 b 0 (Nat.le_of_eq hb)
    simp only [(goOnce F).2, belowOnce.2, goHead, belowHead, motHead, Tm.toExpr_app, Tm.toExpr_const, Tm.toExpr_lam, Tm.toExpr_pi, Tm.toExpr_sort, Tm.toExpr_bvar, lvs, List.map_cons, List.map_nil, lev1.2, levM.2, levI.2, levS.2, belowR, ty,
      Numbers.recCall, Numbers.goR, Numbers.motC, Numbers.pprodRec, Numbers.belowR, Numbers.natRec, Numbers.pprod, Numbers.pmk, Numbers.below, Numbers.punit, Numbers.unit, Numbers.app2, Numbers.app4, Numbers.app5, Numbers.cNat, Numbers.cZ, Numbers.cS,
      Expr.liftN_lam, Expr.liftN_pi, Expr.liftN_const, h1]⟩

/-- The same of a power, `Numbers.powCall M b`. -/
def mkPowCall (M b : Tm) (hM : M.loose = 0) (hb : b.loose = 0) : {t : Tm // t.toExpr = Numbers.powCall M.toExpr b.toExpr} :=
  let nat : Tm := .const "Nat" []
  let ls : List Lev := [lev1.1, levM.1]
  let mot : Tm := .lam nat nat
  let F : Tm := .app (.const "Nat.pow._f" []) M
  let pp (P Q : Tm) : Tm := .app (.app (.const "PProd" ls) P) Q
  let mk (P Q p q : Tm) : Tm := .app (.app (.app (.app (.const "PProd.mk" ls) P) Q) p) q
  let below (n : Tm) : Tm := .app (.app (.const "Nat.below" [lev1.1]) mot) n
  let belowR : Tm := .app (.app (.app (.app (.const "Nat.rec" [levS.1]) (.lam nat (.sort levM.1))) (.const "PUnit" [levM.1])) (.lam nat (.lam (.sort levM.1) (pp (.app mot (.bvar 1)) (.bvar 0))))) b
  let unit : Tm := .const "PUnit.unit" [levM.1]
  let ty : Tm := .app mot b
  let zero : Tm := .const "Nat.zero" []
  let succ (n : Tm) : Tm := .app (.const "Nat.succ" []) n
  let go : Tm := .app (.app (.app (.app (.const "Nat.rec" [levM.1]) (.lam nat (pp (.app mot (.bvar 0)) (below (.bvar 0)))))
    (mk (.app mot zero) (.const "PUnit" [levM.1]) (.app (.app F zero) unit) unit))
    (.lam nat (.lam (pp (.app mot (.bvar 0)) (below (.bvar 0)))
      (mk (.app mot (succ (.bvar 1))) (pp (.app mot (.bvar 1)) (below (.bvar 1))) (.app (.app F (succ (.bvar 1))) (.bvar 0)) (.bvar 0))))) b
  ⟨.app (.app (.app (.app (.app (.const "PProd.rec" [lev1.1, lev1.1, levM.1]) ty) belowR) (.lam (pp ty belowR) ty)) (.lam ty (.lam belowR (.bvar 1)))) go, by
    have h1 : b.toExpr.liftN 1 = b.toExpr := Tm.liftN_loose 1 b 0 (Nat.le_of_eq hb)
    have h2 : M.toExpr.liftN 2 = M.toExpr := Tm.liftN_loose 2 M 0 (Nat.le_of_eq hM)
    simp only [Tm.toExpr_app, Tm.toExpr_const, Tm.toExpr_lam, Tm.toExpr_sort, Tm.toExpr_bvar, lvs, List.map_cons, List.map_nil, lev1.2, levM.2, levS.2, ls, mot, pp, mk, below, belowR, unit, ty, zero, succ, go, nat, F,
      Numbers.powCall, Numbers.powStep, Numbers.recCallN, Numbers.goR, Numbers.motN, Numbers.pprodRec, Numbers.belowR, Numbers.natRec, Numbers.pprod, Numbers.pmk, Numbers.below, Numbers.punit, Numbers.unit, Numbers.app2, Numbers.app4, Numbers.app5, Numbers.cNat, Numbers.cZ, Numbers.cS,
      Expr.liftN_lam, Expr.liftN_app, Expr.liftN_const, h1, h2]⟩

/-- Is `t` the term `r`, which was just made around one or two terms, those with the hashes `h` and `h'`? As `tmDec`, but part by part down to these two, however large the whole is: they were taken out of `t`, so they are the same objects there, and
are not walked through. Without the two `r` has some hundred nodes. A part of `r` that is one object with that of `t` is not looked into, and one with either hash is left to `tmDec`: a number whose sums share their parts can be a tree of `2 ^ 60` nodes. -/
def fitDec (h h' : UInt64) : (t r : Tm) → Decidable (t = r)
  | t, r => withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) t r fun _ =>
    if r.hcode = h || r.hcode = h' || r.size < 200 then tmDec t r else if hh : t.hcode ≠ r.hcode then .isFalse (fun e => hh (by rw [e])) else
    match t, r with
    | .app f x, .app g y => match fitDec h h' x y with
      | .isFalse e => .isFalse (by simp [e])
      | .isTrue e => match fitDec h h' f g with
        | .isTrue e' => .isTrue (by rw [e, e'])
        | .isFalse e' => .isFalse (by simp [e'])
    | .lam f x, .lam g y => match fitDec h h' x y with
      | .isFalse e => .isFalse (by simp [e])
      | .isTrue e => match fitDec h h' f g with
        | .isTrue e' => .isTrue (by rw [e, e'])
        | .isFalse e' => .isFalse (by simp [e'])
    | .pi f x, .pi g y => match fitDec h h' x y with
      | .isFalse e => .isFalse (by simp [e])
      | .isTrue e => match fitDec h h' f g with
        | .isTrue e' => .isTrue (by rw [e, e'])
        | .isFalse e' => .isFalse (by simp [e'])
    | t, r => tmDec t r

/-- The base and the number under of what may be such a power. -/
def powCallParts : Tm → Option (Tm × Tm)
  | .app (.app (.app (.app (.app (.const "PProd.rec" _) _) _) _) _) (.app (.app (.app (.app (.const "Nat.rec" _) _) (.app (.app (.app (.app _ _) _) (.app (.app (.app (.const "Nat.pow._f" _) M) _) _)) _)) _) b) => some (M, b)
  | _ => none

/-- Is `t` such a power? -/
def Tm.powCall? (t : Tm) : Option {p : Tm × Tm // t.toExpr = Numbers.recCallN p.2.toExpr (Numbers.goR Numbers.motN (.app (.const "Nat.pow._f" []) p.1.toExpr) p.2.toExpr)} :=
  match powCallParts t with
  | none => none
  | some (M, b) =>
    if h : M.loose = 0 ∧ b.loose = 0 then
      let r := mkPowCall M b h.1 h.2
      match fitDec b.hcode M.hcode t r.1 with
      | .isTrue e => some ⟨(M, b), by rw [e]; exact r.2⟩
      | .isFalse _ => none
    else none

/-- The operation whose recursive call `t` may be, by its step function; the number under, and the other side. A look at the head and at two places. -/
def recCallParts : Tm → Option (Name × Tm × Tm)
  | .app (.app (.app (.app (.app (.app (.const "PProd.rec" _) _) _) _) _) (.app (.app (.app (.app (.const "Nat.rec" _) _) (.app (.app (.app (.app _ _) _) (.app (.app (.const F []) _) _)) _)) _) b)) a => some (F, b, a)
  | _ => none

/-- Is `t` such a call? -/
def Tm.recCall? (t : Tm) : Option {p : Name × Tm × Tm //
    t.toExpr = .app (Numbers.recCall Numbers.cNat p.2.1.toExpr (Numbers.goR (Numbers.motC Numbers.cNat) (.const p.1 []) p.2.1.toExpr)) p.2.2.toExpr} :=
  match recCallParts t with
  | none => none
  | some (F, b, a) =>
    if hb : b.loose = 0 then
      match ht : t with
      | .app f a' =>
        let r := mkRecCall F b hb
        match fitDec b.hcode b.hcode f r.1 with
        | .isTrue h => some ⟨(F, b, a'), by rw [h, Tm.toExpr_app, r.2]⟩
        | .isFalse _ => none
      | _ => none
    else none

/-- The core's terms. A constant's levels are handed out as con-leche's (`lvs`), which makes a list: so `const?` looks at
constants of at most three levels, more than any constant arithmetic asks about has. -/
instance : Numbers.TermLike Tm where
  toExpr := Tm.toExpr
  const? | .const c ls => if atMostThree ls then some ⟨(c, lvs ls), rfl⟩ else none
         | _ => none
  app? | .app f a => some ⟨(f, a), rfl⟩ | _ => none
  mkConst c ls := ⟨.const c (ls.map fun l => (Lev.ofLevel l).1), by
    rw [Tm.toExpr_const]
    congr 1
    induction ls with
    | nil => rfl
    | cons l ls ih => exact congr (congrArg List.cons (Lev.ofLevel l).2) ih⟩
  mkApp f a := ⟨.app f a, rfl⟩
  recCall? := Tm.recCall?
  powCall? := Tm.powCall?

/-- Head reduction as arithmetic asks for it: `core` is `whnfCore` at the depth of the caller. -/
def numStep (env : PEnv) (Γ : Ctx) (core : (t : Tm) → CM env.env {t' : Tm // TRed env.env Γ t t'}) :
    Numbers.Step env.env (fun _ => Γ.toExprs) Tm (MemoSt env.env) Fail where
  core := core
  unfold t := do pure ((← unfold? env t).map fun ⟨b, hb⟩ => ⟨b, hb Γ⟩)
  budget := numBudget
  tick := tick
  tick_eq := num_tick_eq

/-- The ticks one attempt at arithmetic may spend (fewer after one that gave up, `capped`). When they run out the ordinary rules follow.
-/
def numCap : Nat := 1000000

/-- The steps of head reduction one attempt may take on the way to a number (a number itself is read in one walk). -/
def numFuel : Nat := 64

/-- `Nat.ble a b` or `Nat.beq a b` at two numbers, reduced. `none`: it is not, or was not found to be. -/
def numRed (env : PEnv) (Γ : Ctx) (core : (t : Tm) → CM env.env {t' : Tm // TRed env.env Γ t t'}) (e : Tm) :
    CM env.env (Option {e' : Tm // TRed env.env Γ e e'}) := do
  if !Numbers.boolHead env.num e then return none
  match ← capped numCap (Numbers.boolRed env.num (numStep env Γ core) numFuel e) with
  | some (some ⟨r, h⟩) =>
    let ⟨s, hs⟩ ← share r
    pure (some ⟨s, by rw [hs]; exact h⟩)
  | _ => pure none

/-- Two terms, head-reduced by `core`, compared as numbers: `yes` for one number, with its derivation; `no` for two
different ones of Lean's own `Nat`, whose constructors never meet; `unk` when they are not both found to be numbers, or (0.9.2) when
the file's `Nat.zero` and `Nat.succ` are not known to be Lean's: then the ordinary comparison decides. -/
def numCmp (env : PEnv) (Γ : Ctx) (core : (t : Tm) → CM env.env {t' : Tm // TRed env.env Γ t t'}) (a b : Tm) :
    CM env.env (R (TEq env.env Γ a b)) := do
  if !Numbers.worthCmp env.num a b then return .unk ""
  match ← capped numCap (Numbers.evalCmp env.num (numStep env Γ core) numFuel a b true (a.loose = 0 && b.loose = 0)) with
  | some (.eq h) => pure (.yes h)
  | some .ne => if env.num.cases.isSome then pure .no else pure (.unk "")
  | _ => pure (.unk "")

end ProvedCore
