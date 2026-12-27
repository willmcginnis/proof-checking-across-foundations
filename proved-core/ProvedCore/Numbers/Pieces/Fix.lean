/-
SPDX-License-Identifier: MIT OR Apache-2.0
Shared by the files on eight operations on numbers, `Nat.div` to `Nat.xor`.
-/
import ProvedCore.Numbers.Pieces.Decide
import ProvedCore.Numbers.Pieces.Classes

/-!
# `WellFounded.Nat.fix` on a pair of numbers, measured by the first

`Nat.gcd` and `Nat.bitwise` are written by well-founded recursion. Lean compiles that, for a measure in `Nat`, to
`WellFounded.Nat.fix`: a recursion on fuel, which starts with the measure plus one (`WellFounded.Nat.eager` of it: an `if` on
`Nat.beq x x`, both branches `x`). No proof of accessibility is looked at, so con-leche's rules compute it.

`fix_red`: such a function at a pair `(a, b)`, `a` standing for `m`, starts with fuel for `m + 1` steps. `Calls F k G`: `G` is the
recursive call of the function with body `F`, with fuel for `k` more steps. So a theorem on such a function never sees the fuel's term: it proves,
by induction on `k`, what `G (a, b) _` is for `m < k`.

`pairCases_red`: `PSigma.casesOn` at a pair. `ered_zeta`: a `let`.
-/

namespace ProvedCore.Numbers

open Fragment

variable [Switch]

variable {env : Env} {Γ : List Expr} {w : LeansVersion}

theorem ered_zeta (T v b : Expr) {r : Expr} (h : b.inst v = r) : ERed env Γ (.letE T v b) r := fun _ => h ▸ .zeta

/-! ## Pairs -/

/-- `PSigma`, its constructor, its recursor and `PSigma.casesOn`. -/
structure PairOk (env : Env) : Prop where
  sind : IsInd env "PSigma" psigmaIPs 2 psigmaSort
  smk : IsConst env "PSigma.mk" psigmaIPs psigmaC0T
  srec : IsRec env "PSigma.rec" psigmaRPs psigmaRT 2 1 [("PSigma.mk", 2, psigmaR0)]
  scases : IsDef env "PSigma.casesOn" psigmaCasesPs psigmaCasesV

/-- `fun _ : Nat => Nat`. -/
abbrev natFam : Expr := .lam cNat cNat
/-- The type of the pairs of numbers. -/
abbrev pairT : Expr := app2 (.const "PSigma" [L1, L1]) cNat natFam
/-- The pair `(a, b)`. -/
abbrev pairE (a b : Expr) : Expr := app4 (.const "PSigma.mk" [L1, L1]) cNat natFam a b
/-- `PSigma.casesOn` on a pair of numbers, with motive `M` and the function `s` of the two. -/
abbrev pairCases (l : Level) (M x s : Expr) : Expr := app5 (.const "PSigma.casesOn" [l, L1, L1]) cNat natFam M x s

theorem pairCases_red (h : PairOk env) {l : Level} {M x s a b : Expr} (hx : ERed env Γ x (pairE a b)) :
    ERed env Γ (pairCases l M x s) (app2 s a b) := by
  refine .trans (h.scases.red [l, L1, L1] rfl [cNat, natFam, M, x, s]
    (r := app5 (.const "PSigma.rec" [l, L1, L1]) cNat natFam M (.lam cNat (.lam (.app natFam (.bvar 0)) (app2 (s.liftN 2) (.bvar 1) (.bvar 0)))) x)
    (by inst_eq [psigmaCasesV, psigmaCasesPs])) ?_
  refine .trans (IsRec.red (us := [l, L1, L1]) (usI := [L1, L1]) (usj := [L1, L1]) (ps' := [cNat, natFam])
    (mids := [M, .lam cNat (.lam (.app natFam (.bvar 0)) (app2 (s.liftN 2) (.bvar 1) (.bvar 0)))]) (mps := [cNat, natFam]) (fs := [a, b])
    (rhs := psigmaR0) (nf := 2) h.srec h.sind h.smk (by simp) rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide)
    (bM := .app (M.liftN 1) (.bvar 0)) ?_ ?_ ?_ ?_ hx ?_
    (r := app2 (.lam cNat (.lam (.app natFam (.bvar 0)) (app2 (s.liftN 2) (.bvar 1) (.bvar 0)))) a b) ?_)
    (ered_beta [_, _] _ (by inst_eq []))
  · inst_simp [psigmaRT, psigmaRPs, Expr.piResidual]
  · intro φ; simp [psigmaSort, psigmaIPs, Level.subst, Level.lookupLevel, List.lookup]
  · intro φ; simp
  · inst_simp [psigmaC0T, psigmaIPs, Expr.piResidual]
  · intro o p hp
    simp at hp
    rcases hp with rfl | rfl <;> exact .refl
  · inst_simp [psigmaR0, psigmaRPs]

/-! ## The recursion on fuel -/

/-- What `WellFounded.Nat.fix` on pairs of numbers reads. -/
structure FixOk (w : LeansVersion) (env : Env) : Prop extends AddOk env, OfNatOk env, PairOk env where
  eq : EqOk w env
  hadd : OpOk addN env
  fgo : IsDef env "WellFounded.Nat.fix.go" fixGoPs fixGoV
  feager : IsDef env "WellFounded.Nat.eager" eagerPs eagerV
  ffix : IsDef env "WellFounded.Nat.fix" fixPs fixV

/-- The measure of `Nat.gcd` and `Nat.bitwise`: the first of the pair. -/
abbrev firstE : Expr := .lam pairT (pairCases L1 (.lam pairT cNat) (.bvar 0) (.lam cNat (.lam cNat (.bvar 1))))
/-- `WellFounded.Nat.fix` with the body `F`, at `x`. -/
abbrev fixE (F x : Expr) : Expr := .app (app4 (.const "WellFounded.Nat.fix" [L1, L1]) pairT (.lam pairT cNat) firstE F) x

/-- **`G` is the recursive call of the function with body `F`, with fuel for `k` more steps**: at any `y`, with any proof `r`
that `y` is smaller, it head-reduces to `F y G'` where `G'` has fuel for one step less. -/
def Calls (env : Env) (Γ : List Expr) (F : Expr) : Nat → Expr → Prop
  | 0, _ => True
  | k + 1, G => ∀ y r, ∃ G', Calls env Γ F k G' ∧ ERed env Γ (app2 G y r) (app2 F y G')

theorem Calls.red {F G G' : Expr} {k : Nat} (h : ∀ y r, ∃ r', ERed env Γ (app2 G y r) (app2 G' y r'))
    (hG : Calls env Γ F k G') : Calls env Γ F k G := match k, hG with
  | 0, _ => trivial
  | _ + 1, hG => fun y r =>
    let ⟨r', h1⟩ := h y r
    let ⟨G'', h2, h3⟩ := hG y r'
    ⟨G'', h2, h1.trans h3⟩

/-- `WellFounded.Nat.fix.go` with its fuel. -/
abbrev fixGoE (F fuel : Expr) : Expr := app5 (.const "WellFounded.Nat.fix.go" [L1, L1]) pairT (.lam pairT cNat) firstE F fuel

/-- Its unfolding: `Nat.rec` on the fuel. -/
theorem fixGo_red (h : FixOk w env) (F : Expr) : ∃ (l : Level) (M z s : Expr),
    (∀ fuel, ERed env Γ (fixGoE F fuel) (natRec l M z s fuel)) ∧
    ∀ f R y r, ∃ I q, ERed env Γ (app2 (app2 s f R) y r)
      (app2 F y (.lam pairT (.lam I (app2 (R.liftN 2) (.bvar 1) q)))) := by
  refine ⟨_, _, _, _, fun fuel => h.fgo.red [L1, L1] rfl [_, _, _, _, _] (by inst_simp [fixGoV, fixGoPs]; exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩), ?_⟩
  intro f R y r
  exact ⟨_, _, ered_beta [f, R, y, r] _ (by inst_simp []; exact ⟨rfl, rfl⟩)⟩

theorem fixGo_calls (h : FixOk w env) (F : Expr) : ∀ {k : Nat} {fuel : Expr}, IsNum env Γ fuel k → Calls env Γ F k (fixGoE F fuel) := by
  obtain ⟨l, M, z, s, h1, h2⟩ := fixGo_red (Γ := Γ) h F
  have key : ∀ {k : Nat} {fuel : Expr}, IsNum env Γ fuel k → Calls env Γ F k (natRec l M z s fuel) := by
    intro k
    induction k with
    | zero => intros; trivial
    | succ k ih =>
      intro fuel hf y r
      cases hf with
      | @succ _ f _ hf hk =>
        obtain ⟨I, q, h3⟩ := h2 f (natRec l M z s f) y r
        refine ⟨_, ?_, .trans (ERed.app (ERed.app (natRec_succ h.toNatOk hf) y) r) h3⟩
        exact Calls.red (fun y r => ⟨_, ered_beta [y, r] _ (by inst_eq [])⟩) (ih hk)
  intro k fuel hf
  exact Calls.red (fun y r => ⟨r, ERed.app (ERed.app (h1 fuel) y) r⟩) (key hf)

/-- **`WellFounded.Nat.fix` with the body `F`, at a pair whose first number is `m`**, is a call with fuel for `m + 1` steps. -/
theorem fix_red (h : FixOk w env) (F : Expr) {a : Expr} (b : Expr) {m : Nat} (ha : IsNum env Γ a m) :
    ∃ G r, Calls env Γ F (m + 1) G ∧ ERed env Γ (fixE F (pairE a b)) (app2 G (pairE a b) r) := by
  let x : Expr := .app firstE (pairE a b)
  have hx : IsNum env Γ x m := by
    refine .red (ered_beta [pairE a b] _ (r := pairCases L1 (.lam pairT cNat) (pairE a b) (.lam cNat (.lam cNat (.bvar 1))))
      (by inst_eq [])) ?_
    exact .red (pairCases_red h.toPairOk .refl) (.red (ered_beta [a, b] _ (by inst_eq [])) ha)
  have h1 : IsNum env Γ (binOp addN x (litE 1)) (m + 1) := .red (binOp_red h.hadd _ _) (add_num h.toAddOk hx (litE_num h.toOfNatOk 1))
  have h2 : IsNum env Γ (.app (.const "WellFounded.Nat.eager" []) (binOp addN x (litE 1))) (m + 1) := by
    generalize binOp addN x (litE 1) = e at h1
    refine .red (h.feager.red [] rfl [e] (r := app5 (.const "ite" [L1]) cNat
      (eqBool (app2 (.const "Nat.beq" []) e e) fTrue)
      (app2 (.const "instDecidableEqBool" []) (app2 (.const "Nat.beq" []) e e) fTrue) e e) (by inst_eq [eagerV])) ?_
    refine .red (ite_boolEq h.eq (v := true) (beq_red h.eq.beq h1 h1) .refl) ?_
    split <;> exact h1
  refine ⟨_, app3 (.const "WellFounded.Nat.fix._proof_2" [L1]) pairT firstE (pairE a b), fixGo_calls h F h2, ?_⟩
  exact h.ffix.red [L1, L1] rfl [_, _, _, _, _] (by inst_eq [fixV, fixPs, addN, succChain, x])

end ProvedCore.Numbers
