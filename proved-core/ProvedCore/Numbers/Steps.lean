/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: `inst_lift_lt` is con-leche's `inst_liftN_absorb`, ConLeche/Model/IndSubst.lean at con-leche 4d39834,
Apache-2.0, modified: stated for the fragment's `Expr` instead of `Term`, by structural recursion instead of `induction`,
the position written `k + d`; the case of a variable repeats its proof.)
Part of proved-core 0.9.0 (2026-12-23): arithmetic, characters and strings by con-leche's rules.
-/
import ProvedCore.Switch.Rules

/-!
# Head reduction of applied definitions and recursors, as equations on whole spines

What the number lemmas (`Ops.lean`) are built from: δ then β along a spine (`betaApp`), and one lemma for
`Red.iotaStrict` on a recursor with no index and a constructor given by its stored facts. The facts about the
environment are small `Prop`s (`IsDef`, `IsInd`, `IsConst`, `IsRec`), each implied by equality with a stored constant.

These files import con-leche's rules and nothing of the core, and speak of con-leche's terms only: the core's own term
type (0.8.0) reaches them through its map (`Eval.lean`, `TermLike`).
-/

namespace ProvedCore.Numbers

open Fragment hiding Infer Red DefEq DefEqLams DefEqIn
open Fragment.Expr
open Sw

variable [Switch]

/-- `Red env Γ e e'` at every level oracle, on con-leche's terms. -/
abbrev ERed (env : Env) (Γ : List Expr) (e e' : Expr) : Prop := ∀ o : LevelOracle, @Red _ o env Γ e e'

/-- `DefEq env Γ a b` at every level oracle, on con-leche's terms. -/
abbrev EEq (env : Env) (Γ : List Expr) (a b : Expr) : Prop := ∀ o : LevelOracle, @DefEq _ o env Γ a b

theorem ERed.refl {env : Env} {Γ : List Expr} {a : Expr} : ERed env Γ a a := fun _ => .refl

theorem ERed.trans {env : Env} {Γ : List Expr} {a b c : Expr} (h₁ : ERed env Γ a b) (h₂ : ERed env Γ b c) :
    ERed env Γ a c := fun o => .trans (h₁ o) (h₂ o)

theorem EEq.redL {env : Env} {Γ : List Expr} {a a' b : Expr} (ha : ERed env Γ a a') (h : EEq env Γ a' b) :
    EEq env Γ a b := fun o => .redL (ha o) (h o)

theorem EEq.redR {env : Env} {Γ : List Expr} {a b b' : Expr} (hb : ERed env Γ b b') (h : EEq env Γ a b') :
    EEq env Γ a b := fun o => .symm (.redL (hb o) (.symm (h o)))

theorem red_mkAppN [LevelOracle] {env : Env} {Γ : List Expr} :
    ∀ {f f' : Expr} (as : List Expr), Red env Γ f f' → Red env Γ (mkAppN f as) (mkAppN f' as)
  | _, _, [], h => h
  | _, _, _ :: as, h => red_mkAppN as (.appFn h)

/-! ## Terms under binders: an argument put under binders and taken out again -/

omit [Switch] in
theorem liftN_zero : ∀ (e : Expr) (k : Nat), e.liftN 0 k = e
  | .bvar i, k => by simp
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .app f a, k => by rw [liftN_app, liftN_zero f k, liftN_zero a k]
  | .lam A b, k => by rw [liftN_lam, liftN_zero A k, liftN_zero b (k + 1)]
  | .pi A B, k => by rw [liftN_pi, liftN_zero A k, liftN_zero B (k + 1)]
  | .letE T v b, k => by rw [liftN_letE, liftN_zero T k, liftN_zero v k, liftN_zero b (k + 1)]

omit [Switch] in
theorem inst_lift_lt : ∀ (e a : Expr) (n k d : Nat), k ≤ n →
    (e.liftN (n + 1) d).inst a (k + d) = e.liftN n d
  | .bvar i, a, n, k, d, h => by
    simp only [liftN_bvar, inst_bvar]
    by_cases h1 : i < d
    · simp only [h1, ite_true]
      rw [ite_eq_left (show i < k + d by omega)]
    · simp only [h1, ite_false]
      rw [ite_eq_right (show ¬ i + (n + 1) < k + d by omega), ite_eq_right (show ¬ i + (n + 1) = k + d by omega)]
      congr 1
  | .sort _, _, _, _, _, _ => rfl
  | .const _ _, _, _, _, _, _ => rfl
  | .app f x, a, n, k, d, h => by
    simp only [liftN_app, inst_app, inst_lift_lt f a n k d h, inst_lift_lt x a n k d h]
  | .lam A b, a, n, k, d, h => by
    have := inst_lift_lt b a n k (d + 1) h
    simp only [liftN_lam, inst_lam, inst_lift_lt A a n k d h, ← this, Nat.add_assoc]
  | .pi A b, a, n, k, d, h => by
    have := inst_lift_lt b a n k (d + 1) h
    simp only [liftN_pi, inst_pi, inst_lift_lt A a n k d h, ← this, Nat.add_assoc]
  | .letE T v b, a, n, k, d, h => by
    have := inst_lift_lt b a n k (d + 1) h
    simp only [liftN_letE, inst_letE, inst_lift_lt T a n k d h, inst_lift_lt v a n k d h, ← this,
      Nat.add_assoc]

omit [Switch] in
/-- The form `simp` uses: an instantiation inside a lift takes one off it. -/
theorem inst_lift (e a : Expr) (n d k : Nat) (hd : d ≤ k) (h : k < n + d) :
    (e.liftN n d).inst a k = e.liftN (n - 1) d := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + d := ⟨k - d, by omega⟩
  simpa using inst_lift_lt e a m j d (by omega)

/-! ## δ and β along a spine -/

/-- `f as` after β at the head, as long as the head is a λ. -/
def betaApp : List Expr → Expr → Expr
  | a :: as, .lam _ b => betaApp as (b.inst a)
  | as, f => mkAppN f as

omit [Switch] in
theorem betaApp_nil (f : Expr) : betaApp [] f = f := by cases f <;> rfl
omit [Switch] in
theorem betaApp_lam (a : Expr) (as : List Expr) (A b : Expr) :
    betaApp (a :: as) (.lam A b) = betaApp as (b.inst a) := rfl
omit [Switch] in
theorem betaApp_const (as : List Expr) (c : Name) (ls : List Level) :
    betaApp as (.const c ls) = mkAppN (.const c ls) as := by cases as <;> rfl
omit [Switch] in
theorem betaApp_app (as : List Expr) (f a : Expr) :
    betaApp as (.app f a) = mkAppN (.app f a) as := by cases as <;> rfl

theorem red_betaApp [LevelOracle] {env : Env} {Γ : List Expr} : ∀ (as : List Expr) (f : Expr),
    Red env Γ (mkAppN f as) (betaApp as f)
  | [], f => by rw [betaApp_nil]; exact .refl
  | a :: as, .lam A b => .trans (red_mkAppN as .beta) (red_betaApp as (b.inst a))
  | _ :: _, .bvar _ => .refl
  | _ :: _, .sort _ => .refl
  | _ :: _, .const _ _ => .refl
  | _ :: _, .app _ _ => .refl
  | _ :: _, .pi _ _ => .refl
  | _ :: _, .letE _ _ _ => .refl

/-- β along the arguments, at every oracle. -/
theorem ered_beta {env : Env} {Γ : List Expr} (as : List Expr) (f : Expr) {r : Expr} (h : betaApp as f = r) :
    ERed env Γ (mkAppN f as) r := fun o => h ▸ @red_betaApp _ o env Γ as f

/-! ## What the lemmas ask of the environment -/

/-- `c` is stored as a definition with these level parameters and this value. -/
def IsDef (env : Env) (c : Name) (ps : List Name) (v : Expr) : Prop :=
  ∃ ci, env.find? c = some ci ∧ ci.lparams = ps ∧ ci.value? = some v

/-- `c` is stored as an inductive family with these level parameters, `nP` parameters, no indices, and this sort. -/
def IsInd (env : Env) (c : Name) (ps : List Name) (nP : Nat) (s : Level) : Prop :=
  ∃ ci cs S, env.find? c = some ci ∧ ci.lparams = ps ∧ ci.type.hasPis nP = true ∧
    ci.kind = .induct nP 0 cs S ∧ S.sort = s

/-- `c` is stored with these level parameters and this type. -/
def IsConst (env : Env) (c : Name) (ps : List Name) (T : Expr) : Prop :=
  ∃ ci, env.find? c = some ci ∧ ci.lparams = ps ∧ ci.type = T

/-- `c` is stored as a recursor with `nP` parameters, one motive, `nMin` minors, no indices, these level parameters,
this type and these rules (constructor, field count, right-hand side; none stored for a nested block). -/
def IsRec (env : Env) (c : Name) (ps : List Name) (T : Expr) (nP nMin : Nat) (rs : List (Name × Nat × Expr)) : Prop :=
  ∃ ci rules, env.find? c = some ci ∧ ci.lparams = ps ∧ ci.type = T ∧
    ci.kind = .recursor nP 1 nMin 0 rules ∧ ∀ r ∈ rs, ∃ rl ∈ rules, rl.ctor = r.1 ∧ rl.nfields = r.2.1 ∧
      rl.rhs = r.2.2 ∧ rl.inst = none

/-- δ, then β along the arguments. -/
theorem IsDef.red {env : Env} {Γ : List Expr} {c : Name} {ps : List Name} {v : Expr} (h : IsDef env c ps v)
    (ls : List Level) (hl : ls.length = ps.length) (as : List Expr) {r : Expr}
    (hr : betaApp as (v.instL ps ls) = r) :
    ERed env Γ (mkAppN (.const c ls) as) r := by
  intro o
  obtain ⟨ci, h1, rfl, h3⟩ := h
  subst hr
  exact .trans (red_mkAppN as (.delta h1 h3 hl)) (red_betaApp as _)

/-- **`Red.iotaStrict` at a recursor with no index** whose family is never a proposition: the major reduces to a
constructor applied to the parameters `mps` (definitionally the recursor's `ps'`) and the fields `fs`. -/
theorem IsRec.red {env : Env} {Γ : List Expr} {c I cj : Name} {ps psI psj : List Name} {T Tj rhs : Expr}
    {nP nMin nf : Nat} {rs : List (Name × Nat × Expr)} {s : Level} {us usI usj : List Level}
    {ps' mids mps fs : List Expr} {x bM r : Expr}
    (h : IsRec env c ps T nP nMin rs) (hI : IsInd env I psI nP s) (hj : IsConst env cj psj Tj)
    (hr : (cj, nf, rhs) ∈ rs)
    (hus : us.length = ps.length) (husI : usI.length = psI.length) (husj : usj.length = psj.length)
    (hnP : ps'.length = nP) (hmids : mids.length = 1 + nMin) (hmps : mps.length = nP) (hfs : fs.length = nf)
    (hT : T.hasPis (nP + 1 + nMin + 0 + 1) = true) (hTj : Tj.hasPis (nP + nf) = true)
    (hslot : Expr.piResidual (T.instL ps us) (ps' ++ mids) = some (.pi (mkAppN (.const I usI) ps') bM))
    (hs : ∀ φ, 1 ≤ Level.eval φ (s.subst psI usI))
    (hlev : ∀ φ, usj.map (Level.eval φ) = (us.drop (us.length - usj.length)).map (Level.eval φ))
    (hres : Expr.piResidual (Tj.instL psj usj) (mps ++ fs) = some (mkAppN (.const I usj) mps))
    (hx : ERed env Γ x (mkAppN (.const cj usj) (mps ++ fs)))
    (hpar : ∀ o : LevelOracle, ∀ p ∈ mps.zip ps', @DefEq _ o env Γ p.1 p.2)
    (hb : betaApp (ps' ++ mids ++ fs) (rhs.instL ps us) = r) :
    ERed env Γ (mkAppN (.const c us) (ps' ++ mids ++ [x])) r := by
  intro o
  obtain ⟨ci, rules, h1, rfl, rfl, h4, h5⟩ := h
  obtain ⟨ciI, cs, S, i1, rfl, i3, i4, rfl⟩ := hI
  obtain ⟨cij, j1, rfl, rfl⟩ := hj
  obtain ⟨rl, r1, r2, r3, r4, r5⟩ := h5 _ hr
  simp only at r2 r3 r4
  have hlen : (ps' ++ mids).length = nP + 1 + nMin + 0 := by simp [hnP, hmids]; omega
  have htake : (ps' ++ mids ++ [x]).take (nP + 1 + nMin + 0) = ps' ++ mids := by
    rw [← hlen, List.take_left']
    rfl
  have hget : (ps' ++ mids ++ [x]).getD (nP + 1 + nMin + 0) (.bvar 0) = x := by
    rw [← hlen]; simp
  subst hb
  have key := @Sw.Red.iotaStrict _ o env Γ c us ci nP 1 nMin 0 rules (ps' ++ mids ++ [x])
    (mkAppN (.const cj usj) (mps ++ fs)) cj usj cij (mps ++ fs) rl (mkAppN (.const I usI) ps') bM I usI ps' ciI
    nP 0 cs S (mkAppN (.const I usj) mps) I usj mps []
    h1 h4 hus (by simp [hnP, hmids]; omega) hT (by rw [hget]; exact hx o) rfl r1 r2 r5 j1 husj
    (by simp [hmps, hfs, r3]) (by rw [r3]; exact hTj) (by rw [htake]; exact hslot) rfl i1 i4 husI (by simp [hnP])
    (by simpa using i3)
    ((LevelOracle.le_iff _ _).mpr (by intro φ; simpa using hs φ))
    ((Level.eqList_iff _ _).mpr hlev)
    (by
      have e1 : (mps ++ fs).take nP = mps := by rw [← hmps, List.take_left']; rfl
      have e2 : (ps' ++ mids ++ [x]).take nP = ps' := by rw [← hnP, List.append_assoc, List.take_left']; rfl
      rw [e1, e2]; exact hpar o)
    hres (by simp) hmps (by simp)
  have e3 : (ps' ++ mids ++ [x]).take (nP + 1 + nMin) = ps' ++ mids := by simpa using htake
  have e4 : (mps ++ fs).drop nP = fs := by rw [← hmps, List.drop_left']; rfl
  rw [e3, e4, r4] at key
  exact .trans key (red_betaApp _ _)

end ProvedCore.Numbers
