import Star9Fidelity.Den
import Star9Cert.Deriv9
import DerivCert.Closed

/-!
# Star9Fidelity.Link (star9-certificates-fidelity)

The link from the ✱9 core's `Deriv9` to the subject's `Thm9` under reading A:


```
theorem link {V : Ty → Type} (S : Sys V) {τ : Ty} (ρ : Rho V τ) {Γ : List Nat} {φ : Star9Cert.Fm}
    (h : Star9Cert.Deriv9 Γ φ) (hΓ : allSome ρ Γ = true) : Thm9 S Reading.printed (den ρ noEnv φ)
```

for every `V`, `S`, `τ` (no inhabitant of any `V τ` is ever needed: a variable gets a value only
from `Thm9.gen`'s binder or from `ρ`). The parts:

- adequacy up to `PEq` (`≈`): renaming (`denMx_ren`, `den_ren`), `Fm.neg` against `PF.neg`
  (`den_neg`), `orElR`/`orR` against `PF.orEl`/`PF.orPrinted` with renamed environments
  (`den_orElR`, `den_orR`), hence `Fm.or`, `Fm.imp` (`den_or`, `den_imp`); instantiation in the
  two forms (`den_open` and its uses: (gen) `hasFv z = false` with ρ updated at z,
  (ex1/ex2) `ρ.vars x = some v` with ρ unchanged);
- the identity `peq_imp : X ≈ Y → Thm9 S Reading.printed (Reading.printed.imp X Y)`, by induction on
  `≈` with ✱9·13 (`Thm9.gen`), ✱9·1 (`Thm9.ex1`), ✱9·12 (`Thm9.mp`) and ✱2·08 for elementary
  propositions, which is DerivCert's own closed `DerivCert.Closed.PM.t2_08` lifted by `liftDeriv`
  (a `DerivCert.Deriv` derivation turned into `Thm9` steps by induction). No subject theorem is
  used anywhere: only the subject's definitions, `Thm9` and its constructors.

No `funext`: equalities under binders are replaced by `PEq`. Proof style as DerivCert/Formula.lean's
header (no `simp`, `split`, `unfold` or equation lemmas).
-/

namespace Star9Fidelity
open PM PM.F9 Star9Cert

section
variable {V : Ty → Type} {τ : Ty}

/-! ## Small Boolean facts -/

theorem or_left {x y : Bool} (h : x = true) : (x || y) = true := by
  subst h
  rfl

theorem or_right : ∀ {x y : Bool}, y = true → (x || y) = true
  | true, _, _ => rfl
  | false, _, h => h

theorem and_intro {x y : Bool} (h1 : x = true) (h2 : y = true) : (x && y) = true := by
  subst h1
  subst h2
  rfl

theorem selB_true {β : Type} {b : Bool} {t f : β} (h : b = true) : selB b t f = t := by
  subst h
  rfl

theorem selB_false {β : Type} {b : Bool} {t f : β} (h : b = false) : selB b t f = f := by
  subst h
  rfl

theorem efOr_congr {a a' b b' : EF V} (h1 : a = a') (h2 : b = b') : EF.or a b = EF.or a' b' := by
  subst h1
  subst h2
  rfl

theorem denAp_congr {f g : V τ → EF V} {o o' : Option (V τ)} (h1 : f = g) (h2 : o = o') :
    denAp f o = denAp g o' := by
  subst h1
  subst h2
  rfl

theorem isSomeB_ex {β : Type} : ∀ (o : Option β), isSomeB o = true → ∃ v, o = some v
  | some v, _ => ⟨v, rfl⟩
  | none, h => absurd h DerivCert.ff_ne_tt

/-! ## Assignments and contexts -/

/-- A listed variable has a value. -/
theorem allSome_mem (ρ : Rho V τ) {x : Nat} :
    ∀ {Γ : List Nat}, allSome ρ Γ = true → x ∈ Γ → ∃ v, ρ.vars x = some v
  | [], _, hm => by cases hm
  | _ :: _, h, hm => by
    cases hm with
    | head => exact isSomeB_ex _ (DerivCert.and_left h)
    | tail _ hm' => exact allSome_mem ρ (DerivCert.and_right h) hm'

theorem upd_isSome (ρ : Rho V τ) (z : Nat) (v : V τ) (n : Nat)
    (h : Nat.beq n z = false → isSomeB (ρ.vars n) = true) :
    isSomeB ((ρ.upd z v).vars n) = true :=
  have key : ∀ b, Nat.beq n z = b → isSomeB (selB b (some v) (ρ.vars n)) = true := by
    intro b hb
    cases b with
    | true => rfl
    | false => exact h hb
  key (Nat.beq n z) rfl

theorem allSome_upd_tail (ρ : Rho V τ) (z : Nat) (v : V τ) :
    ∀ {Γ : List Nat}, allSome ρ Γ = true → allSome (ρ.upd z v) Γ = true
  | [], _ => rfl
  | n :: _, h =>
    and_intro (upd_isSome ρ z v n (fun _ => DerivCert.and_left h))
      (allSome_upd_tail ρ z v (DerivCert.and_right h))

/-- Updating `z` declares it. -/
theorem allSome_upd (ρ : Rho V τ) (z : Nat) (v : V τ) {Γ : List Nat} (h : allSome ρ Γ = true) :
    allSome (ρ.upd z v) (z :: Γ) = true :=
  and_intro
    (upd_isSome ρ z v z (fun hb => absurd (hb.symm.trans (DerivCert.natBeq_refl z)) DerivCert.ff_ne_tt))
    (allSome_upd_tail ρ z v h)

/-! ## Renaming -/

theorem denMx_ren (ρ : Rho V τ) (s : Nat → Nat) :
    ∀ (m : Mx) (env env' : Env V τ), (∀ i, env' i = env (s i)) →
      denMx ρ env (m.ren s) = denMx ρ env' m
  | .lt _, _, _, _ => rfl
  | .ap _ (.fv _), _, _, _ => rfl
  | .ap k (.bv i), _, _, h => congrArg (denAp (ρ.funs k)) (h i).symm
  | .neg a, env, env', h => congrArg EF.neg (denMx_ren ρ s a env env' h)
  | .or a b, env, env', h =>
    efOr_congr (denMx_ren ρ s a env env' h) (denMx_ren ρ s b env env' h)

/-- Going under a binder: `up s` against `cons`. -/
theorem consH {env env' : Env V τ} {s : Nat → Nat} (v : V τ) (h : ∀ i, env' i = env (s i)) :
    ∀ i, cons v env' i = cons v env (up s i)
  | 0 => rfl
  | j + 1 => h j

/-- Renaming: `den` of `p.ren s` is `den` of `p` in the renamed environment. -/
theorem den_ren (ρ : Rho V τ) :
    ∀ (p : Fm) (s : Nat → Nat) (env env' : Env V τ), (∀ i, env' i = env (s i)) →
      PEq (den ρ env (p.ren s)) (den ρ env' p)
  | .el m, s, env, env', h => PEq.ofEq (denMx_ren ρ s m env env' h)
  | .all φ, s, env, env', h =>
    PEq.all fun v => den_ren ρ φ (up s) (cons v env) (cons v env') (consH v h)
  | .ex φ, s, env, env', h =>
    PEq.ex fun v => den_ren ρ φ (up s) (cons v env) (cons v env') (consH v h)

/-! ## Negation and disjunction -/

/-- `Fm.neg` against `PF.neg` (✱9·01, ✱9·02). -/
theorem den_neg (ρ : Rho V τ) : ∀ (p : Fm) (env : Env V τ), PEq (den ρ env p.neg) (PF.neg (den ρ env p))
  | .el _, _ => PEq.el _
  | .all φ, env => PEq.ex fun v => den_neg ρ φ (cons v env)
  | .ex φ, env => PEq.all fun v => den_neg ρ φ (cons v env)

/-- `orElR` against `PF.orEl` (✱9·04, ✱9·06), with the renamed environment. -/
theorem den_orElR (ρ : Rho V τ) :
    ∀ (q : Fm) (a : Mx) (s : Nat → Nat) (env env' : Env V τ) (A : EF V), denMx ρ env a = A →
      (∀ i, env' i = env (s i)) → PEq (den ρ env (orElR a s q)) (PF.orEl A (den ρ env' q))
  | .el b, _, s, env, env', _, hA, h =>
    PEq.ofEq (efOr_congr hA (denMx_ren ρ s b env env' h))
  | .all ψ, a, s, env, env', _, hA, h =>
    PEq.all fun v => den_orElR ρ ψ (a.ren Nat.succ) (up s) (cons v env) (cons v env') _
      ((denMx_ren ρ Nat.succ a (cons v env) env (fun _ => rfl)).trans hA) (consH v h)
  | .ex ψ, a, s, env, env', _, hA, h =>
    PEq.ex fun v => den_orElR ρ ψ (a.ren Nat.succ) (up s) (cons v env) (cons v env') _
      ((denMx_ren ρ Nat.succ a (cons v env) env (fun _ => rfl)).trans hA) (consH v h)

/-- `orR s1 s2 p q` against `PF.orPrinted` (✱9·03–✱9·08 as printed), with `p` in the environment
renamed by `s1` and `q` by `s2`. -/
theorem den_orR (ρ : Rho V τ) :
    ∀ (p q : Fm) (s1 s2 : Nat → Nat) (env env1 env2 : Env V τ),
      (∀ i, env1 i = env (s1 i)) → (∀ i, env2 i = env (s2 i)) →
      PEq (den ρ env (orR s1 s2 p q)) (PF.orPrinted (den ρ env1 p) (den ρ env2 q))
  | .el a, q, s1, s2, env, env1, env2, h1, h2 =>
    den_orElR ρ q (a.ren s1) s2 env env2 (denMx ρ env1 a) (denMx_ren ρ s1 a env env1 h1) h2
  | .all φ, .el b, s1, s2, env, env1, env2, h1, h2 =>
    PEq.all fun v => den_orR ρ φ (.el b) (up s1) (fun i => s2 i + 1) (cons v env) (cons v env1) env2
      (consH v h1) (fun i => h2 i)
  | .all φ, .all ψ, s1, s2, env, env1, env2, h1, h2 =>
    PEq.all fun v => den_orR ρ φ (.all ψ) (up s1) (fun i => s2 i + 1) (cons v env) (cons v env1) env2
      (consH v h1) (fun i => h2 i)
  | .all φ, .ex ψ, s1, s2, env, env1, env2, h1, h2 =>
    PEq.all fun x => PEq.ex fun y =>
      den_orR ρ φ ψ (fun i => up s1 i + 1) (up (fun i => s2 i + 1)) (cons y (cons x env))
        (cons x env1) (cons y env2) (fun i => consH x h1 i) (consH y (fun i => h2 i))
  | .ex ψ, .el b, s1, s2, env, env1, env2, h1, h2 =>
    PEq.ex fun v => den_orR ρ ψ (.el b) (up s1) (fun i => s2 i + 1) (cons v env) (cons v env1) env2
      (consH v h1) (fun i => h2 i)
  | .ex ψ, .ex χ, s1, s2, env, env1, env2, h1, h2 =>
    PEq.ex fun v => den_orR ρ ψ (.ex χ) (up s1) (fun i => s2 i + 1) (cons v env) (cons v env1) env2
      (consH v h1) (fun i => h2 i)
  | .ex ψ, .all φ, s1, s2, env, env1, env2, h1, h2 =>
    PEq.all fun x => PEq.ex fun y =>
      den_orR ρ ψ φ (up (fun i => s1 i + 1)) (fun i => up s2 i + 1) (cons y (cons x env))
        (cons y env1) (cons x env2) (consH y (fun i => h1 i)) (fun i => consH x h2 i)

/-- `Fm.or` against `Reading.printed.or` (`PF.orPrinted`). -/
theorem den_or (ρ : Rho V τ) (p q : Fm) (env : Env V τ) :
    PEq (den ρ env (Fm.or p q)) (PF.orPrinted (den ρ env p) (den ρ env q)) :=
  den_orR ρ p q (fun i => i) (fun i => i) env env env (fun _ => rfl) (fun _ => rfl)

/-- `Fm.imp` against `Reading.printed.imp` (✱1·01 with `PF.neg` and `PF.orPrinted`). -/
theorem den_imp (ρ : Rho V τ) (p q : Fm) (env : Env V τ) :
    PEq (den ρ env (Fm.imp p q)) (PF.orPrinted (PF.neg (den ρ env p)) (den ρ env q)) :=
  PEq.trans (den_or ρ p.neg q env) (PEq.orPrinted (den_neg ρ p env) (PEq.refl _))

/-! ## Instantiation -/

theorem tm_open_bv (ρ1 : Rho V τ) (z d i : Nat) (env env' : Env V τ)
    (he : ∀ i, Nat.beq i d = false → env' i = env i) (hz : ρ1.vars z = env' d) :
    denTm ρ1 env (Tm.openAt d (.fv z) (.bv i)) = env' i :=
  have key : ∀ b, Nat.beq i d = b →
      denTm ρ1 env (match b with | true => Tm.fv z | false => Tm.bv i) = env' i := by
    intro b hb
    cases b with
    | true =>
      have e : i = d := DerivCert.natBeq_sound i d hb
      subst e
      exact hz
    | false => exact (he i hb).symm
  key (Nat.beq i d) rfl

theorem denMx_open (ρ1 ρ2 : Rho V τ) (z : Nat) (hp : ∀ k, ρ1.props k = ρ2.props k)
    (hf : ∀ k, ρ1.funs k = ρ2.funs k) :
    ∀ (m : Mx) (d : Nat) (env env' : Env V τ), (∀ i, Nat.beq i d = false → env' i = env i) →
      ρ1.vars z = env' d → (∀ n, m.hasFv n = true → ρ1.vars n = ρ2.vars n) →
      denMx ρ1 env (m.openAt d (.fv z)) = denMx ρ2 env' m
  | .lt k, _, _, _, _, _, _ => hp k
  | .ap k (.fv n), _, _, _, _, _, hv =>
    denAp_congr (hf k) (hv n (DerivCert.natBeq_refl n))
  | .ap k (.bv i), d, env, env', he, hz, _ =>
    denAp_congr (hf k) (tm_open_bv ρ1 z d i env env' he hz)
  | .neg a, d, env, env', he, hz, hv =>
    congrArg EF.neg (denMx_open ρ1 ρ2 z hp hf a d env env' he hz hv)
  | .or a b, d, env, env', he, hz, hv =>
    efOr_congr
      (denMx_open ρ1 ρ2 z hp hf a d env env' he hz (fun n h => hv n (or_left h)))
      (denMx_open ρ1 ρ2 z hp hf b d env env' he hz (fun n h => hv n (or_right h)))

/-- Going under a binder in `den_open`. -/
theorem heS {env env' : Env V τ} {d : Nat} (v : V τ) (he : ∀ i, Nat.beq i d = false → env' i = env i) :
    ∀ i, Nat.beq i (d + 1) = false → cons v env' i = cons v env i
  | 0, _ => rfl
  | j + 1, h => he j h

/-- Instantiation: `den` of `φ` opened at `d` by the variable `z` (under `ρ1`) against `den` of `φ`
with index `d` holding `z`'s value (under `ρ2`), when the two assignments agree on the letters
and on the variables `φ` has. -/
theorem den_open (ρ1 ρ2 : Rho V τ) (z : Nat) (hp : ∀ k, ρ1.props k = ρ2.props k)
    (hf : ∀ k, ρ1.funs k = ρ2.funs k) :
    ∀ (φ : Fm) (d : Nat) (env env' : Env V τ), (∀ i, Nat.beq i d = false → env' i = env i) →
      ρ1.vars z = env' d → (∀ n, φ.hasFv n = true → ρ1.vars n = ρ2.vars n) →
      PEq (den ρ1 env (φ.openAt d (.fv z))) (den ρ2 env' φ)
  | .el m, d, env, env', he, hz, hv => PEq.ofEq (denMx_open ρ1 ρ2 z hp hf m d env env' he hz hv)
  | .all φ, d, env, env', he, hz, hv =>
    PEq.all fun v => den_open ρ1 ρ2 z hp hf φ (d + 1) (cons v env) (cons v env') (heS v he) hz hv
  | .ex φ, d, env, env', he, hz, hv =>
    PEq.ex fun v => den_open ρ1 ρ2 z hp hf φ (d + 1) (cons v env) (cons v env') (heS v he) hz hv

/-- At the top: index 0 holds `v`, nothing else. -/
theorem he0 (v : V τ) : ∀ i, Nat.beq i 0 = false → cons v noEnv i = (noEnv : Env V τ) i
  | 0, h => absurd h.symm DerivCert.ff_ne_tt
  | _ + 1, _ => rfl

/-- The (ex1/ex2) form: `ρ.vars x = some v`, ρ unchanged. -/
theorem den_inst_val (ρ : Rho V τ) (φ : Fm) (x : Nat) (v : V τ) (hv : ρ.vars x = some v) :
    PEq (den ρ noEnv (φ.inst x)) (den ρ (cons v noEnv) φ) :=
  den_open ρ ρ x (fun _ => rfl) (fun _ => rfl) φ 0 noEnv (cons v noEnv) (he0 v) hv (fun _ _ => rfl)

/-- The variables `φ` has keep their values when `ρ` is updated at a `z` that `φ` does not have. -/
theorem upd_agree (ρ : Rho V τ) (z : Nat) (v : V τ) (φ : Fm) (hz : φ.hasFv z = false) :
    ∀ n, φ.hasFv n = true → (ρ.upd z v).vars n = ρ.vars n := fun n hn =>
  have key : ∀ b, Nat.beq n z = b → selB b (some v) (ρ.vars n) = ρ.vars n := by
    intro b hb
    cases b with
    | true =>
      have e : n = z := DerivCert.natBeq_sound n z hb
      subst e
      exact absurd (hz.symm.trans hn) DerivCert.ff_ne_tt
    | false => rfl
  key (Nat.beq n z) rfl

/-- The (gen) form: `hasFv z = false`, ρ updated at z to `some v`. -/
theorem den_inst_upd (ρ : Rho V τ) (φ : Fm) (z : Nat) (v : V τ) (hz : φ.hasFv z = false) :
    PEq (den (ρ.upd z v) noEnv (φ.inst z)) (den ρ (cons v noEnv) φ) :=
  den_open (ρ.upd z v) ρ z (fun _ => rfl) (fun _ => rfl) φ 0 noEnv (cons v noEnv) (he0 v)
    (selB_true (DerivCert.natBeq_refl z)) (upd_agree ρ z v φ hz)

end

/-! ## ✱1–✱5 for elementary propositions, from DerivCert, without any subject theorem -/

section
variable {V : Ty → Type} {S : Sys V}

/-- A `DerivCert` formula over elementary propositions, as an elementary proposition. -/
def toEF : DerivCert.Formula (EF V) → EF V
  | .var e => e
  | .neg a => .neg (toEF a)
  | .or a b => .or (toEF a) (toEF b)

/-- `R.imp` between elementary propositions is ✱1·01's, under every reading. -/
theorem elImp : ∀ (R : Reading) {a b : EF V},
    Thm9 S R (.el (.or (.neg a) b)) → Thm9 S R (R.imp (.el a) (.el b))
  | ⟨.printed, _⟩, _, _, h => h
  | ⟨.convention, _⟩, _, _, h => h
  | ⟨.plus, _⟩, _, _, h => h

/-- Every `DerivCert.Deriv` derivation over elementary propositions gives `Thm9` (by induction:
✱1·1 as ✱9·12, ✱1·2–✱1·6 as Thm9's own). -/
theorem liftDeriv {R : Reading} {ψ : DerivCert.Formula (EF V)} (h : DerivCert.Deriv ψ) :
    Thm9 S R (.el (toEF ψ)) := by
  induction h with
  | mp _ _ ih1 ih2 => exact Thm9.mp ih1 (elImp R ih2)
  | taut p => exact Thm9.taut (toEF p)
  | add p q => exact Thm9.add (toEF p) (toEF q)
  | perm p q => exact Thm9.perm (toEF p) (toEF q)
  | assoc p q r => exact Thm9.assoc (toEF p) (toEF q) (toEF r)
  | sum p q r => exact Thm9.sum (toEF p) (toEF q) (toEF r)

/-- ✱2·08 for an elementary proposition, from DerivCert's closed `t2_08`. -/
theorem idEl {R : Reading} (e : EF V) : Thm9 S R (.el (.or (.neg e) e)) :=
  liftDeriv (DerivCert.Closed.PM.t2_08 (DerivCert.Formula.var e))

/-- The identity: `X ≈ Y` gives `⊢ X ⊃ Y` under reading A (✱9·13, ✱9·1, ✱9·12, ✱2·08). -/
theorem peq_imp' (S : Sys V) {X Y : PF V} (h : PEq X Y) :
    Thm9 S Reading.printed (Reading.printed.imp X Y) := by
  induction h with
  | el e => exact idEl e
  | @all σ f g _ ih =>
    exact Thm9.gen fun x =>
      Thm9.mp (ih x) (Thm9.ex1 (fun y => PF.orPrinted (PF.neg (f y)) (g x)) x)
  | @ex σ f g _ ih =>
    exact Thm9.gen fun x =>
      Thm9.mp (ih x) (Thm9.ex1 (fun y => PF.orPrinted (PF.neg (f x)) (g y)) x)

/-- The identity, stated with `≈`. -/
theorem peq_imp (S : Sys V) {X Y : PF V} (h : X ≈ Y) :
    Thm9 S Reading.printed (Reading.printed.imp X Y) :=
  peq_imp' S h

/-- Moving a theorem along `≈`. -/
theorem transport (S : Sys V) {X Y : PF V} (h : PEq X Y) (hx : Thm9 S Reading.printed X) :
    Thm9 S Reading.printed Y :=
  Thm9.mp hx (peq_imp' S h)

end

/-! ## The link -/

/-- Every `Deriv9` derivation gives the subject's `Thm9` under reading A, for every `V`, `S`, `τ`
and every assignment that gives each declared variable a value. -/
theorem link {V : Ty → Type} (S : Sys V) {τ : Ty} (ρ : Rho V τ) {Γ : List Nat} {φ : Star9Cert.Fm}
    (h : Star9Cert.Deriv9 Γ φ) (hΓ : allSome ρ Γ = true) : Thm9 S Reading.printed (den ρ noEnv φ) := by
  induction h generalizing ρ with
  | @mp Γ p q _ _ ih1 ih2 =>
    exact Thm9.mp (ih1 ρ hΓ) (transport S (den_imp ρ p q noEnv) (ih2 ρ hΓ))
  | taut p => exact Thm9.taut (denMx ρ noEnv p)
  | add p q => exact Thm9.add (denMx ρ noEnv p) (denMx ρ noEnv q)
  | perm p q => exact Thm9.perm (denMx ρ noEnv p) (denMx ρ noEnv q)
  | assoc p q r => exact Thm9.assoc (denMx ρ noEnv p) (denMx ρ noEnv q) (denMx ρ noEnv r)
  | sum p q r => exact Thm9.sum (denMx ρ noEnv p) (denMx ρ noEnv q) (denMx ρ noEnv r)
  | ex1 φ x _ hx =>
    have ⟨v, hv⟩ := allSome_mem ρ hΓ hx
    have b : PEq (den ρ noEnv ((φ.inst x).imp (.ex φ)))
        (PF.orPrinted (PF.neg (den ρ (cons v noEnv) φ)) (den ρ noEnv (.ex φ))) :=
      PEq.trans (den_imp ρ (φ.inst x) (.ex φ) noEnv)
        (PEq.orPrinted (PEq.neg (den_inst_val ρ φ x v hv)) (PEq.refl _))
    exact transport S b.symm (Thm9.ex1 (fun w => den ρ (cons w noEnv) φ) v)
  | ex2 φ x y _ hx hy =>
    have ⟨v, hv⟩ := allSome_mem ρ hΓ hx
    have ⟨w, hw⟩ := allSome_mem ρ hΓ hy
    have b : PEq (den ρ noEnv (((φ.inst x).or (φ.inst y)).imp (.ex φ)))
        (PF.orPrinted
          (PF.neg (PF.orPrinted (den ρ (cons v noEnv) φ) (den ρ (cons w noEnv) φ)))
          (den ρ noEnv (.ex φ))) :=
      PEq.trans (den_imp ρ ((φ.inst x).or (φ.inst y)) (.ex φ) noEnv)
        (PEq.orPrinted
          (PEq.neg (PEq.trans (den_or ρ (φ.inst x) (φ.inst y) noEnv)
            (PEq.orPrinted (den_inst_val ρ φ x v hv) (den_inst_val ρ φ y w hw))))
          (PEq.refl _))
    exact transport S b.symm (Thm9.ex2 (fun u => den ρ (cons u noEnv) φ) v w)
  | gen φ z _ hz _ ih =>
    exact Thm9.gen fun v =>
      transport S (den_inst_upd ρ φ z v hz) (ih (ρ.upd z v) (allSome_upd ρ z v hΓ))

end Star9Fidelity
