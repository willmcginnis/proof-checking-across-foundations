/- SPDX-License-Identifier: Apache-2.0
Part of zf-stages 0.1.0, the package zf-stages/subject/ 0.1.0. New, with passages adapted from con-leche's whitepaper/Fragment at 4d39834 (Apache-2.0, a copy in zf-stages/LICENSE-con-leche), modified. -/
import ZfStages.Main

/-!
# What a checked list's types denote

`ZfStages.model_exists` gives a model of a checked list of declarations with the shape: every constant is a member of
what its type denotes, a definition is what its value denotes, every recursor's rules hold (`IsModel`). Membership alone
does not say that what a type denotes is a type and not a stray set, nor that every application inside a term is a
function applied to a member of its domain. The soundness proof has both, and `model_exists_types` keeps them, for the
SAME model:

* `TypesHaveValues V M C`: for every constant of `C` and every list of level values of its length, its DECLARED type is
  well-denoted (`WellDenoted`) and denotes a type (`IsTy`: a truth value or a strict set), and the constant's set is a
  member of it;
* `BodiesHaveValues V M ds`: for every definition's value and every theorem's proof in `ds`, at every list of level
  values, the body is well-denoted and its denotation is a member of what the declared type denotes. So the binder
  types INSIDE the bodies are covered: the domain of every `λ` and `∀` in them denotes a type, at all values of the variables before
  it (`WellDenoted_lam`, `WellDenoted_pi`); of a type passed as an argument it says only that it has a value. A proof is not stored, so `IsModel` says nothing of it; its well-denotedness
  comes from soundness in the environment it was checked in, of which the final model is a model
  (`envModelRestrict`);
* `SortsHaveValues V`: every sort denotes the set of types `typeU n` at the value `n` of its level, in every
  assignment, and that set is a type and a member of the next one.

Not restated here: the right-hand sides of the recursors' rules, terms the block's specification generates, whose
equations `IsModel` has; and the annotation of a `let`, which `WellDenoted` does not read.
-/

namespace ZfStagesSubject

open ZfStages ZfStages.SetLib

universe u

/-- **Every declared type has a value, and its constant is in it**: for every constant `c` of `C`, stored as `ci`, and
every list `vals` of level values, one per level parameter, the type of `c` is well-denoted, denotes a type, and has
what `M` gives `c` as a member. -/
def TypesHaveValues (V : Type u) [SetLib V] (M : Fragment.Name → List Nat → V)
    (C : Fragment.Name → Fragment.ConstInfo → Prop) : Prop :=
  ∀ c ci, C c ci → ∀ vals : List Nat, vals.length = ci.lparams.length →
    WellDenoted M (Fragment.valOf ci.lparams vals) base ci.type ∧
    IsTy (interp M (Fragment.valOf ci.lparams vals) base ci.type) ∧
    M c vals ∈ˢ interp M (Fragment.valOf ci.lparams vals) base ci.type

/-- **Every definition's value and every theorem's proof has a value in its declared type**: `v` the value of a
definition of `ds` or the proof of a theorem of `ds`, declared as `ci`, and `vals` level values, one per level
parameter: `v` is well-denoted (so every `λ` and `∀` domain inside it denotes a type; the annotation of a `let` is not
read) and denotes a member of its type's set. -/
def BodiesHaveValues (V : Type u) [SetLib V] (M : Fragment.Name → List Nat → V) (ds : List Fragment.Decl) : Prop :=
  ∀ c ci v, (Fragment.Decl.thm c ci v ∈ ds ∨ (Fragment.Decl.defn c ci ∈ ds ∧ ci.kind = .defn v)) →
    ∀ vals : List Nat, vals.length = ci.lparams.length →
      WellDenoted M (Fragment.valOf ci.lparams vals) base v ∧
      interp M (Fragment.valOf ci.lparams vals) base v ∈ˢ interp M (Fragment.valOf ci.lparams vals) base ci.type

/-- **Every sort has a value**: `Sort l` denotes `typeU n`, `n` the value of `l`; `typeU n` is a type, and a member of
`typeU (n + 1)`. -/
def SortsHaveValues (V : Type u) [SetLib V] : Prop :=
  (∀ (M : Fragment.Name → List Nat → V) (φ : Fragment.Name → Nat) (ρ : Nat → V) (l : Fragment.Level),
    interp M φ ρ (.sort l) = typeU (l.eval φ)) ∧
  ∀ n : Nat, IsTy (typeU n : V) ∧ (typeU n : V) ∈ˢ typeU (n + 1)

theorem sorts_have_values (V : Type u) [SetLib V] : SortsHaveValues V :=
  ⟨fun _ _ _ _ => by rw [interp_sort], fun n => ⟨IsTy_typeU n, typeU_mem_typeU_succ n⟩⟩

/-- The typing law of a model of an environment, read at level values. -/
theorem typesHaveValues_of_envModel {V : Type u} [SetLib V] {E : Fragment.Env} (m : EnvModel V E)
    {c : Fragment.Name} {ci : Fragment.ConstInfo} (hf : E.find? c = some ci) (vals : List Nat)
    (hvals : vals.length = ci.lparams.length) :
    WellDenoted m.M (Fragment.valOf ci.lparams vals) base ci.type ∧
    IsTy (interp m.M (Fragment.valOf ci.lparams vals) base ci.type) ∧
    m.M c vals ∈ˢ interp m.M (Fragment.valOf ci.lparams vals) base ci.type := by
  have hl : (vals.map Fragment.Level.ofNat).length = ci.lparams.length := by simpa using hvals
  have h := m.type_ok c ci hf (Fragment.valOf ci.lparams vals) base (vals.map Fragment.Level.ofNat) hl
  rw [WellDenoted_instL, interp_instL, Fragment.Level.map_eval_ofNat,
    Fragment.Level.substVal_ofNat ci.lparams vals hvals] at h
  exact h

/-! ## The bodies: soundness in the environment each was checked in -/

/-- **A model of an environment is one of every smaller environment**, at the same assignment: every law is about the
entries the environment finds. -/
def envModelRestrict {V : Type u} [SetLib V] {E E' : Fragment.Env} (m : EnvModel V E')
    (h : ∀ n ci, E.find? n = some ci → E'.find? n = some ci) : EnvModel V E where
  M := m.M
  type_ok := fun c ci hf => m.type_ok c ci (h _ _ hf)
  unfold := fun c ci v hf => m.unfold c ci v (h _ _ hf)
  rec_rules := fun c ci nP nM nMin nI rules hf hk rl hrl hinst cij hcij =>
    m.rec_rules c ci nP nM nMin nI rules (h _ _ hf) hk rl hrl hinst cij (h _ _ hcij)
  ind_fib := fun I ci nP nI cs S hf hk => m.ind_fib I ci nP nI cs S (h _ _ hf) hk
  rec_rules_slot := fun c ci nP nM nMin nI rules hf hk rl hrl cij hcij =>
    m.rec_rules_slot c ci nP nM nMin nI rules (h _ _ hf) hk rl hrl cij (h _ _ hcij)
  rec_rules_k := fun c ci nP nM nMin nI rules hf hk rl hrl hkr =>
    m.rec_rules_k c ci nP nM nMin nI rules (h _ _ hf) hk rl hrl hkr

variable [Fragment.LevelOracle]

/-- **Each declaration of a checked list was checked in an environment the final one extends**, and that environment has
the shape. -/
theorem checks_prefix {E : Fragment.Env} {ds : List Fragment.Decl} (hc : Fragment.Checks E ds) :
    EnvShape E → DeclsShape ds → ∀ d ∈ ds, ∃ P : Fragment.Env, EnvShape P ∧ d.Ok P ∧
      ∀ n ci, P.find? n = some ci → (Fragment.applyAll ds E).find? n = some ci := by
  induction hc with
  | nil => intro _ _ d hd; cases hd
  | @cons E d₀ ds hd₀ hc' ih =>
    intro hE hs d hd
    rcases List.mem_cons.mp hd with h | h
    · rw [h]
      exact ⟨E, hE, hd₀, fun _ _ hf => (Fragment.Checks.cons hd₀ hc').find?_context hf⟩
    · exact ih (envShape_apply hE (hs d₀ List.mem_cons_self)) (fun x hx => hs x (List.mem_cons_of_mem _ hx)) d h

/-- **A checked body is well-denoted and denotes a member of its declared type**, in every model of the environment it
was checked in: soundness of inference and of definitional equality. -/
theorem body_has_value {V : Type u} [SetLib V] {P : Fragment.Env} (m : EnvModel V P) (hE : EnvShape P)
    {c : Fragment.Name} {ci : Fragment.ConstInfo} {v : Fragment.Expr} (hk : ci.kind = .defn v)
    (hT : Typ ci.type) (hv : Val v) (hok : Fragment.DefOk P c ci) (φ : Fragment.Name → Nat) :
    WellDenoted m.M φ base v ∧ interp m.M φ base v ∈ˢ interp m.M φ base ci.type := by
  obtain ⟨-, ⟨s, l, hTs, hsl⟩, ⟨v', T, hk', hvT, hd, -⟩, -⟩ := hok
  rw [hk] at hk'
  cases hk'
  have hvs := (infer_sound (m := m) (φ := φ) hE hvT ctxTyp_nil (typ_of_val hv)).val hv base (Sat_nil _ _ _)
  have hTy := type_sound m φ hE ctxTyp_nil hT hTs hsl
  have heq := defeq_sound (m := m) (φ := φ) hE hd ctxTyp_nil
    (infer_typ hE hvT ctxTyp_nil (typ_of_val hv)) hT base (Sat_nil _ _ _)
    hvs.2.1 (hTy.wd base (Sat_nil _ _ _)) hvs.2.2.1.ne_pt (hTy.ty base (Sat_nil _ _ _)).ne_pt
  have hmem := hvs.2.2.2
  rw [heq] at hmem
  exact ⟨hvs.1, hmem⟩

/-- **Every body of a checked list has a value in its type**, in every model of the environment the list ends in. -/
theorem bodiesHaveValues_of_envModel {V : Type u} [SetLib V] {ds : List Fragment.Decl}
    (h : Fragment.Checks Fragment.Env.empty ds) (hshape : DeclsShape ds)
    (m : EnvModel V (Fragment.applyAll ds Fragment.Env.empty)) : BodiesHaveValues V m.M ds := by
  intro c ci v hd vals _
  rcases hd with hd | ⟨hd, hk⟩
  · obtain ⟨P, hP, hok, hfind⟩ := checks_prefix h envShape_empty hshape _ hd
    have hs : CIShape ci ∧ Val v := hshape _ hd
    have hok' : Fragment.ThmOk P c ci v := hok
    exact body_has_value (ci := { ci with kind := .defn v }) (envModelRestrict m hfind) hP rfl hs.1.1 hs.2 hok'.2.1
      (Fragment.valOf ci.lparams vals)
  · obtain ⟨P, hP, hok, hfind⟩ := checks_prefix h envShape_empty hshape _ hd
    have hs : CIShape ci := hshape _ hd
    have hv : Val v := by
      have h' := hs.2
      rw [hk] at h'
      exact h'
    exact body_has_value (envModelRestrict m hfind) hP hk hs.1 hv hok (Fragment.valOf ci.lparams vals)

/-! ## The main theorem -/

/-- **The main theorem, keeping what it says of types**: a checked list of declarations with the shape has a model
in which every declared type has a value, and so has every definition's value and every theorem's proof, the binder
domains and `∀`-types inside them included, not the annotation of a `let`. -/
theorem model_exists_types (V : Type u) [IndLib V] {ds : List Fragment.Decl}
    (h : Fragment.Checks Fragment.Env.empty ds) (hshape : ∀ d ∈ ds, DeclShape d) :
    ∃ M : Fragment.Name → List Nat → V,
      IsModel V M (Fragment.constantsOf ds) ∧ TypesHaveValues V M (Fragment.constantsOf ds) ∧
        BodiesHaveValues V M ds := by
  obtain ⟨m, -, -, hh⟩ := ZfStages.Checks.blockModel (V := V) h Fragment.Env.Scoped.empty envShape_empty hshape
    (ZfStages.BlockModel.empty (V := V) fun _ _ => pt) (fun _ _ hf => by simp at hf) (ZfStages.Holds.empty _)
  exact ⟨m.M, fun c ci ⟨d, hd, hm⟩ => hh c ci (h.find?_of_stores hd hm),
    fun c ci ⟨d, hd, hm⟩ => typesHaveValues_of_envModel m.toEnvModel (h.find?_of_stores hd hm),
    bodiesHaveValues_of_envModel h hshape m.toEnvModel⟩

end ZfStagesSubject
