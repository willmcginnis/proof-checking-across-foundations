/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: the statement of `law` restates con-leche's `IndSpec.BlockLaw`, whitepaper/Fragment/BlockModel.lean at con-leche
4d39834, Apache-2.0, a copy in bounded-fragment/LICENSE-con-leche, modified: as a lemma about a stored block with no nesting, its last
clause only for as many level values as the block has parameters, and those `adm` admits.)
Part of bounded-fragment, the link package bounded-fragment/link/.
New in link 0.6.0: in the models built here, closed, well-typed, fully applied terms of different constructors of an inductive type that
is never a proposition have different values if both are within the bound, so no false statement (`FalseStatement`) that is itself a
type within the bound has a closed proof within the bound. 0.6.2: `member_is_ctor` says
what its name does, that the member is that constructor's value. It imports only core packages (no Mathlib).
-/
import BoundedFragment.ModularModel
import BoundedFragment.Sound
import BoundedFragment.Census
import BoundedFragmentLink.EnvGrows
import BoundedFragmentLink.FalseStatement
import BoundedFragmentLink.NoProofOfFalseModel

/-!
# Closed, well-typed terms that are `Apart` have different values, if both are within the bound

A model of a list of declarations that asks an inductive type and its constructors for membership only can still read two
constructors as one element (`BoundedFragmentLinkTests/EveryFileDegenerate.lean` has such a model). The models
`Checks.blockModel` builds do not: for an inductive type that is never a proposition, the value of a closed, well-typed, fully applied
constructor term that is `Below` the bound is the pair of the constructor's number and its fields' values (`ctor_value`). (Of constructors as functions, not applied to all their arguments, nothing
is said: two functions on an empty domain are equal.) From that:

* `Apart.value_ne`: two typed terms that are `Apart` have different values, if both are `Below` the bound (if they are not closed:
  each at values that fit the context it is typed in, that context being below the bound too);
* `FalseStatement.no_value`: a typed `FalseStatement` that is `Below` the bound denotes the empty set;
* `no_proof_of_falseStatement`: so no closed term that is `Below` the bound has a type definitionally equal to one.

All are stated in an environment `env` with a model `m` that remembers its blocks (`BlockModel`), over the level values an
arbitrary `adm` admits.
-/

namespace BoundedFragmentLink

open Fragment BoundedFragment BoundedFragment.SetLib BoundedFragment.UnivLib BoundedFragment.IndLib

/-! ## Typed spines (syntax) -/

theorem hasPis_residual : ∀ {as : List Expr} {T R : Expr}, T.hasPis (as.length + 1) = true →
    Expr.piResidual T as = some R → ∃ A B, R = .pi A B
  | [], .pi A B, R, _, h => ⟨A, B, by simpa using h.symm⟩
  | a :: as, .pi A B, R, hp, h => by
    rw [Expr.piResidual_pi_cons] at h
    exact hasPis_residual (Expr.hasPis_inst a B 0 _ (by simpa using hp)) h
  | _, .bvar _, _, hp, _ | _, .sort _, _, hp, _ | _, .const _ _, _, hp, _ | _, .app _ _, _, hp, _
  | _, .lam _ _, _, hp, _ | _, .letE _ _ _, _, hp, _ => by simp [Expr.hasPis] at hp

theorem piResidual_snoc {a A B : Expr} : ∀ {as : List Expr} {T : Expr}, Expr.piResidual T as = some (.pi A B) →
    Expr.piResidual T (as ++ [a]) = some (B.inst a)
  | [], T, h => by simp at h; subst h; simp
  | x :: as, .pi A' B', h => by
    rw [Expr.piResidual_pi_cons] at h
    rw [List.cons_append, Expr.piResidual_pi_cons]
    exact piResidual_snoc h
  | _ :: _, .bvar _, h | _ :: _, .sort _, h | _ :: _, .const _ _, h | _ :: _, .app _ _, h | _ :: _, .lam _ _, h
  | _ :: _, .letE _ _ _, h => by simp [Expr.piResidual] at h

section

variable [LevelOracle] {env : Env}

theorem infer_app_inv {Γ : List Expr} {f a T : Expr} (h : Infer env Γ (.app f a) T) :
    ∃ tf A B ta, Infer env Γ f tf ∧ Red env Γ tf (.pi A B) ∧ Infer env Γ a ta ∧ DefEq env Γ ta A ∧ T = B.inst a := by
  cases h with
  | app h1 h2 h3 h4 => exact ⟨_, _, _, _, h1, h2, h3, h4, rfl⟩

/-- **`E` is a type** in the environment `env`, by con-leche's rules: its inferred type reduces to a sort. -/
def IsType (env : Env) (E : Expr) : Prop := ∃ s u, Infer env [] E s ∧ Red env [] s (.sort u)

end

universe u

variable {V : Type u} [BoundedFragment.IndLib V] [LevelOracle] {adm : Name → List Nat → Prop} {env : Env}
  {φ : Name → Nat}

/-- A typed spine headed by a constant, at most as long as the constant's telescope: every argument is typed, and the
arguments' values fit the telescope. -/
theorem spine (m : BoundedFragment.EnvModel V adm env)
    (hE : EnvBelow adm (SetLib.bound (V := V)) env) {Γ : List Expr} {c : Name} {us : List Level} {ci : ConstInfo}
    (hf : env.find? c = some ci) :
    ∀ (n : Nat) (as : List Expr) (T : Expr), as.length = n → Infer env Γ (.mkAppN (.const c us) as) T →
      ci.type.hasPis as.length = true →
      us.length = ci.lparams.length ∧ Expr.piResidual (ci.type.instL ci.lparams us) as = some T ∧
      (∀ a ∈ as, ∃ ta, Infer env Γ a ta) ∧
      (CtxBelow adm (SetLib.bound (V := V)) φ Γ → Below adm (SetLib.bound (V := V)) φ (.mkAppN (.const c us) as) →
        ∀ ρ, Sat m.M φ Γ ρ → TeleFit m.M φ ρ (ci.type.instL ci.lparams us) as) := by
  intro n
  induction n with
  | zero =>
    intro as T hn hi _
    obtain rfl := List.length_eq_zero_iff.1 hn
    rw [Expr.mkAppN_nil] at hi
    cases hi with
    | const h1 h2 =>
      rw [hf] at h1
      obtain rfl := Option.some.inj h1
      exact ⟨h2, rfl, by simp, fun _ _ _ _ => trivial⟩
  | succ n ih =>
    intro as T hn hi hp
    rcases List.eq_nil_or_concat as with rfl | ⟨xs, a, rfl⟩
    · simp at hn
    rw [List.concat_eq_append] at hn hi hp ⊢
    have hn' : xs.length = n := by simpa using hn
    rw [Expr.mkAppN_append] at hi
    obtain ⟨tf, A, B, ta, h1, h2, h3, h4, rfl⟩ := infer_app_inv (f := .mkAppN (.const c us) xs) (a := a) hi
    have hp' : ci.type.hasPis (xs.length + 1) = true := by simpa using hp
    obtain ⟨hus, hres, hty, hfit⟩ := ih xs tf hn' h1 (Fragment.Expr.hasPis_of_succ _ _ hp')
    obtain ⟨A', B', rfl⟩ := hasPis_residual (by rw [Expr.hasPis_instL]; exact hp') hres
    obtain ⟨rfl, rfl⟩ := Expr.pi.inj (red_pi_inv h2)
    refine ⟨hus, piResidual_snoc hres, fun x hx => ?_, fun hΓ hb ρ hs => ?_⟩
    · rcases List.mem_append.1 hx with hx | hx
      · exact hty x hx
      · obtain rfl := List.mem_singleton.1 hx
        exact ⟨ta, h3⟩
    · rw [Expr.mkAppN_append] at hb
      obtain ⟨hb1, hb2⟩ := (below_app (f := .mkAppN (.const c us) xs) (a := a)).1 hb
      have hS := infer_sound (m := m) hE h1 hΓ hb1 ρ hs
      obtain ⟨-, hwa, hTa, hma⟩ := infer_sound (m := m) hE h3 hΓ hb2 ρ hs
      have hpi := hS.2.1
      rw [WellDenoted_pi] at hpi
      have hAb := (belowTy_pi.1 (infer_belowTy hE h1 hΓ hb1)).1
      have heq := defeq_sound (m := m) hE h4 hΓ (infer_belowTy hE h3 hΓ hb2) (belowTy_of_below hAb) ρ hs hwa hpi.1
        hTa.ne_pt hpi.2.1.ne_pt
      rw [heq] at hma
      exact teleFit_snoc (m := m) (hfit hΓ hb1 ρ hs) hres hma

/-! ## Reading a telescope at the block's own valuation -/

omit [LevelOracle] in
theorem teleFitV_scoped {M : Name → List Nat → V} {φ φ' : Name → Nat} {ps : List Name} (hφ : ∀ n ∈ ps, φ n = φ' n) :
    ∀ (vs : List V) (T : Expr) (k : Nat) (ρ ρ' : Nat → V), T.closedAt k = true → T.lparamsIn ps = true →
      (∀ i, i < k → ρ i = ρ' i) → (TeleFitV M φ ρ T vs ↔ TeleFitV M φ' ρ' T vs)
  | [], _, _, _, _, _, _, _ => ⟨fun _ => TeleFitV_nil _ _ _ _, fun _ => TeleFitV_nil _ _ _ _⟩
  | v :: vs, .pi A B, k, ρ, ρ', hc, hl, hρ => by
    simp only [Expr.closedAt_pi, Bool.and_eq_true] at hc
    simp only [Expr.lparamsIn_pi, Bool.and_eq_true] at hl
    rw [TeleFitV_pi_cons, TeleFitV_pi_cons, BoundedFragment.interp_closedAt hc.1 hρ,
      BoundedFragment.interp_lparams hl.1 hφ]
    refine and_congr Iff.rfl (teleFitV_scoped hφ vs B (k + 1) _ _ hc.2 hl.2 fun i hi => ?_)
    cases i with
    | zero => rfl
    | succ i => exact hρ i (by omega)
  | _ :: _, .bvar _, _, _, _, _, _, _ => Iff.rfl
  | _ :: _, .sort _, _, _, _, _, _, _ => Iff.rfl
  | _ :: _, .const _ _, _, _, _, _, _, _ => Iff.rfl
  | _ :: _, .app _ _, _, _, _, _, _, _ => Iff.rfl
  | _ :: _, .lam _ _, _, _, _, _, _, _ => Iff.rfl
  | _ :: _, .letE _ _ _, _, _, _, _, _, _ => Iff.rfl

/-- The arguments of a typed application of a stored constant whose type is a telescope `Γ₀`, read at the constant's own
level values and in the empty environment. -/
theorem spine_fits (m : BoundedFragment.EnvModel V adm env) (hE : EnvBelow adm (SetLib.bound (V := V)) env)
    (hs : Env.Scoped env) {Γ : List Expr} {c : Name} {us : List Level} {ci : ConstInfo} {as Γ₀ : List Expr} {b T : Expr}
    (hf : env.find? c = some ci) (hT : ci.type = Expr.mkPis Γ₀ b) (hi : Infer env Γ (.mkAppN (.const c us) as) T)
    (hlen : as.length = Γ₀.length) (hΓ : CtxBelow adm (SetLib.bound (V := V)) φ Γ)
    (hb : Below adm (SetLib.bound (V := V)) φ (.mkAppN (.const c us) as)) {ρ : Nat → V} (hsat : Sat m.M φ Γ ρ) :
    us.length = ci.lparams.length ∧
      FitsVals m.M (valOf ci.lparams (us.map (Level.eval φ))) base Γ₀ (as.map (interp m.M φ ρ)).reverse := by
  have hp : ci.type.hasPis as.length = true := by rw [hT, hlen]; exact Fragment.hasPis_mkPis Γ₀ b
  obtain ⟨hus, -, -, hfit⟩ := spine (φ := φ) m hE hf _ as T rfl hi hp
  refine ⟨hus, ?_⟩
  have h1 := teleFitV_of_teleFit m.M φ ρ (by rw [Expr.hasPis_instL]; exact hp) (hfit hΓ hb ρ hsat)
  rw [TeleFitV_instL] at h1
  obtain ⟨hcl, -, hlp⟩ := (hs c ci hf).1
  rw [teleFitV_scoped (fun n hn => substVal_eq_valOf hus n hn) _ _ 0 ρ base hcl hlp fun i hi => absurd hi (by omega),
    hT] at h1
  exact (TeleFitV_mkPis m.M _ (by simpa using hlen)).1 h1

/-! ## A constructor's value -/

variable (m : BlockModel V adm env)

omit [LevelOracle] in
/-- What the model remembers of a stored plain block. -/
theorem law {S : IndSpec} (hS : env.find? S.name = some S.indInfo) (hpl : S.nest = none) :
    S.Scoped env ∧ S.NoCont ∧ env.find? S.name = some S.indInfo ∧
    (∀ (j : Nat) (c : CtorSpec), S.ctors[j]? = some c → env.find? c.name = some (S.ctorInfo c)) ∧
    (∀ ls, m.M S.name ls = IndSpec.famSet S m.M ls) ∧
    (∀ (j : Nat) (c : CtorSpec), S.ctors[j]? = some c → ∀ ls, m.M c.name ls = IndSpec.ctorSet S m.M ls j c) ∧
    (∀ ls ps, ls.length = S.lparams.length → adm S.name ls →
      FitsVals m.M (S.ψ ls) base S.params ps → IndSpec.DomsBounded S m.M ls ps) :=
  m.blocks S.name S.indInfo S.nP S.nI _ S hS rfl hpl

/-- **A constructor's value**: for a well-typed, fully applied term of a constructor of an inductive type that is never a
proposition, if the term is `Below` the bound (and, if it is not closed, its context too, at values that fit it): the constructor's number with the values of its fields. -/
theorem ctor_value (hE : EnvBelow adm (SetLib.bound (V := V)) env) (hs : Env.Scoped env) {S : IndSpec}
    (hS : env.find? S.name = some S.indInfo) (hpl : S.nest = none) {j : Nat} {c : CtorSpec} (hc : S.ctors[j]? = some c)
    (hz : ∀ φ, Level.eval φ S.sort ≠ 0) {Γ : List Expr} {us : List Level} {as : List Expr} {T : Expr}
    (hi : Infer env Γ (.mkAppN (.const c.name us) as) T) (hlen : as.length = S.nP + c.fields.length)
    (hΓ : CtxBelow adm (SetLib.bound (V := V)) φ Γ)
    (hb : Below adm (SetLib.bound (V := V)) φ (.mkAppN (.const c.name us) as)) {ρ : Nat → V} (hsat : Sat m.M φ Γ ρ) :
    interp m.M φ ρ (.mkAppN (.const c.name us) as) =
      tag (S.tagOf j) (tuple ((as.map (interp m.M φ ρ)).drop S.nP)) := by
  obtain ⟨-, -, -, h4, h5, h6, -⟩ := law m hS hpl
  obtain ⟨-, hfit⟩ := spine_fits m.toEnvModel hE hs (Γ₀ := S.fieldCtx c.fields ++ S.params) (h4 j c hc) rfl hi
    (by simp [hlen, IndSpec.length_fieldCtx, IndSpec.nP]; omega) hΓ hb hsat
  have hM : BoundedFragment.IndSpec.M₁ S m.M = m.M := by
    funext n ls'
    simp only [BoundedFragment.IndSpec.M₁, BoundedFragment.IndSpec.M₁F]
    split
    · next h => rw [h, h5]; rfl
    · rfl
  rw [interp_mkAppN_appList, interp_const, h6 j c hc]
  generalize hvs : as.map (interp m.M φ ρ) = vs at hfit ⊢
  have hvl : vs.length = S.nP + c.fields.length := by rw [← hvs, List.length_map, hlen]
  have h7 := appList_lamCtx m.M (S.ψ (us.map (Level.eval φ)))
    (F := fun ρ' => IndSpec.ctorVal S (us.map (Level.eval φ)) j (readEnv c.fields.length ρ')) hfit
  rw [List.reverse_reverse] at h7
  unfold BoundedFragment.IndSpec.ctorSet
  rw [hM, h7]
  have hsplit : vs.reverse = (vs.drop S.nP).reverse ++ (vs.take S.nP).reverse := by
    rw [← List.reverse_append, List.take_append_drop]
  rw [hsplit, consList_append, readEnv_consList (by simp [hvl])]
  have hz' : S.z (us.map (Level.eval φ)) = false := by
    simp only [IndSpec.z, IndSpec.u₀]
    exact decide_eq_false (hz _)
  simp only [BoundedFragment.IndSpec.ctorVal, hz', Bool.false_eq_true, ite_false, List.reverse_reverse]

/-- **Terms that are apart have different values**, if both are well-typed and `Below` the bound, each read in a context
of its own that it is typed in and that is below the bound (`CtxBelow`), at values that fit it (`Sat`), behind `n` and `n'` binders. -/
theorem Apart.value_ne {ds : List Decl} (hE : EnvBelow adm (SetLib.bound (V := V)) env) (hs : Env.Scoped env)
    (hds : ∀ S, Decl.ind S ∈ ds → env.find? S.name = some S.indInfo ∧ S.nest = none) {Γ Γ' : List Expr}
    (hΓ : CtxBelow adm (SetLib.bound (V := V)) φ Γ) (hΓ' : CtxBelow adm (SetLib.bound (V := V)) φ Γ') {ρ ρ' : Nat → V}
    (hsat : Sat m.M φ Γ ρ) (hsat' : Sat m.M φ Γ' ρ') (n n' : Nat) {a b : Expr} (h : Apart ds a b) :
    ∀ {ta tb : Expr}, Infer env Γ (a.liftN n) ta → Infer env Γ' (b.liftN n') tb →
      Below adm (SetLib.bound (V := V)) φ a → Below adm (SetLib.bound (V := V)) φ b →
      interp m.M φ ρ (a.liftN n) ≠ interp m.M φ ρ' (b.liftN n') := by
  induction h with
  | @ctors S j k c d us ws as bs hS hz hc hd hne ha hb =>
    intro ta tb hia hib hba hbb he
    rw [liftN_mkAppN] at hia hib
    replace hba := (below_liftN n _ 0).2 hba
    replace hbb := (below_liftN n' _ 0).2 hbb
    rw [liftN_mkAppN] at hba hbb
    rw [liftN_mkAppN, liftN_mkAppN] at he
    obtain ⟨h1, h2⟩ := hds S hS
    rw [Expr.liftN_const, ctor_value m hE hs h1 h2 hc hz hia (by simpa using ha) hΓ hba hsat, Expr.liftN_const,
      ctor_value m hE hs h1 h2 hd hz hib (by simpa using hb) hΓ' hbb hsat'] at he
    have := (tag_inj he).1
    simp only [IndSpec.tagOf] at this
    omega
  | @field S j i c us ws as bs a b hS hz hc ha hb hai hbi _ ih =>
    intro ta tb hia hib hba hbb he
    have hma := List.mem_of_getElem? hai
    have hmb := List.mem_of_getElem? hbi
    have hba₀ := ((below_mkAppN _ _).1 hba).2 a hma
    have hbb₀ := ((below_mkAppN _ _).1 hbb).2 b hmb
    rw [liftN_mkAppN] at hia hib
    replace hba := (below_liftN n _ 0).2 hba
    replace hbb := (below_liftN n' _ 0).2 hbb
    rw [liftN_mkAppN] at hba hbb
    rw [liftN_mkAppN, liftN_mkAppN] at he
    obtain ⟨h1, h2⟩ := hds S hS
    rw [Expr.liftN_const, ctor_value m hE hs h1 h2 hc hz hia (by simpa using ha) hΓ hba hsat, Expr.liftN_const,
      ctor_value m hE hs h1 h2 hc hz hib (by simpa using hb) hΓ' hbb hsat'] at he
    have he' := tuple_inj (tag_inj he).2
    have hcf := (law m h1 h2).2.2.2.1 j c hc
    have hp : (S.ctorInfo c).type.hasPis (S.nP + c.fields.length) = true := by
      have := Fragment.hasPis_mkPis (S.fieldCtx c.fields ++ S.params) (S.famAt c.fields.length c.idx)
      rwa [List.length_append, IndSpec.length_fieldCtx, Nat.add_comm] at this
    obtain ⟨-, -, hta, -⟩ := spine (φ := φ) m.toEnvModel hE hcf _ _ _ rfl hia (by rw [List.length_map, ha]; exact hp)
    obtain ⟨-, -, htb, -⟩ := spine (φ := φ) m.toEnvModel hE hcf _ _ _ rfl hib (by rw [List.length_map, hb]; exact hp)
    obtain ⟨_, hia'⟩ := hta _ (List.mem_map.2 ⟨a, hma, rfl⟩)
    obtain ⟨_, hib'⟩ := htb _ (List.mem_map.2 ⟨b, hmb, rfl⟩)
    refine ih hia' hib' hba₀ hbb₀ ?_
    have h3 := congrArg (fun l : List V => l[i]?) he'
    simp only [List.getElem?_drop, List.getElem?_map, hai, hbi, Option.map_some, Option.some.injEq] at h3
    exact h3

/-! ## An inductive type's members -/

/-- **A member of an inductive type is a constructor's value**, at typed parameters and indices, if the type so applied is
`Below` the bound: for some constructor (number
`j`) and some values `fs` of its fields, last first, that fit the fields' types, the indices are the ones asked for and the
member `x` is that constructor's value at `fs` (`IndSpec.ctorVal`; in a proposition every constructor has the one value). -/
theorem member_is_ctor (hE : EnvBelow adm (SetLib.bound (V := V)) env) (hs : Env.Scoped env) {S : IndSpec}
    (hS : env.find? S.name = some S.indInfo) (hpl : S.nest = none) {Γ : List Expr} {us : List Level} {as : List Expr}
    {T : Expr} (hi : Infer env Γ (.mkAppN (.const S.name us) as) T) (hlen : as.length = S.nP + S.nI)
    (hΓ : CtxBelow adm (SetLib.bound (V := V)) φ Γ)
    (hb : Below adm (SetLib.bound (V := V)) φ (.mkAppN (.const S.name us) as)) {ρ : Nat → V} (hsat : Sat m.M φ Γ ρ)
    {x : V} (hx : x ∈ˢ interp m.M φ ρ (.mkAppN (.const S.name us) as)) :
    ∃ (j : Nat) (c : CtorSpec) (fs : List V), S.ctors[j]? = some c ∧ fs.length = c.fields.length ∧
      BoundedFragment.IndSpec.FitsFields S m.M (us.map (Level.eval φ))
        (BoundedFragment.IndSpec.Fam S m.M (us.map (Level.eval φ)) ((as.map (interp m.M φ ρ)).take S.nP).reverse)
        ((as.map (interp m.M φ ρ)).take S.nP).reverse c.fields fs ∧
      ((as.map (interp m.M φ ρ)).drop S.nP).reverse = BoundedFragment.IndSpec.idxVals S m.M (us.map (Level.eval φ))
        (consList fs (BoundedFragment.envP ((as.map (interp m.M φ ρ)).take S.nP).reverse)) c.idx ∧
      x = BoundedFragment.IndSpec.ctorVal S (us.map (Level.eval φ)) j fs := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := law m hS hpl
  obtain ⟨hus, hfit⟩ := spine_fits m.toEnvModel hE hs (Γ₀ := S.indices ++ S.params) hS rfl hi
    (by simp [hlen, IndSpec.nI, IndSpec.nP]; omega) hΓ hb hsat
  have hadm : adm S.name (us.map (Level.eval φ)) := ((below_mkAppN _ _).1 hb).1
  -- the family's sort is at most the bound
  have hsort : S.u₀ (us.map (Level.eval φ)) ≤ SetLib.bound (V := V) := by
    have h8 := (below_instL _ _ _).1 (hE S.name S.indInfo hS φ us hus hadm).1
    have h9 : ∀ (Γ₀ : List Expr) (b : Expr) (ψ : Name → Nat),
        Below adm (SetLib.bound (V := V)) ψ (Expr.mkPis Γ₀ b) → Below adm (SetLib.bound (V := V)) ψ b := by
      intro Γ₀
      induction Γ₀ with
      | nil => intro b ψ h; exact h
      | cons A Γ₀ ih => intro b ψ h; rw [Expr.mkPis_cons] at h; exact (below_pi.1 (ih _ _ h)).2
    have h10 := below_sort.1 (h9 _ _ _ h8)
    rw [eval_congr_of_paramsIn (fun n hn => substVal_eq_valOf hus n hn) S.sort h1.2.2.1] at h10
    exact Nat.le_of_lt h10
  rw [interp_mkAppN_appList, interp_const, h5] at hx
  generalize hvs : as.map (interp m.M φ ρ) = vs at hfit hx ⊢
  have hvl : vs.length = S.nP + S.nI := by rw [← hvs, List.length_map, hlen]
  have hsplit : vs.reverse = (vs.drop S.nP).reverse ++ (vs.take S.nP).reverse := by
    rw [← List.reverse_append, List.take_append_drop]
  have h11 := appList_lamCtx m.M (S.ψ (us.map (Level.eval φ)))
    (F := fun ρ' => BoundedFragment.IndSpec.Fam S m.M (us.map (Level.eval φ)) (readEnv S.nP (shiftE S.nI 0 ρ'))
      (readEnv S.nI ρ')) hfit
  rw [List.reverse_reverse] at h11
  have hil : (vs.drop S.nP).reverse.length = S.nI := by simp [hvl]
  have hps : (vs.take S.nP).reverse.length = S.nP := by simp [hvl]
  unfold BoundedFragment.IndSpec.famSet BoundedFragment.IndSpec.famSetF at hx
  have h12 : shiftE S.nI 0 (consList (vs.drop S.nP).reverse (consList (vs.take S.nP).reverse base)) =
      consList (vs.take S.nP).reverse (base : Nat → V) :=
    shiftE_consList_mid (vs := []) rfl hil _
  rw [h11, hsplit, consList_append, readEnv_consList hil, h12, readEnv_consList hps] at hx
  rw [hsplit, FitsVals_append m.M _ hil] at hfit
  have hnr : S.NoRecDep := fun c hc => (h1.2.2.2.1 c hc).2.1
  obtain ⟨j, c, fs, hc, hfs, his, hxv⟩ := (BoundedFragment.IndSpec.mem_Fam S m.M _ hsort hnr
    (h7 _ _ (by rw [List.length_map]; exact hus) hadm hfit.1) (BoundedFragment.IndSpec.contOk_of_plain S m.M _ hpl _)).1 hx
  exact ⟨j, c, fs, hc, BoundedFragment.IndSpec.FitsFields_length S m.M _ hfs, hfs, his, hxv⟩

/-! ## The false statements denote the empty set -/

/-- **A typed false statement denotes the empty set.** -/
theorem FalseStatement.no_value {ds : List Decl} (hE : EnvBelow adm (SetLib.bound (V := V)) env) (hs : Env.Scoped env)
    (hds : ∀ S, Decl.ind S ∈ ds → env.find? S.name = some S.indInfo ∧ S.nest = none) {E T : Expr}
    (h : FalseStatement ds E) (hi : Infer env [] E T) (hb : Below adm (SetLib.bound (V := V)) φ E) (ρ : Nat → V) (x : V) :
    ¬ x ∈ˢ interp m.M φ ρ E := by
  intro hx
  cases h with
  | all => exact not_mem_interp_forallProp m.M φ ρ x hx
  | empty hS hc hl =>
    obtain ⟨h1, h2⟩ := hds _ hS
    obtain ⟨j, c, -, hcj, -⟩ := member_is_ctor m hE hs h1 h2 hi hl ctxBelow_nil hb (Sat_nil m.M φ ρ) hx
    have hcm := List.mem_of_getElem? hcj
    rw [hc] at hcm
    cases hcm
  | @leibniz A a b hab =>
    -- the predicate `· = a`
    obtain ⟨_, _, _, _, -, hiQ, -, hiB, -⟩ := infer_pi_inv hi
    obtain ⟨_, _, _, _, -, hiA, hAu, -, -⟩ := infer_pi_inv hiQ
    obtain ⟨_, _, _, _, -, hi1, h1u, hi2, -⟩ := infer_pi_inv hiB
    obtain ⟨hbQ, hbB⟩ := below_pi.1 hb
    obtain ⟨hb1, hb2⟩ := below_pi.1 hbB
    have hbA := (below_pi.1 hbQ).1
    -- the values of `a` and `b` lie in the value of `A`
    let D := interp m.M φ ρ A
    have hDty : WellDenoted m.M φ ρ A ∧ IsTy D := by
      have h1 := infer_sound (m := m.toEnvModel) hE hiA ctxBelow_nil hbA
      have h2 := red_sound (m := m.toEnvModel) hE hAu ctxBelow_nil (infer_belowTy hE hiA ctxBelow_nil hbA)
      obtain ⟨h3, h4⟩ := BoundedFragment.Infer.mem_typeU_of h1 h2 (Sat_nil m.M φ ρ)
      exact ⟨h3, IsTy_of_mem_typeU h4⟩
    have hQv : ∀ ρ, interp m.M φ ρ (.pi A (.sort .zero)) = piV (interp m.M φ ρ A) fun _ => typeU 0 := fun ρ => by
      simp only [interp_pi, interp_sort, Level.eval_zero]
    have hQw : WellDenoted m.M φ ρ (.pi A (.sort .zero)) ∧ IsTy (interp m.M φ ρ (.pi A (.sort .zero))) := by
      refine ⟨?_, by rw [hQv]; exact IsTy_piV⟩
      rw [WellDenoted_pi]
      refine ⟨hDty.1, hDty.2, fun _ _ => WellDenoted_sort m.M φ _ _, fun _ _ => ?_⟩
      rw [interp_sort, Level.eval_zero]
      exact IsTy_typeU 0 (Nat.zero_le _)
    have hΓ1 : CtxBelow adm (SetLib.bound (V := V)) φ [.pi A (.sort .zero)] := by simpa [CtxBelow] using hbQ
    have hpred : ∀ P : V → Prop, lamV D (fun y => truthVal (P y)) ∈ˢ interp m.M φ ρ (.pi A (.sort .zero)) := by
      intro P
      rw [hQv]
      exact lamV_mem (fun _ _ => mem_typeU_zero.2 (truthVal_mem_univ_zero _)) fun _ _ => IsTy_typeU 0 (Nat.zero_le _)
    have hsat1 : ∀ q, q ∈ˢ interp m.M φ ρ (.pi A (.sort .zero)) → Sat m.M φ [.pi A (.sort .zero)] (cons q ρ) :=
      fun q hq => (Sat_cons m.M φ).2 ⟨trivial, hQw.1, hQw.2, hq⟩
    have arg : ∀ {Γ : List Expr} {i : Nat} {e T : Expr} {ρ' : Nat → V}, Γ[i]? = some (.pi A (.sort .zero)) →
        CtxBelow adm (SetLib.bound (V := V)) φ Γ → Sat m.M φ Γ ρ' → Infer env Γ (.app (.bvar i) e) T →
        Below adm (SetLib.bound (V := V)) φ e →
        (∃ te, Infer env Γ e te) ∧ interp m.M φ ρ' e ∈ˢ interp m.M φ ρ' (A.liftN (i + 1)) := by
      intro Γ i e T ρ' hg hΓ hsat hi hbe
      obtain ⟨tf, A', B', te, hf, hr, he, hd, -⟩ := infer_app_inv hi
      have hiv := hf
      cases hf with
      | bvar hg' =>
        rw [hg] at hg'
        obtain rfl := Option.some.inj hg'
        obtain ⟨rfl, rfl⟩ := Expr.pi.inj (red_pi_inv hr)
        refine ⟨⟨_, he⟩, ?_⟩
        obtain ⟨-, hwt, hTt, hm⟩ := infer_sound (m := m.toEnvModel) hE he hΓ hbe ρ' hsat
        have hw := (infer_sound (m := m.toEnvModel) hE hiv hΓ (below_bvar.2 trivial) ρ' hsat).2.1
        rw [Expr.liftN_pi, WellDenoted_pi] at hw
        rw [← defeq_sound (m := m.toEnvModel) hE hd hΓ (infer_belowTy hE he hΓ hbe)
          (belowTy_of_below ((below_liftN _ _ _).2 hbA)) ρ' hsat hwt hw.1 hTt.ne_pt hw.2.1.ne_pt]
        exact hm
    obtain ⟨hb1', hb2'⟩ : Below adm (SetLib.bound (V := V)) φ (a.liftN 1) ∧ Below adm (SetLib.bound (V := V)) φ (b.liftN 2) :=
      ⟨(below_app.1 hb1).2, (below_app.1 hb2).2⟩
    have lift1 : ∀ (q : V) (e : Expr), interp m.M φ (cons q ρ) (e.liftN 1) = interp m.M φ ρ e := fun q e => by
      rw [interp_liftN]; congr 1
    have lift2 : ∀ (p q : V) (e : Expr), interp m.M φ (cons p (cons q ρ)) (e.liftN 2) = interp m.M φ ρ e := fun p q e => by
      rw [interp_liftN]; congr 1
    -- both arguments, typed in the context `P, P a` at the true predicate
    let q₁ := lamV D (fun _ => (truthVal True : V))
    have hq₁ : q₁ ∈ˢ interp m.M φ ρ (.pi A (.sort .zero)) := hpred fun _ => True
    obtain ⟨⟨ta, hta⟩, hma⟩ := arg (i := 0) rfl hΓ1 (hsat1 _ hq₁) hi1 hb1'
    rw [lift1, lift1] at hma
    have hval : ∀ q y, q ∈ˢ interp m.M φ ρ (.pi A (.sort .zero)) → interp m.M φ (cons q ρ) (.app (.bvar 0) (a.liftN 1)) =
        app q (interp m.M φ ρ a) ∧ interp m.M φ (cons y (cons q ρ)) (.app (.bvar 1) (b.liftN 2)) =
        app q (interp m.M φ ρ b) := fun q y _ => by
      rw [interp_app, interp_app, lift1, lift2]; exact ⟨rfl, rfl⟩
    have hsat2 : Sat m.M φ [.app (.bvar 0) (a.liftN 1), .pi A (.sort .zero)] (cons pt (cons q₁ ρ)) := by
      obtain ⟨h6, h7⟩ := BoundedFragment.Infer.mem_typeU_of (infer_sound (m := m.toEnvModel) hE hi1 hΓ1 hb1)
        (red_sound (m := m.toEnvModel) hE h1u hΓ1 (infer_belowTy hE hi1 hΓ1 hb1)) (hsat1 _ hq₁)
      refine (Sat_cons m.M φ).2 ⟨hsat1 _ hq₁, h6, IsTy_of_mem_typeU h7, ?_⟩
      rw [(hval q₁ pt hq₁).1, app_lamV hma]
      exact pt_mem_truthVal trivial
    have hΓ2 : CtxBelow adm (SetLib.bound (V := V)) φ [.app (.bvar 0) (a.liftN 1), .pi A (.sort .zero)] :=
      ctxBelow_cons.2 ⟨hb1, hΓ1⟩
    obtain ⟨⟨tb, htb⟩, hmb⟩ := arg (i := 1) rfl hΓ2 hsat2 hi2 hb2'
    rw [lift2, lift2] at hmb
    -- the statement at the predicate `· = a`
    have hq := hpred fun y => y = interp m.M φ ρ a
    unfold BoundedFragmentLink.leibniz at hx
    rw [interp_pi] at hx
    have h1 := app_mem_piV hx hq
    rw [interp_pi] at h1
    have h2 := app_mem_piV (a := pt) h1 (by
      rw [(hval _ pt hq).1, app_lamV hma]; exact pt_mem_truthVal rfl)
    rw [(hval _ pt hq).2, app_lamV hmb] at h2
    have heq := of_mem_truthVal h2
    exact Apart.value_ne m hE hs hds hΓ1 hΓ2 (hsat1 _ hq₁) hsat2 1 2 hab hta htb ((below_liftN _ _ _).1 hb1')
      ((below_liftN _ _ _).1 hb2') (by rw [lift1, lift2]; exact heq.symm)
  | @equality S us A a b hS hEq hab =>
    obtain ⟨h1, h2⟩ := hds _ hS
    obtain ⟨A', c, hp, hidx, hcs, hcf, hci⟩ := hEq
    have hnP : S.nP = 2 := by simp [IndSpec.nP, hp]
    have hnI : S.nI = 1 := by simp [IndSpec.nI, hidx]
    obtain ⟨j, c', fs, hcj, hfs, -, his, -⟩ := member_is_ctor m hE hs h1 h2 hi (by simp [hnP, hnI]) ctxBelow_nil hb
      (Sat_nil m.M φ ρ) hx
    have hcm := List.mem_of_getElem? hcj
    rw [hcs, List.mem_singleton] at hcm
    subst hcm
    rw [hcf, List.length_nil, List.length_eq_zero_iff] at hfs
    subst hfs
    have hv : interp m.M φ ρ a = interp m.M φ ρ b := by
      simp [hnP, hci, BoundedFragment.IndSpec.idxVals, BoundedFragment.envP] at his
      exact his.symm
    have hp' : S.indInfo.type.hasPis 3 = true := by
      have := Fragment.hasPis_mkPis (S.indices ++ S.params) (.sort S.sort)
      rw [List.length_append, show S.indices.length = 1 from hnI, show S.params.length = 2 from hnP] at this
      exact this
    obtain ⟨-, -, hty, -⟩ := spine (φ := φ) m.toEnvModel hE h1 _ [A, a, b] _ rfl hi hp'
    obtain ⟨_, hia⟩ := hty a (by simp)
    obtain ⟨_, hib⟩ := hty b (by simp)
    have hbs := ((below_mkAppN _ _).1 hb).2
    have hne := Apart.value_ne m hE hs hds ctxBelow_nil ctxBelow_nil (Sat_nil m.M φ ρ) (Sat_nil m.M φ ρ) 0 0 hab
      (by rw [liftN_zero]; exact hia) (by rw [liftN_zero]; exact hib) (hbs a (by simp)) (hbs b (by simp))
    rw [liftN_zero, liftN_zero] at hne
    exact hne hv

include m in
/-- **No closed term proves a false statement.** Let `E` be a false statement, itself a type, and within the admitted
level values. Then no closed term within them is inferred a type definitionally equal to `E`. -/
theorem no_proof_of_falseStatement {ds : List Decl} (hE : EnvBelow adm (SetLib.bound (V := V)) env) (hs : Env.Scoped env)
    (hds : ∀ S, Decl.ind S ∈ ds → env.find? S.name = some S.indInfo ∧ S.nest = none) {t T E : Expr}
    (h : FalseStatement ds E) (hty : IsType env E) (hbE : Below adm (SetLib.bound (V := V)) φ E)
    (hbt : Below adm (SetLib.bound (V := V)) φ t) (ht : Infer env [] t T) (hd : DefEq env [] T E) : False := by
  obtain ⟨s, u, hiE, hr⟩ := hty
  let ρ : Nat → V := fun _ => pt
  obtain ⟨-, hwT, hTT, hm⟩ := infer_sound (m := m.toEnvModel) (φ := φ) hE ht ctxBelow_nil hbt ρ (Sat_nil m.M φ ρ)
  obtain ⟨hwE, hme⟩ := BoundedFragment.Infer.mem_typeU_of
    (infer_sound (m := m.toEnvModel) (φ := φ) hE hiE ctxBelow_nil hbE)
    (red_sound (m := m.toEnvModel) (φ := φ) hE hr ctxBelow_nil (infer_belowTy hE hiE ctxBelow_nil hbE)) (Sat_nil m.M φ ρ)
  rw [defeq_sound (m := m.toEnvModel) (φ := φ) hE hd ctxBelow_nil (infer_belowTy hE ht ctxBelow_nil hbt)
    (belowTy_of_below hbE) ρ (Sat_nil m.M φ ρ) hwT hwE hTT.ne_pt (IsTy_of_mem_typeU hme).ne_pt] at hm
  exact h.no_value m hE hs hds hiE hbE ρ _ hm

end BoundedFragmentLink
