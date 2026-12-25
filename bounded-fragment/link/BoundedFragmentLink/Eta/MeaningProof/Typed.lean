/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: the theorems use con-leche's `IndSpec.BlockLaw`, whitepaper/Fragment/BlockModel.lean at con-leche 4d39834, by way of BoundedFragmentLink/ConstructorsApart.lean, Apache-2.0, a copy in bounded-fragment/LICENSE-con-leche, modified: for terms typed with structure eta.)
Part of the link package bounded-fragment/link/. Made from BoundedFragmentLink/{ConstructorsApart,Parts,Projections}.lean by a script.
-/
import BoundedFragmentLink.Eta.File
import BoundedFragment.Eta.Model

/-!
# Terms that have a type by the rules with structure eta

What ConstructorsApart.lean, Parts.lean and Projections.lean prove of terms typed by con-leche's rules, for terms typed with structure eta: a constructor's value, terms that are apart, the false statements, the parts of a typed term, a
projection's value. The proofs are the old ones: they use the rules through their soundness alone, here `infer_sound`, `red_sound`, `defeq_sound` and `infer_belowTy` below.
-/

namespace BoundedFragmentLink.Eta

-- each statement is for every level oracle on purpose, as in EveryFile.lean
set_option linter.concreteInstances false

open Fragment hiding Infer Red DefEq DefEqLams DefEqIn DefOk ThmOk
open BoundedFragment.Eta (Infer Red DefEq DefEqLams DefEqIn DeclOk ChecksGiven)
open BoundedFragment BoundedFragment.SetLib BoundedFragment.UnivLib BoundedFragment.IndLib
open BoundedFragment.Eta (infer_pi_inv red_pi_inv)

section

variable [LevelOracle] {env : Env}

theorem infer_app_inv {Γ : List Expr} {f a T : Expr} (h : Infer env Γ (.app f a) T) :
    ∃ tf A B ta, Infer env Γ f tf ∧ Red env Γ tf (.pi A B) ∧ Infer env Γ a ta ∧ DefEq env Γ ta A ∧ T = B.inst a := by
  cases h with
  | app h1 h2 h3 h4 => exact ⟨_, _, _, _, h1, h2, h3, h4, rfl⟩

end

/-! ## The soundness of the rules, its conditions in one -/

/-- What the soundness of the rules asks of an environment: it is within the bound, in scope, and covers a type's constructors and recursor with the type. -/
structure Within (adm : Name → List Nat → Prop) (N : Nat) (env : Env) : Prop where
  below : EnvBelow adm N env
  inScope : Env.Scoped env
  covered : BlocksCovered adm N env

universe u

variable {V : Type u} [BoundedFragment.IndLib V] [LevelOracle] {adm : Name → List Nat → Prop} {env : Env}
  {φ : Name → Nat}

theorem infer_sound {m : BlockModel V adm env} (h : Within adm (SetLib.bound (V := V)) env) {Γ : List Expr} {e T : Expr} (hi : Infer env Γ e T)
    (hΓ : CtxBelow adm (SetLib.bound (V := V)) φ Γ) (hb : Below adm (SetLib.bound (V := V)) φ e) : InferSem m.toEnvModel φ Γ e T :=
  BoundedFragment.Eta.infer_sound BoundedFragment.expand_value BoundedFragment.projectors_below h.below h.inScope h.covered hi hΓ hb

theorem red_sound {m : BlockModel V adm env} (h : Within adm (SetLib.bound (V := V)) env) {Γ : List Expr} {e e' : Expr} (hr : Red env Γ e e')
    (hΓ : CtxBelow adm (SetLib.bound (V := V)) φ Γ) (hb : BelowTy adm (SetLib.bound (V := V)) φ e) : RedSem m.toEnvModel φ Γ e e' :=
  BoundedFragment.Eta.red_sound BoundedFragment.expand_value BoundedFragment.projectors_below h.below h.inScope h.covered hr hΓ hb

theorem defeq_sound {m : BlockModel V adm env} (h : Within adm (SetLib.bound (V := V)) env) {Γ : List Expr} {a b : Expr} (hd : DefEq env Γ a b)
    (hΓ : CtxBelow adm (SetLib.bound (V := V)) φ Γ) (ha : BelowTy adm (SetLib.bound (V := V)) φ a) (hb : BelowTy adm (SetLib.bound (V := V)) φ b) :
    DefEqSem m.toEnvModel φ Γ a b :=
  BoundedFragment.Eta.defeq_sound BoundedFragment.expand_value BoundedFragment.projectors_below h.below h.inScope h.covered hd hΓ ha hb

theorem infer_belowTy {N : Nat} (h : Within adm N env) {Γ : List Expr} {e T : Expr} (hi : Infer env Γ e T) (hΓ : CtxBelow adm N φ Γ) (hb : Below adm N φ e) : BelowTy adm N φ T :=
  BoundedFragment.Eta.infer_belowTy BoundedFragment.projectors_below h.below h.covered hi hΓ hb

/-! ## Typed spines -/

/-- A typed spine headed by a constant, at most as long as the constant's telescope: every argument is typed, and the
arguments' values fit the telescope. -/
theorem spine (m : BlockModel V adm env)
    (hE : Within adm (SetLib.bound (V := V)) env) {Γ : List Expr} {c : Name} {us : List Level} {ci : ConstInfo}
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
      exact teleFit_snoc (m := m.toEnvModel) (hfit hΓ hb1 ρ hs) hres hma

/-- The arguments of a typed application of a stored constant whose type is a telescope `Γ₀`, read at the constant's own
level values and in the empty environment. -/
theorem spine_fits (m : BlockModel V adm env) (hE : Within adm (SetLib.bound (V := V)) env)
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

section
variable (m : BlockModel V adm env)

/-- **A constructor's value**: for a well-typed, fully applied term of a constructor of an inductive type that is never a
proposition, if the term is `Below` the bound (and, if it is not closed, its context too, at values that fit it): the constructor's number with the values of its fields. -/
theorem ctor_value (hE : Within adm (SetLib.bound (V := V)) env) (hs : Env.Scoped env) {S : IndSpec}
    (hS : env.find? S.name = some S.indInfo) (hpl : S.nest = none) {j : Nat} {c : CtorSpec} (hc : S.ctors[j]? = some c)
    (hz : ∀ φ, Level.eval φ S.sort ≠ 0) {Γ : List Expr} {us : List Level} {as : List Expr} {T : Expr}
    (hi : Infer env Γ (.mkAppN (.const c.name us) as) T) (hlen : as.length = S.nP + c.fields.length)
    (hΓ : CtxBelow adm (SetLib.bound (V := V)) φ Γ)
    (hb : Below adm (SetLib.bound (V := V)) φ (.mkAppN (.const c.name us) as)) {ρ : Nat → V} (hsat : Sat m.M φ Γ ρ) :
    interp m.M φ ρ (.mkAppN (.const c.name us) as) =
      tag (S.tagOf j) (tuple ((as.map (interp m.M φ ρ)).drop S.nP)) := by
  obtain ⟨-, -, -, h4, h5, h6, -⟩ := law m hS hpl
  obtain ⟨-, hfit⟩ := spine_fits m hE hs (Γ₀ := S.fieldCtx c.fields ++ S.params) (h4 j c hc) rfl hi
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
theorem Apart.value_ne {ds : List Decl} (hE : Within adm (SetLib.bound (V := V)) env) (hs : Env.Scoped env)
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
    obtain ⟨-, -, hta, -⟩ := spine (φ := φ) m hE hcf _ _ _ rfl hia (by rw [List.length_map, ha]; exact hp)
    obtain ⟨-, -, htb, -⟩ := spine (φ := φ) m hE hcf _ _ _ rfl hib (by rw [List.length_map, hb]; exact hp)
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
theorem member_is_ctor (hE : Within adm (SetLib.bound (V := V)) env) (hs : Env.Scoped env) {S : IndSpec}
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
  obtain ⟨hus, hfit⟩ := spine_fits m hE hs (Γ₀ := S.indices ++ S.params) hS rfl hi
    (by simp [hlen, IndSpec.nI, IndSpec.nP]; omega) hΓ hb hsat
  have hadm : adm S.name (us.map (Level.eval φ)) := ((below_mkAppN _ _).1 hb).1
  -- the family's sort is at most the bound
  have hsort : S.u₀ (us.map (Level.eval φ)) ≤ SetLib.bound (V := V) := by
    have h8 := (below_instL _ _ _).1 (hE.below S.name S.indInfo hS φ us hus hadm).1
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
theorem FalseStatement.no_value {ds : List Decl} (hE : Within adm (SetLib.bound (V := V)) env) (hs : Env.Scoped env)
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
      have h1 := infer_sound (m := m) hE hiA ctxBelow_nil hbA
      have h2 := red_sound (m := m) hE hAu ctxBelow_nil (infer_belowTy hE hiA ctxBelow_nil hbA)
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
        obtain ⟨-, hwt, hTt, hm⟩ := infer_sound (m := m) hE he hΓ hbe ρ' hsat
        have hw := (infer_sound (m := m) hE hiv hΓ (below_bvar.2 trivial) ρ' hsat).2.1
        rw [Expr.liftN_pi, WellDenoted_pi] at hw
        rw [← defeq_sound (m := m) hE hd hΓ (infer_belowTy hE he hΓ hbe)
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
      obtain ⟨h6, h7⟩ := BoundedFragment.Infer.mem_typeU_of (infer_sound (m := m) hE hi1 hΓ1 hb1)
        (red_sound (m := m) hE h1u hΓ1 (infer_belowTy hE hi1 hΓ1 hb1)) (hsat1 _ hq₁)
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
    obtain ⟨-, -, hty, -⟩ := spine (φ := φ) m hE h1 _ [A, a, b] _ rfl hi hp'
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
theorem no_proof_of_falseStatement {ds : List Decl} (hE : Within adm (SetLib.bound (V := V)) env) (hs : Env.Scoped env)
    (hds : ∀ S, Decl.ind S ∈ ds → env.find? S.name = some S.indInfo ∧ S.nest = none) {t T E : Expr}
    (h : FalseStatement ds E) (hty : IsType env E) (hbE : Below adm (SetLib.bound (V := V)) φ E)
    (hbt : Below adm (SetLib.bound (V := V)) φ t) (ht : Infer env [] t T) (hd : DefEq env [] T E) : False := by
  obtain ⟨s, u, hiE, hr⟩ := hty
  let ρ : Nat → V := fun _ => pt
  obtain ⟨-, hwT, hTT, hm⟩ := infer_sound (m := m) (φ := φ) hE ht ctxBelow_nil hbt ρ (Sat_nil m.M φ ρ)
  obtain ⟨hwE, hme⟩ := BoundedFragment.Infer.mem_typeU_of
    (infer_sound (m := m) (φ := φ) hE hiE ctxBelow_nil hbE)
    (red_sound (m := m) (φ := φ) hE hr ctxBelow_nil (infer_belowTy hE hiE ctxBelow_nil hbE)) (Sat_nil m.M φ ρ)
  rw [defeq_sound (m := m) (φ := φ) hE hd ctxBelow_nil (infer_belowTy hE ht ctxBelow_nil hbt)
    (belowTy_of_below hbE) ρ (Sat_nil m.M φ ρ) hwT hwE hTT.ne_pt (IsTy_of_mem_typeU hme).ne_pt] at hm
  exact FalseStatement.no_value m hE hs hds h hiE hbE ρ _ hm

end

/-! ## The parts of a well-typed term -/

/-- **Every part of a well-typed term is well typed where it stands**, with terms put in for the variables that a `let` binds. -/
theorem typed_part (m : BlockModel V adm env) (hE : Within adm (bound (V := V)) env) {t : Expr} {ρt : Nat → V} {e : Expr} {ρe : Nat → V} (h : PartAt m.M φ t ρt e ρe) :
    ∀ {σ : List (Nat × Expr)} {ρ : Nat → V} {Γ : List Expr} {T : Expr}, before m.M φ σ ρ = ρt → Infer env Γ (putIn σ t) T → CtxBelow adm (bound (V := V)) φ Γ →
      Below adm (bound (V := V)) φ (putIn σ t) → Sat m.M φ Γ ρ →
    ∃ (σ' : List (Nat × Expr)) (ρ' : Nat → V) (Γ' : List Expr) (T' : Expr), before m.M φ σ' ρ' = ρe ∧ Infer env Γ' (putIn σ' e) T' ∧ CtxBelow adm (bound (V := V)) φ Γ' ∧
      Below adm (bound (V := V)) φ (putIn σ' e) ∧ Sat m.M φ Γ' ρ' := by
  induction h with
  | whole => intro σ ρ Γ T h1 h2 h3 h4 h5; exact ⟨σ, ρ, Γ, T, h1, h2, h3, h4, h5⟩
  | fn _ ih =>
    intro σ ρ Γ T h1 h2 h3 h4 h5
    rw [putIn_app] at h2 h4
    cases h2 with
    | app hf => exact ih h1 hf h3 (below_app.1 h4).1 h5
  | arg _ ih =>
    intro σ ρ Γ T h1 h2 h3 h4 h5
    rw [putIn_app] at h2 h4
    cases h2 with
    | app _ _ ha => exact ih h1 ha h3 (below_app.1 h4).2 h5
  | lamType _ ih =>
    intro σ ρ Γ T h1 h2 h3 h4 h5
    rw [putIn_lam] at h2 h4
    cases h2 with
    | lam hA => exact ih h1 hA h3 (below_lam.1 h4).1 h5
  | @lamBody A b _ x _ _ hx _ ih =>
    intro σ ρ Γ T h1 h2 h3 h4 h5
    rw [putIn_lam] at h2 h4
    have hw := (WellDenoted_lam m.M φ ρ _ _).1 (infer_sound (m := m) hE h2 h3 h4 ρ h5).1
    cases h2 with
    | lam _ _ hb =>
      refine ih (σ := up σ) (ρ := cons x ρ) (by rw [before_up, h1]) hb (ctxBelow_cons.2 ⟨(below_lam.1 h4).1, h3⟩) (below_lam.1 h4).2 ((Sat_cons m.M φ).2 ⟨h5, hw.1, hw.2.1, ?_⟩)
      rw [interp_putIn, h1]; exact hx
  | piType _ ih =>
    intro σ ρ Γ T h1 h2 h3 h4 h5
    rw [putIn_pi] at h2 h4
    cases h2 with
    | pi hA => exact ih h1 hA h3 (below_pi.1 h4).1 h5
  | @piBody A b _ x _ _ hx _ ih =>
    intro σ ρ Γ T h1 h2 h3 h4 h5
    rw [putIn_pi] at h2 h4
    have hw := (WellDenoted_pi m.M φ ρ _ _).1 (infer_sound (m := m) hE h2 h3 h4 ρ h5).1
    cases h2 with
    | pi _ _ hb =>
      refine ih (σ := up σ) (ρ := cons x ρ) (by rw [before_up, h1]) hb (ctxBelow_cons.2 ⟨(below_pi.1 h4).1, h3⟩) (below_pi.1 h4).2 ((Sat_cons m.M φ).2 ⟨h5, hw.1, hw.2.1, ?_⟩)
      rw [interp_putIn, h1]; exact hx
  | letType _ ih =>
    intro σ ρ Γ T h1 h2 h3 h4 h5
    rw [putIn_letE] at h2 h4
    cases h2 with
    | letE hT => exact ih h1 hT h3 (below_letE.1 h4).1 h5
  | letValue _ ih =>
    intro σ ρ Γ T h1 h2 h3 h4 h5
    rw [putIn_letE] at h2 h4
    cases h2 with
    | letE _ _ hv => exact ih h1 hv h3 (below_letE.1 h4).2.1 h5
  | @letBody T' v b _ _ _ _ ih =>
    intro σ ρ Γ T h1 h2 h3 h4 h5
    rw [putIn_letE] at h2 h4
    cases h2 with
    | letE _ _ _ _ hb =>
      have h6 := below_inst (below_letE.1 h4).2.1 _ 0 (below_letE.1 h4).2.2
      rw [putIn_snoc] at hb h6
      refine ih (σ := up σ ++ [(0, putIn σ v)]) (ρ := ρ) ?_ hb h3 h6 h5
      rw [before_snoc, before_up, interp_putIn, h1]

/-! ## A projection -/

/-- **A projection's value.** -/
theorem projection_value (m : BlockModel V adm env) (hE : Within adm (SetLib.bound (V := V)) env) (hs : Env.Scoped env) {S : IndSpec} {c : CtorSpec}
    (hS : env.find? S.name = some S.indInfo) (hpl : S.nest = none) (hrec : env.find? S.recName = some S.recInfo) (hone : S.ctors = [c]) (hidx : S.indices = [])
    {us : List Level} {params binders : List Expr} {motive s : Expr} {k : Nat} (hp : params.length = S.nP) (hb : binders.length = c.fields.length + c.recFields.length)
    (hk : k < c.fields.length) {Γ : List Expr} {T : Expr} (hi : Infer env Γ (projectionTerm S us params motive binders k s) T)
    (hΓ : CtxBelow adm (SetLib.bound (V := V)) φ Γ) (hbe : Below adm (SetLib.bound (V := V)) φ (projectionTerm S us params motive binders k s)) {ρ : Nat → V} (hsat : Sat m.M φ Γ ρ) :
    ∃ fs : List V, fs.length = c.fields.length ∧
      ((us.drop (us.length - S.lparams.length)).length = S.lparams.length ∧ adm c.name ((us.drop (us.length - S.lparams.length)).map (Level.eval φ)) ∧
        ∀ ρ₂, TeleFitV m.M φ ρ₂ ((S.ctorType c).instL S.lparams (us.drop (us.length - S.lparams.length))) (params.map (interp m.M φ ρ) ++ fs)) ∧
      interp m.M φ ρ s = appList (m.M c.name ((us.drop (us.length - S.lparams.length)).map (Level.eval φ))) (params.map (interp m.M φ ρ) ++ fs) ∧
      (fs[k]? = some (interp m.M φ ρ (projectionTerm S us params motive binders k s)) ∨ interp m.M φ ρ T ∈ˢ univ 0) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := law m hS hpl
  have hn : S.n = 1 := by simp [IndSpec.n, hone]
  have hnI : S.nI = 0 := by simp [IndSpec.nI, hidx]
  have hc : S.ctors[0]? = some c := by simp [hone]
  have hctor := h4 0 c hc
  have hcm : c ∈ S.ctors := by simp [hone]
  -- the term's values fit the recursor's telescope
  obtain ⟨hus, hfit⟩ := spine_fits m hE hs (Γ₀ := S.recCtx) hrec rfl hi
    (by rw [IndSpec.length_recCtx]; simp [hp, hn, hnI]; omega) hΓ hbe hsat
  have hadm : adm S.recName (us.map (Level.eval φ)) := ((BoundedFragment.below_mkAppN _ _).1 hbe).1
  have hbr := (BoundedFragment.below_instL _ _ _).1 (hE.below S.recName S.recInfo hrec φ us hus hadm).1
  generalize hφr : valOf S.recInfo.lparams (us.map (Level.eval φ)) = φr at hfit
  have hφs : ∀ n ∈ S.recLparams, Level.substVal φ S.recLparams us n = φr n := fun n hn => by rw [← hφr]; exact BoundedFragment.substVal_eq_valOf hus n hn
  have hls : S.lparams.map φr = (us.drop (us.length - S.lparams.length)).map (Level.eval φ) := by
    rw [← IndSpec.lparams_map_substVal_rec h1 φ hus]
    exact List.map_congr_left fun n hn => (hφs n (S.lparams_sub_recLparams hn)).symm
  have hlm : S.lparams.map (Level.substVal φ S.recLparams us) = S.lparams.map φr := List.map_congr_left fun n hn => hφs n (S.lparams_sub_recLparams hn)
  have hψ : ∀ n ∈ S.lparams, S.ψ (S.lparams.map φr) n = φr n := by
    intro n hn
    have h := substVal_eq_valOf (φ := φr) (ps := S.lparams) (ls := S.lvls) (by simp [IndSpec.lvls]) n hn
    rw [IndSpec.lvls, List.map_map] at h
    have h' : Level.substVal φr S.lparams (S.lparams.map .param) n = φr n := congrFun (Level.substVal_self φr S.lparams) n
    exact h.symm.trans h'
  have hadmS : adm S.name (S.lparams.map φr) := by
    have h := fam_adm_of_recType_below hbr
    rw [← hlm]; exact h
  have hadmC : adm c.name (S.lparams.map φr) := by
    have h := ((below_mkPis _ _).1 hbr).1 (S.minorTy c 0) (by simp [IndSpec.minorsCtx, hn, hone])
    unfold IndSpec.minorTy at h
    have h' := ((below_mkAppN _ _).1 ((below_mkPis _ _).1 h).2).2 (.mkAppN (.const c.name S.lvls) (Expr.varsAt (c.recFields.length + c.fields.length + 0 + 1) S.nP ++ Expr.varsAt c.recFields.length c.fields.length)) (by simp)
    have h2 : adm c.name (S.lvls.map (Level.eval (Level.substVal φ S.recLparams us))) := ((below_mkAppN _ _).1 h').1
    rw [IndSpec.lvls, List.map_map] at h2
    rw [← hlm]; exact h2
  -- the family's sort is at most the bound
  have hbd : S.u₀ (S.lparams.map φr) ≤ SetLib.bound (V := V) := by
    have h8 := (hE.below S.name S.indInfo hS φr S.lvls (by simp [IndSpec.lvls]; rfl) (by rw [IndSpec.lvls, List.map_map]; exact hadmS)).1
    rw [below_instL] at h8
    have h10 := below_sort.1 ((below_mkPis _ _).1 h8).2
    have h9 : S.sort.eval (Level.substVal φr S.indInfo.lparams S.lvls) = S.sort.eval (S.ψ (S.lparams.map φr)) := by
      refine eval_congr_of_paramsIn (fun n hn => ?_) S.sort h1.2.2.1
      have := substVal_eq_valOf (φ := φr) (ps := S.lparams) (ls := S.lvls) (by simp [IndSpec.lvls]) n hn
      rw [IndSpec.lvls, List.map_map] at this
      exact this
    rw [h9] at h10
    exact Nat.le_of_lt h10
  have hnr : S.NoRecDep := fun c hc => (h1.2.2.2.1 c hc).2.1
  have R : BoundedFragment.IndSpec.Reader S (env := env) m.M φr (BoundedFragment.IndSpec.Fam S m.M) m.M φr :=
    { agree := fun _ _ _ => rfl
      fam := h5
      val := fun _ _ => rfl
      adm := fun ps is _ _ => BoundedFragment.IndSpec.adm_Fam_of S m.M _ hbd hnr (BoundedFragment.IndSpec.contOk_of_plain S m.M _ hpl ps) is }
  -- the structure's value is the constructor's
  obtain ⟨ps, hps⟩ : ∃ ps, ps = (params.map (interp m.M φ ρ)).reverse := ⟨_, rfl⟩
  have hpl' : ps.length = S.nP := by simp [hps, hp]
  have hrev : ((params ++ [motive, binders.foldr Expr.lam (.bvar (binders.length - 1 - k)), s]).map (interp m.M φ ρ)).reverse =
      interp m.M φ ρ s :: [] ++ [interp m.M φ ρ (binders.foldr Expr.lam (.bvar (binders.length - 1 - k)))] ++ [interp m.M φ ρ motive] ++ ps := by simp [hps]
  rw [hrev, R.fits_recCtx_iff h1 (by simp [hnI]) (by simp [hn]) hpl'] at hfit
  obtain ⟨hfp, -, -, -, hsv⟩ := hfit
  obtain ⟨j, c', fs, hc', hff, -, hx⟩ := (BoundedFragment.IndSpec.mem_Fam S m.M _ hbd hnr (h7 _ _ (by simp) hadmS hfp) (BoundedFragment.IndSpec.contOk_of_plain S m.M _ hpl _)).1 hsv
  obtain ⟨rfl, rfl⟩ : 0 = j ∧ c = c' := by
    rw [hone] at hc'
    cases j with
    | zero => exact ⟨rfl, by simpa using hc'⟩
    | succ j => simp at hc'
  have hfl := BoundedFragment.IndSpec.FitsFields_length S m.M _ hff
  -- the constructor's telescope, at the parameters and these fields
  have husj : (us.drop (us.length - S.lparams.length)).length = S.lparams.length := by
    have := congrArg List.length hls; simpa using this.symm
  generalize husjd : us.drop (us.length - S.lparams.length) = usj at hls husj ⊢
  have hφc : ∀ n ∈ S.lparams, Level.substVal φ S.lparams usj n = φr n :=
    List.map_inj_left.1 ((map_substVal_eq φ h1.2.2.2.2.2.1 husj).trans hls.symm)
  have R' : BoundedFragment.IndSpec.Reader S (env := env) m.M φr (BoundedFragment.IndSpec.Fam S m.M) m.M (Level.substVal φ S.lparams usj) :=
    { agree := fun _ _ _ => rfl
      fam := h5
      val := hφc
      adm := R.adm }
  have hctx₂ : ∀ ρ₂ : Nat → V, _ := fun ρ₂ => by
    obtain ⟨wdC, tyC, -⟩ := m.type_ok c.name (S.ctorInfo c) hctor φ ρ₂ usj husj (by rw [← hls]; exact hadmC)
    rw [WellDenoted_instL] at wdC
    rw [interp_instL] at tyC
    exact (R'.idxFit_of_wd h1 hcm wdC tyC (BoundedFragment.IndSpec.NestFit_of_plain hpl) hpl' hfp).2 fs hff
  have hctx := hctx₂ ρ
  have htele₂ : ∀ ρ₂, TeleFitV m.M φ ρ₂ ((S.ctorType c).instL S.lparams usj) (params.map (interp m.M φ ρ) ++ fs.reverse) := by
    intro ρ₂
    have hfitC : FitsVals m.M (Level.substVal φ S.lparams usj) ρ₂ (S.fieldCtx c.fields ++ S.params) (fs ++ ps) :=
      (FitsVals_append _ _ (by rw [hfl, S.length_fieldCtx])).2 ⟨(R'.fits_params h1).2 hfp, (hctx₂ ρ₂).1⟩
    rw [TeleFitV_instL, IndSpec.ctorType, TeleFitV_mkPis m.M _ (by simp [hp, hfl, S.length_fieldCtx, IndSpec.nP]; omega)]
    simpa [hps] using hfitC
  have htele := htele₂ ρ
  -- its value there
  have hM : BoundedFragment.IndSpec.M₁ S m.M = m.M := by
    funext n ls'
    simp only [BoundedFragment.IndSpec.M₁, BoundedFragment.IndSpec.M₁F]
    split
    · next h => rw [h, h5]; rfl
    · rfl
  have hval : interp m.M φ ρ s = appList (m.M c.name (usj.map (Level.eval φ))) (params.map (interp m.M φ ρ) ++ fs.reverse) := by
    rw [hx, ← hls, h6 0 c hc]
    unfold BoundedFragment.IndSpec.ctorSet
    rw [hM]
    have hfitC' : FitsVals m.M (S.ψ (S.lparams.map φr)) base (S.fieldCtx c.fields ++ S.params) (fs ++ ps) := by
      have R'' : BoundedFragment.IndSpec.Reader S (env := env) m.M φr (BoundedFragment.IndSpec.Fam S m.M) m.M (S.ψ (S.lparams.map φr)) :=
        { agree := fun _ _ _ => rfl
          fam := h5
          val := hψ
          adm := R.adm }
      exact (FitsVals_append _ _ (by rw [hfl, S.length_fieldCtx])).2 ⟨(R''.fits_params h1).2 hfp, R''.fits_fieldCtx_of_idx h1 (h1.2.2.2.1 c hcm).1 hpl' hfp hff hctx.2.1⟩
    have h := appList_lamCtx m.M (S.ψ (S.lparams.map φr)) (F := fun ρ' => BoundedFragment.IndSpec.ctorVal S (S.lparams.map φr) 0 (readEnv c.fields.length ρ')) hfitC'
    rw [show params.map (interp m.M φ ρ) ++ fs.reverse = (fs ++ ps).reverse by simp [hps], h, consList_append, readEnv_consList hfl]
  refine ⟨fs.reverse, by simp [hfl], ⟨husj, by rw [← hls]; exact hadmC, htele₂⟩, hval, ?_⟩
  -- the written term's value
  obtain ⟨wde, -, tyT, memT⟩ := infer_sound (m := m) hE hi hΓ hbe ρ hsat
  by_cases hne : interp m.M φ ρ (projectionTerm S us params motive binders k s) = pt
  · refine .inr ?_
    rcases tyT with h | h
    · exact h
    · exact absurd (hne ▸ memT) h.2
  · refine .inl (proj_value m.toEnvModel φ hone hidx hrec hctor hus husj ?_ hadm (by rw [← hls]; exact hadmC) hp hb hk rfl wde hne (by simp [hfl]) hval htele)
    rw [husj, husjd]

end BoundedFragmentLink.Eta
