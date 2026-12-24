/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: `appList_tower` and its proof restate con-leche's `appList_of_wd` (the file Read.lean of its proof fragment at 4d39834, Apache-2.0, a copy in bounded-fragment/LICENSE-con-leche), modified: for values
in place of terms. The rest is new.)
Part of bounded-fragment 0.4.0. New: the value, in the model, of the term that stands for a projection.
-/
import BoundedFragment.Sound
import BoundedFragment.InstallIota

/-!
# What is written for a projection is the field

The checked terms have no projection. The reader writes `s.k`, for `s` in a structure `I`, as `I.rec us params motive (fun f₀ … h₀ … => f_k) s`
(`ProvedCore/ExportFile.lean`, `TermSays.proj`). `proj_value` says what that is in the model: where the value of `s` is the constructor's at some fields, and the value of the written term is not
the point, it is the value of field `k`. (The point is the one value every proof has. Where the value of the written term is the point, that term is a proof, or a field that is one.)

Asked are the conditions the reader's shape gives (the recursor of the structure, as many binders as its premise has) and that the term is well denoted, which con-leche's soundness gives for a well-typed term within
the bound. Nothing is asked of the motive, the binders' types or the levels.
-/

namespace BoundedFragment
open Fragment
open BoundedFragment.SetLib BoundedFragment.UnivLib BoundedFragment.IndLib

universe u
variable {V : Type u} [IndLib V] {M : Name → List Nat → V} {φ : Name → Nat}

/-- An abstraction tower applied to values, when the result is not the point: the values fit the tower's context, and the result is its body there. (con-leche's `appList_of_wd`, on values.) -/
theorem appList_tower {ρ₀ : Nat → V} : ∀ {vs : List V} {Γ : List Expr} {F : (Nat → V) → V},
    SpineOk (lamCtx M φ ρ₀ Γ F) vs → appList (lamCtx M φ ρ₀ Γ F) vs ≠ pt → vs.length = Γ.length →
    FitsVals M φ ρ₀ Γ vs.reverse ∧ appList (lamCtx M φ ρ₀ Γ F) vs = F (consList vs.reverse ρ₀) := by
  intro vs
  induction vs generalizing ρ₀ with
  | nil =>
    intro Γ F _ _ hlen
    cases Γ with
    | nil => exact ⟨trivial, rfl⟩
    | cons _ _ => simp at hlen
  | cons v vs ih =>
    intro Γ F hok hne hlen
    obtain ⟨Γ', A, rfl⟩ : ∃ Γ' A, Γ = Γ' ++ [A] := by
      rcases List.eq_nil_or_concat Γ with h | ⟨Γ', A, h⟩
      · subst h; simp at hlen
      · exact ⟨Γ', A, by simpa [List.concat_eq_append] using h⟩
    have hlen' : vs.length = Γ'.length := by simpa using hlen
    obtain ⟨hap, hok'⟩ := hok
    rw [appList_cons] at hne ⊢
    have hne₀ : lamCtx M φ ρ₀ (Γ' ++ [A]) F ≠ pt := fun h => hne (by rw [h, app_pt, appList_pt])
    have hstep : ∀ hmem : v ∈ˢ interp M φ ρ₀ A, app (lamCtx M φ ρ₀ (Γ' ++ [A]) F) v = lamCtx M φ (cons v ρ₀) Γ' F := fun hmem => by
      rw [lamCtx_append, lamCtx_cons, lamCtx_nil, app_lamV hmem]
    have hmem : v ∈ˢ interp M φ ρ₀ A := by
      rw [lamCtx_append, lamCtx_cons, lamCtx_nil] at hap hne₀
      rw [lamV_eq_graph hne₀] at hap
      exact (appliesTo_graph.mp hap).2
    rw [hstep hmem] at hok' hne ⊢
    obtain ⟨hfit, hval⟩ := ih hok' hne hlen'
    refine ⟨?_, ?_⟩
    · rw [List.reverse_cons]
      exact (FitsVals_append M φ (by simpa using FitsVals_length M φ hfit)).mpr ⟨⟨trivial, by simpa using hmem⟩, by simpa using hfit⟩
    · rw [List.reverse_cons, consList_append]
      exact hval

/-- The body of a well-denoted abstraction tower, under values that fit it. -/
theorem wd_body_of_mkLams : ∀ {Γ : List Expr} {b : Expr} {ρ : Nat → V} {vs : List V},
    WellDenoted M φ ρ (Expr.mkLams Γ b) → FitsVals M φ ρ Γ vs → WellDenoted M φ (consList vs ρ) b
  | [], _, _, [], h, _ => h
  | [], _, _, _ :: _, _, hf => hf.elim
  | _ :: _, _, _, [], _, hf => hf.elim
  | A :: Γ, b, ρ, v :: vs, h, hf => by
    rw [Expr.mkLams_cons] at h
    have h1 := wd_body_of_mkLams h hf.1
    rw [WellDenoted_lam] at h1
    exact h1.2.2 v hf.2

theorem spineOk_of_mkAppN {ρ : Nat → V} : ∀ {args : List Expr} {f : Expr}, WellDenoted M φ ρ (Expr.mkAppN f args) → SpineOk (interp M φ ρ f) (args.map (interp M φ ρ))
  | [], _, _ => trivial
  | a :: args, f, h => by
    rw [Expr.mkAppN_cons] at h
    have h1 := (WellDenoted_mkAppN M φ h).1
    rw [WellDenoted_app] at h1
    exact ⟨h1.2.2, spineOk_of_mkAppN (f := .app f a) h⟩

theorem foldr_lam (b : Expr) : ∀ As : List Expr, As.foldr Expr.lam b = Expr.mkLams As.reverse b := by
  have key : ∀ (Γ : List Expr) (A b : Expr), Expr.mkLams (Γ ++ [A]) b = .lam A (Expr.mkLams Γ b) := by
    intro Γ
    induction Γ with
    | nil => intro A b; rfl
    | cons B Γ ih => intro A b; exact ih A (.lam B b)
  intro As
  induction As with
  | nil => rfl
  | cons A As ih => rw [List.foldr_cons, ih, List.reverse_cons, key]

/-- **The value of what is written for a projection.** `S` is a stored inductive type without indices, with one constructor `c`; `minor` picks field `k` of `c`; the term is the recursor of `S` at some
parameters, a motive, `minor` and `s`. If it is well denoted and its value is not the point, and the value of `s` is the constructor's at the same parameters and fields `fs`, its value is `fs[k]`. -/
theorem proj_value {adm : Name → List Nat → Prop} {env : Env} (m : EnvModel V adm env) (φ : Name → Nat) {S : IndSpec} {c : CtorSpec} (hone : S.ctors = [c]) (hidx : S.indices = [])
    (hrec : env.find? S.recName = some S.recInfo) (hctor : env.find? c.name = some (S.ctorInfo c)) {us usj : List Level} (hus : us.length = S.recLparams.length)
    (husj : usj.length = S.lparams.length) (hlv : usj.map (Level.eval φ) = (us.drop (us.length - usj.length)).map (Level.eval φ))
    (hadm : adm S.recName (us.map (Level.eval φ))) (hadmc : adm c.name (usj.map (Level.eval φ)))
    {params binders : List Expr} {motive s : Expr} {k : Nat} (hp : params.length = S.nP) (hb : binders.length = c.fields.length + c.recFields.length) (hk : k < c.fields.length)
    {ρ : Nat → V} {e : Expr}
    (he : e = Expr.mkAppN (.const S.recName us) (params ++ [motive, binders.foldr Expr.lam (.bvar (binders.length - 1 - k)), s]))
    (hwd : WellDenoted m.M φ ρ e) (hne : interp m.M φ ρ e ≠ pt) {fs : List V} (hfs : fs.length = c.fields.length)
    (hs : interp m.M φ ρ s = appList (m.M c.name (usj.map (Level.eval φ))) (params.map (interp m.M φ ρ) ++ fs))
    (hfit : TeleFitV m.M φ ρ ((S.ctorType c).instL S.lparams usj) (params.map (interp m.M φ ρ) ++ fs)) :
    fs[k]? = some (interp m.M φ ρ e) := by
  subst he
  have hn : S.n = 1 := by simp [IndSpec.n, hone]
  have hnI : S.nI = 0 := by simp [IndSpec.nI, hidx]
  obtain ⟨wdT, -, memT⟩ := m.type_ok S.recName S.recInfo hrec φ ρ us hus hadm
  generalize hmin : binders.foldr Expr.lam (.bvar (binders.length - 1 - k)) = minor at *
  have hpis : (S.recType.instL S.recLparams us).hasPis (params ++ [motive, minor, s]).length = true := by
    rw [Expr.hasPis_instL, IndSpec.recType]
    have hl : (params ++ [motive, minor, s]).length = (S.famVars (S.n + 1) :: S.indicesAt (S.n + 1) ++ S.minorsCtx ++ [S.motiveTy] ++ S.params).length := by
      simp [IndSpec.indicesAt, hidx, IndSpec.length_minorsCtx, hn, hp, IndSpec.nP]
      omega
    rw [hl]
    exact hasPis_mkPis _ _
  have hfitR := teleFitV_of_teleFit m.M φ ρ hpis (teleFit_of_ne_pt (m := m) (f := .const S.recName us) wdT (by rw [interp_const]; exact memT) hpis hwd hne)
  rw [interp_mkAppN_appList, interp_const] at hne ⊢
  obtain ⟨ps, hps⟩ : ∃ ps, ps = params.map (interp m.M φ ρ) := ⟨_, rfl⟩
  have hpl : ps.length = S.nP := by rw [hps, List.length_map, hp]
  have hargs : (params ++ [motive, minor, s]).map (interp m.M φ ρ) =
      (ps ++ [interp m.M φ ρ motive, interp m.M φ ρ minor]) ++ [appList (m.M c.name (usj.map (Level.eval φ))) (ps ++ fs)] := by
    simp [hps, hs]
  rw [← hps] at hfit
  rw [hargs] at hne hfitR ⊢
  -- the recursor's rule
  have hrl : (⟨c.name, c.fields.length, S.ruleRhs c 0, none, S.isK⟩ : RecRule) ∈ S.rules := by
    simp [IndSpec.rules, hn, hone]
  obtain ⟨heq, hwr, hsp⟩ := m.rec_rules S.recName S.recInfo S.nP 1 S.n S.nI S.rules hrec rfl _ hrl rfl (S.ctorInfo c) hctor φ ρ us usj
    (ps ++ [interp m.M φ ρ motive, interp m.M φ ρ minor]) (ps ++ fs) hus husj hadm hadmc (by simp [hpl, hn, hnI]) (by simp [hpl, hfs]) hfitR hfit hlv
    (by
      rw [List.take_left' hpl, List.take_left' hpl]
      intro p hp' _ _
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp'
      simp)
    (by
      intro B ρ' I lsI rps ridx _ _ _ p hp'
      rw [List.drop_eq_nil_of_le (by simp [hpl, hn])] at hp'
      simp at hp')
    hne
  have h2 : (ps ++ [interp m.M φ ρ motive, interp m.M φ ρ minor]).take (S.nP + 1 + S.n) ++ (ps ++ fs).drop S.nP = ps ++ [interp m.M φ ρ motive, interp m.M φ ρ minor] ++ fs := by
    rw [List.take_of_length_le (by simp [hpl, hn]), List.drop_left' hpl]
  rw [h2] at heq hsp
  rw [heq] at hne ⊢
  clear heq hfitR hfit h2 memT wdT hpis
  -- its right-hand side, an abstraction tower over parameters, motive, minor premise and fields
  rw [WellDenoted_instL] at hwr
  rw [interp_instL] at hsp hne ⊢
  generalize hφ' : Level.substVal φ S.recInfo.lparams us = φ' at *
  have hrhs : S.ruleRhs c 0 = Expr.mkLams (S.ruleCtx c) (Expr.mkAppN (.bvar c.fields.length)
      (Expr.varsAt 0 c.fields.length ++ c.recFields.map fun kf => S.ihVal c.fields.length kf.1 kf.2)) := by
    simp [IndSpec.ruleRhs, hn]
  simp only at hwr hsp hne ⊢
  rw [hrhs] at hwr hsp hne ⊢
  rw [interp_mkLams] at hsp hne ⊢
  have hlen : (ps ++ [interp m.M φ ρ motive, interp m.M φ ρ minor] ++ fs).length = (S.ruleCtx c).length := by
    simp [IndSpec.ruleCtx, IndSpec.length_fieldCtxAt, IndSpec.length_minorsCtx, hn, hpl, hfs, IndSpec.nP]
    omega
  obtain ⟨hf1, hv1⟩ := appList_tower hsp hne hlen
  have hwb := wd_body_of_mkLams hwr hf1
  rw [hv1] at hne ⊢
  have henv : (ps ++ [interp m.M φ ρ motive, interp m.M φ ρ minor] ++ fs).reverse = fs.reverse ++ (interp m.M φ ρ minor :: interp m.M φ ρ motive :: ps.reverse) := by simp
  rw [henv, consList_append] at hwb hne ⊢
  -- which is the minor premise at the fields and the induction hypotheses
  have hok2 := spineOk_of_mkAppN hwb
  rw [interp_mkAppN_appList] at hne ⊢
  have hbv : interp m.M φ' (consList fs.reverse (consList (interp m.M φ ρ minor :: interp m.M φ ρ motive :: ps.reverse) ρ)) (.bvar c.fields.length) = interp m.M φ ρ minor := by
    rw [interp_bvar, ← hfs, ← List.length_reverse, ← Nat.zero_add fs.reverse.length, consList_ge]; rfl
  have hvars : (Expr.varsAt 0 c.fields.length).map (interp m.M φ' (consList fs.reverse (consList (interp m.M φ ρ minor :: interp m.M φ ρ motive :: ps.reverse) ρ))) = fs := by
    rw [interp_varsAt, shiftE_zero_zero, ← hfs, readEnv_consList List.length_reverse, List.reverse_reverse]
  rw [hbv, List.map_append, hvars] at hok2 hne ⊢
  obtain ⟨hs', hhs⟩ : ∃ hs', hs' = (c.recFields.map fun kf => S.ihVal c.fields.length kf.1 kf.2).map
      (interp m.M φ' (consList fs.reverse (consList (interp m.M φ ρ minor :: interp m.M φ ρ motive :: ps.reverse) ρ))) := ⟨_, rfl⟩
  have hhl : hs'.length = c.recFields.length := by simp [hhs]
  rw [← hhs] at hok2 hne ⊢
  -- and the minor premise picks field `k`
  have hm : interp m.M φ ρ minor = lamCtx m.M φ ρ binders.reverse (fun ρ' => ρ' (binders.length - 1 - k)) := by
    rw [← hmin, foldr_lam, interp_mkLams]; rfl
  rw [hm] at hok2 hne ⊢
  obtain ⟨-, hv2⟩ := appList_tower hok2 hne (by simp [hfs, hhl, hb])
  rw [hv2, IndSpec.consList_getD (by simp [hfs, hhl, hb]; omega)]
  have hkl : k < fs.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_reverse (by simp [hfs, hhl, hb]; omega), List.length_append, hfs, hhl, hb,
    show c.fields.length + c.recFields.length - 1 - (c.fields.length + c.recFields.length - 1 - k) = k by omega, List.getElem?_append_left hkl, List.getElem?_eq_getElem hkl]
  rfl

end BoundedFragment
