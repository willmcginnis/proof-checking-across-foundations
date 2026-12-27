/-
SPDX-License-Identifier: Apache-2.0
Part of zf-wider 0.3.0. New.
-/
import ZfWider.InstallInd

/-!
# A family of proofs goes on the list after its block

`IndSpec.oneLaw_grow`: in a model of the environment with an accepted block in it, whose former has the set that the installation gives it, all fibres of the family are
included in one member of its sort's stage, whatever the parameters and the indices, if every field of the block is a proof by its form. Then the law holds for
the list with this family on it.
-/

namespace ZfStages.Wider
open Fragment
open ZfStages ZfStages.SetLib ZfStages.IndLib

universe u

section Spine

variable {V : Type u} [IndLib V]

/-- **An abstraction over a context, applied along a spine that is well formed**, is the point or its body at fitting values. -/
theorem appList_lamCtx_cases (M : Name → List Nat → V) (φ : Name → Nat) {ρ : Nat → V} :
    ∀ {Γ : List Expr} {F : (Nat → V) → V} {vs : List V}, vs.length = Γ.length → BddCtx M φ ρ Γ F →
      SpineOk (lamCtx M φ ρ Γ F) vs.reverse →
      appList (lamCtx M φ ρ Γ F) vs.reverse = pt ∨
        (FitsVals M φ ρ Γ vs ∧ appList (lamCtx M φ ρ Γ F) vs.reverse = F (consList vs ρ))
  | [], F, [], _, _, _ => .inr ⟨trivial, rfl⟩
  | A :: Γ, F, v :: vs, hl, hb, hs => by
    rw [lamCtx_cons] at hs ⊢
    rw [List.reverse_cons, SpineOk_append_single] at hs
    rw [List.reverse_cons, appList_append, appList_cons, appList_nil]
    rcases appList_lamCtx_cases M φ (Γ := Γ) (F := fun ρ' => lamV (interp M φ ρ' A) fun x => F (cons x ρ')) (vs := vs)
        (by simpa using hl) hb.lam hs.1 with h | ⟨hfit, h⟩
    · rw [h]; exact .inl (app_pt v)
    · have ha := hs.2
      rw [h] at ha ⊢
      rcases ha with hp | ⟨F', A', hg, -, hv⟩
      · rw [hp]; exact .inl (app_pt v)
      · have hne : lamV (interp M φ (consList vs ρ) A) (fun x => F (cons x (consList vs ρ))) ≠ pt := by rw [hg]; exact graph_ne_pt
        have hA := graph_dom_unique ((lamV_eq_graph hne).symm.trans hg)
        have hv' : v ∈ˢ interp M φ (consList vs ρ) A := by rw [hA]; exact hv
        exact .inr ⟨⟨hfit, hv'⟩, app_lamV (hb.bdd hfit) hv'⟩
  | [], _, _ :: _, hl, _, _ => by simp at hl
  | _ :: _, _, [], hl, _, _ => by simp at hl

end Spine

namespace IndSpec
open Fragment.IndSpec

variable {V : Type u} [IndLib V] [LevelOracle] {H : Heads} {env : Env} {S : IndSpec}
variable (hpl : S.nest = none) (hs : Env.Scoped env) (m : EnvModel V env) (hok : S.Ok env)
  (hE : EnvShape H env) (hO : OneLaw H m) (hD : DeclShape H (.ind S))
include hpl hs m hok hE hO hD

/-- **One set of the stage includes every fibre**, whatever the parameters that fit and the indices. -/
theorem fam_oneBound (hP : ProofBlock H S) (φ : Name → Nat) :
    ∃ C, C ∈ˢ (univ (max 1 (S.u₀ (S.lparams.map φ))) : V) ∧ ∀ ps, ps.length = S.nP →
      FitsVals m.M (S.ψ (S.lparams.map φ)) base S.params ps → ∀ is, ZfStages.IndSpec.Fam S m.M (S.lparams.map φ) ps is ⊆ˢ C := by
  cases hz : S.z (S.lparams.map φ) with
  | true =>
    refine ⟨one, one_mem_univ _, fun ps _ _ is x hx => mem_one.mpr ?_⟩
    have h := IndSpec.Fam_mem_univ S m.M (S.lparams.map φ) ps is
    rw [(S.z_iff _).mp hz] at h
    exact eq_pt_of_mem_univ_zero h hx
  | false =>
    obtain ⟨C, hC, h⟩ := (proof_fields V S m.M (S.lparams.map φ) hz).2
      (fun ps => ps.length = S.nP ∧ FitsVals m.M (S.ψ (S.lparams.map φ)) base S.params ps)
      fun ps hp => allProofs_of hpl hs m hok hE hO hD hP φ hz hp.1 hp.2
    exact ⟨C, univ_mono (Nat.le_max_right _ _) hC, fun ps hl hp is => h ps ⟨hl, hp⟩ is⟩

/-- **The law for the list with the family on it.** -/
theorem oneLaw_grow (hP : ProofBlock H S) {E : Env} {m' : EnvModel V E} (hO' : OneLaw H m')
    (hfind : E.find? S.name = some S.indInfo) (hM : ∀ ls, m'.M S.name ls = ZfStages.IndSpec.famSet S m.M ls) :
    OneLaw (H.addOne S.name (S.nP + S.nI)) m' := by
  intro c ci n w hf h1 hp hc φ ls hls
  simp only [Heads.addOne, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
  rcases h1.symm with h1 | ⟨rfl, rfl⟩
  · exact hO' c ci n w hf h1 hp hc φ ls hls
  rw [hfind] at hf
  cases hf
  have hw : w = S.sort := by
    have h2 : S.indType.piConcl = .sort w := hc
    unfold IndSpec.indType at h2
    rw [piConcl_mkPis] at h2
    cases h2
    rfl
  subst hw
  have hls' : ls.length = S.lparams.length := hls
  have hmap := lparams_map_substVal hok φ hls'
  have hu : S.u₀ (S.lparams.map (Level.substVal φ S.lparams ls)) = Level.eval φ (S.sort.subst S.lparams ls) := by
    rw [Level.eval_subst]
    exact (ZfStages.IndSpec.reader₃ hok m.M (Level.substVal φ S.lparams ls)).R.u₀_eq hok.scoped.2.2.1
  obtain ⟨C, hC, hsub⟩ := fam_oneBound hpl hs m hok hE hO hD hP (Level.substVal φ S.lparams ls)
  rw [hu] at hC
  rw [hmap] at hsub
  obtain ⟨Y, hY, hin, -⟩ := hull [C, pt] (n := max 1 (Level.eval φ (S.sort.subst S.lparams ls))) (by omega) (by
    intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl
    · exact hC
    · exact pt_mem_univ (by omega))
  refine ⟨Y, hY, fun vs hvs hsp => ?_⟩
  rw [hM] at hsp ⊢
  rcases appList_lamCtx_cases m.M (S.ψ (ls.map (Level.eval φ))) (ρ := base) (Γ := S.indices ++ S.params) (vs := vs.reverse)
      (by rw [List.length_reverse, hvs, List.length_append]; unfold IndSpec.nP IndSpec.nI; omega)
      (IndSpec.fam_bdd S m.M (ls.map (Level.eval φ)) (fun ρ' => readEnv S.nP (shiftE S.nI 0 ρ')) fun ρ' => readEnv S.nI ρ')
      (by rw [List.reverse_reverse]; exact hsp) with h | ⟨hfit, h⟩
  · rw [List.reverse_reverse] at h
    have h' : appList (ZfStages.IndSpec.famSet S m.M (ls.map (Level.eval φ))) vs = pt := h
    rw [h']
    exact hin pt (by simp)
  · rw [List.reverse_reverse] at h
    have h' : appList (ZfStages.IndSpec.famSet S m.M (ls.map (Level.eval φ))) vs
        = ZfStages.IndSpec.Fam S m.M (ls.map (Level.eval φ)) (readEnv S.nP (shiftE S.nI 0 (consList vs.reverse base)))
            (readEnv S.nI (consList vs.reverse base)) := h
    rw [h']
    have hl := FitsVals_length _ _ hfit
    simp only [List.length_append] at hl
    obtain ⟨is, ps, hsplit, hi⟩ : ∃ is ps, vs.reverse = is ++ ps ∧ is.length = S.indices.length :=
      ⟨vs.reverse.take S.indices.length, vs.reverse.drop S.indices.length, (List.take_append_drop _ _).symm, by rw [List.length_take]; omega⟩
    rw [hsplit] at hfit hl ⊢
    have hpl' : ps.length = S.nP := by simp only [List.length_append] at hl; unfold IndSpec.nP; omega
    have hps := ((FitsVals_append m.M _ hi).mp hfit).1
    rw [consList_append, show S.nI = is.length from hi.symm, shiftE_consList, readEnv_consList hpl']
    exact SetLib.Sub.trans (hsub ps hpl' hps _) (hin C (by simp))

end IndSpec

end ZfStages.Wider
