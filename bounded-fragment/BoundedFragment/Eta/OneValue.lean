/-
SPDX-License-Identifier: MIT OR Apache-2.0
New in bounded-fragment. The proof of `OneValueStatement`.
-/
import BoundedFragment.Eta.OneValueStatement

namespace BoundedFragment
open Fragment BoundedFragment.SetLib

universe u

variable {V : Type u} [IndLib V] {S : IndSpec} {c : CtorSpec} {M : Name → List Nat → V}

-- As in BoundedFragmentLink.teleFitV_scoped, agreement extends under each binder.
private theorem teleFitV_scoped {φ φ' : Name → Nat} {ns : List Name}
    (hφ : ∀ n ∈ ns, φ n = φ' n) :
    ∀ {vs : List V} {T : Expr} {k : Nat} {ρ ρ' : Nat → V}, T.closedAt k = true →
      T.lparamsIn ns = true → (∀ i, i < k → ρ i = ρ' i) → TeleFitV M φ ρ T vs → TeleFitV M φ' ρ' T vs
  | [], _, _, _, _, _, _, _, _ => TeleFitV_nil _ _ _ _
  | v :: vs, .pi A B, k, ρ, ρ', hc, hl, hρ, hfit => by
    simp only [Expr.closedAt_pi, Bool.and_eq_true] at hc
    simp only [Expr.lparamsIn_pi, Bool.and_eq_true] at hl
    rw [TeleFitV_pi_cons, interp_closedAt hc.1 hρ, interp_lparams hl.1 hφ] at hfit
    rw [TeleFitV_pi_cons]
    refine ⟨hfit.1, teleFitV_scoped hφ hc.2 hl.2 ?_ hfit.2⟩
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact hρ i (by omega)
  | _ :: _, .bvar _, _, _, _, _, _, _, h
  | _ :: _, .sort _, _, _, _, _, _, _, h
  | _ :: _, .const _ _, _, _, _, _, _, _, h
  | _ :: _, .app _ _, _, _, _, _, _, _, h
  | _ :: _, .lam _ _, _, _, _, _, _, _, h
  | _ :: _, .letE _ _ _, _, _, _, _, _, _, h => h

-- With no indices the family graph takes just the parameters.
private theorem applyFamily {ls : List Nat} {ps : List V} (hi : S.indices = [])
    (hfit : FitsVals M (S.ψ ls) base S.params ps.reverse) :
    appList (IndSpec.famSet S M ls) ps = IndSpec.Fam S M ls ps.reverse [] := by
  have hp : ps.reverse.length = S.nP := FitsVals_length M _ hfit
  have h := appList_lamCtx M (S.ψ ls)
    (F := fun ρ => IndSpec.Fam S M ls (readEnv S.nP ρ) []) hfit
  rw [List.reverse_reverse, readEnv_consList hp] at h
  simpa only [IndSpec.famSet, IndSpec.famSetF, IndSpec.nI, hi, List.nil_append,
    List.length_nil, shiftE_zero_zero, readEnv_zero] using h

-- With no fields the constructor graph is constant on the same context.
private theorem applyConstructor {ls : List Nat} {ps : List V} (hc : c.fields = [])
    (hfam : ∀ us, M S.name us = IndSpec.famSet S M us)
    (hfit : FitsVals M (S.ψ ls) base S.params ps.reverse) :
    appList (IndSpec.ctorSet S M ls 0 c) ps = IndSpec.ctorVal S ls 0 [] := by
  have hM : IndSpec.M₁ S M = M := by
    funext n us
    simp only [IndSpec.M₁, IndSpec.M₁F]
    split
    · next h => rw [h, hfam]; rfl
    · rfl
  have h := appList_lamCtx M (S.ψ ls) (F := fun _ => IndSpec.ctorVal S ls 0 []) hfit
  rw [List.reverse_reverse] at h
  simpa only [IndSpec.ctorSet, hM, hc, IndSpec.fieldCtx, List.nil_append,
    List.length_nil, readEnv_zero] using h

private theorem onlyInstance {ls : List Nat} {ps : List V} {x : V}
    (hone : S.ctors = [c]) (hc : c.fields = [])
    (hx : IndSpec.Inst S M ls (IndSpec.Fam S M ls ps) ps [] x) :
    x = IndSpec.ctorVal S ls 0 [] := by
  obtain ⟨j, d, fs, hj, hfields, -, hx⟩ := hx
  rw [hone] at hj
  obtain ⟨rfl, rfl⟩ : 0 = j ∧ c = d := by
    cases j with
    | zero => exact ⟨rfl, by simpa using hj⟩
    | succ j => simp at hj
  have hlen := IndSpec.FitsFields_length S M ls hfields
  rw [hc, List.length_nil, List.length_eq_zero_iff] at hlen
  rwa [hlen] at hx

/-- **In every model, a member of a type with one constructor and no fields is that constructor.** -/
theorem oneValue : OneValueStatement.{u} := by
  intro V _ adm env m hE hs S c hS hc φ ρ ls ps hl hp ha hfit x hx
  obtain ⟨hsc, -, -, -, hfam, hctor, hdom⟩ :=
    m.blocks S.name S.indInfo S.nP S.nI _ S hS.type rfl hS.plain
  have hls := map_substVal_eq φ hsc.2.2.2.2.2.1 hl
  -- Read the parameter telescope at the block's own valuation and base.
  have hparams : FitsVals m.M (S.ψ (ls.map (Level.eval φ))) base S.params ps.reverse := by
    obtain ⟨hcl, -, hlp⟩ := (hs S.name S.indInfo hS.type).1
    rw [TeleFitV_instL] at hfit
    have h := teleFitV_scoped (IndSpec.ψ_map_agree S (Level.substVal φ S.lparams ls))
      hcl hlp (ρ' := base) (fun i hi => absurd hi (by omega)) hfit
    change TeleFitV m.M _ _ S.indType ps at h
    rw [hls, IndSpec.indType, hS.indices, List.nil_append] at h
    exact (TeleFitV_mkPis m.M _ hp).1 h
  have hsort : S.u₀ (ls.map (Level.eval φ)) ≤ SetLib.bound (V := V) := by
    have hb := (below_instL _ _ _).1 (hE S.name S.indInfo hS.type φ ls hl ha).1
    rw [← hls]
    exact Nat.le_of_lt (u₀_lt_of_below hsc.2.2.1 hb)
  have hnr : S.NoRecDep := fun d hd => (hsc.2.2.2.1 d hd).2.1
  have hb := hdom _ _ (by rw [List.length_map]; exact hl) ha hparams
  rw [hfam, applyFamily hS.indices hparams] at hx
  rw [hctor 0 c (by simp [hS.ctors]), applyConstructor hc hfam hparams]
  exact onlyInstance hS.ctors hc ((IndSpec.mem_Fam S m.M _ hsort hnr hb
    (IndSpec.contOk_of_plain S m.M _ hS.plain _)).1 hx)

end BoundedFragment
