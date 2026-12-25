/-
SPDX-License-Identifier: MIT OR Apache-2.0
New in bounded-fragment. The proof of `ExpandStatement`.
-/
import BoundedFragment.Eta.ExpandStatement
import BoundedFragment.Eta.ExpandProof.Step

/-!
# The proof

The value of `t` is the constructor's at fields `fs` that fit its telescope (`ExpandProof.Use.members`). By induction on the field, with the earlier ones in hand (`ExpandProof.projector_step`), projector `k` at such a value has the value `fs[k]`:
it is the field by `proj_value`, unless its value is the point; then it lies with `fs[k]` in one type, whose members are all the point or none. So the expanded term is the constructor at `fs`.
-/

namespace BoundedFragment
open Fragment
open BoundedFragment.SetLib BoundedFragment.ExpandProof

universe u

/-- **In every model, a value of a structure is its constructor at its projections.** -/
theorem expand_value : ExpandStatement.{u} := by
  intro V _ adm env m hE hs hcov S c hst φ ρ ls ps us t hls hps hus hub hlarge hb hw hty hF hwt hmt _
  have h : Use m S c φ ρ ls ps := ⟨hE, hs, hcov, hst, hls, hps, ((below_mkAppN _ _).1 hb).1, hw, hty⟩
  obtain ⟨L, hL⟩ : ∃ L, L = Struct.projectors S c ls ps us := ⟨_, rfl⟩
  have hLl : L.length = c.fields.length := by rw [hL, projectors_length, hus]
  have key : ∀ K, K ≤ c.fields.length →
      (∀ q ∈ L.take K, WellDenoted m.M φ ρ q ∧ ∃ B, interp m.M φ ρ q ∈ˢ piV (interp m.M φ ρ (Struct.typeAt S ls ps)) B) ∧
      ∀ fs, Fits m.M S c φ ls (ps.map (interp m.M φ ρ)) fs →
        (L.take K).map (fun q => app (interp m.M φ ρ q) (appList (m.M c.name (ls.map (Level.eval φ))) (ps.map (interp m.M φ ρ) ++ fs))) = fs.take K := by
    intro K
    induction K with
    | zero => intro _; exact ⟨fun q hq => by simp at hq, fun fs _ => by simp⟩
    | succ K ih =>
      intro hK
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hKu : K < us.length := by omega
      have hget := projectors_get S c ls ps (List.getElem?_eq_getElem hKu)
      rw [← hL] at hget
      have hdl : (L.take K).length = K := by rw [List.length_take]; omega
      have hmem : us[K] ∈ us := List.getElem_mem hKu
      obtain ⟨h1, h2, h3⟩ := projector_step h (u := us[K]) (done := L.take K) (by omega) (hub _ hmem) (hlarge.imp id fun hz => hz _ hmem)
        (fun x hx => hF K _ us[K] (by simp [Struct.fieldTypes, hKu, ← hL]) (List.getElem?_eq_getElem hKu) x hx)
        (fun fs hfs => by rw [hdl]; exact ih2 fs hfs)
      have htk : L.take (K + 1) = L.take K ++ [Struct.projector S c ls ps us[K] (L.take K)] := by rw [List.take_add_one, hget]; rfl
      refine ⟨fun q hq => ?_, fun fs hfs => ?_⟩
      · rw [htk] at hq
        rcases List.mem_append.1 hq with hq | hq
        · exact ih1 q hq
        · rw [List.mem_singleton.1 hq]; exact ⟨h1, _, h2⟩
      · have h3' := h3 fs hfs
        rw [hdl] at h3'
        rw [htk, List.map_append, ih2 fs hfs, List.take_add_one, h3']; rfl
  obtain ⟨hq, hv⟩ := key _ (Nat.le_refl _)
  rw [← hLl, List.take_length] at hq
  obtain ⟨fs, hfs, ht⟩ := h.members hmt
  have hv := hv fs hfs
  rw [← hLl, List.take_length, hLl, ← hfs.1, List.take_length, ← ht] at hv
  have hargs : (ps ++ L.map fun q => Expr.app q t).map (interp m.M φ ρ) = ps.map (interp m.M φ ρ) ++ fs := by
    rw [List.map_append, List.map_map, ← hv]; rfl
  obtain ⟨wdC, -, memC⟩ := m.type_ok c.name (S.ctorInfo c) hst.ctor φ ρ ls hls h.adm_ctor
  rw [Struct.expand, ← hL]
  refine ⟨WellDenoted_mkAppN_of_spineOk m.M φ ρ trivial (fun a ha => ?_) ?_, ?_⟩
  · rcases List.mem_append.1 ha with ha | ha
    · exact (WellDenoted_mkAppN m.M φ (f := .const S.name ls) hw).2 a ha
    · obtain ⟨q, hqm, rfl⟩ := List.mem_map.1 ha
      obtain ⟨hwq, B, hB⟩ := hq q hqm
      rw [WellDenoted_app]
      exact ⟨hwq, hwt, appliesTo_of_mem_piV hB hty hmt⟩
  · rw [hargs, interp_const]
    exact spineOk_of_teleFitV m.M φ wdC memC (hfs.2 ρ)
  · rw [interp_mkAppN_appList, hargs, interp_const]
    exact ht

end BoundedFragment
