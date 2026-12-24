/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: the proof is `staysBelow_rec`'s, StaysBelow.lean, which rests on restated lemmas of con-leche's, Apache-2.0, a copy in
bounded-fragment/LICENSE-con-leche.)
Part of the link package bounded-fragment/link/ 0.8.0. New: `staysBelow_rec` for a list
of declarations with given constants. It imports only core packages (no Mathlib).
-/
import BoundedFragment.Axioms.Given
import BoundedFragment.Axioms.Layer
import BoundedFragmentLink.StaysBelow

/-!
# Where an inductive type is covered, its recursor is: with given constants in the list

`staysBelow_rec` (`StaysBelow.lean`) asks that the whole list passes con-leche's check, which a list with an axiom or the quotient constants does not. The proof
needs less: that each block and theorem of the list passed the check where it stands, and that what is stored is found. So it is repeated
here for `ChecksGiven`, its text otherwise unchanged; `StaysBelow.lean` is not edited.
-/

namespace BoundedFragmentLink

open Fragment

variable {ds : List Decl} {N : Nat}

/-- **A recursor stays below the bound with its inductive type, at every elimination level below the bound**: `staysBelow_rec`, for a list
that may hold given constants. -/
theorem staysBelow_rec_given [LevelOracle] {q : Bool} (hc : BoundedFragment.ChecksGiven q Env.empty ds) {S : IndSpec} (hS : Decl.ind S ∈ ds)
    (hpl : S.nest = none) {vs : List Nat} (h : StaysBelow ds N S.name vs)
    {e : Nat} (he : e < N) : StaysBelow ds N S.recName (if S.large then e :: vs else vs) := by
  obtain ⟨P, hP, hPS⟩ := h
  obtain ⟨E, hok⟩ := hc.ok_of_mem hS (fun _ _ h => by cases h)
  have hok : S.Ok E := by simpa [Decl.Ok, IndOk, hpl] using hok
  have hscope := hok.2.2.1
  have hnd := hscope.2.2.2.2.2.1
  have hel := hscope.2.2.2.2.1
  have hst : ∀ p ∈ (Decl.ind S).stores, (applyAll ds Env.empty).find? p.1 = some p.2 := fun p hp =>
    hc.find?_of_stores hS hp
  have hrec := hst (S.recName, S.recInfo) ((mem_stores_plain hpl).2 (.inl rfl))
  generalize hrv : (if S.large then e :: vs else vs) = rv
  let Q : Name → List Nat → Prop := fun c ws => P c ws ∨ (c = S.recName ∧ ws = rv)
  have hPQ : ∀ c ws, P c ws → Q c ws := fun c ws h => .inl h
  refine ⟨Q, ?_, .inr ⟨rfl, rfl⟩⟩
  -- the recursor itself
  have hR : BoundedFragment.CIBelow Q N S.recName S.recInfo := by
    intro φ ls hl hadm
    by_cases hold : P S.recName (ls.map (Level.eval φ))
    · obtain ⟨h1, h2, h3⟩ := (hP _ hS).1 (S.recName, S.recInfo) ((mem_stores_plain hpl).2 (.inl rfl)) φ ls hl hold
      exact ⟨below_mono hPQ _ h1, fun v hv => below_mono hPQ _ (h2 v hv),
        fun nP nM nm nI rules hk rl hrl => below_mono hPQ _ (h3 nP nM nm nI rules hk rl hrl)⟩
    have hrw : ls.map (Level.eval φ) = rv := (hadm.resolve_left hold).2
    -- the use's level arguments for the block's own parameters
    obtain ⟨ls', hl', hls', helim, hψ, hself⟩ : ∃ ls' : List Level, ls'.length = S.lparams.length ∧
        ls'.map (Level.eval φ) = vs ∧ Level.eval (Level.substVal φ S.recLparams ls) S.ℓ < N ∧
        (∀ n ∈ S.lparams, Level.substVal φ S.recLparams ls n = Level.substVal φ S.lparams ls' n) ∧
        S.recLvls.map (Level.eval (Level.substVal φ S.recLparams ls)) = rv := by
      cases hlg : S.large with
      | false =>
        have hrl : S.recLparams = S.lparams := by simp [IndSpec.recLparams, hlg]
        have hrv' : vs = rv := by simpa [hlg] using hrv
        have hl2 : ls.length = S.lparams.length := by simpa [IndSpec.recInfo, hrl] using hl
        refine ⟨ls, hl2, hrw.trans hrv'.symm, ?_, fun n _ => by rw [hrl], ?_⟩
        · simp only [IndSpec.ℓ, hlg, Bool.false_eq_true, ite_false, Level.eval_zero]; omega
        · simp only [IndSpec.recLvls, hrl, List.map_map]
          rw [← hrw]
          exact map_substVal_eq φ hnd hl2
      | true =>
        have hrl : S.recLparams = S.elim :: S.lparams := by simp [IndSpec.recLparams, hlg]
        have hrv' : e :: vs = rv := by simpa [hlg] using hrv
        have hl2 : ls.length = S.lparams.length + 1 := by simpa [IndSpec.recInfo, hrl] using hl
        have hnd' : (S.elim :: S.lparams).Nodup := List.nodup_cons.2 ⟨hel hlg, hnd⟩
        cases ls with
        | nil => simp at hl2
        | cons l0 ls' =>
          have h2 : l0.eval φ = e ∧ ls'.map (Level.eval φ) = vs := by
            rw [← hrv'] at hrw; simpa using hrw
          refine ⟨ls', by simpa using hl2, h2.2, ?_, fun n hn => ?_, ?_⟩
          · simp only [IndSpec.ℓ, hlg, ite_true, Level.eval_param, hrl, Level.substVal, Level.lookupLevel,
              List.zip_cons_cons, List.lookup_cons, beq_self_eq_true, h2.1]
            exact he
          · have hne : (n == S.elim) = false := by
              simp only [beq_eq_false_iff_ne]; rintro rfl; exact hel hlg hn
            simp only [hrl, Level.substVal, Level.lookupLevel, List.zip_cons_cons, List.lookup_cons, hne]
          · simp only [IndSpec.recLvls, hrl, List.map_map]
            rw [← hrw]
            exact map_substVal_eq φ hnd' hl2
    generalize hψ0 : Level.substVal φ S.recLparams ls = ψ at helim hψ hself
    -- the block's own syntax, below at the use's levels
    have hvs : P S.name (ls'.map (Level.eval φ)) := by rw [hls']; exact hPS
    have hT := ((hP _ hS).1 (S.name, S.indInfo) ((mem_stores_plain hpl).2 (.inr (.inr rfl))) φ ls' hl' hvs).1
    have hC : ∀ c ∈ S.ctors, P c.name (ls'.map (Level.eval φ)) := fun c hc => (hP _ hS).2 _ hvs c hc
    have hCT : ∀ c ∈ S.ctors, BoundedFragment.Below P N φ ((S.ctorType c).instL S.lparams ls') := fun c hcc =>
      ((hP _ hS).1 (c.name, S.ctorInfo c) ((mem_stores_plain hpl).2 (.inr (.inl ⟨c, hcc, rfl⟩))) φ ls' hl' (hC c hcc)).1
    have move : ∀ x : Expr, x.lparamsIn S.lparams = true → BoundedFragment.Below P N φ (x.instL S.lparams ls') →
        BoundedFragment.Below Q N ψ x := by
      intro x hx hb
      rw [BoundedFragment.below_instL] at hb
      exact below_mono hPQ _ ((BoundedFragment.below_congr_of_lparamsIn hψ x hx).2 hb)
    have hT' := (below_mkPis _ _).1 (move _ (S.lparamsIn_indType hscope) hT)
    have hCT' := fun c hcc => (below_mkPis _ _).1 (move _ (S.lparamsIn_ctorType hscope hcc) (hCT c hcc))
    have hlv : S.lvls.map (Level.eval ψ) = ls'.map (Level.eval φ) := by
      rw [← map_substVal_eq φ hnd hl', IndSpec.lvls, List.map_map]
      exact List.map_congr_left fun n hn => hψ n hn
    have hparts : PartsBelow Q N ψ S := by
      refine ⟨fun A hA => hT'.1 A (List.mem_append_right _ hA), fun A hA => hT'.1 A (List.mem_append_left _ hA), ?_, ?_,
        ?_, fun c hcc => ?_, ?_, helim, by omega⟩
      · intro c hcc f hf
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hf
        have hd := (hCT' c hcc).1 (S.fieldDom (c.fields.length - 1 - i) f) (List.mem_append_left _
          (List.mem_of_getElem? (i := i) (by rw [S.fieldCtx_getElem?, hi]; rfl)))
        cases f with
        | ordinary A => exact hd
        | reflexive tele es =>
          obtain ⟨h1, h2⟩ := (below_mkPis _ _).1 hd
          exact ⟨h1, fun e he => ((BoundedFragment.below_mkAppN _ _).1 h2).2 e (List.mem_append_right _ he)⟩
        | container => trivial
      · intro c hcc e he
        exact ((BoundedFragment.below_mkAppN _ _).1 (hCT' c hcc).2).2 e (List.mem_append_right _ he)
      · rw [hlv]; exact .inl hvs
      · rw [hlv]; exact .inl (hC c hcc)
      · rw [hself]; exact .inr ⟨rfl, rfl⟩
    refine ⟨?_, fun v hv => ?_, fun nP nM nm nI rules hk rl hrl => ?_⟩
    · rw [BoundedFragment.below_instL]
      simp only [IndSpec.recInfo, hψ0]
      exact hparts.recType hpl
    · simp [ConstInfo.value?, ConstKind.value?, IndSpec.recInfo] at hv
    · simp only [IndSpec.recInfo, ConstKind.recursor.injEq] at hk
      obtain ⟨-, -, -, -, rfl⟩ := hk
      simp only [IndSpec.rules, List.mem_map, List.mem_range] at hrl
      obtain ⟨j, hj, rfl⟩ := hrl
      rw [BoundedFragment.below_instL]
      simp only [IndSpec.recInfo, hψ0]
      refine hparts.ruleRhs hpl ?_ j
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      exact List.getElem_mem hj
  -- every stored constant
  have hall : ∀ d ∈ ds, ∀ p ∈ d.stores, BoundedFragment.CIBelow P N p.1 p.2 → BoundedFragment.CIBelow Q N p.1 p.2 := by
    intro d hd p hp hb
    by_cases hn : p.1 = S.recName
    · have h1 := hc.find?_of_stores hd (show (p.1, p.2) ∈ d.stores from hp)
      rw [hn, hrec] at h1
      rw [hn, ← Option.some.inj h1]
      exact hR
    · intro φ ls hl hadm
      obtain ⟨h1, h2, h3⟩ := hb φ ls hl (hadm.resolve_right fun h => hn h.1)
      exact ⟨below_mono hPQ _ h1, fun v hv => below_mono hPQ _ (h2 v hv),
        fun nP nM nm nI rules hk rl hrl => below_mono hPQ _ (h3 nP nM nm nI rules hk rl hrl)⟩
  intro d hd
  cases d with
  | defn c ci =>
    have hm : (c, ci) ∈ (Decl.defn c ci).stores := by simp [Decl.stores, Decl.apply, Env.add]
    exact hall _ hd _ hm (hP _ hd)
  | thm c ci v =>
    have hm : (c, ci) ∈ (Decl.thm c ci v).stores := by simp [Decl.stores, Decl.apply, Env.add]
    refine ⟨hall _ hd _ hm (hP _ hd).1, fun φ ls hl hadm => ?_⟩
    refine below_mono hPQ _ ((hP _ hd).2 φ ls hl (hadm.resolve_right fun h => ?_))
    -- a theorem is not the recursor
    obtain ⟨E', hok'⟩ := hc.ok_of_mem hd (fun _ _ h => by cases h)
    have h1 := hc.find?_of_stores hd hm
    rw [h.1, hrec] at h1
    have h2 : ci.kind = .assumed := hok'.1
    rw [← Option.some.inj h1] at h2
    simp [IndSpec.recInfo] at h2
  | ind S' =>
    refine ⟨fun p hp => hall _ hd p hp ((hP _ hd).1 p hp), fun ws hws k hk => .inl ((hP _ hd).2 ws ?_ k hk)⟩
    refine hws.resolve_right fun h => ?_
    -- a type former is not the recursor
    have hpl' : (S'.name, S'.indInfo) ∈ (Decl.ind S').stores := by
      have hC : (S'.envCtors Env.empty).consts =
          (S'.ctors.map fun c => (c.name, S'.ctorInfo c)).reverse ++ [(S'.name, S'.indInfo)] :=
        IndSpec.foldl_add_empty S' S'.ctors [(S'.name, S'.indInfo)]
      simp only [Decl.stores, Decl.apply, IndSpec.install, IndSpec.installN]
      cases S'.nest <;> simp [Env.add, hC]
    have h1 := hc.find?_of_stores hd hpl'
    rw [h.1, hrec] at h1
    have h2 := congrArg ConstInfo.kind (Option.some.inj h1)
    simp [IndSpec.recInfo, IndSpec.indInfo] at h2
  | hole c ps T => exact (hP _ hd).elim

/-- So the level values covered hold a block's constructors and its recursor wherever they hold its type former. -/
theorem blocksCovered_of_checks [LevelOracle] {q : Bool} (hc : BoundedFragment.ChecksGiven q Env.empty ds)
    (hpl : ∀ S, Decl.ind S ∈ ds → S.nest = none) (hP : ∃ P, BoundedFragment.DeclsBelow P N ds) :
    BoundedFragment.BlocksCovered (StaysBelow ds N) N (applyAll ds Env.empty) := by
  intro S hf vs hvs
  have hS := hc.ind_of_find? hf
  exact ⟨(StaysBelow.declsBelow hP _ hS).2 vs hvs, fun e he => staysBelow_rec_given hc hS (hpl S hS) hvs he⟩

end BoundedFragmentLink
