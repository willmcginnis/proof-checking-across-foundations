/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: `staysBelow_rec_given` follows `staysBelow_rec`, StaysBelow.lean, which rests on restated lemmas of con-leche's, Apache-2.0, a copy in bounded-fragment/LICENSE-con-leche, modified: for lists checked with structure eta.)
Part of the link package bounded-fragment/link/. Made from BoundedFragmentLink/Axioms/{CoveredRec,GivenCovered}.lean by a script.
-/
import BoundedFragment.Eta.ModelProof.Lists
import BoundedFragmentLink.Axioms.CoveredRec
import BoundedFragmentLink.Axioms.GivenCovered

/-!
# The level values that a list checked with structure eta covers

What CoveredRec.lean and GivenCovered.lean prove of con-leche's lists, for `Eta.ChecksGiven`: a recursor is covered with its type, and Lean's own constants at all level values below the bound. No rule occurs.
-/

namespace BoundedFragmentLink.Eta

open Fragment hiding Infer Red DefEq DefEqLams DefEqIn DefOk ThmOk
open BoundedFragment.Eta (Infer Red DefEq DefEqLams DefEqIn DeclOk ChecksGiven)

section
variable {ds : List Decl} {N : Nat}

/-- **A recursor stays below the bound with its inductive type, at every elimination level below the bound**: `staysBelow_rec`, for a list
that may hold given constants. -/
theorem staysBelow_rec_given [LevelOracle] {q : Bool} (hc : ChecksGiven q Env.empty ds) {S : IndSpec} (hS : Decl.ind S ∈ ds)
    (hpl : S.nest = none) {vs : List Nat} (h : StaysBelow ds N S.name vs)
    {e : Nat} (he : e < N) : StaysBelow ds N S.recName (if S.large then e :: vs else vs) := by
  obtain ⟨P, hP, hPS⟩ := h
  obtain ⟨E, hok⟩ := hc.ok_of_mem hS (fun _ _ h => by cases h)
  have hok : S.Ok E := by simpa [DeclOk, IndOk, hpl] using hok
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
theorem blocksCovered_of_checks [LevelOracle] {q : Bool} (hc : ChecksGiven q Env.empty ds)
    (hpl : ∀ S, Decl.ind S ∈ ds → S.nest = none) (hP : ∃ P, BoundedFragment.DeclsBelow P N ds) :
    BoundedFragment.BlocksCovered (StaysBelow ds N) N (applyAll ds Env.empty) := by
  intro S hf vs hvs
  have hS := hc.ind_of_find? hf
  exact ⟨(StaysBelow.declsBelow hP _ hS).2 vs hvs, fun e he => staysBelow_rec_given hc hS (hpl S hS) hvs he⟩

end

section
open BoundedFragment hiding ChecksGiven
variable {N : Nat} [LevelOracle] {ds : List Decl}

/-- **A checked list stores no name twice**: two of its declarations that store one name are the same. -/
theorem same_decl {q : Bool} {E : Env} (h : ChecksGiven q E ds) {d d' : Decl} (hd : d ∈ ds) (hd' : d' ∈ ds) {p p' : Name × ConstInfo}
    (hp : p ∈ d.stores) (hp' : p' ∈ d'.stores) (hn : p.1 = p'.1) : d = d' := by
  induction h with
  | nil => cases hd
  | @ok q E x ds hx ha ht ih =>
    have stored : ∀ {r : Name × ConstInfo}, r ∈ x.stores → (x.apply E).find? r.1 = some r.2 := fun hr =>
      BoundedFragment.Eta.DeclOk.find?_of_stores hx hr
    rcases List.mem_cons.1 hd with a | a <;> rcases List.mem_cons.1 hd' with b | b
    · rw [a, b]
    · have h1 := ht.fresh b hp'
      rw [← hn, stored (a ▸ hp)] at h1; cases h1
    · have h1 := ht.fresh a hp
      rw [hn, stored (b ▸ hp')] at h1; cases h1
    · exact ih a b
  | @given q E gs ds hg ht ih =>
    rcases List.mem_append.1 hd with hd | hd <;> rcases List.mem_append.1 hd' with hd' | hd'
    · cases hg with
      | propext => rw [List.mem_singleton.1 hd, List.mem_singleton.1 hd']
      | sound => rw [List.mem_singleton.1 hd, List.mem_singleton.1 hd']
      | choice => rw [List.mem_singleton.1 hd, List.mem_singleton.1 hd']
      | quot =>
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hd
        obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hd'
        rw [mem_stores_defn.1 hp, mem_stores_defn.1 hp'] at hn
        have h4 := quotStored_addQuot Env.empty r hr
        have h5 := quotStored_addQuot Env.empty r' hr'
        simp only at hn
        rw [hn, h5] at h4
        rw [hn, Option.some.inj h4]
    · have h1 := ht.fresh hd' hp'
      rw [← hn, hg.find?_of_stores hd hp] at h1; cases h1
    · have h1 := ht.fresh hd hp
      rw [hn, hg.find?_of_stores hd' hp'] at h1; cases h1
    · exact ih hd hd'

/-- **A part of a checked list that speaks only of itself, in plain levels, is covered at all level values below the bound.** -/
theorem staysBelow_core {core : List Decl} (hc : ChecksGiven false Env.empty ds) (hs : ∀ d ∈ core, d ∈ ds)
    (hp : ∀ d ∈ core, PlainDecl (core.flatMap (·.names)) d) (h0 : 0 < N) {c : Name} (hcn : c ∈ core.flatMap (·.names)) {vs : List Nat}
    (hvs : ∀ v ∈ vs, v < N) : StaysBelow ds N c vs := by
  refine ⟨CoreAt (core.flatMap (·.names)) N, fun d hd => ?_, hcn, hvs⟩
  by_cases hx : ∃ p ∈ d.stores, p.1 ∈ core.flatMap (·.names)
  · -- a declaration of the part itself
    obtain ⟨p, h1, h2⟩ := hx
    obtain ⟨d', hd', h3⟩ := List.mem_flatMap.1 h2
    obtain ⟨ci, h4⟩ := (d'.mem_names_iff p.1).1 h3
    obtain rfl := same_decl hc hd (hs _ hd') h1 h4 rfl
    have h5 := hp _ hd'
    cases d with
    | defn n ci => exact ciBelow_plain h0 h5
    | ind S =>
      refine ⟨fun r hr => ciBelow_plain h0 (h5 r hr), fun us hus k hk => ⟨List.mem_flatMap.2 ⟨_, hd', ?_⟩, hus.2⟩⟩
      simp only [Decl.names, IndSpec.names]
      split <;> simp only [List.mem_cons, List.mem_map] <;> grind
    | _ => exact h5.elim
  · -- none of whose names is one of the part's
    have no : ∀ p ∈ d.stores, CIBelow (CoreAt (core.flatMap (·.names)) N) N p.1 p.2 := fun p hp φ ls _ h => (hx ⟨p, hp, h.1⟩).elim
    cases d with
    | defn n ci => exact no (n, ci) (mem_stores_defn.2 rfl)
    | thm n ci v =>
      have hm : (n, ci) ∈ (Decl.thm n ci v).stores := by simp [Decl.stores, Decl.apply, Env.add, Env.empty]
      exact ⟨no (n, ci) hm, fun φ ls _ h => (hx ⟨(n, ci), hm, h.1⟩).elim⟩
    | ind S =>
      refine ⟨no, fun us hus k _ => ?_⟩
      obtain ⟨ci, hci⟩ := ((Decl.ind S).mem_names_iff S.name).1 (by simp only [Decl.names, IndSpec.names]; split <;> exact List.mem_cons_self)
      exact (hx ⟨_, hci, hus.1⟩).elim
    | hole n ps T =>
      obtain ⟨E', hok⟩ := hc.ok_of_mem hd (fun _ _ h => by cases h)
      exact hok.elim

/-- A block stored in an environment the list goes on from is in the list. -/
theorem mem_of_storedBlock (hc : ChecksGiven false Env.empty ds) {E : Env} (hg : ∀ n ci, E.find? n = some ci → (applyAll ds Env.empty).find? n = some ci)
    {S : IndSpec} (h : StoredBlock E S) : Decl.ind S ∈ ds :=
  hc.ind_of_find? (hg _ _ h.1)

/-- **The quotient constants are covered at all level values below the bound**, in a checked list with Lean's `Eq` and the quotient block. -/
theorem staysBelow_quot (hc : ChecksGiven false Env.empty ds) (hE : ∃ u e, Decl.ind (eqSpec u e) ∈ ds) (hQ : ∀ d ∈ quotBlock, d ∈ ds)
    {p : Name × ConstInfo} (hp : p ∈ quotStores) {vs : List Nat} (hl : vs.length = p.2.lparams.length) (hvs : ∀ v ∈ vs, v < N) : StaysBelow ds N p.1 vs := by
  obtain ⟨u, e, hE⟩ := hE
  have h0 : 0 < N := by
    cases vs with
    | nil => exact absurd hl (by revert p; decide)
    | cons v _ => exact Nat.lt_of_le_of_lt (Nat.zero_le v) (hvs v List.mem_cons_self)
  refine staysBelow_core (core := quotCore u e) hc (List.forall_mem_cons.2 ⟨hE, hQ⟩) (plain_quotCore u e) h0 ?_ hvs
  exact List.mem_flatMap.2 ⟨.defn p.1 p.2, List.mem_cons_of_mem _ (List.mem_map.2 ⟨p, hp, rfl⟩), List.mem_singleton_self _⟩

/-- **So is `Quot.sound`.** -/
theorem staysBelow_sound (hc : ChecksGiven false Env.empty ds) (hE : ∃ u e, Decl.ind (eqSpec u e) ∈ ds) (hQ : ∀ d ∈ quotBlock, d ∈ ds)
    (hS : Decl.defn "Quot.sound" soundCI ∈ ds) {n : Nat} (hn : n < N) : StaysBelow ds N "Quot.sound" [n] := by
  obtain ⟨u, e, hE⟩ := hE
  refine staysBelow_core (core := soundCore u e) hc (List.forall_mem_cons.2 ⟨hE, List.forall_mem_cons.2 ⟨hS, hQ⟩⟩) (plain_soundCore u e) (by omega) ?_
    (by simpa using hn)
  exact List.mem_flatMap.2 ⟨.defn "Quot.sound" soundCI, by simp [soundCore], List.mem_singleton_self _⟩

/-- **So is `Classical.choice`**, in a checked list with Lean's `Nonempty`. -/
theorem staysBelow_choice (hc : ChecksGiven false Env.empty ds) (hE : ∃ u e, Decl.ind (nonemptySpec u e) ∈ ds)
    (hS : Decl.defn "Classical.choice" choiceCI ∈ ds) {n : Nat} (hn : n < N) : StaysBelow ds N "Classical.choice" [n] := by
  obtain ⟨u, e, hE⟩ := hE
  refine staysBelow_core (core := choiceCore u e) hc (List.forall_mem_cons.2 ⟨hE, List.forall_mem_singleton.2 hS⟩) (plain_choiceCore u e) (by omega) ?_
    (by simpa using hn)
  exact List.mem_flatMap.2 ⟨.defn "Classical.choice" choiceCI, by simp [choiceCore], List.mem_singleton_self _⟩

end

end BoundedFragmentLink.Eta
