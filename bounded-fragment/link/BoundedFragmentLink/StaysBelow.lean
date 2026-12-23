/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: the section "The recursor" restates con-leche's lemmas on the level parameters of the generated terms,
`lparamsIn_famAt` to `lparamsIn_ruleRhs` of its InstallScope.lean, for `Below` in place of `lparamsIn`, at con-leche 4d39834,
Apache-2.0, a copy in bounded-fragment/LICENSE-con-leche, modified.)
Part of bounded-fragment, the link package bounded-fragment/link/.
New in link 0.6.0: the level values a model covers, described without a list. It imports only core packages (no Mathlib).
-/
import BoundedFragment.Census
import ProvedCore.EndToEnd

/-!
# The level values that stay below a bound

A constant with level parameters is used at level values. `StaysBelow ds N c vs` says of a constant `c` and level values
`vs`, for the declarations `ds`: **at these values `c`, and everything it is built from, uses only sorts below `N`**.
"Everything it is built from" is followed through types, values, proofs, constructors and recursor rules, and through the
constants met on the way at the values they are met at. It is stated as: some set of pairs (constant, level values) holds
`(c, vs)`, and is closed (`DeclsBelow`): every sort in the syntax of a constant of the set is below `N`, and every constant
in it is again in the set.

No list and no search is mentioned, so the description is the same for every file. The check lists some such pairs
(`ProvedCore.levelPairs`, from level values 0) only to make sure that each constant has at least one; the model covers all
of them (`StaysBelow.declsBelow`: the largest closed set is itself closed).

`staysBelow_rec`: where an inductive type stays below `N`, so does its recursor; for recursors that eliminate into data, into
`Sort e` for **every** `e < N` (not only at the `e` the file happens to use). That is what makes a model tell a type's elements apart.
-/

namespace BoundedFragmentLink

open Fragment

/-- **At the level values `vs`, `c` and everything it is built from use only sorts below `N`** (see the module's text). -/
def StaysBelow (ds : List Decl) (N : Nat) (c : Name) (vs : List Nat) : Prop :=
  ∃ P : Name → List Nat → Prop, BoundedFragment.DeclsBelow P N ds ∧ P c vs

section Mono

variable {P Q : Name → List Nat → Prop} {N : Nat}

/-- `Below` grows with the set of admitted pairs. -/
theorem below_mono (h : ∀ c vs, P c vs → Q c vs) {φ : Name → Nat} : ∀ e : Expr,
    BoundedFragment.Below P N φ e → BoundedFragment.Below Q N φ e
  | .bvar _, _ => trivial
  | .sort _, hb => hb
  | .const _ _, hb => h _ _ hb
  | .app f a, hb => ⟨below_mono h f hb.1, below_mono h a hb.2⟩
  | .lam A b, hb => ⟨below_mono h A hb.1, below_mono h b hb.2⟩
  | .pi A b, hb => ⟨below_mono h A hb.1, below_mono h b hb.2⟩
  | .letE T v b, hb => ⟨below_mono h T hb.1, below_mono h v hb.2.1, below_mono h b hb.2.2⟩

end Mono

variable {ds : List Decl} {N : Nat}

theorem ciBelow_sup {c : Name} {ci : ConstInfo}
    (h : ∀ P, BoundedFragment.DeclsBelow P N ds → BoundedFragment.CIBelow P N c ci) :
    BoundedFragment.CIBelow (StaysBelow ds N) N c ci := by
  rintro φ ls hl ⟨P, hP, hc⟩
  have hm : ∀ c vs, P c vs → StaysBelow ds N c vs := fun c vs hp => ⟨P, hP, hp⟩
  obtain ⟨h1, h2, h3⟩ := h P hP φ ls hl hc
  exact ⟨below_mono hm _ h1, fun v hv => below_mono hm _ (h2 v hv),
    fun nP nM nm nI rules hk rl hrl => below_mono hm _ (h3 nP nM nm nI rules hk rl hrl)⟩

/-- **The largest closed set is closed**: so a model can be asked about every pair that stays below the bound. (`h`: some
closed set exists at all, which is where the level parameters' scope and the absence of holes come from.) -/
theorem StaysBelow.declsBelow (h : ∃ P, BoundedFragment.DeclsBelow P N ds) :
    BoundedFragment.DeclsBelow (StaysBelow ds N) N ds := by
  obtain ⟨P₀, hP₀⟩ := h
  intro d hd
  cases d with
  | defn c ci => exact ciBelow_sup fun P hP => hP _ hd
  | thm c ci v =>
    refine ⟨ciBelow_sup fun P hP => (hP _ hd).1, ?_⟩
    rintro φ ls hl ⟨P, hP, hc⟩
    exact below_mono (fun c vs hp => ⟨P, hP, hp⟩) _ ((hP _ hd).2 φ ls hl hc)
  | ind S =>
    refine ⟨fun p hp => ciBelow_sup fun P hP => (hP _ hd).1 p hp, ?_⟩
    rintro vs ⟨P, hP, hc⟩ k hk
    exact ⟨P, hP, (hP _ hd).2 vs hc k hk⟩
  | hole c ps T => exact (hP₀ _ hd).elim

/-! ## The recursor -/

section Recursor

variable {P : Name → List Nat → Prop} {ψ : Name → Nat}

/-- A field's pieces are below the bound. -/
def FieldBelow (P : Name → List Nat → Prop) (N : Nat) (ψ : Name → Nat) : Field → Prop
  | .ordinary A => BoundedFragment.Below P N ψ A
  | .reflexive tele es =>
    (∀ T ∈ tele, BoundedFragment.Below P N ψ T) ∧ ∀ e ∈ es, BoundedFragment.Below P N ψ e
  | .container => True

/-- What a recursor is built from: the block's own expressions, its constants and the elimination level. -/
structure PartsBelow (P : Name → List Nat → Prop) (N : Nat) (ψ : Name → Nat) (S : IndSpec) : Prop where
  params : ∀ A ∈ S.params, BoundedFragment.Below P N ψ A
  indices : ∀ A ∈ S.indices, BoundedFragment.Below P N ψ A
  fields : ∀ c ∈ S.ctors, ∀ f ∈ c.fields, FieldBelow P N ψ f
  idx : ∀ c ∈ S.ctors, ∀ e ∈ c.idx, BoundedFragment.Below P N ψ e
  former : P S.name (S.lvls.map (Level.eval ψ))
  ctors : ∀ c ∈ S.ctors, P c.name (S.lvls.map (Level.eval ψ))
  recursor : P S.recName (S.recLvls.map (Level.eval ψ))
  elim : Level.eval ψ S.ℓ < N
  zero : 0 < N

theorem below_mkPis : ∀ (Γ : List Expr) (b : Expr), BoundedFragment.Below P N ψ (Expr.mkPis Γ b) ↔
    (∀ A ∈ Γ, BoundedFragment.Below P N ψ A) ∧ BoundedFragment.Below P N ψ b
  | [], b => by simp
  | A :: Γ, b => by
    rw [Expr.mkPis_cons, below_mkPis Γ, BoundedFragment.below_pi, List.forall_mem_cons]
    exact ⟨fun h => ⟨⟨h.2.1, h.1⟩, h.2.2⟩, fun h => ⟨h.1.2, h.1.1, h.2⟩⟩

theorem below_mkLams : ∀ (Γ : List Expr) (b : Expr), BoundedFragment.Below P N ψ (Expr.mkLams Γ b) ↔
    (∀ A ∈ Γ, BoundedFragment.Below P N ψ A) ∧ BoundedFragment.Below P N ψ b
  | [], b => by simp
  | A :: Γ, b => by
    rw [Expr.mkLams_cons, below_mkLams Γ, BoundedFragment.below_lam, List.forall_mem_cons]
    exact ⟨fun h => ⟨⟨h.2.1, h.1⟩, h.2.2⟩, fun h => ⟨h.1.2, h.1.1, h.2⟩⟩

theorem below_varsAt (o n : Nat) : ∀ e ∈ Expr.varsAt o n, BoundedFragment.Below P N ψ e := by
  intro e he
  simp only [Expr.varsAt, List.mem_map] at he
  obtain ⟨j, -, rfl⟩ := he
  trivial

theorem below_atCtx (nF k l o d : Nat) (e : Expr) :
    BoundedFragment.Below P N ψ (Expr.atCtx nF k l o d e) ↔ BoundedFragment.Below P N ψ e := by
  rw [Expr.atCtx, BoundedFragment.below_liftN, BoundedFragment.below_liftN]

namespace PartsBelow

variable {S : IndSpec} (h : PartsBelow P N ψ S)

include h

theorem famAt (o : Nat) {es : List Expr} (hes : ∀ e ∈ es, BoundedFragment.Below P N ψ e) :
    BoundedFragment.Below P N ψ (S.famAt o es) := by
  refine (BoundedFragment.below_mkAppN _ _).2 ⟨h.former, fun a ha => ?_⟩
  rcases List.mem_append.1 ha with ha | ha
  · exact below_varsAt _ _ a ha
  · exact hes a ha

theorem famVars (e : Nat) : BoundedFragment.Below P N ψ (S.famVars e) := h.famAt _ (below_varsAt _ _)

theorem fieldDom (hpl : S.nest = none) (k : Nat) {f : Field} (hf : FieldBelow P N ψ f) :
    BoundedFragment.Below P N ψ (S.fieldDom k f) := by
  cases f with
  | ordinary A => exact hf
  | reflexive tele es => exact (below_mkPis _ _).2 ⟨hf.1, h.famAt _ hf.2⟩
  | container =>
    simp only [IndSpec.fieldDom, hpl]
    exact h.zero

theorem fieldCtxAt (hpl : S.nest = none) {c : CtorSpec} (hc : c ∈ S.ctors) (o : Nat) :
    ∀ A ∈ S.fieldCtxAt c o, BoundedFragment.Below P N ψ A := by
  intro A hA
  obtain ⟨i, A', hi, rfl⟩ := Expr.mem_liftCtx hA
  rw [BoundedFragment.below_liftN]
  obtain ⟨j, f, hj, rfl⟩ := S.mem_fieldCtx (List.mem_of_getElem? hi)
  exact h.fieldDom hpl _ (h.fields c hc f (List.mem_of_getElem? hj))

theorem motiveTy : BoundedFragment.Below P N ψ S.motiveTy := by
  refine (below_mkPis _ _).2 ⟨fun A hA => ?_, h.elim⟩
  rcases List.mem_cons.1 hA with rfl | hA
  · exact h.famVars 0
  · exact h.indices A hA

theorem recField {c : CtorSpec} (hc : c ∈ S.ctors) {kf : Nat × Field} (hk : kf ∈ c.recFields) :
    FieldBelow P N ψ kf.2 := by
  obtain ⟨hf, -, -⟩ := mem_recFields hk
  exact h.fields c hc _ (List.mem_of_getElem? hf)

omit h in
theorem ihTy (h0 : 0 < N) {f : Field} (hf : FieldBelow P N ψ f) (nF k l o : Nat) :
    BoundedFragment.Below P N ψ (IndSpec.ihTy nF k l o f) := by
  cases f with
  | ordinary A => exact h0
  | container => exact (BoundedFragment.below_mkAppN _ _).2 ⟨trivial, fun a ha => by
      rw [List.mem_singleton.1 ha]; trivial⟩
  | reflexive tele es =>
    simp only [IndSpec.ihTy]
    refine (below_mkPis _ _).2 ⟨fun T hT => ?_, (BoundedFragment.below_mkAppN _ _).2 ⟨trivial, fun a ha => ?_⟩⟩
    · obtain ⟨t, T', ht, rfl⟩ := Expr.mem_liftCtx hT
      rw [below_atCtx]
      exact hf.1 T' (List.mem_of_getElem? ht)
    · rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
        rw [below_atCtx]
        exact hf.2 e he
      · rw [List.mem_singleton.1 ha]
        exact (BoundedFragment.below_mkAppN _ _).2 ⟨trivial, below_varsAt _ _⟩

theorem minorTy (hpl : S.nest = none) {c : CtorSpec} (hc : c ∈ S.ctors) (j : Nat) :
    BoundedFragment.Below P N ψ (S.minorTy c j) := by
  simp only [IndSpec.minorTy]
  refine (below_mkPis _ _).2 ⟨fun A hA => ?_, (BoundedFragment.below_mkAppN _ _).2 ⟨trivial, fun a ha => ?_⟩⟩
  · rcases List.mem_append.1 hA with hA | hA
    · obtain ⟨kf, hkf, l, rfl⟩ := IndSpec.mem_ihCtx hA
      exact PartsBelow.ihTy h.zero (h.recField hc hkf) _ _ _ _
    · exact h.fieldCtxAt hpl hc _ A hA
  · rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
      rw [below_atCtx]
      exact h.idx c hc e he
    · rw [List.mem_singleton.1 ha]
      refine (BoundedFragment.below_mkAppN _ _).2 ⟨h.ctors c hc, fun a ha => ?_⟩
      rcases List.mem_append.1 ha with ha | ha
      · exact below_varsAt _ _ a ha
      · exact below_varsAt _ _ a ha

theorem minorsCtx (hpl : S.nest = none) : ∀ A ∈ S.minorsCtx, BoundedFragment.Below P N ψ A := by
  intro A hA
  obtain ⟨j, c, hj, rfl⟩ := S.mem_minorsCtx hA
  exact h.minorTy hpl (List.mem_of_getElem? hj) j

theorem recType (hpl : S.nest = none) : BoundedFragment.Below P N ψ S.recType := by
  refine (below_mkPis _ _).2 ⟨fun A hA => ?_, (BoundedFragment.below_mkAppN _ _).2 ⟨trivial, fun a ha => ?_⟩⟩
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hA
    rcases hA with (((rfl | hA) | hA) | rfl) | hA
    · exact h.famVars _
    · obtain ⟨t, T, ht, rfl⟩ := Expr.mem_liftCtx hA
      rw [BoundedFragment.below_liftN]
      exact h.indices T (List.mem_of_getElem? ht)
    · exact h.minorsCtx hpl A hA
    · exact h.motiveTy
    · exact h.params A hA
  · rcases List.mem_append.1 ha with ha | ha
    · exact below_varsAt _ _ a ha
    · rw [List.mem_singleton.1 ha]; trivial

theorem ihVal {f : Field} (hf : FieldBelow P N ψ f) (nF k : Nat) :
    BoundedFragment.Below P N ψ (S.ihVal nF k f) := by
  cases f with
  | ordinary A => exact h.zero
  | container => exact h.zero
  | reflexive tele es =>
    simp only [IndSpec.ihVal]
    refine (below_mkLams _ _).2 ⟨fun T hT => ?_, (BoundedFragment.below_mkAppN _ _).2 ⟨h.recursor, fun a ha => ?_⟩⟩
    · obtain ⟨t, T', ht, rfl⟩ := Expr.mem_liftCtx hT
      rw [below_atCtx]
      exact hf.1 T' (List.mem_of_getElem? ht)
    · simp only [List.mem_append, List.mem_singleton, List.mem_map] at ha
      rcases ha with (((ha | rfl) | ha) | ⟨e, he, rfl⟩) | rfl
      · exact below_varsAt _ _ a ha
      · trivial
      · exact below_varsAt _ _ a ha
      · rw [below_atCtx]
        exact hf.2 e he
      · exact (BoundedFragment.below_mkAppN _ _).2 ⟨trivial, below_varsAt _ _⟩

theorem ruleRhs (hpl : S.nest = none) {c : CtorSpec} (hc : c ∈ S.ctors) (j : Nat) :
    BoundedFragment.Below P N ψ (S.ruleRhs c j) := by
  simp only [IndSpec.ruleRhs]
  refine (below_mkLams _ _).2 ⟨fun A hA => ?_, (BoundedFragment.below_mkAppN _ _).2 ⟨trivial, fun a ha => ?_⟩⟩
  · simp only [IndSpec.ruleCtx, List.mem_append, List.mem_singleton] at hA
    rcases hA with ((hA | hA) | rfl) | hA
    · exact h.fieldCtxAt hpl hc _ A hA
    · exact h.minorsCtx hpl A hA
    · exact h.motiveTy
    · exact h.params A hA
  · rcases List.mem_append.1 ha with ha | ha
    · exact below_varsAt _ _ a ha
    · obtain ⟨kf, hkf, rfl⟩ := List.mem_map.1 ha
      exact h.ihVal (h.recField hc hkf) _ _

end PartsBelow

end Recursor

/-- Each declaration of a checked list was checked in some environment. -/
theorem checks_ok [LevelOracle] {E : Env} {ds : List Decl} (hc : Checks E ds) : ∀ d ∈ ds, ∃ E', d.Ok E' := by
  induction hc with
  | nil => intro d hd; cases hd
  | cons h _ ih =>
    intro d hd
    rcases List.mem_cons.1 hd with rfl | hd
    · exact ⟨_, h⟩
    · exact ih d hd

/-- What a plain block stores. -/
theorem mem_stores_plain {S : IndSpec} (hpl : S.nest = none) {p : Name × ConstInfo} :
    p ∈ (Decl.ind S).stores ↔
      p = (S.recName, S.recInfo) ∨ (∃ c ∈ S.ctors, p = (c.name, S.ctorInfo c)) ∨ p = (S.name, S.indInfo) := by
  have hC : (S.envCtors Env.empty).consts =
      (S.ctors.map fun c => (c.name, S.ctorInfo c)).reverse ++ [(S.name, S.indInfo)] :=
    IndSpec.foldl_add_empty S S.ctors [(S.name, S.indInfo)]
  simp only [Decl.stores, Decl.apply, IndSpec.install, hpl, Env.add, hC, List.mem_cons, List.mem_append,
    List.mem_reverse, List.mem_map, List.not_mem_nil, or_false]
  constructor
  · rintro (h | ⟨c, hc, rfl⟩ | h)
    · exact .inl h
    · exact .inr (.inl ⟨c, hc, rfl⟩)
    · exact .inr (.inr h)
  · rintro (h | ⟨c, hc, rfl⟩ | h)
    · exact .inl h
    · exact .inr (.inl ⟨c, hc, rfl⟩)
    · exact .inr (.inr h)

/-- **A recursor stays below the bound with its inductive type, at every elimination level below the bound.** If an
inductive type of a checked list stays below `N` at the level values `vs`, then so does its recursor; for recursors that
eliminate into data, into `Sort e`, for every `e < N`. (A recursor that eliminates into `Prop` only has no elimination level: then it stays below at
`vs`.) -/
theorem staysBelow_rec [LevelOracle] (hc : Checks Env.empty ds) {S : IndSpec} (hS : Decl.ind S ∈ ds)
    (hpl : S.nest = none) {vs : List Nat} (h : StaysBelow ds N S.name vs)
    {e : Nat} (he : e < N) : StaysBelow ds N S.recName (if S.large then e :: vs else vs) := by
  obtain ⟨P, hP, hPS⟩ := h
  obtain ⟨E, hok⟩ := checks_ok hc _ hS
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
    obtain ⟨E', hok'⟩ := checks_ok hc _ hd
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

end BoundedFragmentLink
