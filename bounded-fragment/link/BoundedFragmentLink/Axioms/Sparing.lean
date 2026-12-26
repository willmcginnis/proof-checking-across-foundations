/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: `recInfo_below` follows `staysBelow_rec`, StaysBelow.lean, which rests on restated lemmas of con-leche's, Apache-2.0, a copy in bounded-fragment/LICENSE-con-leche.)
Part of the link package bounded-fragment/link/. The proof of `BoundStatement`.
-/
import BoundedFragmentLink.Axioms.SparingStatement

/-!
# No reading of a file covers more than one whose projections are written sparingly

Let `P` be what the other reading `recs₂` covers at `N`. It is enough that `P` is closed for the declarations of `recs₁`, since `CoveredA` is the largest closed set.

* `step_below`, `finds_belowTy`: reducing at the head and finding a type stay within the bound. So the type `S ps` found for a structure's term is within it where the term is, and its projectors are (`projectors_below`).
* `sparing_below`: two terms that one record says differ in their projections alone, and where the other is within the bound, so is the sparing one.
* `sparing_decl` transfers the bound for a single record. In a block, `SparingBlock.below` handles the type former first, then the constructors in the extended environment, then the generated recursor by `recInfo_below`.
* `sparing_file` follows the two readings together. At each step `StoredBelow.step` extends the bounds on the environment and the coverage of its blocks.
-/

namespace BoundedFragmentLink

open Fragment ProvedCore BoundedFragment
open ProvedCore.ExportFile (Tables DeclRec Each)
open Checker.Translate (LocalDecl)
open BoundedFragment.Struct (typeAt projectors)

variable {P : Name → List Nat → Prop} {N : Nat} {φ : Name → Nat} {env : Env}

/-! ## Reduction at the head and the type found -/

/-- Every type and every `let` value of the context is within the bound. -/
def LocalsBelow (P : Name → List Nat → Prop) (N : Nat) (φ : Name → Nat) (Δ : List LocalDecl) : Prop :=
  ∀ d ∈ Δ, Below P N φ d.type ∧ ∀ v, d.value = some v → Below P N φ v

theorem LocalsBelow.cons {Δ : List LocalDecl} {A : Expr} {v : Option Expr} (h : LocalsBelow P N φ Δ) (hA : Below P N φ A) (hv : ∀ x, v = some x → Below P N φ x) :
    LocalsBelow P N φ (⟨A, v⟩ :: Δ) := by
  intro d hd
  rcases List.mem_cons.1 hd with rfl | hd
  · exact ⟨hA, hv⟩
  · exact h d hd

theorem step_below (hE : EnvBelow P N env) {Δ : List LocalDecl} (hΔ : LocalsBelow P N φ Δ) {e e' : Expr} (h : Step env Δ e e') : Below P N φ e → Below P N φ e' := by
  induction h with
  | refl => exact id
  | trans _ _ ih₁ ih₂ => exact fun hb => ih₂ (ih₁ hb)
  | appFn _ ih => exact fun hb => ⟨ih hb.1, hb.2⟩
  | beta => exact fun hb => below_inst hb.2 _ 0 hb.1.2
  | zeta => exact fun hb => below_inst hb.2.1 _ 0 hb.2.2
  | letVar hi => exact fun _ => (below_liftN _ _ 0).2 ((hΔ _ (List.mem_of_getElem? hi)).2 _ rfl)
  | delta hf hv hl => exact fun hb => value_below_of_find hE hf hv hl hb
  | @iota c us ci nP nM nMin nI rules args cj usj margs rl n hf hk hl _ hrl _ ih =>
    intro hb
    have hb' := (below_mkAppN _ _).1 hb
    have hm := ((below_mkAppN _ _).1 (ih (getD_of_forall hb'.2 (below_bvar.2 trivial) _))).2
    exact iota_reduct_below hE hf hk hl hrl hb hm _ _

/-- A sort reduces to itself alone, and so does a `∀`. -/
theorem step_inert {Δ : List LocalDecl} {e e' : Expr} (h : Step env Δ e e') : ((∃ u, e = .sort u) ∨ ∃ A B, e = .pi A B) → e' = e := by
  induction h with
  | refl => exact fun _ => rfl
  | trans _ _ ih₁ ih₂ => intro h; have h1 := ih₁ h; subst h1; exact ih₂ h
  | iota =>
    rintro (⟨u, h⟩ | ⟨A, B, h⟩)
    · exact (mkAppN_const_ne_sort _ _ _ _ h).elim
    · exact (mkAppN_const_ne_pi _ _ _ _ _ h).elim
  | _ => rintro (⟨u, h⟩ | ⟨A, B, h⟩) <;> cases h

theorem step_belowTy (hE : EnvBelow P N env) {Δ : List LocalDecl} (hΔ : LocalsBelow P N φ Δ) {e e' : Expr} (h : Step env Δ e e') (hb : BelowTy P N φ e) : BelowTy P N φ e' := by
  by_cases hi : (∃ u, e = .sort u) ∨ ∃ A B, e = .pi A B
  · rw [step_inert h hi]; exact hb
  · exact belowTy_of_below (step_below hE hΔ h ((belowTy_iff_below (fun u hu => hi (.inl ⟨u, hu⟩)) (fun A B hp => hi (.inr ⟨A, B, hp⟩))).1 hb))

/-- **The type found for a term within the bound is within it**, but that a sort in it may be the bound itself. -/
theorem finds_belowTy (hE : EnvBelow P N env) {Δ : List LocalDecl} {e T : Expr} (h : Finds env Δ e T) : LocalsBelow P N φ Δ → Below P N φ e → BelowTy P N φ T := by
  induction h with
  | bvar hi => exact fun hΔ _ => belowTy_of_below ((below_liftN _ _ 0).2 (hΔ _ (List.mem_of_getElem? hi)).1)
  | sort => exact fun _ hb => by rw [belowTy_sort, Level.eval_succ]; exact below_sort.1 hb
  | const hf hl => exact fun _ hb => belowTy_of_below (type_below_of_find hE hf hl hb)
  | app _ hs ih => exact fun hΔ hb => belowTy_inst hb.2 _ 0 (belowTy_pi.1 (step_belowTy hE hΔ hs (ih hΔ hb.1))).2
  | lam _ ih => exact fun hΔ hb => belowTy_pi.2 ⟨hb.1, ih (hΔ.cons hb.1 (fun _ h => by cases h)) hb.2⟩
  | pi _ hs _ ht ih₁ ih₂ =>
    intro hΔ hb
    have hΔ' := hΔ.cons hb.1 (v := none) (fun _ h => by cases h)
    have h1 := belowTy_sort.1 (step_belowTy hE hΔ hs (ih₁ hΔ hb.1))
    have h2 := belowTy_sort.1 (step_belowTy hE hΔ' ht (ih₂ hΔ' hb.2))
    rw [belowTy_sort, Level.eval_imax]
    exact imaxNat_le h1 h2
  | letE _ ih => exact fun hΔ hb => belowTy_inst hb.2.1 _ 0 (ih (hΔ.cons hb.1 (fun _ h => by cases h; exact hb.2.1)) hb.2.2)

/-! ## One record, read twice -/

section Terms

variable {T : Tables}

theorem levelSays_unique {i : Nat} {a b : Level} (ha : T.LevelSays i a) : T.LevelSays i b → a = b := by
  induction ha generalizing b with
  | zero => intro hb; cases hb; rfl
  | succ h _ ih => intro hb; cases hb with
    | succ h' h1 => rw [h] at h'; cases h'; rw [ih h1]
    | max h' | imax h' | param h' => rw [h] at h'; cases h'
  | max h _ _ ih₁ ih₂ => intro hb; cases hb with
    | max h' h1 h2 => rw [h] at h'; cases h'; rw [ih₁ h1, ih₂ h2]
    | succ h' | imax h' | param h' => rw [h] at h'; cases h'
  | imax h _ _ ih₁ ih₂ => intro hb; cases hb with
    | imax h' h1 h2 => rw [h] at h'; cases h'; rw [ih₁ h1, ih₂ h2]
    | succ h' | max h' | param h' => rw [h] at h'; cases h'
  | param h hn => intro hb; cases hb with
    | param h' h1 => rw [h] at h'; cases h'; rw [hn.unique h1]
    | succ h' | max h' | imax h' => rw [h] at h'; cases h'

theorem each_unique {α β : Type} {R : α → β → Prop} (hR : ∀ {a b c}, R a b → R a c → b = c) {as : List α} {bs : List β} (h : Each R as bs) :
    ∀ {cs : List β}, Each R as cs → bs = cs := by
  induction h with
  | nil => intro cs h; cases h; rfl
  | cons h1 _ ih => intro cs h; cases h with | cons h2 h3 => rw [hR h1 h2, ih h3]

/-- **A sparing term is within the bound where any other term of the same record is.** -/
theorem sparing_below (hE : EnvBelow P N env) (hB : BlocksCovered P N env) {Δ : List LocalDecl} {i : Nat} {e₁ : Expr} (h : Sparing T env Δ i e₁) :
    ∀ {e₂ : Expr}, T.TermSays i e₂ → LocalsBelow P N φ Δ → Below P N φ e₂ → Below P N φ e₁ := by
  induction h with
  | bvar => exact fun _ _ _ => trivial
  | sort h hu => intro e₂ h2 _ hb; cases h2 with
    | sort h' hu' => rw [h] at h'; cases h'; rw [levelSays_unique hu hu']; exact hb
    | _ h' => rw [h] at h'; cases h'
  | const h hn hu => intro e₂ h2 _ hb; cases h2 with
    | const h' hn' hu' => rw [h] at h'; cases h'; rw [hn.unique hn', each_unique (R := T.LevelSays) (fun a b => levelSays_unique a b) hu hu']; exact hb
    | _ h' => rw [h] at h'; cases h'
  | app h _ _ ih₁ ih₂ => intro e₂ h2 hΔ hb; cases h2 with
    | app h' h1 h2 => rw [h] at h'; cases h'; exact ⟨ih₁ h1 hΔ hb.1, ih₂ h2 hΔ hb.2⟩
    | _ h' => rw [h] at h'; cases h'
  | lam h _ _ ih₁ ih₂ => intro e₂ h2 hΔ hb; cases h2 with
    | lam h' h1 h2 =>
      rw [h] at h'; cases h'
      have hA := ih₁ h1 hΔ hb.1
      exact ⟨hA, ih₂ h2 (hΔ.cons hA (fun _ h => by cases h)) hb.2⟩
    | _ h' => rw [h] at h'; cases h'
  | forallE h _ _ ih₁ ih₂ => intro e₂ h2 hΔ hb; cases h2 with
    | forallE h' h1 h2 =>
      rw [h] at h'; cases h'
      have hA := ih₁ h1 hΔ hb.1
      exact ⟨hA, ih₂ h2 (hΔ.cons hA (fun _ h => by cases h)) hb.2⟩
    | _ h' => rw [h] at h'; cases h'
  | letE h _ _ _ ih₁ ih₂ ih₃ => intro e₂ h2 hΔ hb; cases h2 with
    | letE h' h1 h2 h3 =>
      rw [h] at h'; cases h'
      have hA := ih₁ h1 hΔ hb.1
      have hV := ih₂ h2 hΔ hb.2.1
      exact ⟨hA, hV, ih₃ h3 (hΔ.cons hA (fun _ h => by cases h; exact hV)) hb.2.2⟩
    | _ h' => rw [h] at h'; cases h'
  | natVal h => intro e₂ h2 _ hb; cases h2 with
    | natVal h' => rw [h] at h'; cases h'; exact hb
    | _ h' => rw [h] at h'; cases h'
  | strVal h => intro e₂ h2 _ hb; cases h2 with
    | strVal h' => rw [h] at h'; cases h'; exact hb
    | _ h' => rw [h] at h'; cases h'
  | proj h _ _ hS hl hp hu hf hs hle hlg hq ih => intro e₂ h2 hΔ hb; cases h2 with
    | proj h' _ _ h1 =>
      rw [h] at h'; cases h'
      have hE₁ := ih h1 hΔ (((below_mkAppN _ _).1 hb).2 _ (by simp))
      have hty := (belowTy_iff_below (mkAppN_const_ne_sort _ _ _) (mkAppN_const_ne_pi _ _ _)).1 (step_belowTy hE hΔ hs (finds_belowTy hE hf hΔ hE₁))
      exact ⟨projectors_below P N _ hE hB _ _ hS φ _ _ _ hl hp hu hty (fun u hu => hle u hu φ) (hlg.imp_right fun h u hu => h u hu φ) _ (List.mem_of_getElem? hq), hE₁⟩
    | _ h' => rw [h] at h'; cases h'

end Terms

/-! ## An inductive type -/

/-- What a block's own type names is covered where it is: its constructors, and its recursor at every elimination level below the bound. -/
def Covers (P : Name → List Nat → Prop) (N : Nat) (S : IndSpec) : Prop :=
  ∀ vs, P S.name vs → (∀ c ∈ S.ctors, P c.name vs) ∧ ∀ e, e < N → P S.recName (if S.large then e :: vs else vs)

/-- **A recursor is within the bound where another block's of the same names and levels is**, if the block's type and its constructors' types are: it is made from these. -/
theorem recInfo_below {S₁ S₂ : IndSpec} (hs : S₁.Scoped env) (hpl : S₁.nest = none) (hn : S₁.name = S₂.name) (hlp : S₁.lparams = S₂.lparams) (hrn : S₁.recName = S₂.recName)
    (hrl : S₁.recLparams = S₂.recLparams) (hel : S₁.ℓ = S₂.ℓ) (hT : ∀ ψ : Name → Nat, P S₁.name (S₁.lparams.map ψ) → Below P N ψ S₁.indType)
    (hC : ∀ c ∈ S₁.ctors, ∀ ψ : Name → Nat, P c.name (S₁.lparams.map ψ) → Below P N ψ (S₁.ctorType c)) (hcov : ∀ vs, P S₁.name vs → ∀ c ∈ S₁.ctors, P c.name vs)
    (h₂ : CIBelow P N S₂.recName S₂.recInfo) : CIBelow P N S₁.recName S₁.recInfo := by
  intro φ ls hl hadm
  have hl' : ls.length = S₁.recLparams.length := hl
  have hself : S₁.recLvls.map (Level.eval (Level.substVal φ S₁.recLparams ls)) = ls.map (Level.eval φ) := by
    rw [IndSpec.recLvls, List.map_map]
    exact map_substVal_eq φ (recLparams_nodup_of hs) hl'
  -- what the other recursor's type has in it
  have h1 := (h₂ φ ls (by rw [hl', hrl]; rfl) (by rw [← hrn]; exact hadm)).1
  rw [below_instL, show S₂.recInfo.lparams = S₁.recLparams from hrl.symm] at h1
  generalize hψ : Level.substVal φ S₁.recLparams ls = ψ at hself h1
  have h2 := (below_mkPis _ _).1 (show Below P N ψ S₂.recType from h1)
  have hmot : Below P N ψ S₂.motiveTy := h2.1 _ (by simp)
  have hform : P S₂.name (S₂.lvls.map (Level.eval ψ)) := ((below_mkAppN _ _).1 (h2.1 (S₂.famVars (S₂.n + 1)) (by simp))).1
  have helim : Level.eval ψ S₁.ℓ < N := by rw [hel]; exact ((below_mkPis _ _).1 hmot).2
  have hform₁ : P S₁.name (S₁.lparams.map ψ) := by
    rw [hn, hlp]; simpa [IndSpec.lvls, List.map_map, Function.comp_def] using hform
  have hlv : S₁.lvls.map (Level.eval ψ) = S₁.lparams.map ψ := by simp [IndSpec.lvls, List.map_map, Function.comp_def]
  have hT' := (below_mkPis _ _).1 (hT ψ hform₁)
  have hCT' := fun c hc => (below_mkPis _ _).1 (hC c hc ψ (hcov _ hform₁ c hc))
  have hparts : PartsBelow P N ψ S₁ := by
    refine ⟨fun A hA => hT'.1 A (List.mem_append_right _ hA), fun A hA => hT'.1 A (List.mem_append_left _ hA), ?_, ?_, ?_, fun c hc => ?_, ?_, helim, by omega⟩
    · intro c hc f hf
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hf
      have hd := (hCT' c hc).1 (S₁.fieldDom (c.fields.length - 1 - i) f) (List.mem_append_left _ (List.mem_of_getElem? (i := i) (by rw [S₁.fieldCtx_getElem?, hi]; rfl)))
      cases f with
      | ordinary A => exact hd
      | reflexive tele es =>
        obtain ⟨h3, h4⟩ := (below_mkPis _ _).1 hd
        exact ⟨h3, fun e he => ((below_mkAppN _ _).1 h4).2 e (List.mem_append_right _ he)⟩
      | container => trivial
    · intro c hc e he
      exact ((below_mkAppN _ _).1 (hCT' c hc).2).2 e (List.mem_append_right _ he)
    · rw [hlv]; exact hform₁
    · rw [hlv]; exact hcov _ hform₁ c hc
    · rw [hself]; exact hadm
  refine ⟨?_, fun v hv => ?_, fun nP nM nm nI rules hk rl hrl => ?_⟩
  · rw [below_instL]; simp only [IndSpec.recInfo, hψ]; exact hparts.recType hpl
  · simp [ConstInfo.value?, ConstKind.value?, IndSpec.recInfo] at hv
  · simp only [IndSpec.recInfo, ConstKind.recursor.injEq] at hk
    obtain ⟨-, -, -, -, rfl⟩ := hk
    simp only [IndSpec.rules, List.mem_map, List.mem_range] at hrl
    obtain ⟨j, hj, rfl⟩ := hrl
    rw [below_instL]
    simp only [IndSpec.recInfo, hψ]
    refine hparts.ruleRhs hpl ?_ j
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    exact List.getElem_mem hj

/-- The two blocks have one elimination level, if their level parameters and their recursors' are the same. -/
theorem elim_same {S₁ S₂ : IndSpec} (hlp : S₁.lparams = S₂.lparams) (hrl : S₁.recLparams = S₂.recLparams) : S₁.large = S₂.large ∧ S₁.ℓ = S₂.ℓ := by
  unfold IndSpec.recLparams at hrl
  unfold IndSpec.ℓ
  cases h1 : S₁.large <;> cases h2 : S₂.large <;> simp only [h1, h2, Bool.false_eq_true, ite_true, ite_false] at hrl ⊢
  · simp
  · have := congrArg List.length hrl; simp [hlp] at this
  · have := congrArg List.length hrl; simp [hlp] at this
  · obtain ⟨h, -⟩ := List.cons.inj hrl
    simp [h]

/-- No other constant of a block is stored as its type is. -/
theorem indInfo_stored {S S' : IndSpec} (hpl : S'.nest = none) (h : (S.name, S.indInfo) ∈ (Decl.ind S').stores) : S = S' := by
  rcases (mem_stores_plain hpl).1 h with h | ⟨c, -, h⟩ | h
  · have := congrArg (·.2.kind) h; simp [IndSpec.indInfo, IndSpec.recInfo] at this
  · have := congrArg (·.2.kind) h; simp [IndSpec.indInfo, IndSpec.ctorInfo] at this
  · have := congrArg (·.2.kind) h; simp [IndSpec.indInfo] at this; exact this.2.2.2

/-- Blocks stored in a larger environment are old ones or new ones. -/
theorem blocksCovered_applyAll : ∀ {ds : List Decl} {E : Env}, (∀ d ∈ ds, ∀ S : IndSpec, (S.name, S.indInfo) ∈ d.stores → Covers P N S) → BlocksCovered P N E → BlocksCovered P N (applyAll ds E)
  | [], _, _, h => h
  | d :: ds, E, hd, h => by
    refine blocksCovered_applyAll (ds := ds) (E := d.apply E) (fun d' h' => hd d' (List.mem_cons_of_mem _ h')) fun S hS => ?_
    rw [Decl.apply_eq] at hS
    change (d.stores ++ E.consts).lookup S.name = some S.indInfo at hS
    cases hl : d.stores.lookup S.name with
    | some ci =>
      rw [lookup_append_of_some hl] at hS
      cases hS
      exact hd d List.mem_cons_self S (key_of_lookup hl)
    | none =>
      rw [lookup_append_of_none hl] at hS
      exact h S hS

/-! ## Along the file -/

section File

variable {T : Tables} {recs₂ : List Rec}

theorem recOk_of_mem {recs : List Rec} (h : FileOk false Env.empty recs) {r : Rec} (hr : r ∈ recs) : ∃ q E, RecOk q E r := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem hr
  exact ⟨_, _, fileOk_split h⟩

/-- A term at level arguments. -/
theorem sparing_below_instL (hE : EnvBelow P N env) (hB : BlocksCovered P N env) {i : Nat} {e₁ e₂ : Expr} (h : Sparing T env [] i e₁) (h₂ : T.TermSays i e₂) (ps : List Name) (ls : List Level)
    (hb : Below P N φ (e₂.instL ps ls)) : Below P N φ (e₁.instL ps ls) := by
  rw [BoundedFragment.below_instL] at hb ⊢
  exact sparing_below hE hB h h₂ (fun d hd => by cases hd) hb

theorem ciBelow_assumed {c : Name} {ps : List Name} {t : Expr} (h : ∀ (φ : Name → Nat) (ls : List Level), ls.length = ps.length → P c (ls.map (Level.eval φ)) → Below P N φ (t.instL ps ls)) :
    CIBelow P N c ⟨ps, t, .assumed⟩ :=
  fun φ ls hl ha => ⟨h φ ls hl ha, fun v hv => by simp [ConstInfo.value?, ConstKind.value?] at hv, fun _ _ _ _ _ hk => by cases hk⟩

theorem ciBelow_defn {c : Name} {ps : List Name} {t v : Expr} (h : ∀ (φ : Name → Nat) (ls : List Level), ls.length = ps.length → P c (ls.map (Level.eval φ)) →
    Below P N φ (t.instL ps ls) ∧ Below P N φ (v.instL ps ls)) : CIBelow P N c ⟨ps, t, .defn v⟩ :=
  fun φ ls hl ha => ⟨(h φ ls hl ha).1, fun w hw => by simp [ConstInfo.value?, ConstKind.value?] at hw; exact hw ▸ (h φ ls hl ha).2, fun _ _ _ _ _ hk => by cases hk⟩

theorem not_ind_of_kind {c : Name} {ci : ConstInfo} (h : ∀ a b x S, ci.kind ≠ .induct a b x S) {d : Decl} (hd : d = .defn c ci ∨ ∃ v, d = .thm c ci v) (S : IndSpec) :
    (S.name, S.indInfo) ∉ d.stores := by
  intro hm
  have : (S.name, S.indInfo) = (c, ci) := by
    rcases hd with rfl | ⟨v, rfl⟩ <;> simpa [Decl.stores, Decl.apply, Env.add, Env.empty] using hm
  exact h _ _ _ _ (congrArg (·.2.kind) this).symm

open Checker.Translate (FConst FIndType FCtor FRec)
open ProvedCore.ExportFile (CtorRec TypeRec RecRec)

/-- The two properties needed to extend the environment, attached to each declaration
so that we can restrict them to any part of the file. -/
private def StoredBelow (P : Name → List Nat → Prop) (N : Nat) (ds : List Decl) : Prop :=
  ∀ d ∈ ds, DeclBelow P N d ∧ ∀ S : IndSpec, (S.name, S.indInfo) ∈ d.stores → Covers P N S

private theorem storedBelow_covered (hok : FileOk false Env.empty recs₂)
    (hex : ∃ Q, DeclsBelow Q N (fileDeclsA recs₂)) :
    StoredBelow (CoveredA recs₂ N) N (fileDeclsA recs₂) := by
  have hc := fileOk_checks hok classicalOracle
  have hb := @blocksCovered_of_checks _ _ classicalOracle _ hc (fun _ h => mem_fileDeclsA_ind h) hex
  intro d hd
  exact ⟨StaysBelow.declsBelow hex d hd, fun S hm =>
    hb S (@ChecksGiven.find?_of_stores classicalOracle _ _ _ hc _ _ _ hd hm)⟩

private theorem StoredBelow.single {d : Decl} (hd : DeclBelow P N d)
    (hb : ∀ S : IndSpec, (S.name, S.indInfo) ∈ d.stores → Covers P N S) :
    StoredBelow P N [d] := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  exact ⟨hd, hb⟩

private theorem StoredBelow.split {r : Rec} {rs : List Rec} (h : StoredBelow P N (fileDeclsA (r :: rs))) :
    StoredBelow P N (recDecls r) ∧ StoredBelow P N (fileDeclsA rs) := by
  rw [fileDeclsA_cons] at h
  exact ⟨fun d hd => h d (List.mem_append_left _ hd), fun d hd => h d (List.mem_append_right _ hd)⟩

private theorem StoredBelow.step {r : Rec} {rs : List Rec} (h : StoredBelow P N (recDecls r))
    (hE : EnvBelow P N env) (hB : BlocksCovered P N env)
    (tail : EnvBelow P N (applyAll (recDecls r) env) → BlocksCovered P N (applyAll (recDecls r) env) →
      DeclsBelow P N (fileDeclsA rs)) : DeclsBelow P N (fileDeclsA (r :: rs)) := by
  have hd : DeclsBelow P N (recDecls r) := fun d hm => (h d hm).1
  have ht := tail (envBelow_applyAll hE hd) (blocksCovered_applyAll (fun d hm => (h d hm).2) hB)
  rw [fileDeclsA_cons]
  intro d hm
  exact (List.mem_append.1 hm).elim (hd d) (ht d)

private theorem same_const {c : ExportFile.Const} {C D : FConst}
    (h : T.ConstSays c C) (h' : T.ConstSays c D) : C.name = D.name ∧ C.lparams = D.lparams :=
  ⟨h.1.unique h'.1, each_unique (R := T.NameSays) (fun a b => a.unique b) h.2.1 h'.2.1⟩

/-- The name determines which of the three given statements is stored. -/
private theorem same_given {q q' : Bool} {E E' : Env} {n : Name} {ci ci' : ConstInfo}
    (h : Given q E [.defn n ci]) (h' : Given q' E' [.defn n ci']) : ci = ci' := by
  rcases h.one with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h'.one with ⟨hn, rfl⟩ | ⟨hn, rfl⟩ | ⟨hn, rfl⟩ <;> first | rfl | contradiction

/-- Matching names make both searches stop at the same constructor record. -/
private theorem sparing_find_ctor {X Y : FIndType} {cs : List CtorRec} {Cs Ds : List FCtor}
    (hs : Each (fun c C => Sparing T env [] c.const.type C.c.type) cs Cs)
    (h : Each (T.CtorSays X) cs Cs) (h' : Each (T.CtorSays Y) cs Ds)
    {n : Name} {C D : FCtor} (hf : Cs.find? (·.c.name == n) = some C) (hf' : Ds.find? (·.c.name == n) = some D) :
    ∃ i, Sparing T env [] i C.c.type ∧ T.TermSays i D.c.type := by
  induction hs generalizing Ds with
  | nil => cases hf
  | @cons a b as bs ha _ ih =>
    cases h with
    | cons hb ht =>
      cases h' with
      | @cons _ d _ ds hd ht' =>
        have hn := hb.1.1.unique hd.1.1
        by_cases he : b.c.name = n
        · simp only [List.find?_cons, he, ← hn, beq_self_eq_true] at hf hf'
          cases hf
          cases hf'
          exact ⟨_, ha, hd.1.2.2⟩
        · have hne : (b.c.name == n) = false := by simp [he]
          simp only [List.find?_cons, ← hn, hne] at hf hf'
          exact ih ht ht' hf hf'


/-- What the two readings of an inductive block have in common. The expressions can
differ, but in each pair the same term record determines both expressions. -/
private structure SparingBlock (T : Tables) (env : Env) (A B : IndSpec) : Prop where
  plain : A.nest = none
  plain' : B.nest = none
  name : A.name = B.name
  params : A.lparams = B.lparams
  recName : A.recName = B.recName
  recParams : A.recLparams = B.recLparams
  former : ∃ i, Sparing T env [] i A.indType ∧ T.TermSays i B.indType
  ctors : ∀ c ∈ A.ctors, ∃ d ∈ B.ctors, c.name = d.name ∧
    ∃ i, Sparing T (A.envInd env) [] i (A.ctorType c) ∧ T.TermSays i (B.ctorType d)

private theorem sparing_block {A B : IndSpec} {t : TypeRec} {cs : List CtorRec} {rs : List RecRec}
    {X Y : FIndType} {Cs Ds : List FCtor} {Rs Us : List FRec}
    (ht : Sparing T env [] t.const.type X.c.type)
    (hs : Each (fun c C => Sparing T (A.envInd env) [] c.const.type C.c.type) cs Cs)
    (hx : T.TypeSays t X) (hc : Each (T.CtorSays X) cs Cs) (hr : Each T.RecSays rs Rs)
    (hy : T.TypeSays t Y) (hd : Each (T.CtorSays Y) cs Ds) (hu : Each T.RecSays rs Us)
    (ha : BlockMatches [X] Cs Rs A) (hb : BlockMatches [Y] Ds Us B) :
    SparingBlock T env A B := by
  obtain ⟨x, r, ex, rfl, pa, na, la, ta, ca, -, fa, ra, sa, -⟩ := ha
  obtain ⟨y, u, ey, rfl, pb, nb, lb, tb, cb, -, fb, rb, sb, -⟩ := hb
  obtain rfl : x = X := (List.cons.inj ex).1.symm
  obtain rfl : y = Y := (List.cons.inj ey).1.symm
  obtain ⟨hn, hl⟩ := same_const hx.1 hy.1
  have hru : r.c.name = u.c.name ∧ r.c.lparams = u.c.lparams := by
    cases hr with
    | cons hr _ =>
      cases hu with
      | cons hu _ => exact same_const hr.1 hu.1
  refine ⟨pa, pb, na.symm.trans (hn.trans nb), la.symm.trans (hl.trans lb),
    ra.symm.trans (hru.1.trans rb), sa.symm.trans (hru.2.trans sb), ?_, ?_⟩
  · rw [← ta, ← tb]
    exact ⟨_, ht, hy.1.2.2⟩
  · intro c hca
    have names : A.ctors.map (·.name) = B.ctors.map (·.name) := by
      rw [← ca, ← cb]
      exact each_unique (R := T.NameSays) (fun a b => a.unique b) hx.2.2.2.1 hy.2.2.2.1
    have hm : c.name ∈ B.ctors.map (·.name) := names ▸ List.mem_map.2 ⟨c, hca, rfl⟩
    obtain ⟨d, hdb, he⟩ := List.mem_map.1 hm
    obtain ⟨C, hf, -, hC⟩ := fa c hca
    obtain ⟨D, hg, -, hD⟩ := fb d hdb
    refine ⟨d, hdb, he.symm, ?_⟩
    rw [← hC, ← hD]
    rw [he] at hg
    exact sparing_find_ctor hs hc hd hf hg

private theorem SparingBlock.covers {A B : IndSpec} (h : SparingBlock T env A B)
    (hb : Covers P N B) : Covers P N A := by
  intro vs hv
  rw [h.name] at hv
  obtain ⟨hc, hr⟩ := hb vs hv
  refine ⟨fun c ha => ?_, ?_⟩
  · obtain ⟨d, hd, hn, -⟩ := h.ctors c ha
    rw [hn]
    exact hc d hd
  · rw [h.recName, (elim_same h.params h.recParams).1]
    exact hr

private theorem blocksCovered_envInd {A : IndSpec} (h : BlocksCovered P N env) (ha : Covers P N A) :
    BlocksCovered P N (A.envInd env) := by
  intro S hf
  rw [IndSpec.envInd, Env.find?_add] at hf
  split at hf
  · have he := congrArg ConstInfo.kind (Option.some.inj hf)
    simp only [IndSpec.indInfo, ConstKind.induct.injEq] at he
    rw [← he.2.2.2]
    exact ha
  · exact h S hf

/-- For a type former or a constructor only the type needs to be compared. -/
private theorem sparing_ci_type {c d : Name} {a b : ConstInfo} {i : Nat}
    (hE : EnvBelow P N env) (hB : BlocksCovered P N env)
    (hb : CIBelow P N d b) (hn : c = d) (hl : a.lparams = b.lparams)
    (hs : Sparing T env [] i a.type) (ht : T.TermSays i b.type)
    (hv : a.value? = none) (hk : ∀ p m n j rs, a.kind ≠ .recursor p m n j rs)
    : CIBelow P N c a := by
  intro φ ls hlen hadm
  refine ⟨?_, ?_, fun p m n j rs h => (hk p m n j rs h).elim⟩
  · rw [hn] at hadm
    rw [hl] at hlen ⊢
    exact sparing_below_instL hE hB hs ht _ _ (hb φ ls hlen hadm).1
  · intro v h
    rw [hv] at h
    cases h

private theorem SparingBlock.below {A B : IndSpec} (h : SparingBlock T env A B)
    (hE : EnvBelow P N env) (hB : BlocksCovered P N env)
    (hs : A.Scoped env) (hb : StoredBelow P N [.ind B]) : StoredBelow P N [.ind A] := by
  obtain ⟨hd, hcov⟩ := hb (.ind B) List.mem_cons_self
  have ha := h.covers (hcov B ((mem_stores_plain h.plain').2 (.inr (.inr rfl))))
  obtain ⟨i, hi, hi'⟩ := h.former
  have ht : CIBelow P N A.name A.indInfo :=
    sparing_ci_type hE hB (hd.ind_former h.plain') h.name h.params hi hi' rfl (fun _ _ _ _ _ he => by cases he)
  have hc : ∀ c ∈ A.ctors, CIBelow P N c.name (A.ctorInfo c) := by
    intro c hca
    obtain ⟨d, hdb, hn, j, hj, hj'⟩ := h.ctors c hca
    exact sparing_ci_type (envBelow_add hE ht) (blocksCovered_envInd hB ha) (hd.ind_ctor h.plain' hdb)
      hn h.params hj hj' rfl (fun _ _ _ _ _ he => by cases he)
  have hu := fun vs hv => (ha vs hv).1
  have hr := recInfo_below hs h.plain h.name h.params h.recName h.recParams (elim_same h.params h.recParams).2
    ht.below_type_at (fun c hca => (hc c hca).below_type_at) hu (hd.ind_rec h.plain')
  refine StoredBelow.single ⟨?_, hu⟩ ?_
  · intro p hp
    rcases (mem_stores_plain h.plain).1 hp with rfl | ⟨c, hca, rfl⟩ | rfl
    · exact hr
    · exact hc c hca
    · exact ht
  · intro S hm
    rw [indInfo_stored h.plain hm]
    exact ha


private theorem scoped_of_block {X : FIndType} {Cs : List FCtor} {Rs : List FRec} {A : IndSpec}
    (ha : specOfE [X] Cs Rs = .ok A)
    (hc : ∀ o : LevelOracle, @Checks o env (toDecls (.induct [X] Cs Rs) .accepted)) :
    A.Scoped env := by
  have h := hc classicalOracle
  rw [toDecls_ind ha] at h
  cases h with
  | cons ho _ =>
    have ho : @IndOk classicalOracle env A := ho
    have hok : @IndSpec.Ok classicalOracle A env := by
      unfold IndOk at ho
      rwa [specOfE_nest ha] at ho
    exact hok.2.2.1

/-- Transfer both bounds for the declarations stored by one record. -/
private theorem sparing_decl {d : DeclRec} {r s : Rec} {q q' : Bool} {E : Env}
    (hE : EnvBelow P N env) (hB : BlocksCovered P N env) (hs : SparingDecl T env d r)
    (h₁ : T.DeclSays d r) (h₂ : T.DeclSays d s) (o₁ : RecOk q env r) (o₂ : RecOk q' E s)
    (hb : StoredBelow P N (recDecls s)) : StoredBelow P N (recDecls r) := by
  cases hs with
  | defn ht hv =>
    cases h₁ with
    | defn hc _ =>
      cases h₂ with
      | @defn _ _ _ _ D W hd hw =>
        obtain ⟨hn, hl⟩ := same_const hc hd
        have h : CIBelow P N D.name ⟨D.lparams, D.type, .defn W⟩ := (hb _ List.mem_cons_self).1
        simp only [recDecls, toDecls, hn, hl]
        refine StoredBelow.single (ciBelow_defn ?_) ?_
        · intro φ ls hlen ha
          obtain ⟨hT, hV, -⟩ := h φ ls hlen ha
          exact ⟨sparing_below_instL hE hB ht hd.2.2 _ _ hT,
            sparing_below_instL hE hB hv hw _ _ (hV W rfl)⟩
        · exact fun S hm => (not_ind_of_kind (fun _ _ _ _ he => by cases he) (.inl rfl) S hm).elim
  | opaq ht hv =>
    cases h₁ with
    | opaq hc _ =>
      cases h₂ with
      | @opaq _ _ _ D W hd hw =>
        obtain ⟨hn, hl⟩ := same_const hc hd
        have h : CIBelow P N D.name ⟨D.lparams, D.type, .defn W⟩ := (hb _ List.mem_cons_self).1
        simp only [recDecls, toDecls, hn, hl]
        refine StoredBelow.single (ciBelow_defn ?_) ?_
        · intro φ ls hlen ha
          obtain ⟨hT, hV, -⟩ := h φ ls hlen ha
          exact ⟨sparing_below_instL hE hB ht hd.2.2 _ _ hT,
            sparing_below_instL hE hB hv hw _ _ (hV W rfl)⟩
        · exact fun S hm => (not_ind_of_kind (fun _ _ _ _ he => by cases he) (.inl rfl) S hm).elim
  | thm ht hv =>
    cases h₁ with
    | thm hc _ =>
      cases h₂ with
      | @thm _ _ _ D W hd hw =>
        obtain ⟨hn, hl⟩ := same_const hc hd
        have h : DeclBelow P N (.thm D.name (axInfo D) W) := (hb _ List.mem_cons_self).1
        simp only [recDecls, toDecls, hn, hl]
        refine StoredBelow.single ⟨ciBelow_assumed ?_, ?_⟩ ?_
        · intro φ ls hlen ha
          exact sparing_below_instL hE hB ht hd.2.2 _ _ (h.1 φ ls hlen ha).1
        · intro φ ls hlen ha
          exact sparing_below_instL hE hB hv hw _ _ (h.2 φ ls hlen ha)
        · exact fun S hm => (not_ind_of_kind (fun _ _ _ _ he => by cases he) (.inr ⟨_, rfl⟩) S hm).elim
  | ax =>
    cases h₁ with
    | ax hc =>
      cases h₂ with
      | ax hd =>
        have hn := hc.1.unique hd.1
        simp only [RecOk] at o₁ o₂
        simp only [recDecls]
        rw [hn] at o₁ ⊢
        rw [same_given o₁ o₂]
        exact hb
  | ind ha ht hs =>
    cases h₁ with
    | ind hx hc hr =>
      cases h₂ with
      | ind hy hd hu =>
        obtain ⟨hck, ⟨_, ha', ma⟩, -⟩ := o₁
        rw [ha] at ha'
        cases ha'
        obtain ⟨_, ⟨_, hb', mb⟩, -⟩ := o₂
        rw [recDecls, toDecls_ind hb'] at hb
        rw [recDecls, toDecls_ind ha]
        exact (sparing_block ht hs hx hc hr hy hd hu ma mb).below hE hB (scoped_of_block ha hck) hb


/-- A single declaration in one reading takes exactly one record in the other. -/
private theorem one_tails {d : DeclRec} {ds : List DeclRec} {r : Rec} {rs ss : List Rec}
    (hs : SparingDecl T env d r) (h : T.DeclsSay (d :: ds) (r :: rs)) (h' : T.DeclsSay (d :: ds) ss) :
    T.DeclSays d r ∧ T.DeclsSay ds rs ∧ ∃ s ss', ss = s :: ss' ∧ T.DeclSays d s ∧ T.DeclsSay ds ss' := by
  cases h with
  | one hd ht =>
    cases h' with
    | one hd' ht' => exact ⟨hd, ht, _, _, rfl, hd', ht'⟩
    | quot | quot' => cases hd
  | quot | quot' => cases hs

/-- Both orders of the last two quotient records consume four records. -/
private theorem quot_tails {a b c d : DeclRec} {ds : List DeclRec} {cs : List FConst} {rs ss : List Rec}
    (h : T.DeclsSay (a :: b :: c :: d :: ds) (.quot cs :: rs)) (h' : T.DeclsSay (a :: b :: c :: d :: ds) ss) :
    T.DeclsSay ds rs ∧ ∃ cs' ss', ss = .quot cs' :: ss' ∧ T.DeclsSay ds ss' := by
  cases h with
  | one hd _ => cases hd
  | quot _ _ _ _ ht =>
    cases h' with
    | one hd _ => cases hd
    | quot _ _ _ _ ht' => exact ⟨ht, _, _, rfl, ht'⟩
  | quot' _ _ _ _ ht =>
    cases h' with
    | one hd _ => cases hd
    | quot' _ _ _ _ ht' => exact ⟨ht, _, _, rfl, ht'⟩

private theorem sparing_file {ds : List DeclRec} {recs₁ : List Rec} {q q' : Bool} {E : Env}
    (hs : SparingFile T env ds recs₁) (h₁ : T.DeclsSay ds recs₁) (h₂ : T.DeclsSay ds recs₂)
    (o₁ : FileOk q env recs₁) (o₂ : FileOk q' E recs₂)
    (hE : EnvBelow P N env) (hB : BlocksCovered P N env) (hb : StoredBelow P N (fileDeclsA recs₂)) :
    DeclsBelow P N (fileDeclsA recs₁) := by
  induction hs generalizing q q' E recs₂ with
  | nil => intro d hd; cases hd
  | one hs _ ih =>
    obtain ⟨hd, ht, s, ss, rfl, hd', ht'⟩ := one_tails hs h₁ h₂
    cases o₁ with
    | cons ho ot =>
      cases o₂ with
      | cons ho' ot' =>
        obtain ⟨head, tail⟩ := hb.split
        exact (sparing_decl hE hB hs hd hd' ho ho' head).step hE hB
          (fun he hc => ih ht ht' ot ot' he hc tail)
  | @quot _ _ _ _ _ cs _ _ _ ih =>
    obtain ⟨ht, cs', ss, rfl, ht'⟩ := quot_tails h₁ h₂
    cases o₁ with
    | cons _ ot =>
      cases o₂ with
      | cons _ ot' =>
        have head : StoredBelow P N (recDecls (.quot cs)) := hb.split.1
        exact head.step hE hB (fun he hc => ih ht ht' ot ot' he hc hb.split.2)

end File

/-- **No reading of a file covers more than one whose projections are written sparingly.** -/
theorem sparing_covers_most : BoundStatement := by
  intro f recs₁ recs₂ h₁ h₂ o₁ o₂ hs N c vs hc
  have hex : ∃ Q, DeclsBelow Q N (fileDeclsA recs₂) := by
    obtain ⟨Q, hQ, -⟩ := hc
    exact ⟨Q, hQ⟩
  refine ⟨CoveredA recs₂ N, ?_, hc⟩
  exact sparing_file hs h₁.decls h₂.decls o₁ o₂ envBelow_empty (fun _ hf => by cases hf) (storedBelow_covered o₂ hex)

end BoundedFragmentLink
