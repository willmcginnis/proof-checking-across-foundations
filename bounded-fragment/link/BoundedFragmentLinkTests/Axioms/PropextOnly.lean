/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the link package bounded-fragment/link/ 0.9.0. New: a test that nothing changed for a file whose only axiom is `propext`.
-/
import BoundedFragmentLink.Axioms.GoodWith

/-!
# A file with `propext` and no other axiom: the statement is the one of 0.7.0

`Given`, `axiomNames` and `GoodWith` below are the texts of the link package 0.7.0 (at e283c95), when `propext` was the only axiom covered; the one word changed
is the last case of `axiomNames`, since a record can be the quotient constants now. `goodWith_propext_iff`: for a file that has no axiom but
`propext` and no quotient constant, today's `GoodWith` says that, neither more nor less.
-/

namespace BoundedFragmentLinkTests.PropextOnly

open Fragment ProvedCore BoundedFragmentLink
open BoundedFragment (LeansIff LeansEq propextTy)

universe w

namespace Old

inductive Given (E : Env) : Name → ConstInfo → Prop
  /-- `propext`, over Lean's `Iff` and `Eq`. -/
  | propext : E.find? "propext" = none → LeansIff E → LeansEq E → Given E "propext" ⟨[], propextTy, .assumed⟩

/-- The names of a file's axioms, in file order. -/
def axiomNames (fs : List Rec) : List Name :=
  fs.filterMap fun f => match f with
    | .ax c => some c.name
    | _ => none

structure GoodWith (axs : List Name) (N : Nat) (V : Type w) [BoundedChain.IndLibB N V] (fs : List Rec) : Prop where
  named : axs = axiomNames fs
  given : ∀ before c after, fs = before ++ Rec.ax c :: after →
    Given (fileEnvA before) c.name ⟨c.lparams, c.type, .assumed⟩
  checked : ∀ (o : LevelOracle) before d after, fs = before ++ Rec.decl d :: after →
    @Checks o (fileEnvA before) (toDecls d .accepted)
  proofs : ∀ (o : LevelOracle) (c : Checker.Translate.FConst) (v : Expr) before d after, fs = before ++ Rec.decl d :: after →
    d = Checker.Translate.FDecl.thm c v ∨ d = Checker.Translate.FDecl.defn c v →
    ∃ T, @Infer o (fileEnvA before) [] v T ∧ @DefEq o (fileEnvA before) [] T c.type
  model : ∃ M : Name → List Nat → V,
    @BoundedFragment.IsModel V (BoundedFragment.IndLib.ofIndLibB N V).toSetLib (CoveredA fs N) M
      (constantsOf (fileDeclsA fs)) ∧
    ∀ (o : LevelOracle) (φ : Name → Nat) (a b ta tb : Expr), Apart (fileDeclsA fs) a b →
      @Infer o (fileEnvA fs) [] a ta → @Infer o (fileEnvA fs) [] b tb →
      BoundedFragment.Below (CoveredA fs N) N φ a → BoundedFragment.Below (CoveredA fs N) N φ b →
      ∀ ρ, @BoundedFragment.interp V (BoundedFragment.IndLib.ofIndLibB N V).toSetLib M φ ρ a ≠
        @BoundedFragment.interp V (BoundedFragment.IndLib.ofIndLibB N V).toSetLib M φ ρ b
  covered : ∀ c ci, constantsOf (fileDeclsA fs) c ci → CoveredA fs N c (ci.lparams.map fun _ => 0)
  covered_rec : ∀ S, Decl.ind S ∈ fileDeclsA fs → ∀ vs, CoveredA fs N S.name vs → ∀ e, e < N →
    CoveredA fs N S.recName (if S.large then e :: vs else vs)
  no_false : ∀ (c : Checker.Translate.FConst) (v : Expr),
    Rec.decl (.thm c v) ∈ fs ∨ Rec.decl (.defn c v) ∈ fs → ¬ FalseStatement (fileDeclsA fs) c.type
  no_proof : ∀ (o : LevelOracle) (φ : Name → Nat) (t T E : Expr), FalseStatement (fileDeclsA fs) E →
    @IsType o (fileEnvA fs) E → BoundedFragment.Below (CoveredA fs N) N φ E →
    BoundedFragment.Below (CoveredA fs N) N φ t → @Infer o (fileEnvA fs) [] t T →
    ¬ @DefEq o (fileEnvA fs) [] T E
  none_skipped : ∀ d, Rec.decl d ∈ fs → ∃ x, toDecls d .accepted = [x]
  blocks : ∀ types ctors recs, Rec.decl (.induct types ctors recs) ∈ fs →
    ∃ S, specOfE types ctors recs = .ok S ∧ Decl.ind S ∈ fileDeclsA fs ∧ BlockMatches types ctors recs S
  annotations : ∀ types ctors recs, Rec.decl (.induct types ctors recs) ∈ fs →
    ∃ S before after, specOfE types ctors recs = .ok S ∧ fs = before ++ Rec.decl (.induct types ctors recs) :: after ∧
      ∀ n ∈ annConsumedRec S, annIdentB (fileEnvA before).find? n = true

end Old

theorem goodWith_propext_iff {axs : List Name} {N : Nat} {V : Type w} [BoundedChain.IndLibB N V] {fs : List Rec}
    (h : ∀ n ∈ givenNames fs, n = "propext") : GoodWith axs N V fs ↔ Old.GoodWith axs N V fs := by
  have hq : ∀ f ∈ fs, f.isQuot = false := by
    intro f hf
    cases f with
    | quot cs => exact absurd (h "Quot" (List.mem_flatMap.2 ⟨_, hf, by simp [quotNames]⟩)) (by decide)
    | _ => rfl
  have hq0 : ¬ hasQuot fs = true := fun h1 => by
    obtain ⟨f, hf, h1⟩ := List.any_eq_true.1 h1
    rw [hq f hf] at h1
    cases h1
  have hq1 : ∀ {before : List Rec} {f : Rec} {after : List Rec}, fs = before ++ f :: after → ¬ hasQuot before = true := by
    rintro before f after rfl h1
    exact hq0 (by rw [hasQuot_append, h1]; rfl)
  have hn : givenNames fs = Old.axiomNames fs := by
    clear hq0 hq1 h
    induction fs with
    | nil => rfl
    | cons f fs ih =>
      have ih := ih fun f' hf' => hq f' (List.mem_cons_of_mem _ hf')
      cases f with
      | quot cs => exact absurd (hq _ List.mem_cons_self) (by simp [Rec.isQuot])
      | ax c => simp only [givenNames, Old.axiomNames, List.flatMap_cons, List.filterMap_cons] at ih ⊢; rw [ih]; rfl
      | decl d => simpa only [givenNames, Old.axiomNames, List.flatMap_cons, List.filterMap_cons, List.nil_append] using ih
  constructor
  · rintro ⟨h1, h2, -, -, h5, h6, h7, h8, -, -, h10, h11, h12, h13, h14, h15⟩
    refine ⟨h1.trans hn, fun before c after hf => ?_, h5, h6, let ⟨M, a, _, b⟩ := h7; ⟨M, a, b⟩, h8, h10, h11, h12, h13, h14, h15⟩
    have h3 := h2 before c after hf
    have h4 : c.name = "propext" := h _ (List.mem_flatMap.2 ⟨.ax c, by rw [hf]; simp, List.mem_singleton_self _⟩)
    rcases h3.one with ⟨-, h9⟩ | ⟨h9, -⟩ | ⟨h9, -⟩
    · rw [h4, h9] at h3 ⊢
      have h3' := BoundedFragment.givenB_iff.2 h3
      simp only [BoundedFragment.givenB, BoundedFragment.isQuotBlock, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        Option.isNone_iff_eq_none, BoundedFragment.leansIffB_iff, BoundedFragment.leansEqB_iff] at h3'
      rcases h3' with ((h3' | h3') | h3') | h3'
      · exact .propext h3'.1.1.2 h3'.1.2 h3'.2
      · exact absurd (congrArg List.length h3'.1.1) (by simp [BoundedFragment.quotBlock, quotStores])
      · exact absurd h3'.1.1.1 (by simp)
      · exact absurd h3'.1.1 (by simp)
    · rw [h4] at h9; exact absurd h9 (by decide)
    · rw [h4] at h9; exact absurd h9 (by decide)
  · rintro ⟨h1, h2, h5, h6, h7, h8, h10, h11, h12, h13, h14, h15⟩
    refine ⟨h1.trans hn.symm, fun before c after hf => ?_, fun before cs after hf => ?_, fun before d after hf hb => absurd hb (hq1 hf), h5, h6,
      let ⟨M, a, b⟩ := h7; ⟨M, a, fun hb => absurd hb hq0, b⟩, h8, fun f hf c hc vs hl _ => ?_, fun hb => absurd hb hq0, h10, h11, h12, h13, h14, h15⟩
    · have h3 := h2 before c after hf
      generalize (⟨c.lparams, c.type, .assumed⟩ : ConstInfo) = ci at h3 ⊢
      generalize c.name = n at h3 ⊢
      cases h3 with
      | propext a b c => exact .propext a b c
    · exact absurd (hq (.quot cs) (by rw [hf]; simp)) (by simp [Rec.isQuot])
    · -- `propext` has no level parameter, so it is covered at its only list of level values, the empty one
      cases f with
      | decl d => cases hc
      | quot cs => exact absurd (hq _ hf) (by simp [Rec.isQuot])
      | ax c' =>
        obtain rfl := List.mem_singleton.1 hc
        obtain ⟨before, after, hfs⟩ := List.append_of_mem hf
        have h3 := h2 before c after hfs
        have h4 : c.lparams = [] := by
          generalize hci : (⟨c.lparams, c.type, .assumed⟩ : ConstInfo) = ci at h3
          generalize c.name = n at h3
          cases h3 with
          | propext => exact congrArg ConstInfo.lparams hci
        obtain rfl := List.eq_nil_of_length_eq_zero (hl.trans (by rw [h4]; rfl))
        have h5 := h8 c.name (axInfo c) ⟨.defn c.name (axInfo c), List.mem_flatMap.2 ⟨_, hf, by simp [recDecls]⟩, BoundedFragment.mem_stores_defn.2 rfl⟩
        simpa [h4] using h5

/-- So for such a file nothing changed in what a yes says. -/
theorem everyFile_old (N : Nat) (V : Type w) [BoundedChain.IndLibB N V] (bounds : List Nat) (fs : List Rec) (budget levelBudget : Nat)
    (hp : ∀ n ∈ givenNames fs, n = "propext") (h : (checkFileA bounds fs budget levelBudget).bound? = some N) :
    Old.GoodWith (Old.axiomNames fs) N V fs := by
  have g := (goodWith_propext_iff hp).1 (everyFileWith N V bounds fs budget levelBudget h)
  rwa [g.named] at g

end BoundedFragmentLinkTests.PropextOnly

#print axioms BoundedFragmentLinkTests.PropextOnly.goodWith_propext_iff
#print axioms BoundedFragmentLinkTests.PropextOnly.everyFile_old
