/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: `RecOk` and `GoodWith` name con-leche's judgments in the form of BoundedFragment/Eta/Checks.lean, which is adapted from con-leche, Apache-2.0, a copy in bounded-fragment/LICENSE-con-leche, modified: with structure eta.)
Part of the link package bounded-fragment/link/. Made from proved-core/ProvedCore/AxiomFile.lean and BoundedFragmentLink/Axioms/{GoodWith,OneModel,ProjectionsInFile}.lean by a script.
-/
import BoundedFragment.Eta.Checks
import BoundedFragmentLink.Axioms.BytesMeaning

/-!
# A file whose definitions and theorems were checked with structure eta

`Eta.FileOk` and `Eta.GoodWith` are to a checker that uses structure eta what `FileOk` and `GoodWith` are to the one there is. **The old ones are untouched and stay in use.** Here the words `Infer`, `Red` and `DefEq` mean the relations of
BoundedFragment/Eta/Rules.lean, con-leche's with the one rule more. Beyond that the text of the definitions is the old one, but for one clause:

* `checked`: each declaration passes `Eta.DeclOk` on top of all the records before it: a definition or a theorem by the rules with structure eta, an inductive type by con-leche's.

Set side by side:

| Clause | With structure eta it says |
|---|---|
| `named`, `axioms`, `quotients`, `own_names`, the four about what is covered, `no_false`, `none_skipped`, `blocks`, `annotations`; in `model`, the constants and `Quot.lift` | the same, word for word and in meaning: no rule occurs in them |
| `checked`, `proofs` | less: a proof has its type by more rules |
| the part of `model` about terms that are apart, and `no_proof` | more: under the same conditions, but the rules by which a term has a type, or two are equal, are those with structure eta |

So neither of the two `GoodWith` contains the other. A file with a yes by con-leche's rules has both, at its bound (`FileOk.of_fragment`, `goodWith_of_fileOk`).
-/

namespace BoundedFragmentLink.Eta

-- each statement is for every level oracle on purpose, as in EveryFile.lean
set_option linter.concreteInstances false

open Fragment hiding Infer Red DefEq DefEqLams DefEqIn DefOk ThmOk
open BoundedFragment.Eta (Infer Red DefEq DefEqLams DefEqIn DeclOk ChecksGiven)
open ProvedCore

universe w

/-! ## The check of a file -/

/-- `ProvedCore.RecOk` with structure eta: **an accepted record, in the environment `E` of the records before it**; `q`: are the quotient constants among them? Only the first clause differs. -/
def RecOk (q : Bool) (E : Env) : Rec → Prop
  | .decl d => (∀ o : LevelOracle, ∀ x ∈ toDecls d .accepted, @DeclOk o E x) ∧ Faithful d .accepted ∧ AnnOk E d .accepted ∧
      (q = true → ∀ x ∈ toDecls d .accepted, BoundedFragment.auxFree x = true)
  | .ax c => BoundedFragment.Given q E [.defn c.name (axInfo c)]
  | .quot cs => cs = leansQuot ∧ BoundedFragment.Given q E BoundedFragment.quotBlock

/-- `ProvedCore.FileOk` with structure eta: every record is accepted in the environment of the ones before it. -/
inductive FileOk : Bool → Env → List Rec → Prop
  | nil {q : Bool} {E : Env} : FileOk q E []
  | cons {q : Bool} {E : Env} {f : Rec} {fs : List Rec} : RecOk q E f → FileOk (q || f.isQuot) (applyAll (recDecls f) E) fs → FileOk q E (f :: fs)

/-- A record that con-leche's rules accept is accepted. -/
theorem RecOk.of_fragment {q : Bool} {E : Env} {f : Rec} (h : ProvedCore.RecOk q E f) : RecOk q E f := by
  cases f with
  | decl d =>
    refine ⟨fun o x hx => ?_, h.2⟩
    have h1 := h.1 o
    rcases toDecls_accepted_shape d with h2 | ⟨y, h2, -⟩
    · rw [h2] at hx; cases hx
    · rw [h2] at hx h1
      obtain rfl := List.mem_singleton.1 hx
      cases h1 with
      | cons h1 _ => exact @BoundedFragment.Eta.DeclOk.of_fragment o _ _ h1
  | ax c => exact h
  | quot cs => exact h

/-- **A file that con-leche's rules accept is accepted with structure eta too.** -/
theorem FileOk.of_fragment {q : Bool} {E : Env} {fs : List Rec} (h : ProvedCore.FileOk q E fs) : FileOk q E fs := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (.of_fragment h) ih

/-! ## What a yes says -/

/-- `BoundedFragmentLink.IsType` with structure eta: **`E` is a type** in the environment `env`. -/
def IsType [LevelOracle] (env : Env) (E : Expr) : Prop := ∃ s u, Infer env [] E s ∧ Red env [] s (.sort u)

/-- **What a yes at the bound `N` would say of a file checked with structure eta**, with the given constants `names`, in the set theory `V`: `BoundedFragmentLink.GoodWith`, clause by clause (its comment says what each means); the table above says what is new. -/
structure GoodWith (names : List Name) (N : Nat) (V : Type w) [BoundedChain.IndLibB N V] (fs : List Rec) : Prop where
  named : names = givenNames fs
  axioms : ∀ before c after, fs = before ++ Rec.ax c :: after →
    BoundedFragment.Given (hasQuot before) (fileEnvA before) [.defn c.name ⟨c.lparams, c.type, .assumed⟩]
  quotients : ∀ before cs after, fs = before ++ Rec.quot cs :: after →
    cs = leansQuot ∧ BoundedFragment.Given (hasQuot before) (fileEnvA before) BoundedFragment.quotBlock
  own_names : ∀ before d after, fs = before ++ Rec.decl d :: after → hasQuot before = true →
    ∀ x ∈ toDecls d .accepted, BoundedFragment.auxFree x = true
  checked : ∀ (o : LevelOracle) before d after, fs = before ++ Rec.decl d :: after →
    ∀ x ∈ toDecls d .accepted, @DeclOk o (fileEnvA before) x
  proofs : ∀ (o : LevelOracle) (c : Checker.Translate.FConst) (v : Expr) before d after, fs = before ++ Rec.decl d :: after →
    d = Checker.Translate.FDecl.thm c v ∨ d = Checker.Translate.FDecl.defn c v →
    ∃ T, @Infer o (fileEnvA before) [] v T ∧ @DefEq o (fileEnvA before) [] T c.type
  model : ∃ M : Name → List Nat → V,
    @BoundedFragment.IsModel V (BoundedFragment.IndLib.ofIndLibB N V).toSetLib (CoveredA fs N) M
      (constantsOf (fileDeclsA fs)) ∧
    (hasQuot fs = true → @BoundedFragment.LiftComputes V (BoundedFragment.IndLib.ofIndLibB N V) (CoveredA fs N) M) ∧
    ∀ (o : LevelOracle) (φ : Name → Nat) (a b ta tb : Expr), Apart (fileDeclsA fs) a b →
      @Infer o (fileEnvA fs) [] a ta → @Infer o (fileEnvA fs) [] b tb →
      BoundedFragment.Below (CoveredA fs N) N φ a → BoundedFragment.Below (CoveredA fs N) N φ b →
      ∀ ρ, @BoundedFragment.interp V (BoundedFragment.IndLib.ofIndLibB N V).toSetLib M φ ρ a ≠
        @BoundedFragment.interp V (BoundedFragment.IndLib.ofIndLibB N V).toSetLib M φ ρ b
  covered : ∀ c ci, constantsOf (fileDeclsA fs) c ci → CoveredA fs N c (ci.lparams.map fun _ => 0)
  covered_given : ∀ f ∈ fs, ∀ c ∈ givenConsts f, ∀ vs : List Nat, vs.length = c.lparams.length → (∀ v ∈ vs, v < N) → CoveredA fs N c.name vs
  covered_lift : hasQuot fs = true → ∀ n v, CoveredA fs N "Quot.lift" [n, v] → CoveredA fs N "Quot.mk" [n]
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

/-- `BoundedFragmentLink.ModelOf` with structure eta: what `GoodWith` says of its model `M`. -/
def ModelOf (N : Nat) (V : Type w) [BoundedChain.IndLibB N V] (fs : List Rec) (M : Name → List Nat → V) : Prop :=
    @BoundedFragment.IsModel V (BoundedFragment.IndLib.ofIndLibB N V).toSetLib (CoveredA fs N) M
      (constantsOf (fileDeclsA fs)) ∧
    (hasQuot fs = true → @BoundedFragment.LiftComputes V (BoundedFragment.IndLib.ofIndLibB N V) (CoveredA fs N) M) ∧
    ∀ (o : LevelOracle) (φ : Name → Nat) (a b ta tb : Expr), Apart (fileDeclsA fs) a b →
      @Infer o (fileEnvA fs) [] a ta → @Infer o (fileEnvA fs) [] b tb →
      BoundedFragment.Below (CoveredA fs N) N φ a → BoundedFragment.Below (CoveredA fs N) N φ b →
      ∀ ρ, @BoundedFragment.interp V (BoundedFragment.IndLib.ofIndLibB N V).toSetLib M φ ρ a ≠
        @BoundedFragment.interp V (BoundedFragment.IndLib.ofIndLibB N V).toSetLib M φ ρ b

open BoundedFragment.SetLib in
/-- `BoundedFragmentLink.ProjectionsAreFields` with structure eta: in the model `M`, a term written as the reader writes a projection is the field, or a proof, if it has a type by the rules with structure eta, it and its context are within the bound, and its variables have values of their types. -/
def ProjectionsAreFields (N : Nat) (V : Type w) [BoundedChain.IndLibB N V] (fs : List Rec) (M : Name → List Nat → V) : Prop :=
  letI : BoundedFragment.IndLib V := BoundedFragment.IndLib.ofIndLibB N V
    ∀ (S : IndSpec) (c : CtorSpec), Decl.ind S ∈ fileDeclsA fs → S.ctors = [c] → S.indices = [] →
    ∀ (o : LevelOracle) (φ : Name → Nat) (us : List Level) (params binders : List Expr) (motive s : Expr) (k : Nat),
      params.length = S.nP → binders.length = c.fields.length + c.recFields.length → k < c.fields.length →
    ∀ (Γ : List Expr) (T : Expr), @Infer o (fileEnvA fs) Γ (projectionTerm S us params motive binders k s) T →
      BoundedFragment.CtxBelow (CoveredA fs N) N φ Γ → BoundedFragment.Below (CoveredA fs N) N φ (projectionTerm S us params motive binders k s) →
    ∀ ρ, BoundedFragment.Sat M φ Γ ρ →
      ∃ vs : List V, vs.length = c.fields.length ∧
        ((us.drop (us.length - S.lparams.length)).length = S.lparams.length ∧ CoveredA fs N c.name ((us.drop (us.length - S.lparams.length)).map (Level.eval φ)) ∧
          ∀ ρ₂, BoundedFragment.TeleFitV M φ ρ₂ ((S.ctorType c).instL S.lparams (us.drop (us.length - S.lparams.length))) (params.map (BoundedFragment.interp M φ ρ) ++ vs)) ∧
        BoundedFragment.interp M φ ρ s =
          BoundedFragment.appList (M c.name ((us.drop (us.length - S.lparams.length)).map (Level.eval φ))) (params.map (BoundedFragment.interp M φ ρ) ++ vs) ∧
        (vs[k]? = some (BoundedFragment.interp M φ ρ (projectionTerm S us params motive binders k s)) ∨
          BoundedFragment.interp M φ ρ T ∈ˢ BoundedFragment.SetLib.univ 0)

end BoundedFragmentLink.Eta
