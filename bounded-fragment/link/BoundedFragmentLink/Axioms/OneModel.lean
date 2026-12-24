/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: the proof of `fileOk_model` is a part of that of `goodWith_of_fileOk`, GoodWith.lean, which repeats the proof of con-leche's `model_exists`, whitepaper/Fragment/Main.lean at con-leche
4d39834, Apache-2.0, a copy in bounded-fragment/LICENSE-con-leche, modified.)
Part of the link package bounded-fragment/link/ 0.10.1. New: the model of an accepted file, by itself, with what is known of how it was built.
-/
import BoundedFragmentLink.Axioms.GoodWith

/-!
# The model of an accepted file

`GoodWith` says that the file's constants have a model of some kind, and no more of it. To say several things of ONE model one needs the model itself. `ModelOf` is what `GoodWith` says of its model (`goodWith_model`), and
`fileOk_model` gives the model, built as in the proof of `goodWith_of_fileOk`, as con-leche's `BlockModel`, which remembers what an inductive type's members are.
-/

namespace BoundedFragmentLink

open Fragment ProvedCore

universe w

/-- **What `GoodWith` says of its model `M`** (its clause `model`, word for word): at covered levels constants inhabit their types and, with quotient records, `Quot.lift` computes on suitable arguments. Closed, well-typed `Apart` terms within the bound differ. -/
def ModelOf (N : Nat) (V : Type w) [BoundedChain.IndLibB N V] (fs : List Rec) (M : Name → List Nat → V) : Prop :=
    @BoundedFragment.IsModel V (BoundedFragment.IndLib.ofIndLibB N V).toSetLib (CoveredA fs N) M
      (constantsOf (fileDeclsA fs)) ∧
    (hasQuot fs = true → @BoundedFragment.LiftComputes V (BoundedFragment.IndLib.ofIndLibB N V) (CoveredA fs N) M) ∧
    ∀ (o : LevelOracle) (φ : Name → Nat) (a b ta tb : Expr), Apart (fileDeclsA fs) a b →
      @Infer o (fileEnvA fs) [] a ta → @Infer o (fileEnvA fs) [] b tb →
      BoundedFragment.Below (CoveredA fs N) N φ a → BoundedFragment.Below (CoveredA fs N) N φ b →
      ∀ ρ, @BoundedFragment.interp V (BoundedFragment.IndLib.ofIndLibB N V).toSetLib M φ ρ a ≠
        @BoundedFragment.interp V (BoundedFragment.IndLib.ofIndLibB N V).toSetLib M φ ρ b

/-- `GoodWith`'s clause `model` is that there is a `ModelOf`. -/
theorem goodWith_model {names : List Name} {N : Nat} {V : Type w} [BoundedChain.IndLibB N V] {fs : List Rec} (h : GoodWith names N V fs) : ∃ M, ModelOf N V fs M := h.model

-- `letI` (inlined), as in `goodWith_of_fileOk`
set_option linter.style.haveILetI false in
/-- **An accepted file's model**, with what is known beside it: every constant is within the bound where it is covered, and in scope. -/
theorem fileOk_model (N : Nat) (V : Type w) [BoundedChain.IndLibB N V] (fs : List Rec) (A : List (Name × List Nat))
    (hok : FileOk false Env.empty fs) (hlev : BoundedFragment.levelCensus N A (fileDeclsA fs) = true) (hcov : coversZero A (fileDeclsA fs) = true) :
    letI : BoundedFragment.IndLib V := BoundedFragment.IndLib.ofIndLibB N V
    ∃ m : BoundedFragment.BlockModel V (CoveredA fs N) (fileEnvA fs), ModelOf N V fs m.M ∧ Env.Scoped (fileEnvA fs) ∧
      BoundedFragment.EnvBelow (CoveredA fs N) (BoundedFragment.SetLib.bound (V := V)) (fileEnvA fs) ∧ BoundedFragment.DeclsBelow (CoveredA fs N) N (fileDeclsA fs) ∧
      ∀ {d : Decl} {n : Name} {ci : ConstInfo}, d ∈ fileDeclsA fs → (n, ci) ∈ d.stores → (fileEnvA fs).find? n = some ci := by
  letI : BoundedFragment.IndLib V := BoundedFragment.IndLib.ofIndLibB N V
  have hck := fun o => fileOk_checks hok o
  have hc0 := hck classicalOracle
  have hP : ∃ P, BoundedFragment.DeclsBelow P N (fileDeclsA fs) := ⟨_, BoundedFragment.levelCensus_sound hlev⟩
  have hbelow : BoundedFragment.DeclsBelow (CoveredA fs N) N (fileDeclsA fs) := StaysBelow.declsBelow hP
  have hplain : ∀ S, Decl.ind S ∈ fileDeclsA fs → S.nest = none := fun S hS => mem_fileDeclsA_ind hS
  have hfind : ∀ {d : Decl} {n : Name} {ci : ConstInfo}, d ∈ fileDeclsA fs → (n, ci) ∈ d.stores → (fileEnvA fs).find? n = some ci :=
    fun hd hm => @BoundedFragment.ChecksGiven.find?_of_stores classicalOracle _ _ _ hc0 _ _ _ hd hm
  have hzero : ∀ c ci, constantsOf (fileDeclsA fs) c ci → CoveredA fs N c (ci.lparams.map fun _ => 0) := by
    rintro c ci ⟨d, hd, hm⟩
    exact ⟨_, BoundedFragment.levelCensus_sound hlev, coversZero_sound hcov d hd (c, ci) hm⟩
  have hb : BoundedFragment.NeedsSort (fileDeclsA fs) → 0 < BoundedFragment.SetLib.bound (V := V) := by
    have key : ∀ c T, Decl.defn c ⟨["u"], .pi (.sort (.param "u")) T, .assumed⟩ ∈ fileDeclsA fs → 0 < N := fun c T hd =>
      ((hbelow _ hd (fun _ => 0) [.zero] rfl (hzero c _ ⟨_, hd, BoundedFragment.mem_stores_defn.2 rfl⟩)).1).1
    rintro (h | h)
    · exact key _ _ h
    · exact key _ _ h
  obtain ⟨hsc, m, -, -, hholds⟩ := @BoundedFragment.ChecksGiven.blockModel V _ _ classicalOracle _ _ _ hc0 hb Env.Scoped.empty
    BoundedFragment.envBelow_empty hbelow hplain (@blocksCovered_of_checks _ _ classicalOracle _ hc0 hplain hP)
    (fun hm => @BoundedFragment.sound_covered classicalOracle _ _ hc0 hm)
    (BoundedFragment.BlockModel.empty (V := V) (CoveredA fs N) fun _ _ => BoundedFragment.SetLib.pt)
    (fun _ _ hf => by simp at hf) (BoundedFragment.Holds.empty _ _)
  have hE : BoundedFragment.EnvBelow (CoveredA fs N) (BoundedFragment.SetLib.bound (V := V)) (fileEnvA fs) :=
    BoundedFragment.envBelow_applyAll_empty hbelow
  have hds : ∀ S, Decl.ind S ∈ fileDeclsA fs → (fileEnvA fs).find? S.name = some S.indInfo ∧ S.nest = none :=
    fun S hS => ⟨hfind hS ((mem_stores_plain (hplain S hS)).2 (.inr (.inr rfl))), hplain S hS⟩
  refine ⟨m, ⟨fun c ci ⟨d, hd, hm⟩ => hholds c ci (hfind hd hm), fun hq => ?_, fun o φ a b ta tb hab hia hib hba hbb ρ => ?_⟩, hsc, hE, hbelow, hfind⟩
  · obtain ⟨f, hf, hq⟩ := List.any_eq_true.1 hq
    obtain ⟨before, after, hfs⟩ := List.append_of_mem hf
    cases f with
    | quot cs =>
      have hst : ∀ p ∈ quotStores, (fileEnvA fs).find? p.1 = some p.2 := fun p hp =>
        hfind (d := .defn p.1 p.2) (List.mem_flatMap.2 ⟨.quot cs, hf, List.mem_map.2 ⟨p, hp, rfl⟩⟩) (BoundedFragment.mem_stores_defn.2 rfl)
      exact BoundedFragment.lift_computes m.toEnvModel hst (hE _ _ (hst ("Quot.lift", liftCI) (by simp [quotStores])))
    | _ => cases hq
  · have h1 := @Apart.value_ne V _ o _ _ φ m _ hE hsc hds [] [] BoundedFragment.ctxBelow_nil BoundedFragment.ctxBelow_nil
      ρ ρ (BoundedFragment.Sat_nil m.M φ ρ) (BoundedFragment.Sat_nil m.M φ ρ) 0 0 a b hab ta tb
      (by rw [liftN_zero]; exact hia) (by rw [liftN_zero]; exact hib) hba hbb
    rw [liftN_zero, liftN_zero] at h1
    exact h1

end BoundedFragmentLink
