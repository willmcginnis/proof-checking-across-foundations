/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: one part of the proof of `goodWith_of_fileOk` repeats the proof of con-leche's `model_exists`, whitepaper/Fragment/Main.lean at con-leche 4d39834, Apache-2.0, a copy in bounded-fragment/LICENSE-con-leche, modified: for files checked with structure eta.)
Part of the link package bounded-fragment/link/. Made from BoundedFragmentLink/Axioms/{GoodWith,OneModel,ProjectionsInFile}.lean by a script.
-/
import BoundedFragmentLink.Eta.MeaningProof.Grows
import BoundedFragmentLink.Eta.MeaningProof.Stored

/-!
# The file as a whole, checked with structure eta

The proofs of `goodWith_of_fileOk`, `fileOk_model`, `projectionsAreFields` and `fileProjections`, for `Eta.FileOk`.
-/

namespace BoundedFragmentLink.Eta

-- each statement is for every level oracle on purpose, as in EveryFile.lean
set_option linter.concreteInstances false

open Fragment hiding Infer Red DefEq DefEqLams DefEqIn DefOk ThmOk
open BoundedFragment.Eta (Infer Red DefEq DefEqLams DefEqIn DeclOk ChecksGiven)
open ProvedCore

universe w

/-- Declarations of which each passes the check on top of the same environment, in front of a list: at most one, as a record has. -/
theorem of_decls [LevelOracle] {q : Bool} {E : Env} {d : Checker.Translate.FDecl} {ds : List Decl} (h : ∀ x ∈ toDecls d .accepted, DeclOk E x)
    (ha : q = true → ∀ x ∈ toDecls d .accepted, BoundedFragment.auxFree x = true) (h' : ChecksGiven q (applyAll (toDecls d .accepted) E) ds) : ChecksGiven q E (toDecls d .accepted ++ ds) := by
  rcases toDecls_accepted_shape d with h2 | ⟨x, h2, -⟩ <;> rw [h2] at h ha h' ⊢
  · exact h'
  · exact .ok (h x List.mem_cons_self) (fun hq => ha hq x List.mem_cons_self) h'

/-- An accepted file, cut in two. -/
theorem fileOk_append : ∀ {before after : List Rec} {q : Bool} {E : Env}, FileOk q E (before ++ after) →
    FileOk q E before ∧ FileOk (q || hasQuot before) (applyAll (fileDeclsA before) E) after
  | [], _, q, _, h => ⟨.nil, by rw [show hasQuot [] = false from rfl, Bool.or_false]; exact h⟩
  | f :: before, after, q, E, .cons h1 h => by
    obtain ⟨h2, h3⟩ := fileOk_append (before := before) h
    refine ⟨.cons h1 h2, ?_⟩
    rw [fileDeclsA_cons, applyAll_append, show hasQuot (f :: before) = (f.isQuot || hasQuot before) from rfl, ← Bool.or_assoc]
    exact h3

/-- Every record of an accepted file is accepted in the environment of the ones before it. -/
theorem fileOk_split {before : List Rec} {f : Rec} {after : List Rec} (h : FileOk false Env.empty (before ++ f :: after)) :
    RecOk (hasQuot before) (fileEnvA before) f := by
  cases (fileOk_append h).2 with
  | cons h1 _ => simpa using h1

/-- An accepted file's declarations pass the check with structure eta, but for its given constants, and those are Lean's own. -/
theorem fileOk_checks {q : Bool} {fs : List Rec} {E : Env} (h : FileOk q E fs) (o : LevelOracle) :
    @BoundedFragment.Eta.ChecksGiven o q E (fileDeclsA fs) := by
  induction h with
  | nil => exact .nil
  | @cons q E f fs h _ ih =>
    rw [fileDeclsA_cons]
    cases f with
    | decl d => exact of_decls (h.1 o) h.2.2.2 (by rw [show Rec.isQuot (.decl d) = false from rfl, Bool.or_false] at ih; exact ih)
    | ax c => exact .given h (by rw [show recDecls (.ax c) = [_] from rfl, isQuotBlock_one]; exact ih)
    | quot cs => exact .given h.2 (by rw [show recDecls (.quot cs) = BoundedFragment.quotBlock from rfl, isQuotBlock_block]; exact ih)

/-- What an earlier environment stores is stored in the end. -/
theorem fileOk_grows {before after : List Rec} (h : FileOk false Env.empty (before ++ after)) :
    Grows (fileEnvA before) (fileEnvA (before ++ after)) := by
  intro c ci hf
  have h2 := @BoundedFragment.Eta.ChecksGiven.find?_context classicalOracle _ _ _ (fileOk_checks (fileOk_append h).2 classicalOracle) c ci hf
  rwa [← BoundedFragmentLink.applyAll_append, ← fileDeclsA_append] at h2

-- stated for every level oracle on purpose, as in EveryFile.lean
set_option linter.concreteInstances false in
/-- A theorem or a definition that passed the check with structure eta in `E`: typed as `GoodWith.proofs` says, and its statement is a type there. -/
theorem checked_one [LevelOracle] {E : Env} {d : Checker.Translate.FDecl} (hc : ∀ x ∈ toDecls d .accepted, DeclOk E x)
    {c : Checker.Translate.FConst} {v : Expr} (h : d = Checker.Translate.FDecl.thm c v ∨ d = Checker.Translate.FDecl.defn c v) :
    IsType E c.type ∧ ∃ T, Infer E [] v T ∧ DefEq E [] T c.type := by
  rcases h with rfl | rfl
  · obtain ⟨-, ⟨-, ⟨s, u, hs, hu⟩, ⟨v', T, hk, hinf, hdef, -⟩, -⟩, -⟩ := hc _ List.mem_cons_self
    obtain rfl := ConstKind.defn.inj hk
    exact ⟨⟨s, u, hs, hu⟩, T, hinf, hdef⟩
  · obtain ⟨-, ⟨s, u, hs, hu⟩, ⟨v', T, hk, hinf, hdef, -⟩, -⟩ := hc _ List.mem_cons_self
    obtain rfl := ConstKind.defn.inj hk
    exact ⟨⟨s, u, hs, hu⟩, T, hinf, hdef⟩

-- `letI` (inlined), as in `good_of_checks`
set_option linter.style.haveILetI false in
/-- **`GoodWith` from the judgments and level checks**: nothing here is about a program. -/
theorem goodWith_of_fileOk (N : Nat) (V : Type w) [BoundedChain.IndLibB N V] (fs : List Rec) (A : List (Name × List Nat))
    (hok : FileOk false Env.empty fs) (hlev : BoundedFragment.levelCensus N A (fileDeclsA fs) = true)
    (hcov : coversZero A (fileDeclsA fs) = true) : GoodWith (givenNames fs) N V fs := by
  letI : BoundedFragment.IndLib V := BoundedFragment.IndLib.ofIndLibB N V
  have hck := fun o => fileOk_checks hok o
  have hc0 := hck classicalOracle
  have hP : ∃ P, BoundedFragment.DeclsBelow P N (fileDeclsA fs) := ⟨_, BoundedFragment.levelCensus_sound hlev⟩
  have hbelow : BoundedFragment.DeclsBelow (CoveredA fs N) N (fileDeclsA fs) := StaysBelow.declsBelow hP
  have hplain : ∀ S, Decl.ind S ∈ fileDeclsA fs → S.nest = none := fun S hS => mem_fileDeclsA_ind hS
  have hfind : ∀ {d : Decl} {n : Name} {ci : ConstInfo}, d ∈ fileDeclsA fs → (n, ci) ∈ d.stores → (fileEnvA fs).find? n = some ci :=
    fun hd hm => @BoundedFragment.Eta.ChecksGiven.find?_of_stores classicalOracle _ _ _ hc0 _ _ _ hd hm
  have hzero : ∀ c ci, constantsOf (fileDeclsA fs) c ci → CoveredA fs N c (ci.lparams.map fun _ => 0) := by
    rintro c ci ⟨d, hd, hm⟩
    exact ⟨_, BoundedFragment.levelCensus_sound hlev, coversZero_sound hcov d hd (c, ci) hm⟩
  -- where the quotient constants or choice are stored, `Sort 0` is below the bound
  have hb : BoundedFragment.NeedsSort (fileDeclsA fs) → 0 < BoundedFragment.SetLib.bound (V := V) := by
    have key : ∀ c T, Decl.defn c ⟨["u"], .pi (.sort (.param "u")) T, .assumed⟩ ∈ fileDeclsA fs → 0 < N := fun c T hd =>
      ((hbelow _ hd (fun _ => 0) [.zero] rfl (hzero c _ ⟨_, hd, BoundedFragment.mem_stores_defn.2 rfl⟩)).1).1
    rintro (h | h)
    · exact key _ _ h
    · exact key _ _ h
  have hC := @blocksCovered_of_checks _ _ classicalOracle _ hc0 hplain hP
  -- the model, built along the check
  obtain ⟨hsc, m, -, -, hholds⟩ := @BoundedFragment.Eta.ChecksGiven.blockModel V _ _ classicalOracle _ _ _ hc0 hb Env.Scoped.empty
    BoundedFragment.envBelow_empty hbelow hplain hC
    (fun hm => @BoundedFragment.Eta.sound_covered classicalOracle _ _ hc0 hm)
    (BoundedFragment.BlockModel.empty (V := V) (CoveredA fs N) fun _ _ => BoundedFragment.SetLib.pt)
    (fun _ _ hf => by simp at hf) (BoundedFragment.Holds.empty _ _)
  have hE : BoundedFragment.EnvBelow (CoveredA fs N) (BoundedFragment.SetLib.bound (V := V)) (fileEnvA fs) :=
    BoundedFragment.envBelow_applyAll_empty hbelow
  have hds : ∀ S, Decl.ind S ∈ fileDeclsA fs → (fileEnvA fs).find? S.name = some S.indInfo ∧ S.nest = none :=
    fun S hS => ⟨hfind hS ((mem_stores_plain (hplain S hS)).2 (.inr (.inr rfl))), hplain S hS⟩
  have hdecl : ∀ before d after, fs = before ++ Rec.decl d :: after → RecOk (hasQuot before) (fileEnvA before) (.decl d) := by
    rintro before d after rfl
    exact fileOk_split hok
  have hquot : hasQuot fs = true → ∃ before cs after, fs = before ++ Rec.quot cs :: after := by
    intro h
    obtain ⟨f, hf, hq⟩ := List.any_eq_true.1 h
    obtain ⟨before, after, h1⟩ := List.append_of_mem hf
    cases f with
    | quot cs => exact ⟨before, cs, after, h1⟩
    | _ => cases hq
  -- what the quotient constants stand over, and they themselves, are in the list
  have hblock : hasQuot fs = true → (∃ u e, Decl.ind (BoundedFragment.eqSpec u e) ∈ fileDeclsA fs) ∧ ∀ d ∈ BoundedFragment.quotBlock, d ∈ fileDeclsA fs := by
    intro hq
    obtain ⟨before, cs, after, hfs⟩ := hquot hq
    have h1 := hok
    rw [hfs] at h1
    obtain ⟨u, e, -, h2⟩ := leansEq_of_given (fileOk_split h1).2
    refine ⟨⟨u, e, @mem_of_storedBlock classicalOracle _ hc0 _ (fun _ _ h => ?_) _ h2⟩, fun d hd => List.mem_flatMap.2 ⟨.quot cs, by rw [hfs]; simp, hd⟩⟩
    have h3 := fileOk_grows h1 _ _ h
    rwa [← hfs] at h3
  have hgiven : ∀ f ∈ fs, ∀ c ∈ givenConsts f, ∀ vs : List Nat, vs.length = c.lparams.length → (∀ v ∈ vs, v < N) → CoveredA fs N c.name vs := by
    intro f hf c hc vs hl hvs
    obtain ⟨before, after, hfs⟩ := List.append_of_mem hf
    have h1 := hok
    rw [hfs] at h1
    have h2 := fileOk_split h1
    cases f with
    | decl d => cases hc
    | quot cs =>
      obtain ⟨p, hp, hn, hp'⟩ : ∃ p ∈ quotStores, c.name = p.1 ∧ c.lparams = p.2.lparams := by
        have h3 : c ∈ leansQuot := h2.1 ▸ hc
        simp only [leansQuot, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h3
        rcases h3 with rfl | rfl | rfl | rfl
        · exact ⟨("Quot", quotCI), by simp [quotStores], rfl, rfl⟩
        · exact ⟨("Quot.mk", mkCI), by simp [quotStores], rfl, rfl⟩
        · exact ⟨("Quot.lift", liftCI), by simp [quotStores], rfl, rfl⟩
        · exact ⟨("Quot.ind", indCI), by simp [quotStores], rfl, rfl⟩
      obtain ⟨h3, h4⟩ := hblock (List.any_eq_true.2 ⟨_, hf, rfl⟩)
      rw [hn]
      exact @staysBelow_quot _ classicalOracle _ hc0 h3 h4 _ hp _ (by rw [hl, hp']) hvs
    | ax c' =>
      obtain rfl := List.mem_singleton.1 hc
      have hd : Decl.defn c.name (axInfo c) ∈ fileDeclsA fs := List.mem_flatMap.2 ⟨_, hf, List.mem_singleton_self _⟩
      have h3 : BoundedFragment.Given (hasQuot before) (fileEnvA before) [.defn c.name (axInfo c)] := h2
      have hz := hzero c.name (axInfo c) ⟨_, hd, BoundedFragment.mem_stores_defn.2 rfl⟩
      have hp : c.lparams = (axInfo c).lparams := rfl
      rw [hp] at hl
      generalize c.name = m at hd h3 hz ⊢
      generalize axInfo c = ci at hd h3 hz hl
      rcases h3.one with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain rfl := List.eq_nil_of_length_eq_zero (hl.trans rfl)
        exact hz
      · obtain ⟨n, rfl⟩ := List.length_eq_one_iff.1 (hl.trans rfl)
        obtain ⟨h4, h5⟩ := hblock (by rw [hfs, hasQuot_append, quot_of_given_sound h3]; rfl)
        exact @staysBelow_sound _ classicalOracle _ hc0 h4 h5 hd _ (hvs n (List.mem_singleton_self _))
      · obtain ⟨n, rfl⟩ := List.length_eq_one_iff.1 (hl.trans rfl)
        obtain ⟨u, e, h4⟩ := leansNonempty_of_given h3
        have h5 := @mem_of_storedBlock classicalOracle _ hc0 _ (fun _ _ h => by have h6 := fileOk_grows h1 _ _ h; rwa [← hfs] at h6) _ h4
        exact @staysBelow_choice _ classicalOracle _ hc0 ⟨u, e, h5⟩ hd _ (hvs n (List.mem_singleton_self _))
  refine ⟨rfl, ?_, ?_, fun before d after h => (hdecl before d after h).2.2.2, fun o before d after h => (hdecl before d after h).1 o,
    fun o c v before d after h hd => (@checked_one o _ _ ((hdecl before d after h).1 o) c v hd).2, ?_, hzero, hgiven, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro before c after rfl
    exact fileOk_split hok
  · rintro before cs after rfl
    exact fileOk_split hok
  · refine ⟨m.M, fun c ci ⟨d, hd, hm⟩ => hholds c ci (hfind hd hm), fun hq => ?_, ?_⟩
    · obtain ⟨before, cs, after, hfs⟩ := hquot hq
      have hst : ∀ p ∈ quotStores, (fileEnvA fs).find? p.1 = some p.2 := fun p hp =>
        hfind (d := .defn p.1 p.2) (List.mem_flatMap.2 ⟨.quot cs, by rw [hfs]; simp, List.mem_map.2 ⟨p, hp, rfl⟩⟩) (BoundedFragment.mem_stores_defn.2 rfl)
      exact BoundedFragment.lift_computes m.toEnvModel hst (hE _ _ (hst ("Quot.lift", liftCI) (by simp [quotStores])))
    intro o φ a b ta tb hab hia hib hba hbb ρ
    have h1 := @Apart.value_ne V _ o _ _ φ m _ ⟨hE, hsc, hC⟩ hsc hds [] [] BoundedFragment.ctxBelow_nil BoundedFragment.ctxBelow_nil
      ρ ρ (BoundedFragment.Sat_nil m.M φ ρ) (BoundedFragment.Sat_nil m.M φ ρ) 0 0 a b hab ta tb
      (by rw [liftN_zero]; exact hia) (by rw [liftN_zero]; exact hib) hba hbb
    rw [liftN_zero, liftN_zero] at h1
    exact h1
  · -- the pair of `Quot.mk` can be added wherever `Quot.lift` is covered
    intro hq n v hn
    obtain ⟨before, cs, after, hfs⟩ := hquot hq
    have h1 := hok
    rw [hfs] at h1
    obtain ⟨h2, h3⟩ := fileOk_append h1
    cases h3 with
    | cons h3 h4 =>
      obtain ⟨-, h3⟩ := h3
      have hn' : ∀ p ∈ quotStores, (fileEnvA before).find? p.1 = none := h3.quot_fresh
      have hD : fileDeclsA fs = fileDeclsA before ++ (BoundedFragment.quotBlock ++ fileDeclsA after) := by
        rw [hfs, fileDeclsA_append, fileDeclsA_cons]; rfl
      have h6 := fileOk_checks h4 classicalOracle
      rw [show Rec.isQuot (.quot cs) = true from rfl, Bool.or_true] at h6
      have h5 := @BoundedFragment.Eta.lift_covered classicalOracle N _ _ _ (fileOk_checks h2 classicalOracle) hn' h6 n v (by rw [← hD]; exact hn)
      rw [← hD] at h5
      exact h5
  · exact fun S hS vs hvs e he => @staysBelow_rec_given _ _ classicalOracle _ hc0 S hS (hplain S hS) vs hvs e he
  · -- a stored statement has a member, its own constant; a false one has none
    intro c v hm hF
    obtain ⟨d, hdv, hmem⟩ : ∃ d, (d = Checker.Translate.FDecl.thm c v ∨ d = Checker.Translate.FDecl.defn c v) ∧ Rec.decl d ∈ fs := by
      rcases hm with hm | hm
      · exact ⟨_, .inl rfl, hm⟩
      · exact ⟨_, .inr rfl, hm⟩
    obtain ⟨before, after, hfs⟩ := List.append_of_mem hmem
    obtain ⟨⟨s, u, hs, -⟩, -⟩ := @checked_one classicalOracle _ _ ((hdecl _ _ _ hfs).1 classicalOracle) c v hdv
    have hg : Grows (fileEnvA before) (fileEnvA fs) := by
      have h1 := hok
      rw [hfs] at h1 ⊢
      exact fileOk_grows h1
    obtain ⟨k, hst⟩ : ∃ k, constantsOf (fileDeclsA fs) c.name ⟨c.lparams, c.type, k⟩ := by
      rcases hdv with rfl | rfl
      · exact ⟨_, .thm c.name ⟨c.lparams, c.type, .assumed⟩ v, List.mem_flatMap.2 ⟨_, hmem, by simp [recDecls, toDecls]⟩, by
          simp [Decl.stores, Decl.apply, Env.add, Env.empty]; rfl⟩
      · exact ⟨_, .defn c.name ⟨c.lparams, c.type, .defn v⟩, List.mem_flatMap.2 ⟨_, hmem, by simp [recDecls, toDecls]⟩, by
          simp [Decl.stores, Decl.apply, Env.add, Env.empty]; rfl⟩
    have hz := hzero _ _ hst
    obtain ⟨d', hd', hm'⟩ := hst
    have hf := hfind hd' hm'
    let φ : Name → Nat := fun _ => 0
    have hadm : CoveredA fs N c.name ((c.lparams.map Level.param).map (Level.eval φ)) := by
      rw [List.map_map]; exact hz
    have hb := (hE _ _ hf φ (c.lparams.map .param) (by simp) hadm).1
    rw [BoundedFragment.below_instL, Level.substVal_self] at hb
    have ht := (m.type_ok _ _ hf φ BoundedFragment.base (c.lparams.map .param) (by simp) hadm).2.2
    rw [BoundedFragment.interp_instL, Level.substVal_self] at ht
    exact @FalseStatement.no_value V _ classicalOracle _ _ φ m _ ⟨hE, hsc, hC⟩ hsc hds c.type s hF
      (@Grows.infer classicalOracle _ _ hg _ _ _ hs) hb _ _ ht
  · intro o φ t T E hF hty hbE hbt ht hd
    exact @no_proof_of_falseStatement V _ o _ _ φ m _ ⟨hE, hsc, hC⟩ hsc hds t T E hF hty hbE hbt ht hd
  · intro d hd
    cases d with
    | defn c v => exact ⟨_, rfl⟩
    | thm c v => exact ⟨_, rfl⟩
    | induct types ctors recs =>
      obtain ⟨before, after, hfs⟩ := List.append_of_mem hd
      obtain ⟨-, ⟨S, hS, -⟩, -⟩ := hdecl _ _ _ hfs
      exact ⟨_, toDecls_ind hS⟩
  · intro types ctors recs hd
    obtain ⟨before, after, hfs⟩ := List.append_of_mem hd
    obtain ⟨-, ⟨S, hS, hBM⟩, -⟩ := hdecl _ _ _ hfs
    exact ⟨S, hS, List.mem_flatMap.2 ⟨_, hd, by rw [recDecls, toDecls_ind hS]; simp⟩, hBM⟩
  · intro types ctors recs hd
    obtain ⟨before, after, hfs⟩ := List.append_of_mem hd
    obtain ⟨-, -, ⟨⟨S, hS, hann⟩, -⟩, -⟩ := hdecl _ _ _ hfs
    exact ⟨S, before, after, hS, hfs, hann⟩

-- `letI` (inlined), as in `goodWith_of_fileOk`
set_option linter.style.haveILetI false in
/-- **An accepted file's model**, with what is known beside it: every constant is within the bound where it is covered, and in scope. -/
theorem fileOk_model (N : Nat) (V : Type w) [BoundedChain.IndLibB N V] (fs : List Rec) (A : List (Name × List Nat))
    (hok : FileOk false Env.empty fs) (hlev : BoundedFragment.levelCensus N A (fileDeclsA fs) = true) (hcov : coversZero A (fileDeclsA fs) = true) :
    letI : BoundedFragment.IndLib V := BoundedFragment.IndLib.ofIndLibB N V
    ∃ m : BoundedFragment.BlockModel V (CoveredA fs N) (fileEnvA fs), ModelOf N V fs m.M ∧ Env.Scoped (fileEnvA fs) ∧
      BoundedFragment.EnvBelow (CoveredA fs N) (BoundedFragment.SetLib.bound (V := V)) (fileEnvA fs) ∧ BoundedFragment.BlocksCovered (CoveredA fs N) (BoundedFragment.SetLib.bound (V := V)) (fileEnvA fs) ∧ BoundedFragment.DeclsBelow (CoveredA fs N) N (fileDeclsA fs) ∧
      ∀ {d : Decl} {n : Name} {ci : ConstInfo}, d ∈ fileDeclsA fs → (n, ci) ∈ d.stores → (fileEnvA fs).find? n = some ci := by
  letI : BoundedFragment.IndLib V := BoundedFragment.IndLib.ofIndLibB N V
  have hck := fun o => fileOk_checks hok o
  have hc0 := hck classicalOracle
  have hP : ∃ P, BoundedFragment.DeclsBelow P N (fileDeclsA fs) := ⟨_, BoundedFragment.levelCensus_sound hlev⟩
  have hbelow : BoundedFragment.DeclsBelow (CoveredA fs N) N (fileDeclsA fs) := StaysBelow.declsBelow hP
  have hplain : ∀ S, Decl.ind S ∈ fileDeclsA fs → S.nest = none := fun S hS => mem_fileDeclsA_ind hS
  have hfind : ∀ {d : Decl} {n : Name} {ci : ConstInfo}, d ∈ fileDeclsA fs → (n, ci) ∈ d.stores → (fileEnvA fs).find? n = some ci :=
    fun hd hm => @BoundedFragment.Eta.ChecksGiven.find?_of_stores classicalOracle _ _ _ hc0 _ _ _ hd hm
  have hzero : ∀ c ci, constantsOf (fileDeclsA fs) c ci → CoveredA fs N c (ci.lparams.map fun _ => 0) := by
    rintro c ci ⟨d, hd, hm⟩
    exact ⟨_, BoundedFragment.levelCensus_sound hlev, coversZero_sound hcov d hd (c, ci) hm⟩
  have hb : BoundedFragment.NeedsSort (fileDeclsA fs) → 0 < BoundedFragment.SetLib.bound (V := V) := by
    have key : ∀ c T, Decl.defn c ⟨["u"], .pi (.sort (.param "u")) T, .assumed⟩ ∈ fileDeclsA fs → 0 < N := fun c T hd =>
      ((hbelow _ hd (fun _ => 0) [.zero] rfl (hzero c _ ⟨_, hd, BoundedFragment.mem_stores_defn.2 rfl⟩)).1).1
    rintro (h | h)
    · exact key _ _ h
    · exact key _ _ h
  have hC := @blocksCovered_of_checks _ _ classicalOracle _ hc0 hplain hP
  obtain ⟨hsc, m, -, -, hholds⟩ := @BoundedFragment.Eta.ChecksGiven.blockModel V _ _ classicalOracle _ _ _ hc0 hb Env.Scoped.empty
    BoundedFragment.envBelow_empty hbelow hplain hC
    (fun hm => @BoundedFragment.Eta.sound_covered classicalOracle _ _ hc0 hm)
    (BoundedFragment.BlockModel.empty (V := V) (CoveredA fs N) fun _ _ => BoundedFragment.SetLib.pt)
    (fun _ _ hf => by simp at hf) (BoundedFragment.Holds.empty _ _)
  have hE : BoundedFragment.EnvBelow (CoveredA fs N) (BoundedFragment.SetLib.bound (V := V)) (fileEnvA fs) :=
    BoundedFragment.envBelow_applyAll_empty hbelow
  have hds : ∀ S, Decl.ind S ∈ fileDeclsA fs → (fileEnvA fs).find? S.name = some S.indInfo ∧ S.nest = none :=
    fun S hS => ⟨hfind hS ((mem_stores_plain (hplain S hS)).2 (.inr (.inr rfl))), hplain S hS⟩
  refine ⟨m, ⟨fun c ci ⟨d, hd, hm⟩ => hholds c ci (hfind hd hm), fun hq => ?_, fun o φ a b ta tb hab hia hib hba hbb ρ => ?_⟩, hsc, hE, hC, hbelow, hfind⟩
  · obtain ⟨f, hf, hq⟩ := List.any_eq_true.1 hq
    obtain ⟨before, after, hfs⟩ := List.append_of_mem hf
    cases f with
    | quot cs =>
      have hst : ∀ p ∈ quotStores, (fileEnvA fs).find? p.1 = some p.2 := fun p hp =>
        hfind (d := .defn p.1 p.2) (List.mem_flatMap.2 ⟨.quot cs, hf, List.mem_map.2 ⟨p, hp, rfl⟩⟩) (BoundedFragment.mem_stores_defn.2 rfl)
      exact BoundedFragment.lift_computes m.toEnvModel hst (hE _ _ (hst ("Quot.lift", liftCI) (by simp [quotStores])))
    | _ => cases hq
  · have h1 := @Apart.value_ne V _ o _ _ φ m _ ⟨hE, hsc, hC⟩ hsc hds [] [] BoundedFragment.ctxBelow_nil BoundedFragment.ctxBelow_nil
      ρ ρ (BoundedFragment.Sat_nil m.M φ ρ) (BoundedFragment.Sat_nil m.M φ ρ) 0 0 a b hab ta tb
      (by rw [liftN_zero]; exact hia) (by rw [liftN_zero]; exact hib) hba hbb
    rw [liftN_zero, liftN_zero] at h1
    exact h1

/-- **A term of the file's declarations is well typed, and within the bound at every level value its constant is covered at.** -/
theorem termOf_typed {N : Nat} {fs : List Rec} (hok : FileOk false Env.empty fs) (hbelow : BoundedFragment.DeclsBelow (CoveredA fs N) N (fileDeclsA fs))
    (hfind : ∀ {d : Decl} {n : Name} {ci : ConstInfo}, d ∈ fileDeclsA fs → (n, ci) ∈ d.stores → (fileEnvA fs).find? n = some ci)
    {d : Name} {ps : List Name} {t : Expr} (h : TermOf fs d ps t) :
    (∃ T, @Infer classicalOracle (fileEnvA fs) [] t T) ∧ ∀ φ : Name → Nat, CoveredA fs N d (ps.map φ) → BoundedFragment.Below (CoveredA fs N) N φ t := by
  -- a theorem or a definition
  have one : ∀ {D : Checker.Translate.FDecl} {C : Checker.Translate.FConst} {v : Expr}, Rec.decl D ∈ fs → (D = .thm C v ∨ D = .defn C v) →
      (∃ T, @Infer classicalOracle (fileEnvA fs) [] C.type T) ∧ ∃ T, @Infer classicalOracle (fileEnvA fs) [] v T := by
    intro D C v hm hD
    obtain ⟨before, after, hfs⟩ := List.append_of_mem hm
    have h1 := hok
    rw [hfs] at h1
    obtain ⟨⟨s, u, hs, -⟩, T, hT, -⟩ := @checked_one classicalOracle _ _ ((fileOk_split h1).1 classicalOracle) C v hD
    have hg : Grows (fileEnvA before) (fileEnvA fs) := by rw [hfs]; exact fileOk_grows h1
    exact ⟨⟨s, @Grows.infer classicalOracle _ _ hg _ _ _ hs⟩, T, @Grows.infer classicalOracle _ _ hg _ _ _ hT⟩
  -- an inductive type
  have blk : ∀ {X : Checker.Translate.FIndType} {Cs : List Checker.Translate.FCtor} {Rs : List Checker.Translate.FRec}, Rec.decl (.induct [X] Cs Rs) ∈ fs →
      ∃ S, Decl.ind S ∈ fileDeclsA fs ∧ BlockMatches [X] Cs Rs S ∧ (S.ctors.map (·.name)).Nodup ∧ (∃ T, @Infer classicalOracle (fileEnvA fs) [] S.indType T) ∧
        ∀ c ∈ S.ctors, ∃ T, @Infer classicalOracle (fileEnvA fs) [] (S.ctorType c) T := by
    intro X Cs Rs hm
    obtain ⟨before, after, hfs⟩ := List.append_of_mem hm
    have h1 := hok
    rw [hfs] at h1
    obtain ⟨hc, ⟨S, hS, hBM⟩, -⟩ := fileOk_split h1
    have hSd : Decl.ind S ∈ fileDeclsA fs := List.mem_flatMap.2 ⟨_, hm, by rw [recDecls, toDecls_ind hS]; simp⟩
    have hpl : S.nest = none := specOfE_nest hS
    have hg : Grows (fileEnvA before) (fileEnvA fs) := by rw [hfs]; exact fileOk_grows h1
    have h2 := hc classicalOracle
    replace h2 := h2 (.ind S) (by rw [toDecls_ind hS]; exact List.mem_cons_self)
    have h3 : @IndSpec.Ok classicalOracle S (fileEnvA before) := by
      have h3 : @IndOk classicalOracle (fileEnvA before) S := h2
      unfold IndOk at h3
      rwa [hpl] at h3
    obtain ⟨hnd, -, -, ⟨T, hT⟩, hcs, -, -⟩ := h3
    have hgi : Grows (S.envInd (fileEnvA before)) (fileEnvA fs) := by
      intro c ci hf
      rw [IndSpec.envInd, Env.find?_add] at hf
      split at hf
      · rename_i hcn
        cases hf
        rw [hcn]
        exact hfind hSd ((mem_stores_plain hpl).2 (.inr (.inr rfl)))
      · exact hg _ _ hf
    refine ⟨S, hSd, hBM, ((List.nodup_cons.1 hnd).2 |> List.nodup_cons.1).2, ⟨T, @Grows.infer classicalOracle _ _ hg _ _ _ (@BoundedFragment.Eta.infer_of_fragment classicalOracle _ _ _ _ hT)⟩, fun c hc => ?_⟩
    obtain ⟨⟨T, -, hT, -⟩, -⟩ := hcs c hc
    exact ⟨T, @Grows.infer classicalOracle _ _ hgi _ _ _ (@BoundedFragment.Eta.infer_of_fragment classicalOracle _ _ _ _ hT)⟩
  have hmem : ∀ {D : Checker.Translate.FDecl} {x : Decl}, Rec.decl D ∈ fs → x ∈ toDecls D .accepted → x ∈ fileDeclsA fs := fun hm hx => List.mem_flatMap.2 ⟨_, hm, hx⟩
  have thmB : ∀ {C : Checker.Translate.FConst} {v : Expr}, Rec.decl (.thm C v) ∈ fs → BoundedFragment.DeclBelow (CoveredA fs N) N (.thm C.name ⟨C.lparams, C.type, .assumed⟩ v) :=
    fun hm => hbelow _ (hmem hm List.mem_cons_self)
  have defnB : ∀ {C : Checker.Translate.FConst} {v : Expr}, Rec.decl (.defn C v) ∈ fs → BoundedFragment.DeclBelow (CoveredA fs N) N (.defn C.name ⟨C.lparams, C.type, .defn v⟩) :=
    fun hm => hbelow _ (hmem hm List.mem_cons_self)
  cases h with
  | @thmType C V hm =>
    have hD := thmB hm
    exact ⟨(one hm (.inl rfl)).1, fun φ ha => (below_of_ci hD.1 ha).1⟩
  | @thmProof C _ hm =>
    have hD := thmB hm
    refine ⟨(one hm (.inl rfl)).2, fun φ ha => ?_⟩
    have h2 := hD.2 φ (C.lparams.map .param) (by simp) (by rw [List.map_map]; exact ha)
    rwa [BoundedFragment.below_instL, Level.substVal_self] at h2
  | @defnType C V hm =>
    have hD := defnB hm
    exact ⟨(one hm (.inr rfl)).1, fun φ ha => (below_of_ci hD ha).1⟩
  | @defnValue C _ hm =>
    have hD := defnB hm
    exact ⟨(one hm (.inr rfl)).2, fun φ ha => (below_of_ci hD ha).2 _ rfl⟩
  | @indType X Cs Rs hm =>
    obtain ⟨S, hSd, ⟨t', r', e1, -, hpl, hn, hl, ht, -⟩, -, hT, -⟩ := blk hm
    obtain rfl : X = t' := by simpa using e1
    rw [ht, hn, hl]
    exact ⟨hT, fun φ ha => (below_of_ci ((hbelow _ hSd).1 (S.name, S.indInfo) ((mem_stores_plain hpl).2 (.inr (.inr rfl)))) ha).1⟩
  | @ctorType X Cs Rs C hm hC =>
    obtain ⟨S, hSd, ⟨t', r', -, -, hpl, -, -, -, -, hlen, hcs, -⟩, hnd, -, hT⟩ := blk hm
    obtain ⟨c, hc, hf⟩ := ctor_of_block hlen hnd (fun c hc => let ⟨cr, h, _⟩ := hcs c hc; ⟨cr, h⟩) hC
    obtain ⟨cr, hf', hl, ht⟩ := hcs c hc
    obtain rfl : cr = C := by rw [hf] at hf'; exact (Option.some.inj hf').symm
    have hn : cr.c.name = c.name := by simpa using List.find?_some hf
    rw [ht, hn, hl]
    exact ⟨hT c hc, fun φ ha => (below_of_ci ((hbelow _ hSd).1 (c.name, S.ctorInfo c) ((mem_stores_plain hpl).2 (.inr (.inl ⟨c, hc, rfl⟩)))) ha).1⟩

/-! ## The two statements, of one model -/

-- `letI` (inlined), as in `goodWith_of_fileOk`
set_option linter.style.haveILetI false in
theorem projectionsAreFields (N : Nat) (V : Type w) [BoundedChain.IndLibB N V] (fs : List Rec) :
    letI : BoundedFragment.IndLib V := BoundedFragment.IndLib.ofIndLibB N V
    ∀ m : BoundedFragment.BlockModel V (CoveredA fs N) (fileEnvA fs), Env.Scoped (fileEnvA fs) → BoundedFragment.EnvBelow (CoveredA fs N) (BoundedFragment.SetLib.bound (V := V)) (fileEnvA fs) →
      BoundedFragment.BlocksCovered (CoveredA fs N) (BoundedFragment.SetLib.bound (V := V)) (fileEnvA fs) →
      (∀ {d : Decl} {n : Name} {ci : ConstInfo}, d ∈ fileDeclsA fs → (n, ci) ∈ d.stores → (fileEnvA fs).find? n = some ci) → ProjectionsAreFields N V fs m.M := by
  letI : BoundedFragment.IndLib V := BoundedFragment.IndLib.ofIndLibB N V
  intro m hsc hE hC hfind S c hS hone hidx o φ us params binders motive s k hp hb' hk Γ T hi hΓ hbe ρ hsat
  have hpl := mem_fileDeclsA_ind hS
  exact @projection_value V _ o _ _ φ m ⟨hE, hsc, hC⟩ hsc S c (hfind hS ((mem_stores_plain hpl).2 (.inr (.inr rfl)))) hpl
    (hfind hS ((mem_stores_plain hpl).2 (.inl rfl))) hone hidx us params binders motive s k hp hb' hk Γ T hi hΓ hbe ρ hsat

set_option linter.style.haveILetI false in
theorem fileProjections (N : Nat) (V : Type w) [BoundedChain.IndLibB N V] (T : ExportFile.Tables) (fs : List Rec) (hsay : T.DeclsSay T.decls.toList fs) (hok : FileOk false Env.empty fs)
    (hb : ∀ types ctors rs, Rec.decl (.induct types ctors rs) ∈ fs → ∃ S, specOfE types ctors rs = .ok S ∧ Decl.ind S ∈ fileDeclsA fs ∧ BlockMatches types ctors rs S) :
    letI : BoundedFragment.IndLib V := BoundedFragment.IndLib.ofIndLibB N V
    ∀ m : BoundedFragment.BlockModel V (CoveredA fs N) (fileEnvA fs), Env.Scoped (fileEnvA fs) → BoundedFragment.EnvBelow (CoveredA fs N) (BoundedFragment.SetLib.bound (V := V)) (fileEnvA fs) →
      BoundedFragment.BlocksCovered (CoveredA fs N) (BoundedFragment.SetLib.bound (V := V)) (fileEnvA fs) →
      BoundedFragment.DeclsBelow (CoveredA fs N) N (fileDeclsA fs) →
      (∀ {d : Decl} {n : Name} {ci : ConstInfo}, d ∈ fileDeclsA fs → (n, ci) ∈ d.stores → (fileEnvA fs).find? n = some ci) → FileProjections N V T fs m.M := by
  letI : BoundedFragment.IndLib V := BoundedFragment.IndLib.ofIndLibB N V
  intro m hsc hE hC hbelow hfind d ps t ht φ hφ ρ e ρ' hpart i n k s hi he
  obtain ⟨S, c, us, params, binders, motive, E, hS, hn, hc, hx, hE', rfl, hp, hbn, hk⟩ := projection_record hsay hb hi he
  obtain ⟨⟨T₀, hT⟩, hbe⟩ := termOf_typed (N := N) hok hbelow hfind ht
  obtain ⟨σ, ρ₀, Γ, T₁, h1, h2, h3, h4, h5⟩ := @typed_part V _ classicalOracle _ _ φ m ⟨hE, hsc, hC⟩ t ρ _ ρ' hpart [] ρ [] T₀ rfl hT BoundedFragment.ctxBelow_nil (hbe φ hφ) (BoundedFragment.Sat_nil m.M φ ρ)
  obtain ⟨bs, hbs, hput⟩ := putIn_projectionTerm σ S us params motive binders k E (by omega)
  rw [hput] at h2 h4
  obtain ⟨vs, hv, ⟨hul, hcov, hfit⟩, hval, hor⟩ := projectionsAreFields N V fs m hsc hE hC hfind S c hS hc hx classicalOracle φ us (params.map (putIn σ)) bs (putIn σ motive) (putIn σ E) k (by simpa using hp) (hbs.trans hbn) hk Γ T₁ h2 h3 h4 ρ₀ h5
  have hwhole : BoundedFragment.interp m.M φ ρ₀ (projectionTerm S us (params.map (putIn σ)) (putIn σ motive) bs k (putIn σ E)) =
      BoundedFragment.interp m.M φ ρ' (projectionTerm S us params motive binders k E) := by rw [← hput, interp_putIn, h1]
  rw [interp_putIn, h1] at hval
  refine ⟨S, c, Expr.mkAppN (.const S.recName us) (params ++ [motive, binders.foldr Expr.lam (.bvar (binders.length - 1 - k))]), E, _, (params.map (putIn σ)).map (BoundedFragment.interp m.M φ ρ₀), vs, hS, hn, hc, hx, ?_, hE',
    by simpa using hp, hv, hv ▸ hk, hul, hcov, hfit, hval, ?_⟩
  · rw [projectionTerm, show params ++ [motive, binders.foldr Expr.lam (.bvar (binders.length - 1 - k)), E] = (params ++ [motive, binders.foldr Expr.lam (.bvar (binders.length - 1 - k))]) ++ [E] by simp,
      Expr.mkAppN_append]
    rfl
  · rw [← hwhole]
    rcases hor with h | h
    · exact .inl h
    · exact .inr ⟨_, h, (@infer_sound V _ classicalOracle _ _ φ m ⟨hE, hsc, hC⟩ _ _ _ h2 h3 h4 ρ₀ h5).2.2.2⟩

end BoundedFragmentLink.Eta
