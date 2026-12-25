/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: one part of the proof of `goodWith_of_fileOk` repeats, as `good_of_checks` in EveryFile.lean does, the proof of con-leche's
`model_exists`, whitepaper/Fragment/Main.lean at con-leche 4d39834, Apache-2.0, a copy in bounded-fragment/LICENSE-con-leche, modified.)
Part of the link package bounded-fragment/link/ 0.9.0. New: the statement and the theorem
for a file that may contain Lean's own axioms and quotient constants.
-/
import BoundedFragmentLink.EveryFile
import BoundedFragment.Choice.All
import ProvedCore.AxiomFile
import BoundedFragmentLink.Axioms.CoveredRec
import BoundedFragmentLink.Axioms.GivenCovered

/-!
# Every file the check says yes to, with Lean's own axioms and quotient constants in it

`Good` (`EveryFile.lean`) is what a yes says of a file of declarations alone. `GoodWith names` is what a yes says of a file that also has the
constants `names` without a proof of its own: axioms, and Lean's quotient constants. The clauses that speak of these are new (`named`, `axioms`, `quotients`,
`own_names`, `covered_given`, `covered_lift`, and the part `LiftComputes` of `model`); every other clause is that of `Good`, said of what the file stores, the given constants
among them. So the promises cover proofs that use them. A file of declarations alone gives back `Good`, exactly (`goodWith_nil_iff`).
(A yes here is one by con-leche's rules. For one with structure eta see `Eta/File.lean`.)

**Nothing is assumed about the axioms or the quotient constants.** That they have members in the model is proved (`BoundedFragment.Given.extend`), and the
yes is the only hypothesis of `everyFileWith` and `verifyWith_yes`.
-/

namespace BoundedFragmentLink

open Fragment ProvedCore

universe w

/-- The environment the records `fs` end in. -/
abbrev fileEnvA (fs : List Rec) : Env := applyAll (fileDeclsA fs) Env.empty

/-- **The level values a file's constants are covered at**: those at which the constant, and everything it is built from, uses only sorts
below `N` (`Covered`, for a file with axioms; an axiom is built from its statement). -/
abbrev CoveredA (fs : List Rec) (N : Nat) : Name → List Nat → Prop := StaysBelow (fileDeclsA fs) N

/-! ## The statement -/

/-- The constants a record gives without a proof: an axiom's one, the four of the quotient constants, none of a declaration. -/
def givenConsts : Rec → List Checker.Translate.FConst
  | .ax c => [c]
  | .quot cs => cs
  | .decl _ => []

/-- **What a yes at the bound `N` says of a file with the given constants `names`**, in the set theory `V`.

* `named`: `names` are the names of all the axioms in the file and, if it has them, `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`, in the order of the records
  (the four are one record, and always listed in this order);
* `axioms`: each axiom is one of Lean's own (`BoundedFragment.Given`: `propext`, `Quot.sound` or `Classical.choice`; its name was not taken, its level
  parameters and statement are Lean's, and what that statement speaks of is stored before it as Lean declares it: `Iff` and `Eq`; the quotient
  constants; `Nonempty`; the inductive types with their constructors and recursors);
* `quotients`: the quotient constants are Lean's `Quot`, `Quot.mk`, `Quot.lift` and `Quot.ind`, names, level parameters and types, over Lean's `Eq`. What is
  stored for them is `quotBlock`, which has two constants more, of ours;
* `own_names`: no declaration after them uses or declares one of these two, so a proof that needs `Quot.sound` has it from the file's axiom;
* `checked`: each declaration of the file passes con-leche's check on top of all the records before it;
* the other clauses are those of `Good`, for the constants the file stores, the given ones among them. In particular
  - `model`: the constants have a model, so each axiom's statement has a member in it: it holds there; **and in the same model
    `Quot.lift f h (Quot.mk r a) = f a`** (`LiftComputes`), wherever `Quot.lift` is covered (`covered_lift`);
  - `covered_given`: **the axioms and the quotient constants are covered at all level values below `N`**, not at 0 alone, where every quotient is a proposition and
    `Quot.sound`, `Classical.choice` and the equation for `Quot.lift` say nothing. (At no others: `GoodWith.covered_given_only`, `Corollaries.lean`);
  - `no_false`: no theorem and no definition of the file, whatever axioms its proof uses, has a `FalseStatement` for its statement;
  - `no_proof`: no closed term over the file's constants, the given ones among them, within the bound, has a type definitionally equal to a
    `FalseStatement` that is itself a type within the bound.

It does not say which theorem uses which axiom. -/
structure GoodWith (names : List Name) (N : Nat) (V : Type w) [BoundedChain.IndLibB N V] (fs : List Rec) : Prop where
  named : names = givenNames fs
  axioms : ∀ before c after, fs = before ++ Rec.ax c :: after →
    BoundedFragment.Given (hasQuot before) (fileEnvA before) [.defn c.name ⟨c.lparams, c.type, .assumed⟩]
  quotients : ∀ before cs after, fs = before ++ Rec.quot cs :: after →
    cs = leansQuot ∧ BoundedFragment.Given (hasQuot before) (fileEnvA before) BoundedFragment.quotBlock
  own_names : ∀ before d after, fs = before ++ Rec.decl d :: after → hasQuot before = true →
    ∀ x ∈ toDecls d .accepted, BoundedFragment.auxFree x = true
  checked : ∀ (o : LevelOracle) before d after, fs = before ++ Rec.decl d :: after →
    @Checks o (fileEnvA before) (toDecls d .accepted)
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

/-! ## The proof -/

theorem fileDeclsA_append (as bs : List Rec) : fileDeclsA (as ++ bs) = fileDeclsA as ++ fileDeclsA bs := List.flatMap_append

theorem fileDeclsA_cons (f : Rec) (fs : List Rec) : fileDeclsA (f :: fs) = recDecls f ++ fileDeclsA fs := List.flatMap_cons

theorem mem_fileDeclsA_ind {fs : List Rec} {S : IndSpec} (h : Decl.ind S ∈ fileDeclsA fs) : S.nest = none := by
  obtain ⟨f, -, hx⟩ := List.mem_flatMap.1 h
  cases f with
  | ax c => simp [recDecls] at hx
  | quot cs => obtain ⟨p, -, hp⟩ := List.mem_map.1 hx; cases hp
  | decl d => exact toDecls_accepted_plain [d] S (by simpa [fileDecls, recDecls] using hx)

theorem hasQuot_append (as bs : List Rec) : hasQuot (as ++ bs) = (hasQuot as || hasQuot bs) := List.any_append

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

theorem isQuotBlock_one (d : Decl) : BoundedFragment.isQuotBlock [d] = false := by
  refine decide_eq_false fun h => ?_
  have h1 := congrArg List.length h
  simp [BoundedFragment.quotBlock, quotStores] at h1

theorem isQuotBlock_block : BoundedFragment.isQuotBlock BoundedFragment.quotBlock = true := decide_eq_true rfl

/-- An accepted file's declarations pass con-leche's check, but for its given constants, and those are Lean's own. -/
theorem fileOk_checks {q : Bool} {fs : List Rec} {E : Env} (h : FileOk q E fs) (o : LevelOracle) :
    @BoundedFragment.ChecksGiven o q E (fileDeclsA fs) := by
  induction h with
  | nil => exact .nil
  | @cons q E f fs h _ ih =>
    rw [fileDeclsA_cons]
    cases f with
    | decl d => exact .of_checks_append (h.1 o) h.2.2.2 (by simpa [Rec.isQuot] using ih)
    | ax c => exact .given h (by rw [show recDecls (.ax c) = [_] from rfl, isQuotBlock_one]; exact ih)
    | quot cs => exact .given h.2 (by rw [show recDecls (.quot cs) = BoundedFragment.quotBlock from rfl, isQuotBlock_block]; exact ih)

/-- What an earlier environment stores is stored in the end. -/
theorem fileOk_grows {before after : List Rec} (h : FileOk false Env.empty (before ++ after)) :
    Grows (fileEnvA before) (fileEnvA (before ++ after)) := by
  intro c ci hf
  have h2 := @BoundedFragment.ChecksGiven.find?_context classicalOracle _ _ _ (fileOk_checks (fileOk_append h).2 classicalOracle) c ci hf
  rwa [← applyAll_append, ← fileDeclsA_append] at h2

-- stated for every level oracle on purpose, as in EveryFile.lean
set_option linter.concreteInstances false in
/-- A theorem or a definition that passed con-leche's check in `E`: typed as `GoodWith.proofs` says, and its statement is a type there. -/
theorem checked_one [LevelOracle] {E : Env} {d : Checker.Translate.FDecl} (hc : Checks E (toDecls d .accepted))
    {c : Checker.Translate.FConst} {v : Expr} (h : d = Checker.Translate.FDecl.thm c v ∨ d = Checker.Translate.FDecl.defn c v) :
    IsType E c.type ∧ ∃ T, Infer E [] v T ∧ DefEq E [] T c.type := by
  rcases h with rfl | rfl
  · cases hc with
    | cons hok _ =>
      obtain ⟨-, ⟨-, ⟨s, u, hs, hu⟩, ⟨v', T, hk, hinf, hdef, -⟩, -⟩, -⟩ := hok
      obtain rfl := ConstKind.defn.inj hk
      exact ⟨⟨s, u, hs, hu⟩, T, hinf, hdef⟩
  · cases hc with
    | cons hok _ =>
      obtain ⟨-, ⟨s, u, hs, hu⟩, ⟨v', T, hk, hinf, hdef, -⟩, -⟩ := hok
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
    fun hd hm => @BoundedFragment.ChecksGiven.find?_of_stores classicalOracle _ _ _ hc0 _ _ _ hd hm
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
  -- the model, built along the check
  obtain ⟨hsc, m, -, -, hholds⟩ := @BoundedFragment.ChecksGiven.blockModel V _ _ classicalOracle _ _ _ hc0 hb Env.Scoped.empty
    BoundedFragment.envBelow_empty hbelow hplain (@blocksCovered_of_checks _ _ classicalOracle _ hc0 hplain hP)
    (fun hm => @BoundedFragment.sound_covered classicalOracle _ _ hc0 hm)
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
    have h1 := @Apart.value_ne V _ o _ _ φ m _ hE hsc hds [] [] BoundedFragment.ctxBelow_nil BoundedFragment.ctxBelow_nil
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
      have h5 := @BoundedFragment.lift_covered classicalOracle N _ _ _ (fileOk_checks h2 classicalOracle) hn' h6 n v (by rw [← hD]; exact hn)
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
    exact @FalseStatement.no_value V _ classicalOracle _ _ φ m _ hE hsc hds c.type s hF
      (@Grows.infer classicalOracle _ _ hg _ _ _ hs) hb _ _ ht
  · intro o φ t T E hF hty hbE hbt ht hd
    exact @no_proof_of_falseStatement V _ o _ _ φ m _ hE hsc hds t T E hF hty hbE hbt ht hd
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

/-- **Every file, Lean's own axioms and quotient constants allowed.** For every list of records and every budget: if the check says yes at a bound `N`, then in every
`V` with bounded-chain's classes up to `N` all of `GoodWith` holds, for the given constants the check names. -/
theorem everyFileWith (N : Nat) (V : Type w) [BoundedChain.IndLibB N V] (bounds : List Nat) (fs : List Rec) (budget levelBudget : Nat)
    (h : (checkFileA bounds fs budget levelBudget).bound? = some N) :
    GoodWith (checkFileA bounds fs budget levelBudget).given N V fs := by
  obtain ⟨-, hok, A, hlev, hcov⟩ := checkFileA_yes h
  exact goodWith_of_fileOk N V fs A hok hlev hcov

/-- **What a yes says of a file that may contain Lean's axioms and quotient constants**, at the bounds the command tries: `N` is 3 or 4, and all of `GoodWith` holds at `N`
in Mathlib's `ZFSet.{4}`, for the given constants the check names. The yes is the only hypothesis. -/
theorem verifyWith_yes (fs : List Rec) (budget N : Nat) (h : (checkFileA verifyBounds fs budget).bound? = some N) :
    (N = 3 ∨ N = 4) ∧ ∃ hN : N ≤ 4, @GoodWith (checkFileA verifyBounds fs budget).given N ZFSet.{4} (classesUpTo4 N hN) fs := by
  have h34 : N = 3 ∨ N = 4 := by simpa [verifyBounds] using (checkFileA_yes h).1
  have hN : N ≤ 4 := by omega
  exact ⟨h34, hN, @everyFileWith N ZFSet.{4} (classesUpTo4 N hN) _ _ _ _ h⟩

/-! ## A file of declarations alone gives back `Good` -/

theorem map_decl_split {ds : List Checker.Translate.FDecl} : ∀ {before after : List Rec} {f : Rec},
    ds.map Rec.decl = before ++ f :: after →
    ∃ b d a, before = b.map Rec.decl ∧ f = .decl d ∧ after = a.map Rec.decl ∧ ds = b ++ d :: a := by
  intro before after f h
  obtain ⟨b, r, rfl, rfl, hr⟩ := List.map_eq_append_iff.1 h
  obtain ⟨d, a, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hr
  exact ⟨b, d, a, rfl, rfl, rfl, rfl⟩

theorem mem_map_decl {ds : List Checker.Translate.FDecl} {d : Checker.Translate.FDecl} : Rec.decl d ∈ ds.map Rec.decl ↔ d ∈ ds := by
  constructor
  · intro h
    obtain ⟨d', h1, h2⟩ := List.mem_map.1 h
    cases h2
    exact h1
  · exact fun h => List.mem_map.2 ⟨d, h, rfl⟩

-- as in EveryFile.lean
set_option linter.concreteInstances false in
/-- Checked one after another is checked as a list. -/
theorem checks_of_each [LevelOracle] : ∀ (ds : List Checker.Translate.FDecl) (E : Env),
    (∀ before d after, ds = before ++ d :: after → Checks (applyAll (fileDecls before) E) (toDecls d .accepted)) → Checks E (fileDecls ds)
  | [], _, _ => .nil
  | d :: ds, E, h => by
    have h1 : Checks E (toDecls d .accepted) := h [] d ds rfl
    have h2 := checks_of_each ds (applyAll (toDecls d .accepted) E) fun before d' after hds => by
      have h3 := h (d :: before) d' after (by rw [hds]; rfl)
      rwa [show fileDecls (d :: before) = toDecls d .accepted ++ fileDecls before from List.flatMap_cons, applyAll_append] at h3
    show Checks E (toDecls d .accepted ++ fileDecls ds)
    generalize toDecls d .accepted = xs at h1 h2
    clear h
    induction h1 with
    | nil => exact h2
    | cons h _ ih => exact .cons h (ih h2)

/-- **A file of declarations alone: `GoodWith` is `Good`**, neither weaker nor stronger. -/
theorem goodWith_nil_iff (N : Nat) (V : Type w) [BoundedChain.IndLibB N V] (ds : List Checker.Translate.FDecl) :
    GoodWith [] N V (ds.map Rec.decl) ↔ Good N V ds := by
  have hD : fileDeclsA (ds.map Rec.decl) = fileDecls ds := fileDeclsA_decls ds
  have hB : ∀ b : List Checker.Translate.FDecl, fileEnvA (b.map Rec.decl) = fileEnv b := fun b => by
    show applyAll (fileDeclsA _) _ = _
    rw [fileDeclsA_decls]
  have hQ : ∀ b : List Checker.Translate.FDecl, hasQuot (b.map Rec.decl) = false := hasQuot_decls
  constructor
  · rintro ⟨-, -, -, -, h3, h4, h5, h6, -, -, h7, h8, h9, h10, h11, h12⟩
    simp only [CoveredA, fileEnvA, hD, mem_map_decl] at h5 h6 h7 h8 h9 h10 h11
    refine ⟨fun o => ?_, fun o c v hm => ?_, let ⟨M, h, _, h'⟩ := h5; ⟨M, h, h'⟩, h6, h7, h8, h9, fun d hd => h10 d hd, h11, ?_⟩
    · refine @checks_of_each o ds Env.empty fun before d after hds => ?_
      have h := h3 o (before.map .decl) d (after.map .decl) (by rw [hds]; simp)
      rwa [hB] at h
    · obtain ⟨d, hd, hdv⟩ : ∃ d, d ∈ ds ∧ (d = Checker.Translate.FDecl.thm c v ∨ d = Checker.Translate.FDecl.defn c v) := by
        rcases hm with hm | hm
        · exact ⟨_, hm, .inl rfl⟩
        · exact ⟨_, hm, .inr rfl⟩
      obtain ⟨before, after, hds⟩ := List.append_of_mem hd
      have h := h4 o c v (before.map .decl) d (after.map .decl) (by rw [hds]; simp) hdv
      rw [hB] at h
      exact ⟨before, after, d, hds, hdv, h⟩
    · intro types ctors recs hd
      obtain ⟨S, before, after, hS, hfs, h⟩ := h12 types ctors recs (mem_map_decl.2 hd)
      obtain ⟨b, d', a, rfl, h2, -, hds⟩ := map_decl_split hfs
      cases h2
      rw [hB] at h
      exact ⟨S, b, a, hS, hds, h⟩
  · intro g
    have hsplit : ∀ (o : LevelOracle) before d after, ds = before ++ d :: after →
        @Checks o (fileEnv before) (toDecls d .accepted) := by
      intro o before d after hds
      have h := g.checked o
      rw [hds, fileDecls_append] at h
      have h1 := (@checks_append o _ _ _ h).2
      exact (@checks_append o _ (toDecls d .accepted) (fileDecls after) h1).1
    refine ⟨(givenNames_decls ds).symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro before c after h
      obtain ⟨_, _, _, _, h2, _⟩ := map_decl_split h
      cases h2
    · intro before cs after h
      obtain ⟨_, _, _, _, h2, _⟩ := map_decl_split h
      cases h2
    · intro before d after h hq
      obtain ⟨b, _, _, rfl, _⟩ := map_decl_split h
      rw [hQ] at hq
      cases hq
    · intro o before d after h
      obtain ⟨b, d', a, rfl, h2, -, hds⟩ := map_decl_split h
      cases h2
      rw [hB]
      exact hsplit o b d a hds
    · intro o c v before d after h hdv
      obtain ⟨b, d', a, rfl, h2, -, hds⟩ := map_decl_split h
      cases h2
      rw [hB]
      exact (@checked_one o _ _ (hsplit o b d a hds) c v hdv).2
    all_goals simp only [CoveredA, fileEnvA, hD, mem_map_decl]
    · obtain ⟨M, h, h'⟩ := g.model
      refine ⟨M, h, ?_, h'⟩
      intro hq
      rw [hQ] at hq
      cases hq
    · exact g.covered
    · intro f hf c hc
      obtain ⟨d, -, rfl⟩ := List.mem_map.1 hf
      cases hc
    · intro hq
      rw [hQ] at hq
      cases hq
    · exact g.covered_rec
    · exact g.no_false
    · exact g.no_proof
    · exact fun d hd => g.none_skipped d hd
    · exact g.blocks
    · intro types ctors recs hd
      obtain ⟨S, before, after, hS, hds, h⟩ := g.annotations types ctors recs hd
      refine ⟨S, before.map .decl, after.map .decl, hS, by rw [hds]; simp, ?_⟩
      have h1 := hB before
      simp only [fileEnvA] at h1
      rw [h1]
      exact h

end BoundedFragmentLink
