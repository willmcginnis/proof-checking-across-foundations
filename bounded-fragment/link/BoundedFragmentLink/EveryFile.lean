/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: one part of the proof of `good_of_checks` repeats the proof of con-leche's `model_exists`, whitepaper/Fragment/Main.lean
at con-leche 4d39834, Apache-2.0, a copy in bounded-fragment/LICENSE-con-leche, modified: the call of `Checks.blockModel` from the
empty environment with its arguments, which `no_empty_prop_inhabitant` there makes too, and the look-up of each stored constant.)
Part of bounded-fragment, the link package bounded-fragment/link/.
New in link 0.5.0: the theorem for every file, about the function `proved-core verify` runs. 0.6.0: the
statement `Good` says more (the proofs were checked; level values described without a list; closed, well-typed terms that are
`Apart` have different values, if both are within the bound; more false statements excluded, equations among them). 0.6.1: the words say at which
level values the model is and which equalities are meant; `Good.consistent` for every false statement; `equalityTypes_iff`.
`Good` and every other statement are 0.6.0's. 0.6.2: `oracle_unique`; the words say of which types'
constructors a statement speaks, and at which level values. No older statement of this file changed.
-/
import ProvedCore.EveryFile
import BoundedFragmentLink.EndToEnd
import BoundedFragmentLink.StaysBelow
import BoundedFragmentLink.ConstructorsApart

/-!
# Every file the check says yes to

`ProvedCore.checkFile` (`proved-core/ProvedCore/EveryFile.lean`) is the check of a file's declarations. The command `proved-core verify` calls `ProvedCore.verifyBytes`
(Bytes.lean), which asks this function of the declarations that the file's records say, when there is neither an axiom, nor a quotient constant, nor an opaque constant among them (`Axioms/GoodWith.lean` and `OpaqueBytes.lean` have the other files). The theorems here are about its yes, for every list of declarations and every budget; no file
is named, and no hypothesis is made besides the yes.

(Since proved-core 0.15.0 the command has a second kind of yes, with structure eta. In this file a yes is one by con-leche's rules; `Eta/` is about the other.)

* `every_file`: at a bound `N`, in any `V` with bounded-chain's classes up to `N` (`good_of_checks` is its proof without
  the program: from con-leche's judgments, the agreement of the inductive blocks, the annotations and the level checks);
* `every_file_3`, `every_file_4`: at `N = 3` in Mathlib's `ZFSet.{3}` and at `N = 4` in `ZFSet.{4}`, where those classes
  have instances;
* `verify_yes`: what the command's own call gives, whichever of its two bounds the yes names, in `ZFSet.{4}`.

**What a yes says** is the structure `Good`: its docstring has it clause by clause, with every condition. In short:

If `proved-core verify` says yes to a file, its proofs follow con-leche's rules for Lean, its declarations have a model in
Mathlib's set theory at a limited range of level values, and none of its theorems states `∀ p : Prop, p`, an inductive type
of the file that has no constructor, or one of certain false equations, such as `Nat.zero = Nat.succ Nat.zero` with Lean's own `Nat` and `Eq`.
Lean proves this here of the checking function, for the declarations given to it, and in `Bytes.lean` of the bytes of the file; that the compiled program computes these functions is
trusted. This short form leaves out which level values and which equations are meant, what is said of proofs that are not
in the file, and what the model rests on. It is of a yes by con-leche's rules; for one with structure eta the proofs follow these and structure eta.

**Which equations.** Those between two terms that are `Apart` (`FalseStatement.lean`). In a type that is a proposition any two
terms are equal, so a file may well prove that two of its constructors are: `verify-tests/shape_files.py`, `prop-two-eq`.
A type that is a proposition at some level values, as `inductive Two.{u} : Sort u | a | b` is, is left out at every level value.

**Which clause excludes what.** `no_false` is about a statement as it is written. Lean writes `0 = 1` with
`OfNat.ofNat Nat 0 _`, which is no constructor term. That this is no theorem of a file with Lean's own `Nat`, `Eq`, `OfNat`,
`OfNat.ofNat` and `instOfNatNat` is `no_proof`, through `Good.no_constant_proves`, which reads a statement up to definitional
equality (`BoundedFragmentLinkTests/EveryFileZeroOne.lean`).

**What the proof rests on.** Lean's logic with its three standard axioms, and Lean's own hierarchy of types: it supplies
the three (or four) nested set-theoretic universes the model uses, in ZFC terms like assuming that many inaccessible
cardinals. No axiom and no opaque constant of a file is involved: a list of declarations cannot hold one (for a file with Lean's own axioms
see `Axioms/GoodWith.lean`; any other axiom is declined; an opaque constant is declined by `check`, and `verify` takes it as a definition whose
value is hidden, by another function, `checkFileH`: see `OpaqueBytes.lean`).

What a yes does not say is in the README, section "Every file".
-/

namespace BoundedFragmentLink

open Fragment ProvedCore

universe w

/-- The environment a file's declarations end in. -/
abbrev fileEnv (decls : List Checker.Translate.FDecl) : Env := applyAll (fileDecls decls) Env.empty

/-- **The level values a file's constants are covered at**: those at which the constant, and everything it is built from,
uses only sorts below `N`. -/
abbrev Covered (decls : List Checker.Translate.FDecl) (N : Nat) : Name → List Nat → Prop :=
  StaysBelow (fileDecls decls) N

/-! ## The yes, taken apart -/

/-- The run's part of a yes. -/
theorem allAccepted_spec {st : St} (h : allAccepted st = true) : ∀ it ∈ st.items, it.outcome = .accepted := by
  intro it hit
  have h1 := List.all_eq_true.1 h it hit
  revert h1
  cases it.outcome <;> simp

/-- The coverage part of a yes. -/
theorem coversZero_sound {A : List (Name × List Nat)} {ds : List Decl} (h : coversZero A ds = true) :
    ∀ d ∈ ds, ∀ p ∈ d.stores, (p.1, p.2.lparams.map fun _ => 0) ∈ A := fun d hd p hp =>
  BoundedFragment.mem_of_trieMem (BoundedFragment.all_censusTrie A)
    (List.all_eq_true.1 (List.all_eq_true.1 h d hd) p hp)

/-- **What a yes is**: the bound is one of those asked for, every declaration was accepted, the level census passes at
that bound on the pairs listed, and every stored constant is listed at level values 0. -/
theorem checkFile_yes {bounds : List Nat} {decls : List Checker.Translate.FDecl} {budget levelBudget N : Nat}
    (h : (checkFile bounds decls budget levelBudget).bound? = some N) :
    N ∈ bounds ∧ (∀ it ∈ (run decls budget).items, it.outcome = .accepted) ∧
      BoundedFragment.levelCensus N (levelPairs decls levelBudget) (fileDecls decls) = true ∧
      coversZero (levelPairs decls levelBudget) (fileDecls decls) = true := by
  simp only [checkFile] at h
  split at h
  · rename_i hacc
    have h1 := List.find?_some h
    simp only [levelsBelow, Bool.and_eq_true] at h1
    exact ⟨List.mem_of_find?_eq_some h, allAccepted_spec hacc, h1.1, h1.2⟩
  · simp at h

/-! ## The statement -/

/-- **There is one level oracle.** Its two laws say what it answers for every two levels, so any two are equal: a statement "at
every level oracle" is the statement at the one there is, neither stronger nor weaker, and the quantifier is a convenience. -/
theorem oracle_unique (a b : LevelOracle) : a = b := by
  obtain ⟨le₁, eq₁, h₁, h₂⟩ := a
  obtain ⟨le₂, eq₂, h₃, h₄⟩ := b
  obtain rfl : le₁ = le₂ := funext fun x => funext fun y => Bool.eq_iff_iff.2 ((h₁ x y).trans (h₃ x y).symm)
  obtain rfl : eq₁ = eq₂ := funext fun x => funext fun y => Bool.eq_iff_iff.2 ((h₂ x y).trans (h₄ x y).symm)
  rfl

/-- **What a yes at the bound `N` says** of a file's declarations, in the set theory `V`.

* `checked`: the declarations pass con-leche's check, one after another from the empty environment, at every level oracle
  (there is one, `oracle_unique`: the quantifier, here and below, is a convenience);
* `proofs`: in particular, for each theorem (and definition) of the file, its proof (its value) is inferred a type that is
  definitionally equal to its statement, in the environment of the declarations before it;
* `model`: the declarations' constants have a model `M` in `V`, each at all its covered level values (`Covered`), and only at
  those is anything said of `M`: `def big.{u} : Sort (u + 2) := Sort (u + 1)` gets a yes at 3 and is covered at `u = 0` alone; and
  `M` gives different values to closed, well-typed, fully applied terms of different constructors of an inductive type that is never
  a proposition, if both terms are within the bound (`Below`, as in `no_proof`). (`Apart`: the terms may also differ further in, at a
  field of the same constructor, and then every type on the way there is such a type);
* `covered`: every constant is covered at level values 0;
* `covered_rec`: wherever an inductive type is covered, its recursor is; for recursors that eliminate into data, into `Sort e`
  for every `e < N` (one that eliminates into propositions only has no such level: there the clause says the same for every `e`);
* `no_false`: no theorem and no definition of the file has a `FalseStatement` for its statement, as it is written;
* `no_proof`: no closed term over the file's constants, within the bound (`Below`: sorts below `N`, constants at covered
  level values), has a type definitionally equal to a `FalseStatement` that is itself a type within the bound;
* `none_skipped`: every declaration of the file stands for exactly one declaration that is stored;
* `blocks`: every inductive block of the file has a specification, read off its records; that is what is stored; and the
  records agree with the constants generated from it on the fields `BlockMatches` names (not on every field: its
  docstring lists them, and says that a recursor is compared after the annotations Lean's kernel removes are removed);
* `annotations`: each annotation so removed was stored, before the block, as the identity on its type argument. -/
structure Good (N : Nat) (V : Type w) [BoundedChain.IndLibB N V] (decls : List Checker.Translate.FDecl) : Prop where
  checked : ∀ o : LevelOracle, @Checks o Env.empty (fileDecls decls)
  proofs : ∀ (o : LevelOracle) (c : Checker.Translate.FConst) (v : Expr),
    Checker.Translate.FDecl.thm c v ∈ decls ∨ Checker.Translate.FDecl.defn c v ∈ decls →
    ∃ before after d, decls = before ++ d :: after ∧
      (d = Checker.Translate.FDecl.thm c v ∨ d = Checker.Translate.FDecl.defn c v) ∧
      ∃ T, @Infer o (fileEnv before) [] v T ∧ @DefEq o (fileEnv before) [] T c.type
  model : ∃ M : Name → List Nat → V,
    @BoundedFragment.IsModel V (BoundedFragment.IndLib.ofIndLibB N V).toSetLib (Covered decls N) M
      (constantsOf (fileDecls decls)) ∧
    ∀ (o : LevelOracle) (φ : Name → Nat) (a b ta tb : Expr), Apart (fileDecls decls) a b →
      @Infer o (fileEnv decls) [] a ta → @Infer o (fileEnv decls) [] b tb →
      BoundedFragment.Below (Covered decls N) N φ a → BoundedFragment.Below (Covered decls N) N φ b →
      ∀ ρ, @BoundedFragment.interp V (BoundedFragment.IndLib.ofIndLibB N V).toSetLib M φ ρ a ≠
        @BoundedFragment.interp V (BoundedFragment.IndLib.ofIndLibB N V).toSetLib M φ ρ b
  covered : ∀ c ci, constantsOf (fileDecls decls) c ci → Covered decls N c (ci.lparams.map fun _ => 0)
  covered_rec : ∀ S, Decl.ind S ∈ fileDecls decls → ∀ vs, Covered decls N S.name vs → ∀ e, e < N →
    Covered decls N S.recName (if S.large then e :: vs else vs)
  no_false : ∀ (c : Checker.Translate.FConst) (v : Expr),
    Checker.Translate.FDecl.thm c v ∈ decls ∨ Checker.Translate.FDecl.defn c v ∈ decls →
    ¬ FalseStatement (fileDecls decls) c.type
  no_proof : ∀ (o : LevelOracle) (φ : Name → Nat) (t T E : Expr), FalseStatement (fileDecls decls) E →
    @IsType o (fileEnv decls) E → BoundedFragment.Below (Covered decls N) N φ E →
    BoundedFragment.Below (Covered decls N) N φ t → @Infer o (fileEnv decls) [] t T →
    ¬ @DefEq o (fileEnv decls) [] T E
  none_skipped : ∀ d ∈ decls, ∃ x, toDecls d .accepted = [x]
  blocks : ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ decls →
    ∃ S, specOfE types ctors recs = .ok S ∧ Decl.ind S ∈ fileDecls decls ∧ BlockMatches types ctors recs S
  annotations : ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ decls →
    ∃ S before after, specOfE types ctors recs = .ok S ∧
      decls = before ++ Checker.Translate.FDecl.induct types ctors recs :: after ∧
      ∀ n ∈ annConsumedRec S, annIdentB (fileEnv before).find? n = true

/-! ## The proof -/

theorem fileDecls_append (as bs : List Checker.Translate.FDecl) : fileDecls (as ++ bs) = fileDecls as ++ fileDecls bs :=
  List.flatMap_append

-- stated for every level oracle on purpose, as in NoProofOfFalse.lean
set_option linter.concreteInstances false in
/-- A theorem or a definition of a checked file, in the environment of the declarations before it: typed as `Good.proofs`
says, and its statement is a type there. -/
theorem checked_at [LevelOracle] {decls : List Checker.Translate.FDecl} (hc : Checks Env.empty (fileDecls decls))
    {c : Checker.Translate.FConst} {v : Expr}
    (h : Checker.Translate.FDecl.thm c v ∈ decls ∨ Checker.Translate.FDecl.defn c v ∈ decls) :
    ∃ before after d, decls = before ++ d :: after ∧
      (d = Checker.Translate.FDecl.thm c v ∨ d = Checker.Translate.FDecl.defn c v) ∧
      IsType (fileEnv before) c.type ∧ Grows (fileEnv before) (fileEnv decls) ∧
      ∃ T, Infer (fileEnv before) [] v T ∧ DefEq (fileEnv before) [] T c.type := by
  have key : ∀ d ∈ decls, ∃ before after, decls = before ++ d :: after ∧
      Checks (fileEnv before) (fileDecls (d :: after)) ∧ Grows (fileEnv before) (fileEnv decls) := by
    intro d hd
    obtain ⟨before, after, rfl⟩ := List.append_of_mem hd
    rw [fileDecls_append] at hc
    have h1 := (checks_append hc).2
    refine ⟨before, after, rfl, h1, ?_⟩
    have h2 := grows_applyAll h1
    rwa [← applyAll_append, ← fileDecls_append] at h2
  rcases h with h | h
  · obtain ⟨before, after, he, hch, hg⟩ := key _ h
    cases hch with
    | cons hok _ =>
      obtain ⟨-, ⟨-, ⟨s, u, hs, hu⟩, ⟨v', T, hk, hinf, hdef, -⟩, -⟩, -⟩ := hok
      obtain rfl := ConstKind.defn.inj hk
      exact ⟨before, after, _, he, .inl rfl, ⟨s, u, hs, hu⟩, hg, T, hinf, hdef⟩
  · obtain ⟨before, after, he, hch, hg⟩ := key _ h
    cases hch with
    | cons hok _ =>
      obtain ⟨-, ⟨s, u, hs, hu⟩, ⟨v', T, hk, hinf, hdef, -⟩, -⟩ := hok
      obtain rfl := ConstKind.defn.inj hk
      exact ⟨before, after, _, he, .inr rfl, ⟨s, u, hs, hu⟩, hg, T, hinf, hdef⟩

-- `letI` (inlined), as in `run_model_bounded_of`: the instance is then literally the bridge's structure
set_option linter.style.haveILetI false in
/-- **`Good` from the judgments, block agreement, annotations and level checks**: nothing here is about a program. If the declarations pass con-leche's
check at every level oracle, every inductive block's records agree with the block stored for them, the consumed
annotations are identities, and some list `A` of level values passes the level census at `N` and covers every constant at
0, then all of `Good` holds at `N`, in every `V` with bounded-chain's classes up to `N`. -/
theorem good_of_checks (N : Nat) (V : Type w) [BoundedChain.IndLibB N V] (decls : List Checker.Translate.FDecl)
    (A : List (Name × List Nat)) (hck : ∀ o : LevelOracle, @Checks o Env.empty (fileDecls decls))
    (hblk : ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ decls →
      ∃ S, specOfE types ctors recs = .ok S ∧ BlockMatches types ctors recs S)
    (hann : ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ decls →
      ∃ S before after, specOfE types ctors recs = .ok S ∧
        decls = before ++ Checker.Translate.FDecl.induct types ctors recs :: after ∧
        ∀ n ∈ annConsumedRec S, annIdentB (fileEnv before).find? n = true)
    (hlev : BoundedFragment.levelCensus N A (fileDecls decls) = true) (hcov : coversZero A (fileDecls decls) = true) :
    Good N V decls := by
  letI : BoundedFragment.IndLib V := BoundedFragment.IndLib.ofIndLibB N V
  have hc0 := hck classicalOracle
  have hP : ∃ P, BoundedFragment.DeclsBelow P N (fileDecls decls) := ⟨_, BoundedFragment.levelCensus_sound hlev⟩
  have hbelow : BoundedFragment.DeclsBelow (Covered decls N) N (fileDecls decls) := StaysBelow.declsBelow hP
  have hplain := toDecls_accepted_plain decls
  -- the model, built along the check
  obtain ⟨m, -, -, hholds⟩ := @BoundedFragment.Checks.blockModel V _ classicalOracle _ _ _ hc0 Env.Scoped.empty
    BoundedFragment.envBelow_empty hbelow hplain
    (BoundedFragment.BlockModel.empty (V := V) (Covered decls N) fun _ _ => BoundedFragment.SetLib.pt)
    (fun _ _ hf => by simp at hf) (BoundedFragment.Holds.empty _ _)
  have hE : BoundedFragment.EnvBelow (Covered decls N) (BoundedFragment.SetLib.bound (V := V)) (fileEnv decls) :=
    BoundedFragment.envBelow_applyAll_empty hbelow
  have hsc : Env.Scoped (fileEnv decls) := @Checks.scoped classicalOracle _ _ hc0 Env.Scoped.empty
  have hds : ∀ S, Decl.ind S ∈ fileDecls decls → (fileEnv decls).find? S.name = some S.indInfo ∧ S.nest = none :=
    fun S hS => ⟨@Checks.find?_of_stores classicalOracle _ _ hc0 _ _ _ hS
      ((mem_stores_plain (hplain S hS)).2 (.inr (.inr rfl))), hplain S hS⟩
  have hzero : ∀ c ci, constantsOf (fileDecls decls) c ci → Covered decls N c (ci.lparams.map fun _ => 0) := by
    rintro c ci ⟨d, hd, hm⟩
    exact ⟨_, BoundedFragment.levelCensus_sound hlev, coversZero_sound hcov d hd (c, ci) hm⟩
  refine ⟨hck, ?_, ?_, hzero, ?_, ?_, ?_, ?_, ?_, hann⟩
  · intro o c v hm
    obtain ⟨before, after, d, h1, h2, -, -, T, h3, h4⟩ := @checked_at o decls (hck o) c v hm
    exact ⟨before, after, d, h1, h2, T, h3, h4⟩
  · refine ⟨m.M, fun c ci ⟨d, hd, hm⟩ => hholds c ci (@Checks.find?_of_stores classicalOracle _ _ hc0 _ _ _ hd hm), ?_⟩
    intro o φ a b ta tb hab hia hib hba hbb ρ
    have h1 := @Apart.value_ne V _ o _ _ φ m _ hE hsc hds [] [] BoundedFragment.ctxBelow_nil BoundedFragment.ctxBelow_nil
      ρ ρ (BoundedFragment.Sat_nil m.M φ ρ) (BoundedFragment.Sat_nil m.M φ ρ) 0 0 a b hab ta tb
      (by rw [liftN_zero]; exact hia) (by rw [liftN_zero]; exact hib) hba hbb
    rw [liftN_zero, liftN_zero] at h1
    exact h1
  · exact fun S hS vs hvs e he => @staysBelow_rec _ _ classicalOracle hc0 S hS (hplain S hS) vs hvs e he
  · -- a stored statement has a member, its own constant; a false one has none
    intro c v hm hF
    obtain ⟨before, after, d, -, -, ⟨s, u, hs, -⟩, hg, -⟩ := @checked_at classicalOracle decls hc0 c v hm
    obtain ⟨k, hst⟩ : ∃ k, constantsOf (fileDecls decls) c.name ⟨c.lparams, c.type, k⟩ := by
      rcases hm with hm | hm
      · exact ⟨_, .thm c.name ⟨c.lparams, c.type, .assumed⟩ v, List.mem_flatMap.2 ⟨_, hm, by simp [toDecls]⟩, by
          simp [Decl.stores, Decl.apply, Env.add, Env.empty]; rfl⟩
      · exact ⟨_, .defn c.name ⟨c.lparams, c.type, .defn v⟩, List.mem_flatMap.2 ⟨_, hm, by simp [toDecls]⟩, by
          simp [Decl.stores, Decl.apply, Env.add, Env.empty]; rfl⟩
    have hz := hzero _ _ hst
    obtain ⟨d', hd', hm'⟩ := hst
    have hf := @Checks.find?_of_stores classicalOracle _ _ hc0 _ _ _ hd' hm'
    let φ : Name → Nat := fun _ => 0
    have hadm : Covered decls N c.name ((c.lparams.map Level.param).map (Level.eval φ)) := by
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
      obtain ⟨S, hS, -⟩ := hblk _ _ _ hd
      exact ⟨_, toDecls_ind hS⟩
  · intro types ctors recs hd
    obtain ⟨S, hS, hBM⟩ := hblk _ _ _ hd
    exact ⟨S, hS, List.mem_flatMap.2 ⟨_, hd, by rw [toDecls_ind hS]; simp⟩, hBM⟩

/-- **Every file.** For every list of declarations and every budget: if the check says yes at a bound `N`, then in every
`V` with bounded-chain's classes up to `N` all of `Good` holds. -/
theorem every_file (N : Nat) (V : Type w) [BoundedChain.IndLibB N V]
    (bounds : List Nat) (decls : List Checker.Translate.FDecl) (budget levelBudget : Nat)
    (h : (checkFile bounds decls budget levelBudget).bound? = some N) : Good N V decls := by
  obtain ⟨-, hacc, hlev, hcov⟩ := checkFile_yes h
  exact good_of_checks N V decls _ (fun o => (run_accepts decls budget hacc o).1) (run_blocks_faithful decls budget hacc)
    (run_blocks_annotations decls budget hacc) hlev hcov

/-- **Every file, at the bound 3**: the model is in Mathlib's `ZFSet.{3}`, and the yes is the only hypothesis. -/
theorem every_file_3 (bounds : List Nat) (decls : List Checker.Translate.FDecl) (budget levelBudget : Nat)
    (h : (checkFile bounds decls budget levelBudget).bound? = some 3) : Good 3 ZFSet.{3} decls :=
  every_file 3 ZFSet.{3} bounds decls budget levelBudget h

/-- **Every file, at the bound 4**: the model is in Mathlib's `ZFSet.{4}`, and the yes is the only hypothesis. -/
theorem every_file_4 (bounds : List Nat) (decls : List Checker.Translate.FDecl) (budget levelBudget : Nat)
    (h : (checkFile bounds decls budget levelBudget).bound? = some 4) : Good 4 ZFSet.{4} decls :=
  every_file 4 ZFSet.{4} bounds decls budget levelBudget h

/-- Bounded-chain's classes up to `N ≤ 4` in Mathlib's `ZFSet.{4}`: its instance at 4, weakened (the same membership,
the same chain of universes, fewer of its laws). -/
noncomputable abbrev classesUpTo4 (N : Nat) (h : N ≤ 4) : BoundedChain.IndLibB N ZFSet.{4} :=
  BoundedChain.IndLibB.ofLe N h (I := BoundedChain.instIndLibB4.{0})

/-- **What a yes of `proved-core verify` says**, for a file with neither an axiom nor a quotient constant: the command prints a yes by con-leche's rules for it only when this call, on the declarations that the file's records say, answers `some N`. Then
`N` is 3 or 4, and all of `Good` holds at `N` in Mathlib's `ZFSet.{4}`. The yes is the only hypothesis. What that says: the
docstring of `Good`, clause by clause; in short, the text at the top of this file. -/
theorem verify_yes (decls : List Checker.Translate.FDecl) (budget N : Nat)
    (h : (checkFile verifyBounds decls budget).bound? = some N) :
    (N = 3 ∨ N = 4) ∧ ∃ hN : N ≤ 4, @Good N ZFSet.{4} (classesUpTo4 N hN) decls := by
  have h34 : N = 3 ∨ N = 4 := by simpa [verifyBounds] using (checkFile_yes h).1
  have hN : N ≤ 4 := by omega
  exact ⟨h34, hN, @every_file N ZFSet.{4} (classesUpTo4 N hN) _ _ _ _ h⟩

/-! ## The equalities the program names -/

/-- `isEqualityShape` decides `IsEquality`. -/
theorem isEqualityShape_iff (S : IndSpec) : isEqualityShape S = true ↔ IsEquality S := by
  unfold isEqualityShape
  constructor
  · intro h
    split at h
    · rename_i A c h1 h2 h3
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨A, c, h1, h2, h3, h.1, h.2⟩
    · simp at h
  · rintro ⟨A, c, h1, h2, h3, h4, h5⟩
    simp [h1, h2, h3, h4, h5]

/-- **The names `equalityTypes` lists, which the program prints, are those of the file's types of the shape of Lean's
`Eq`**, all of them and no other: the types the equations of `FalseStatement` are stated with. -/
theorem equalityTypes_iff (decls : List Checker.Translate.FDecl) (Q : Name) :
    Q ∈ equalityTypes decls ↔ ∃ S, Decl.ind S ∈ fileDecls decls ∧ IsEquality S ∧ S.name = Q := by
  simp only [equalityTypes, List.mem_filterMap]
  constructor
  · rintro ⟨d, hd, h⟩
    split at h
    · rename_i S
      split at h
      · rename_i hs
        exact ⟨S, hd, (isEqualityShape_iff S).1 hs, by simpa using h⟩
      · simp at h
    · simp at h
  · rintro ⟨S, hS, hE, rfl⟩
    exact ⟨_, hS, by simp [(isEqualityShape_iff S).2 hE]⟩

/-- A term lifted over one binder, and the binder instantiated: the term. -/
theorem inst_liftN_one (a : Expr) : ∀ (e : Expr) (k : Nat), (e.liftN 1 k).inst a k = e
  | .bvar i, k => by
    by_cases h : i < k
    · simp [h]
    · simp [h, show ¬ i + 1 < k by omega, show i + 1 ≠ k by omega]
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .app f b, k => by simp [inst_liftN_one a f k, inst_liftN_one a b k]
  | .lam A b, k => by simp [inst_liftN_one a A k, inst_liftN_one a b (k + 1)]
  | .pi A b, k => by simp [inst_liftN_one a A k, inst_liftN_one a b (k + 1)]
  | .letE T v b, k => by simp [inst_liftN_one a T k, inst_liftN_one a v k, inst_liftN_one a b (k + 1)]

/-! ## What follows from `Good`, in the plain cases -/

namespace Good

variable {N : Nat} {V : Type w} [BoundedChain.IndLibB N V] {decls : List Checker.Translate.FDecl}

/-- What `emptyTypes` lists is an inductive type of the file, stored without a constructor. -/
theorem emptyTypes_spec (g : Good N V decls) {F : Name} (hF : F ∈ emptyTypes decls) :
    ∃ S, Decl.ind S ∈ fileDecls decls ∧ S.name = F ∧ S.ctors = [] := by
  obtain ⟨d, hd, hf⟩ := List.mem_filterMap.1 hF
  split at hf
  · rename_i t ctors recs
    split at hf
    · rename_i he
      obtain ⟨S, -, hS, t', r, h1, -, -, h2, -, -, h5, -⟩ := g.blocks _ _ _ hd
      obtain rfl : t = t' := by simpa using h1
      refine ⟨S, hS, h2.symm.trans (by simpa using hf), ?_⟩
      rw [List.isEmpty_iff.1 he] at h5
      exact List.map_eq_nil_iff.1 h5.symm
    · simp at hf
  · simp at hf

/-- `emptyTypes` misses none: a stored inductive type without a constructor is listed. -/
theorem emptyTypes_complete (g : Good N V decls) {S : IndSpec} (hS : Decl.ind S ∈ fileDecls decls) (hc : S.ctors = []) :
    S.name ∈ emptyTypes decls := by
  obtain ⟨d, hd, hx⟩ := List.mem_flatMap.1 hS
  cases d with
  | defn c v => simp [toDecls] at hx
  | thm c v => simp [toDecls] at hx
  | induct types ctors recs =>
    obtain ⟨S', hS', -, t, r, rfl, -, -, h2, -, -, h5, -⟩ := g.blocks _ _ _ hd
    rw [toDecls_ind hS', List.mem_singleton] at hx
    obtain rfl := Decl.ind.inj hx
    rw [hc] at h5
    exact List.mem_filterMap.2 ⟨_, hd, by simp [show t.ctors = [] from h5, h2]⟩

/-- **No theorem of the file states `∀ p : Prop, p`.** -/
theorem no_all (g : Good N V decls) {c : Checker.Translate.FConst} {v : Expr}
    (hm : Checker.Translate.FDecl.thm c v ∈ decls) : c.type ≠ falsehood := fun h =>
  g.no_false c v (.inl hm) (by rw [h]; exact .all)

/-- **No theorem of the file states one of the file's own types without constructors** (the names `emptyTypes` lists, the
ones the program prints), applied to all its parameters and indices, `n` of them. -/
theorem no_own_empty (g : Good N V decls) {F : Name} (hF : F ∈ emptyTypes decls) :
    ∃ n : Nat, (∃ S, Decl.ind S ∈ fileDecls decls ∧ S.name = F ∧ n = S.nP + S.nI) ∧
      ∀ (c : Checker.Translate.FConst) (v : Expr), Checker.Translate.FDecl.thm c v ∈ decls →
        ∀ (us : List Level) (as : List Expr), as.length = n → c.type ≠ .mkAppN (.const F us) as := by
  obtain ⟨S, hS, rfl, hc⟩ := g.emptyTypes_spec hF
  refine ⟨S.nP + S.nI, ⟨S, hS, rfl, rfl⟩, fun c v hm us as hl h => g.no_false c v (.inl hm) ?_⟩
  rw [h]
  exact .empty hS hc hl

/-- **No theorem of the file states a false equation between numerals**: neither `∀ P : A → Prop, P m → P n` nor, by an
equality type of the file, `m = n`, for different numerals `m`, `n` of a type of the file with the shape of Lean's `Nat`;
`Nat.zero = Nat.succ Nat.zero` for example. -/
theorem no_false_numeral_equation (g : Good N V decls) {S : IndSpec} {zero succ : Name}
    (hS : Decl.ind S ∈ fileDecls decls) (hN : IsNatural S zero succ) {m n : Nat} (hmn : m ≠ n)
    {c : Checker.Translate.FConst} {v : Expr} (hm : Checker.Translate.FDecl.thm c v ∈ decls) :
    (∀ A, c.type ≠ leibniz A (numeral zero succ m) (numeral zero succ n)) ∧
      ∀ Q, Decl.ind Q ∈ fileDecls decls → IsEquality Q → ∀ us A,
        c.type ≠ .mkAppN (.const Q.name us) [A, numeral zero succ m, numeral zero succ n] :=
  ⟨fun _ h => g.no_false c v (.inl hm) (by rw [h]; exact .leibniz (numeral_apart hS hN hmn)),
    fun _ hQ hEq _ _ h => g.no_false c v (.inl hm) (by rw [h]; exact .equality hQ hEq (numeral_apart hS hN hmn))⟩

/-- **No theorem of the file states that two members of an enumeration are equal**: the same for two different
constructors without fields of an inductive type of the file without parameters; `true = false` for example. -/
theorem no_false_member_equation (g : Good N V decls) {S : IndSpec} (hS : Decl.ind S ∈ fileDecls decls)
    (hp : S.params = []) (hs : ∀ φ, Level.eval φ S.sort ≠ 0) {j k : Nat} {d e : CtorSpec} (hd : S.ctors[j]? = some d)
    (he : S.ctors[k]? = some e) (hjk : j ≠ k) (hdf : d.fields = []) (hef : e.fields = [])
    {c : Checker.Translate.FConst} {v : Expr} (hm : Checker.Translate.FDecl.thm c v ∈ decls) :
    (∀ A, c.type ≠ leibniz A (.const d.name []) (.const e.name [])) ∧
      ∀ Q, Decl.ind Q ∈ fileDecls decls → IsEquality Q → ∀ us A,
        c.type ≠ .mkAppN (.const Q.name us) [A, .const d.name [], .const e.name []] :=
  have hab := members_apart hS hp hs hd he hjk hdf hef
  ⟨fun _ h => g.no_false c v (.inl hm) (by rw [h]; exact .leibniz hab),
    fun _ hQ hEq _ _ h => g.no_false c v (.inl hm) (by rw [h]; exact .equality hQ hEq hab)⟩

-- stated for every level oracle on purpose, here and below, as in NoProofOfFalse.lean
set_option linter.concreteInstances false in
/-- `∀ p : Prop, p` is a type, within every bound above 0. -/
theorem isType_falsehood [LevelOracle] (env : Env) : IsType env falsehood :=
  ⟨_, _, .pi .sort .refl (.bvar (A := .sort .zero) rfl) .refl, .refl⟩

set_option linter.concreteInstances false in
/-- **No closed term within the bound proves `∀ p : Prop, p`.** (The theorem of 0.5.0, over more terms: there a constant
had to be used at level values the check had listed, here at any covered ones.) -/
theorem no_proof_of_all [o : LevelOracle] (g : Good N V decls) (hN : 0 < N) (φ : Name → Nat) (t T : Expr)
    (hb : BoundedFragment.Below (Covered decls N) N φ t) (ht : Infer (fileEnv decls) [] t T) :
    ¬ DefEq (fileEnv decls) [] T falsehood :=
  g.no_proof o φ t T _ .all (isType_falsehood _) ⟨hN, trivial⟩ hb ht

set_option linter.concreteInstances false in
/-- **No closed term within the bound has a type of the file without constructors, parameters and indices** (`False`,
`Empty`), at covered level values. -/
theorem no_proof_of_own_empty [o : LevelOracle] (g : Good N V decls) {S : IndSpec} (hS : Decl.ind S ∈ fileDecls decls)
    (hc : S.ctors = []) (hp : S.params = []) (hi : S.indices = []) (φ : Name → Nat) {us : List Level}
    (hl : us.length = S.lparams.length) (hcov : Covered decls N S.name (us.map (Level.eval φ))) (t T : Expr)
    (hb : BoundedFragment.Below (Covered decls N) N φ t) (ht : Infer (fileEnv decls) [] t T) :
    ¬ DefEq (fileEnv decls) [] T (.const S.name us) := by
  have hpl : S.nest = none := toDecls_accepted_plain decls S hS
  have hf := (g.checked o).find?_of_stores hS ((mem_stores_plain hpl).2 (.inr (.inr rfl)))
  refine g.no_proof o φ t T _ (.empty (as := []) hS hc (by simp [IndSpec.nP, IndSpec.nI, hp, hi])) ?_ hcov hb ht
  refine ⟨_, S.sort.subst S.lparams us, .const hf hl, ?_⟩
  simp only [IndSpec.indInfo, IndSpec.indType, hp, hi, List.append_nil, Expr.mkPis_nil, Expr.instL_sort]
  exact .refl

set_option linter.concreteInstances false in
/-- **No constant of the file proves a false statement**: at level values 0, the type of a stored constant (a theorem's
statement, a definition's or a constructor's type) is not definitionally equal to one that is itself a type within the bound.
So a statement that only reduces to such a one is no theorem of the file either: `0 = 1` as Lean writes it, with
`OfNat.ofNat` (`BoundedFragmentLinkTests/EveryFileZeroOne.lean` carries this case out, for a file with Lean's own `Nat`, `Eq`,
`OfNat`, `OfNat.ofNat` and `instOfNatNat`), or `2 + 2 = 5` where the file's `+` makes it reduce to one. -/
theorem no_constant_proves [o : LevelOracle] (g : Good N V decls) {c : Name} {ci : ConstInfo}
    (hc : constantsOf (fileDecls decls) c ci) {E : Expr} (hF : FalseStatement (fileDecls decls) E)
    (hty : IsType (fileEnv decls) E) (hbE : BoundedFragment.Below (Covered decls N) N (fun _ => 0) E) :
    ¬ DefEq (fileEnv decls) [] (ci.type.instL ci.lparams (ci.lparams.map fun _ => .zero)) E := by
  have hcov := g.covered c ci hc
  obtain ⟨d, hd, hm⟩ := hc
  refine g.no_proof o (fun _ => 0) (.const c (ci.lparams.map fun _ => .zero)) _ E hF hty hbE ?_
    (.const ((g.checked o).find?_of_stores hd hm) (by simp))
  show Covered decls N c _
  simpa [List.map_map, Function.comp_def] using hcov

set_option linter.concreteInstances false in
/-- **Nothing is both proved and refuted.** If a closed term within the bound refutes `A`, then no closed term within the
bound has a type definitionally equal to `A`: so a file with a yes proves no statement that its own constants can refute
below the bound, whatever the statement's shape. To refute `A` is to have a type that reduces to `A → E` for a false
statement `E` that is a type within the bound: `A → False` with the file's own `False`, `A → ∀ p : Prop, p`, or
`A → Nat.zero = Nat.succ Nat.zero`. (`E.liftN 1` is `E` under the binder of `A →`. In 0.6.0 this was stated for `∀ p : Prop, p` alone.) -/
theorem consistent [o : LevelOracle] (g : Good N V decls) (φ : Name → Nat) {r R A E t T : Expr}
    (hF : FalseStatement (fileDecls decls) E) (hty : IsType (fileEnv decls) E)
    (hbE : BoundedFragment.Below (Covered decls N) N φ E)
    (hbr : BoundedFragment.Below (Covered decls N) N φ r) (hr : Infer (fileEnv decls) [] r R)
    (hR : Red (fileEnv decls) [] R (.pi A (E.liftN 1))) (hb : BoundedFragment.Below (Covered decls N) N φ t)
    (ht : Infer (fileEnv decls) [] t T) : ¬ DefEq (fileEnv decls) [] T A := fun hd =>
  g.no_proof o φ (.app r t) _ E hF hty hbE ⟨hbr, hb⟩ (.app hr hR ht hd) (by rw [inst_liftN_one]; exact .refl)

end Good

end BoundedFragmentLink
