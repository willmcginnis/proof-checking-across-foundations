/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the link package bounded-fragment/link/ 0.8.0. New: `GoodWith ["propext"]` for a
file with the axiom, with no hypothesis, and what fails without it.
-/
import BoundedFragmentLink.Axioms.Corollaries

/-!
# A file with `propext` that `GoodWith` holds of, and files it does not hold of

The file `file`: Lean's `Iff`, Lean's `Eq`, the axiom `propext`, and `theorem use : ∀ a b : Prop, (a ↔ b) → a = b := fun a b h => propext a b h`.

* `file_good`: `GoodWith ["propext"]` at the bound 3 in `ZFSet.{3}`, a theorem with no hypothesis. con-leche's check of the two inductive
  types and of the theorem is not run by the core here: the derivations come from `typeOf`, a small type inference without any reduction,
  proved right below and evaluated by Lean's kernel. So `GoodWith` with an axiom is not a statement that never holds.
* `not_named`: with the axiom left out of the list, the statement is false; `wrong_iff_not_good`, `wrong_statement_not_good`: with an `Iff` that
  is not Lean's, or with another statement, it is false, at every bound and for every list of names.
* `oneName_not_leans`: an `Eq` whose recursor's level has the name of its own is not Lean's.
* The check's answers for these files are evaluated (`#guard`), not proved.
-/

namespace BoundedFragmentLinkTests.PropextFile

universe w

open Fragment Checker.Translate ProvedCore BoundedFragmentLink BoundedFragment

/-! ## A small type inference, without reduction -/

/-- The type of a term by con-leche's rules, where no step needs a reduction. -/
def typeOf (E : Fragment.Env) : List Expr → Expr → Option Expr
  | Γ, .bvar i => (Γ[i]?).map (·.liftN (i + 1))
  | _, .sort u => some (.sort (.succ u))
  | _, .const c ls => match E.find? c with
    | some ci => if ls.length = ci.lparams.length then some (ci.type.instL ci.lparams ls) else none
    | none => none
  | Γ, .pi A B => match typeOf E Γ A, typeOf E (A :: Γ) B with
    | some (.sort u), some (.sort v) => some (.sort (.imax u v))
    | _, _ => none
  | Γ, .lam A b => match typeOf E Γ A, typeOf E (A :: Γ) b with
    | some (.sort _), some B => some (.pi A B)
    | _, _ => none
  | Γ, .app f a => match typeOf E Γ f, typeOf E Γ a with
    | some (.pi A B), some A' => if A' = A then some (B.inst a) else none
    | _, _ => none
  | _, .letE _ _ _ => none

section

variable [o : LevelOracle]

-- stated for every level oracle on purpose, as in NoProofOfFalse.lean
set_option linter.concreteInstances false

theorem typeOf_sound {E : Fragment.Env} : ∀ {e : Expr} {Γ : List Expr} {T : Expr}, typeOf E Γ e = some T → Infer E Γ e T := by
  intro e
  induction e with
  | bvar i =>
    intro Γ T h
    simp only [typeOf, Option.map_eq_some_iff] at h
    obtain ⟨A, hA, rfl⟩ := h
    exact .bvar hA
  | sort u => intro Γ T h; cases h; exact .sort
  | const c ls =>
    intro Γ T h
    simp only [typeOf] at h
    split at h
    · rename_i ci hc
      split at h
      · rename_i hl
        cases h
        exact .const hc hl
      · cases h
    · cases h
  | app f a hf ha =>
    intro Γ T h
    simp only [typeOf] at h
    split at h
    · rename_i A B A' h1 h2
      split at h
      · rename_i he
        cases h
        subst he
        exact .app (hf h1) .refl (ha h2) .refl
      · cases h
    · cases h
  | lam A b hA hb =>
    intro Γ T h
    simp only [typeOf] at h
    split at h
    · rename_i u B h1 h2
      cases h
      exact .lam (hA h1) .refl (hb h2)
    · cases h
  | pi A B hA hB =>
    intro Γ T h
    simp only [typeOf] at h
    split at h
    · rename_i u v h1 h2
      cases h
      exact .pi (hA h1) .refl (hB h2) .refl
    · cases h
  | letE _ _ _ => intro Γ T h; cases h

/-- Has the term a sort for its type? -/
def sorted (E : Fragment.Env) (Γ : List Expr) (e : Expr) : Option Fragment.Level := match typeOf E Γ e with
  | some (.sort u) => some u
  | _ => none

theorem sorted_sound {E : Fragment.Env} {Γ : List Expr} {e : Expr} {u : Fragment.Level} (h : sorted E Γ e = some u) :
    Infer E Γ e (.sort u) := by
  unfold sorted at h
  split at h
  · rename_i v h1
    cases h
    exact typeOf_sound h1
  · cases h

theorem has_type {E : Fragment.Env} {Γ : List Expr} {e : Expr} (h : (typeOf E Γ e).isSome = true) : ∃ T, Infer E Γ e T := by
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 h
  exact ⟨T, typeOf_sound hT⟩

theorem has_sort {E : Fragment.Env} {Γ : List Expr} {e : Expr} (h : (sorted E Γ e).isSome = true) :
    ∃ T u, Infer E Γ e T ∧ Red E Γ T (.sort u) := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 h
  exact ⟨_, u, sorted_sound hu, .refl⟩

end

/-! ## The file -/

/-- The records of a block, as an export has them. -/
def block (S : IndSpec) : FDecl :=
  .induct [⟨⟨S.name, S.lparams, S.indType⟩, S.nP, S.nI, S.ctors.map (·.name)⟩]
    (S.ctors.map fun c => ⟨⟨c.name, S.lparams, S.ctorType c⟩, S.name, S.nP, c.fields.length, none, none⟩)
    [⟨⟨S.recName, S.recLparams, S.recType⟩, S.nP, 1, S.n, S.nI, S.isK, S.rules.map fun r => ⟨r.ctor, r.nfields, r.rhs⟩⟩]

abbrev I : IndSpec := iffSpec "u"
abbrev Q : IndSpec := eqSpec "u_1" "u"
/-- The axiom's record. -/
def pe : FConst := ⟨"propext", [], propextTy⟩
/-- `theorem use : ∀ a b : Prop, (a ↔ b) → a = b`. -/
def use : FConst := ⟨"use", [], propextTy⟩
/-- `fun a b h => propext a b h`. -/
def useV : Expr :=
  .lam P0 (.lam P0 (.lam (iffE (.bvar 1) (.bvar 0)) (.app (.app (.app (.const "propext" []) (.bvar 2)) (.bvar 1)) (.bvar 0))))

/-- The file. -/
def file : List Rec := [.decl (block I), .decl (block Q), .ax pe, .decl (.thm use useV)]

def okS (S : IndSpec) : Except Fail IndSpec → Bool
  | .ok s => decide (s = S)
  | .error _ => false

/-- A block's records are read back as its specification. -/
theorem spec_of {S : IndSpec} {types ctors recs} (h : okS S (specOfE types ctors recs) = true) : specOfE types ctors recs = .ok S := by
  cases h1 : specOfE types ctors recs with
  | ok s => rw [h1] at h; simp only [okS, decide_eq_true_eq] at h; rw [h]
  | error e => rw [h1] at h; simp [okS] at h

theorem stores_block {S : IndSpec} (h : ∀ types ctors recs, block S = .induct types ctors recs → specOfE types ctors recs = .ok S) :
    toDecls (block S) .accepted = [.ind S] := toDecls_ind (h _ _ _ rfl)

theorem specI : ∀ types ctors recs, block I = .induct types ctors recs → specOfE types ctors recs = .ok I := by
  intro types ctors recs h; cases h; exact spec_of (by decide +kernel)
theorem specQ : ∀ types ctors recs, block Q = .induct types ctors recs → specOfE types ctors recs = .ok Q := by
  intro types ctors recs h; cases h; exact spec_of (by decide +kernel)

/-! ## con-leche's check of the two types and the theorem -/

section

variable [o : LevelOracle]

-- as above
set_option linter.concreteInstances false

theorem eq_zero {u : Fragment.Level} (h : ∀ φ, Fragment.Level.eval φ u = 0) : LevelOracle.eq u .zero = true :=
  (LevelOracle.eq_iff _ _).2 fun φ => by rw [h φ]; rfl

abbrev E0 : Fragment.Env := Env.empty
abbrev E1 : Fragment.Env := (Decl.ind I).apply E0
abbrev E2 : Fragment.Env := (Decl.ind Q).apply E1
abbrev E3 : Fragment.Env := E2.add "propext" ⟨[], propextTy, .assumed⟩

theorem iff_ok : IndOk E0 I := by
  show I.Ok E0
  refine ⟨by decide +kernel, by decide +kernel, ⟨?_, by simp [I, iffSpec], by decide +kernel, ?_, by decide +kernel, by decide +kernel,
    fun N h => by cases h⟩, has_type (by decide +kernel), ?_, fun _ _ => by decide +kernel,
    has_type (by decide +kernel)⟩
  · intro i A h
    rcases i with _ | _ | i <;> simp [I, iffSpec] at h <;> subst h <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro c hc
    obtain rfl : c = ⟨"Iff.intro", [.ordinary (.pi (.bvar 1) (.bvar 3)), .ordinary (.pi (.bvar 1) (.bvar 1))], []⟩ := by simpa [I, iffSpec] using hc
    refine ⟨?_, ?_, rfl, by simp⟩
    · intro i f h
      rcases i with _ | _ | i <;> simp at h <;> subst h <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
    · intro i f h
      rcases i with _ | _ | i <;> simp at h <;> subst h <;> intro j g hg hr
      · rcases j with _ | j <;> simp at hg
        subst hg
        cases hr
      · simp at hg
  · intro c hc
    obtain rfl : c = ⟨"Iff.intro", [.ordinary (.pi (.bvar 1) (.bvar 3)), .ordinary (.pi (.bvar 1) (.bvar 1))], []⟩ := by simpa [I, iffSpec] using hc
    refine ⟨has_sort (by decide +kernel), ?_, ?_,
      has_type (by decide +kernel)⟩
    · intro i A h
      have hz : ∀ φ, Fragment.Level.eval φ (.imax .zero .zero) = 0 := fun φ => rfl
      rcases i with _ | _ | i
      · obtain rfl : A = .pi (.bvar 1) (.bvar 3) := by simpa [IndSpec.fieldCtx, IndSpec.fieldDom] using h.symm
        exact ⟨_, .imax .zero .zero, typeOf_sound (by decide +kernel), .refl, .inl (eq_zero fun _ => rfl), fun _ _ => .inl (eq_zero hz)⟩
      · obtain rfl : A = .pi (.bvar 1) (.bvar 1) := by simpa [IndSpec.fieldCtx, IndSpec.fieldDom] using h.symm
        exact ⟨_, .imax .zero .zero, typeOf_sound (by decide +kernel), .refl, .inl (eq_zero fun _ => rfl), fun _ _ => .inl (eq_zero hz)⟩
      · simp [IndSpec.fieldCtx] at h
    · intro i tele es h
      rcases i with _ | _ | i <;> simp at h

theorem eq_ok : IndOk E1 Q := by
  show Q.Ok E1
  refine ⟨by decide +kernel, by decide +kernel, ⟨?_, ?_, by decide +kernel, ?_, by decide +kernel, by decide +kernel,
    fun N h => by cases h⟩, has_type (by decide +kernel), ?_, fun _ _ => by decide +kernel,
    has_type (by decide +kernel)⟩
  · intro i A h
    rcases i with _ | _ | i <;> simp [Q, eqSpec] at h <;> subst h <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro i A h
    rcases i with _ | i <;> simp [Q, eqSpec] at h
    subst h
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro c hc
    obtain rfl : c = ⟨"Eq.refl", [], [.bvar 0]⟩ := by simpa [Q, eqSpec] using hc
    refine ⟨by simp, by simp, rfl, ?_⟩
    intro e he
    obtain rfl : e = .bvar 0 := by simpa using he
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro c hc
    obtain rfl : c = ⟨"Eq.refl", [], [.bvar 0]⟩ := by simpa [Q, eqSpec] using hc
    exact ⟨has_sort (by decide +kernel), by simp [IndSpec.fieldCtx], by simp,
      has_type (by decide +kernel)⟩

theorem use_ok : ThmOk E3 "use" ⟨[], propextTy, .assumed⟩ useV := by
  have h1 := sorted_sound (E := E3) (Γ := []) (e := propextTy) (u := (sorted E3 [] propextTy).get (by decide +kernel)) (by simp)
  refine ⟨rfl, ⟨by decide +kernel, ⟨_, _, h1, .refl⟩, ⟨useV, propextTy, rfl, typeOf_sound (by decide +kernel), .refl, by decide +kernel⟩,
    by decide +kernel⟩, ⟨_, _, h1, .refl, eq_zero ?_⟩⟩
  rw [show (sorted E3 [] propextTy).get (by decide +kernel) =
    .imax (.succ .zero) (.imax (.succ .zero) (.imax .zero .zero)) by decide +kernel]
  intro φ
  rfl

end

theorem matches_block {S : IndSpec} (hn : S.nest = none) (hc : ∀ c ∈ S.ctors, ∀ d ∈ S.ctors, d.name = c.name → d = c)
    (ha : annConsumedRec S = []) : ∀ types ctors recs, block S = .induct types ctors recs → BlockMatches types ctors recs S := by
  intro types ctors recs h
  cases h
  refine (BlockMatches_iff_exact ha).2 ⟨_, _, rfl, rfl, hn, rfl, rfl, rfl, rfl, by simp, fun c hcm => ?_, rfl, rfl, rfl, rfl, ?_⟩
  · have key : ∀ l : List CtorSpec, c ∈ l → (∀ d ∈ l, d.name = c.name → d = c) →
        (l.map fun c : CtorSpec => (⟨⟨c.name, S.lparams, S.ctorType c⟩, S.name, S.nP, c.fields.length, none, none⟩ : FCtor)).find?
          (·.c.name == c.name) = some ⟨⟨c.name, S.lparams, S.ctorType c⟩, S.name, S.nP, c.fields.length, none, none⟩ := by
      intro l
      induction l with
      | nil => intro h _; cases h
      | cons d l ih =>
        intro h hd
        rw [List.map_cons, List.find?_cons]
        by_cases he : d.name = c.name
        · obtain rfl := hd d List.mem_cons_self he
          simp
        · have hb : (d.name == c.name) = false := by simpa using he
          simp only [hb]
          refine ih ?_ fun d' hd' => hd d' (List.mem_cons_of_mem _ hd')
          rcases List.mem_cons.1 h with rfl | h
          · exact absurd rfl he
          · exact h
    exact ⟨_, key S.ctors hcm (hc c hcm), rfl, rfl⟩
  · rw [List.map_map]
    rfl

/-- **Every record of the file is accepted where it stands.** -/
theorem file_ok : FileOk false Env.empty file := by
  have cons1 : ∀ (o : LevelOracle) (E : Fragment.Env) (d : Decl), @Decl.Ok o E d → @Checks o E [d] := fun o E d h => .cons h .nil
  refine .cons (f := .decl (block I)) ⟨fun o => ?_, ⟨I, specI _ _ _ rfl, matches_block rfl (by decide +kernel) (by decide +kernel) _ _ _ rfl⟩,
      ⟨⟨I, specI _ _ _ rfl, by rw [show annConsumedRec I = [] by decide +kernel]; simp⟩, by decide +kernel⟩, fun h => by cases h⟩ ?_
  · rw [stores_block specI]; exact cons1 o _ _ (@iff_ok o)
  rw [show recDecls (.decl (block I)) = [.ind I] from stores_block specI]
  refine .cons (f := .decl (block Q)) ⟨fun o => ?_, ⟨Q, specQ _ _ _ rfl, matches_block rfl (by decide +kernel) (by decide +kernel) _ _ _ rfl⟩,
      ⟨⟨Q, specQ _ _ _ rfl, by rw [show annConsumedRec Q = [] by decide +kernel]; simp⟩, by decide +kernel⟩, fun h => by cases h⟩ ?_
  · rw [stores_block specQ]; exact cons1 o _ _ (@eq_ok o)
  rw [show recDecls (.decl (block Q)) = [.ind Q] from stores_block specQ]
  refine .cons (f := .ax pe) (givenB_iff.1 (by decide +kernel)) ?_
  exact .cons (f := .decl (.thm use useV)) ⟨fun o => cons1 o _ _ (@use_ok o), trivial, by simp only [AnnOk]; decide +kernel, fun h => by cases h⟩ .nil

theorem fileDecls_file : fileDeclsA file =
    [.ind I, .ind Q, .defn "propext" ⟨[], propextTy, .assumed⟩, .thm "use" ⟨[], propextTy, .assumed⟩ useV] := by
  show toDecls (block I) .accepted ++ (toDecls (block Q) .accepted ++ _) = _
  rw [stores_block specI, stores_block specQ]
  rfl

/-- The level values the file reaches from 0. -/
def pairs : List (Name × List Nat) :=
  LevelSearch.pairs 1000 [.ind I, .ind Q, .defn "propext" ⟨[], propextTy, .assumed⟩, .thm "use" ⟨[], propextTy, .assumed⟩ useV]
    (LevelSearch.sums [.ind I, .ind Q, .defn "propext" ⟨[], propextTy, .assumed⟩, .thm "use" ⟨[], propextTy, .assumed⟩ useV])

/-- **`GoodWith` for a file with the axiom, with no hypothesis.** -/
theorem file_good : GoodWith ["propext"] 3 ZFSet.{3} file :=
  goodWith_of_fileOk 3 ZFSet.{3} file pairs file_ok (by rw [fileDecls_file]; decide +kernel) (by rw [fileDecls_file]; decide +kernel)

/-- No closed term within the bound proves `∀ p : Prop, p` in it, with the axiom at hand. -/
theorem file_no_proof_of_all (o : LevelOracle) (φ : Name → Nat) (t T : Expr) (hb : Below (CoveredA file 3) 3 φ t)
    (ht : @Infer o (fileEnvA file) [] t T) : ¬ @DefEq o (fileEnvA file) [] T falsehood :=
  file_good.no_proof o φ t T _ .all (@Good.isType_falsehood o _) ⟨show 0 < 3 by decide, trivial⟩ hb ht

/-! ## What fails -/

section

variable {names : List Name} {N : Nat} {V : Type w} [BoundedChain.IndLibB N V]

/-- A list that does not name the axiom. -/
theorem not_named : ¬ GoodWith [] N V file := fun g => by cases g.named

/-- An `Iff` with one field, `a → b`: with it the statement of `propext` is false (`verify-tests/propext_files.py`, `iff-one-field`). -/
def I1 : IndSpec := { iffSpec "u" with ctors := [⟨"Iff.intro", [.ordinary (.pi (.bvar 1) (.bvar 1))], []⟩] }
def wrongIff : List Rec := [.decl (block I1), .decl (block Q), .ax pe]
/-- `axiom propext : ∀ a b : Prop, a = b`. -/
def wrongStatement : List Rec := [.decl (block I), .decl (block Q), .ax ⟨"propext", [], .pi P0 (.pi P0 (eqE (.succ .zero) P0 (.bvar 1) (.bvar 0)))⟩]

theorem wrong_statement_not_good : ¬ GoodWith names N V wrongStatement := fun g => by
  rcases (g.axioms [.decl (block I), .decl (block Q)] _ [] rfl).one with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · revert h; decide +kernel
  · revert h; decide
  · revert h; decide

theorem wrong_iff_not_good : ¬ GoodWith names N V wrongIff := fun g => by
  have h := g.axioms [.decl (block I1), .decl (block Q)] _ [] rfl
  have h1 := givenB_iff.2 h
  have h2 : fileEnvA [.decl (block I1), .decl (block Q)] = applyAll [.ind I1, .ind Q] Env.empty := by
    show applyAll (toDecls (block I1) .accepted ++ (toDecls (block Q) .accepted ++ [])) _ = _
    rw [stores_block (S := I1) (by intro types ctors recs h; cases h; exact spec_of (by decide +kernel)), stores_block specQ]
    rfl
  rw [h2] at h1
  revert h1
  decide +kernel

end

/-- An environment whose `Eq` has one name for its level and its recursor's (no checked file ends in one). -/
def oneName : Fragment.Env := (Decl.ind (eqSpec "u" "u")).apply Env.empty

/-- **It is not Lean's `Eq`**, though stored whole as that specification: the two names have to differ. -/
theorem oneName_not_leans : StoredBlock oneName (eqSpec "u" "u") ∧ ¬ LeansEq oneName := by
  refine ⟨by decide +kernel, fun h => ?_⟩
  have h1 := leansEqB_iff.2 h
  revert h1
  decide +kernel

/-! ## The check's answers (evaluated, not proved) -/

#guard (checkFileA verifyBounds file 100000 1000).bound? == some 3
#guard (checkFileA verifyBounds file 100000 1000).given == ["propext"]
#guard (checkFileA verifyBounds wrongIff 100000 1000).bound? == none
#guard (checkFileA verifyBounds wrongStatement 100000 1000).bound? == none
-- the axiom twice; the axiom before Eq; the theorem before the axiom
#guard (checkFileA verifyBounds (file.take 3 ++ [.ax pe]) 100000 1000).bound? == none
#guard (checkFileA verifyBounds [.decl (block I), .ax pe, .decl (block Q)] 100000 1000).bound? == none
#guard (checkFileA verifyBounds [.decl (block I), .decl (block Q), .decl (.thm use useV), .ax pe] 100000 1000).bound? == none

end BoundedFragmentLinkTests.PropextFile

#print axioms BoundedFragmentLinkTests.PropextFile.file_good
#print axioms BoundedFragmentLinkTests.PropextFile.wrong_iff_not_good
