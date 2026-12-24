/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the link package bounded-fragment/link/ 0.9.0. New: what follows from `GoodWith` in
the plain cases, for the words `proved-core verify` prints of a file with axioms or quotient constants.
-/
import BoundedFragmentLink.Axioms.GoodWith

/-!
# What follows from `GoodWith`

The theorems `EveryFile.lean` draws from `Good`, for a file with the given constants `names`: no theorem of it states `∀ p : Prop, p`, one of its own types
without constructors, or a false equation between numerals; no constant of it, a given one included, proves a false statement that is a type within the bound; and within the bound, at one
choice of level values, no statement is both proved and refuted by closed terms (`consistent`). And `axioms_hold`: each axiom's statement has a member in the model. `axiom_names`: each is one of Lean's three.

The program names a file's empty types and its equalities with `emptyTypes` and `equalityTypes`, of its declarations (`declsOf`).
-/

namespace BoundedFragmentLink

open Fragment ProvedCore

universe w

/-- What a file's declarations store, its given constants left out, holds the same inductive types. -/
theorem mem_fileDecls_declsOf {fs : List Rec} {S : IndSpec} : Decl.ind S ∈ fileDecls (declsOf fs) ↔ Decl.ind S ∈ fileDeclsA fs := by
  simp only [fileDecls, fileDeclsA, declsOf, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨d, ⟨f, hf, h⟩, hS⟩
    cases f with
    | decl d' => exact ⟨_, hf, by cases h; exact hS⟩
    | ax c => cases h
    | quot cs => cases h
  · rintro ⟨f, hf, hS⟩
    cases f with
    | decl d => exact ⟨d, ⟨_, hf, rfl⟩, hS⟩
    | ax c => simp [recDecls] at hS
    | quot cs => obtain ⟨p, -, hp⟩ := List.mem_map.1 hS; cases hp

theorem mem_declsOf {fs : List Rec} {d : Checker.Translate.FDecl} : d ∈ declsOf fs ↔ Rec.decl d ∈ fs := by
  simp only [declsOf, List.mem_filterMap]
  constructor
  · rintro ⟨f, hf, h⟩
    cases f with
    | decl d' => cases h; exact hf
    | ax c => cases h
    | quot cs => cases h
  · exact fun h => ⟨_, h, rfl⟩

/-- The names `equalityTypes` lists for a file with axioms are those of its types of the shape of Lean's `Eq`, all of them and no other. -/
theorem equalityTypes_iffA (fs : List Rec) (Q : Name) :
    Q ∈ equalityTypes (declsOf fs) ↔ ∃ S, Decl.ind S ∈ fileDeclsA fs ∧ IsEquality S ∧ S.name = Q := by
  rw [equalityTypes_iff]
  simp only [mem_fileDecls_declsOf]

namespace GoodWith

variable {names : List Name} {N : Nat} {V : Type w} [BoundedChain.IndLibB N V] {fs : List Rec}

/-- **The file as one list**: its declarations pass con-leche's check, one after another from the empty environment, but for the given constants, and
those are Lean's own. -/
theorem checksGiven (g : GoodWith names N V fs) (o : LevelOracle) : @BoundedFragment.ChecksGiven o false Env.empty (fileDeclsA fs) := by
  have key : ∀ (rest before : List Rec), fs = before ++ rest →
      @BoundedFragment.ChecksGiven o (hasQuot before) (fileEnvA before) (fileDeclsA rest) := by
    intro rest
    induction rest with
    | nil => intro _ _; exact .nil
    | cons f rest ih =>
      intro before h
      have h1 := ih (before ++ [f]) (by rw [h]; simp)
      rw [fileEnvA, fileDeclsA_append, applyAll_append, fileDeclsA_cons f [], hasQuot_append] at h1
      rw [fileDeclsA_cons]
      have h2 : recDecls f ++ fileDeclsA [] = recDecls f := List.append_nil _
      have h3 : hasQuot [f] = f.isQuot := by simp [hasQuot]
      rw [h2, h3] at h1
      cases f with
      | decl d => exact .of_checks_append (g.checked o before d rest h) (g.own_names before d rest h) (by simpa [Rec.isQuot] using h1)
      | ax c => exact .given (g.axioms before c rest h) (by rw [show recDecls (.ax c) = [_] from rfl, isQuotBlock_one]; exact h1)
      | quot cs => exact .given (g.quotients before cs rest h).2 (by rw [show recDecls (.quot cs) = BoundedFragment.quotBlock from rfl, isQuotBlock_block]; exact h1)
  exact key fs [] rfl

/-- **Each axiom of the file is one of Lean's three**, and it is named. -/
theorem axiom_names (g : GoodWith names N V fs) {c : Checker.Translate.FConst} (hc : Rec.ax c ∈ fs) :
    c.name ∈ names ∧ c.name ∈ coveredAxioms := by
  obtain ⟨before, after, h⟩ := List.append_of_mem hc
  refine ⟨by rw [g.named]; exact List.mem_flatMap.2 ⟨_, hc, List.mem_singleton_self _⟩, ?_⟩
  rcases (g.axioms before c after h).one with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> decide

/-- **Each axiom's statement holds in the model**: the axiom's set is a member of it, at all level values the axiom is covered at; level values 0
are among them. -/
theorem axioms_hold (g : GoodWith names N V fs) : ∃ M : Name → List Nat → V,
    @BoundedFragment.IsModel V (BoundedFragment.IndLib.ofIndLibB N V).toSetLib (CoveredA fs N) M (constantsOf (fileDeclsA fs)) ∧
      ∀ c, Rec.ax c ∈ fs → CoveredA fs N c.name (c.lparams.map fun _ => 0) ∧ ∀ vs, vs.length = c.lparams.length → CoveredA fs N c.name vs →
        ∃ x, @BoundedFragment.SetLib.Mem V (BoundedFragment.IndLib.ofIndLibB N V).toSetLib x
        (@BoundedFragment.interp V (BoundedFragment.IndLib.ofIndLibB N V).toSetLib M (valOf c.lparams vs)
          (@BoundedFragment.base V (BoundedFragment.IndLib.ofIndLibB N V).toSetLib) c.type) := by
  obtain ⟨M, hM, -⟩ := g.model
  refine ⟨M, hM, fun c hc => ?_⟩
  have hst : constantsOf (fileDeclsA fs) c.name (axInfo c) :=
    ⟨.defn c.name (axInfo c), List.mem_flatMap.2 ⟨_, hc, by simp [recDecls]⟩, by simp [Decl.stores, Decl.apply, Env.add]⟩
  exact ⟨g.covered _ _ hst, fun vs hl hvs => ⟨M c.name vs, (hM _ _ hst vs hl hvs).1⟩⟩

/-- **An axiom or a quotient constant is covered at level values below the bound and at no others**: with `covered_given`, exactly there. -/
theorem covered_given_only (g : GoodWith names N V fs) {f : Rec} (hf : f ∈ fs) {c : Checker.Translate.FConst} (hc : c ∈ givenConsts f) {vs : List Nat}
    (hl : vs.length = c.lparams.length) (h : CoveredA fs N c.name vs) : ∀ v ∈ vs, v < N := by
  obtain ⟨before, after, hfs⟩ := List.append_of_mem hf
  have one : ∀ {n : Name} {ci : ConstInfo} {T : Expr}, Decl.defn n ci ∈ fileDeclsA fs → ci.lparams = ["u"] → ci.type = .pi (.sort (.param "u")) T →
      vs.length = ci.lparams.length → CoveredA fs N n vs → ∀ v ∈ vs, v < N := by
    intro n ci T hd hp hT hl h
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 (hl.trans (congrArg List.length hp))
    exact List.forall_mem_singleton.2 (lt_of_staysBelow hd hp hT h)
  cases f with
  | decl d => cases hc
  | quot cs =>
    have hq : ∀ p ∈ quotStores, Decl.defn p.1 p.2 ∈ fileDeclsA fs := fun p hp =>
      List.mem_flatMap.2 ⟨_, hf, List.mem_map.2 ⟨p, hp, rfl⟩⟩
    have h3 : c ∈ leansQuot := (g.quotients before cs after hfs).1 ▸ hc
    simp only [leansQuot, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h3
    rcases h3 with rfl | rfl | rfl | rfl
    · exact one (hq ("Quot", quotCI) (by simp [quotStores])) rfl rfl hl h
    · exact one (hq ("Quot.mk", mkCI) (by simp [quotStores])) rfl rfl hl h
    · obtain ⟨n, v, rfl⟩ : ∃ n v, vs = [n, v] := match vs, hl with | [n, v], _ => ⟨n, v, rfl⟩
      have h4 := lt_of_staysBelow_lift (hq ("Quot.lift", liftCI) (by simp [quotStores])) h
      simpa using h4
    · exact one (hq ("Quot.ind", indCI) (by simp [quotStores])) rfl rfl hl h
  | ax c' =>
    obtain rfl := List.mem_singleton.1 hc
    have hd : Decl.defn c.name (axInfo c) ∈ fileDeclsA fs := List.mem_flatMap.2 ⟨_, hf, List.mem_singleton_self _⟩
    have h3 := (g.axioms before c after hfs).one
    change vs.length = (axInfo c).lparams.length at hl
    generalize c.name = m at hd h3 h
    change m = _ ∧ axInfo c = _ ∨ m = _ ∧ axInfo c = _ ∨ m = _ ∧ axInfo c = _ at h3
    generalize axInfo c = ci at hd h3 hl
    rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain rfl := List.eq_nil_of_length_eq_zero (hl.trans rfl)
      simp
    · exact one hd rfl rfl hl h
    · exact one hd rfl rfl hl h

/-- **Each axiom's statement holds in the model at every level value below the bound**: `Quot.sound` and `Classical.choice` at the levels `0, …, N - 1` of the
type they speak of, `propext`, which has no level parameter, as it stands. -/
theorem axioms_hold_below (g : GoodWith names N V fs) : ∃ M : Name → List Nat → V,
    @BoundedFragment.IsModel V (BoundedFragment.IndLib.ofIndLibB N V).toSetLib (CoveredA fs N) M (constantsOf (fileDeclsA fs)) ∧
      ∀ c, Rec.ax c ∈ fs → ∀ vs : List Nat, vs.length = c.lparams.length → (∀ v ∈ vs, v < N) →
        ∃ x, @BoundedFragment.SetLib.Mem V (BoundedFragment.IndLib.ofIndLibB N V).toSetLib x
        (@BoundedFragment.interp V (BoundedFragment.IndLib.ofIndLibB N V).toSetLib M (valOf c.lparams vs)
          (@BoundedFragment.base V (BoundedFragment.IndLib.ofIndLibB N V).toSetLib) c.type) := by
  obtain ⟨M, hM, h⟩ := g.axioms_hold
  exact ⟨M, hM, fun c hc vs hl hvs => (h c hc).2 vs hl (g.covered_given _ hc c (List.mem_singleton_self _) vs hl hvs)⟩

/-- **`Quot.lift f h (Quot.mk r a) = f a` in the model, at all levels `n`, `v` below the bound** of the two types: `LiftComputes` without a word about
what is covered. -/
theorem lift_computes_below (g : GoodWith names N V fs) (hq : hasQuot fs = true) :
    letI := BoundedFragment.IndLib.ofIndLibB N V
    ∃ M : Name → List Nat → V, BoundedFragment.IsModel V (CoveredA fs N) M (constantsOf (fileDeclsA fs)) ∧
      ∀ (n v : Nat) (A r B f h a : V), n < N → v < N →
        BoundedFragment.TeleFitV M (valOf ["u", "v"] [n, v]) BoundedFragment.base liftCI.type [A, r, B, f, h] → BoundedFragment.SetLib.Mem a A →
        BoundedFragment.appList (M "Quot.lift" [n, v]) [A, r, B, f, h, BoundedFragment.appList (M "Quot.mk" [n]) [A, r, a]] = BoundedFragment.SetLib.app f a := by
  obtain ⟨M, hM, hL, -⟩ := g.model
  refine ⟨M, hM, fun n v A r B f h a hn hv ht ha => ?_⟩
  obtain ⟨f', hf, hq'⟩ := List.any_eq_true.1 hq
  cases f' with
  | quot cs =>
    obtain ⟨before, after, hfs⟩ := List.append_of_mem hf
    have h1 := g.covered_given _ hf ⟨"Quot.lift", liftCI.lparams, liftCI.type⟩ (by
      show _ ∈ cs
      rw [(g.quotients before cs after hfs).1]
      simp [leansQuot]) [n, v] rfl (by simp [hn, hv])
    exact hL hq n v A r B f h a h1 (g.covered_lift hq n v h1) ht ha
  | _ => cases hq'

/-- What `emptyTypes` lists is an inductive type of the file, stored without a constructor. -/
theorem emptyTypes_spec (g : GoodWith names N V fs) {F : Name} (hF : F ∈ emptyTypes (declsOf fs)) :
    ∃ S, Decl.ind S ∈ fileDeclsA fs ∧ S.name = F ∧ S.ctors = [] := by
  obtain ⟨d, hd, hf⟩ := List.mem_filterMap.1 hF
  split at hf
  · rename_i t ctors recs
    split at hf
    · rename_i he
      obtain ⟨S, -, hS, t', r, h1, -, -, h2, -, -, h5, -⟩ := g.blocks _ _ _ (mem_declsOf.1 hd)
      obtain rfl : t = t' := by simpa using h1
      refine ⟨S, hS, h2.symm.trans (by simpa using hf), ?_⟩
      rw [List.isEmpty_iff.1 he] at h5
      exact List.map_eq_nil_iff.1 h5.symm
    · simp at hf
  · simp at hf

/-- **No theorem of the file states `∀ p : Prop, p`.** -/
theorem no_all (g : GoodWith names N V fs) {c : Checker.Translate.FConst} {v : Expr} (hm : Rec.decl (.thm c v) ∈ fs) : c.type ≠ falsehood :=
  fun h => g.no_false c v (.inl hm) (by rw [h]; exact .all)

/-- **No theorem of the file states one of the file's own types without constructors** (the names `emptyTypes` lists), applied to all its
parameters and indices, `n` of them. -/
theorem no_own_empty (g : GoodWith names N V fs) {F : Name} (hF : F ∈ emptyTypes (declsOf fs)) :
    ∃ n : Nat, (∃ S, Decl.ind S ∈ fileDeclsA fs ∧ S.name = F ∧ n = S.nP + S.nI) ∧
      ∀ (c : Checker.Translate.FConst) (v : Expr), Rec.decl (.thm c v) ∈ fs →
        ∀ (us : List Level) (as : List Expr), as.length = n → c.type ≠ .mkAppN (.const F us) as := by
  obtain ⟨S, hS, rfl, hc⟩ := g.emptyTypes_spec hF
  refine ⟨S.nP + S.nI, ⟨S, hS, rfl, rfl⟩, fun c v hm us as hl h => g.no_false c v (.inl hm) ?_⟩
  rw [h]
  exact .empty hS hc hl

/-- **No theorem of the file states a false equation between numerals**: neither `∀ P : A → Prop, P m → P n` nor, by an equality type of the
file, `m = n`, for different numerals of a type of the file with the shape of Lean's `Nat`. -/
theorem no_false_numeral_equation (g : GoodWith names N V fs) {S : IndSpec} {zero succ : Name} (hS : Decl.ind S ∈ fileDeclsA fs)
    (hN : IsNatural S zero succ) {m n : Nat} (hmn : m ≠ n) {c : Checker.Translate.FConst} {v : Expr} (hm : Rec.decl (.thm c v) ∈ fs) :
    (∀ A, c.type ≠ leibniz A (numeral zero succ m) (numeral zero succ n)) ∧
      ∀ Q, Decl.ind Q ∈ fileDeclsA fs → IsEquality Q → ∀ us A,
        c.type ≠ .mkAppN (.const Q.name us) [A, numeral zero succ m, numeral zero succ n] :=
  ⟨fun _ h => g.no_false c v (.inl hm) (by rw [h]; exact .leibniz (numeral_apart hS hN hmn)),
    fun _ hQ hEq _ _ h => g.no_false c v (.inl hm) (by rw [h]; exact .equality hQ hEq (numeral_apart hS hN hmn))⟩

-- stated for every level oracle on purpose, here and below, as in EveryFile.lean
set_option linter.concreteInstances false in
/-- **No constant of the file proves a false statement**, an axiom of it neither: at level values 0, the type of a stored constant is not
definitionally equal to a false statement that is itself a type within the bound. -/
theorem no_constant_proves [o : LevelOracle] (g : GoodWith names N V fs) {c : Name} {ci : ConstInfo} (hc : constantsOf (fileDeclsA fs) c ci)
    {E : Expr} (hF : FalseStatement (fileDeclsA fs) E) (hty : IsType (fileEnvA fs) E)
    (hbE : BoundedFragment.Below (CoveredA fs N) N (fun _ => 0) E) :
    ¬ DefEq (fileEnvA fs) [] (ci.type.instL ci.lparams (ci.lparams.map fun _ => .zero)) E := by
  have hcov := g.covered c ci hc
  obtain ⟨d, hd, hm⟩ := hc
  refine g.no_proof o (fun _ => 0) (.const c (ci.lparams.map fun _ => .zero)) _ E hF hty hbE ?_
    (.const ((g.checksGiven o).find?_of_stores hd hm) (by simp))
  show CoveredA fs N c _
  simpa [List.map_map, Function.comp_def] using hcov

set_option linter.concreteInstances false in
/-- **No statement `A` is both proved and refuted within the bound**, with the file's axioms, by closed terms `t` of `A` and `r` of `A → E`, both within the bound at the same level values `φ`, where `E` is a false statement that is a type within the bound at them: `Good.consistent`, for a file with axioms. -/
theorem consistent [o : LevelOracle] (g : GoodWith names N V fs) (φ : Name → Nat) {r R A E t T : Expr}
    (hF : FalseStatement (fileDeclsA fs) E) (hty : IsType (fileEnvA fs) E) (hbE : BoundedFragment.Below (CoveredA fs N) N φ E)
    (hbr : BoundedFragment.Below (CoveredA fs N) N φ r) (hr : Infer (fileEnvA fs) [] r R)
    (hR : Red (fileEnvA fs) [] R (.pi A (E.liftN 1))) (hb : BoundedFragment.Below (CoveredA fs N) N φ t)
    (ht : Infer (fileEnvA fs) [] t T) : ¬ DefEq (fileEnvA fs) [] T A := fun hd =>
  g.no_proof o φ (.app r t) _ E hF hty hbE ⟨hbr, hb⟩ (.app hr hR ht hd) (by rw [inst_liftN_one]; exact .refl)

end GoodWith

end BoundedFragmentLink
