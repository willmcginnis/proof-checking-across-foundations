/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the link package bounded-fragment/link/ 0.11.0 (first written for 0.10.0). New: the projections of an accepted file.
-/
import BoundedFragmentLink.Axioms.OneModel
import BoundedFragmentLink.Projections
import BoundedFragmentLink.Parts
import ProvedCore.SayStructure
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Subperm

/-!
# What is written for a projection has the value of the field, in a file the check says yes to

A file's `s.k` is checked as the recursor of the structure at a function that gives back field `k` (`ExportFile.Tables.TermSays.proj`). Two statements about one model `M` of the file's constants:

* `ProjectionsAreFields`: every such term over the file's constants, well typed and within the bound, has the value of field `k` of `s`, whatever the motive and the binders' types;
* `FileProjections`: **so has every term that stands for a projection record in a checked declaration of the file**: in the statement or the proof of a theorem or a definition, or in the type of an inductive type or of
  a constructor. Nothing is left to be supplied: that the record's structure is a block of the file, without indices, that the parameters are as many as it has and the binders as many as its recursor's premise
  is proved from the yes (`projection_record`), and that each part of a checked declaration is well typed where it stands (`typed_part`).

A value may be read in two ways: a projection whose type is a proposition is a proof, and all proofs have one value in the model. There the statement says that the term is a proof.
-/

namespace BoundedFragmentLink

open Fragment ProvedCore

universe w

open BoundedFragment.SetLib in
/-- **In the model `M`, a term written as the reader writes a projection is the field, or a proof**, if it is well typed, it and its context are within the bound, and its variables have values of their types. For a structure `S` of the file (one constructor `c`, no indices): the value of `s` is that of `c` at the same parameters
and some fields `vs`, at the levels the term gives, where `c` is covered, the parameters and fields being in the values of the domains of `c`'s type one after the other (`TeleFitV`); and the value of the term for `s.k` is `vs[k]`, or the term's type is a proposition there. -/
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

/-- **The terms of a file's declarations**: `t` is the statement or the proof (the type or the value) of the theorem or definition `c`, or the type of the inductive type or constructor `c`; `ps` are `c`'s level parameters.
(Not among them: a recursor's type and rules, which are compared with those that con-leche's rules make from the constructors' types; and the statements of axioms and quotient constants, which are Lean's own.) -/
inductive TermOf (fs : List Rec) : (c : Name) → (ps : List Name) → (t : Expr) → Prop
  | thmType {C V} : Rec.decl (.thm C V) ∈ fs → TermOf fs C.name C.lparams C.type
  | thmProof {C V} : Rec.decl (.thm C V) ∈ fs → TermOf fs C.name C.lparams V
  | defnType {C V} : Rec.decl (.defn C V) ∈ fs → TermOf fs C.name C.lparams C.type
  | defnValue {C V} : Rec.decl (.defn C V) ∈ fs → TermOf fs C.name C.lparams V
  | indType {X Cs Rs} : Rec.decl (.induct [X] Cs Rs) ∈ fs → TermOf fs X.c.name X.c.lparams X.c.type
  | ctorType {X Cs Rs C} : Rec.decl (.induct [X] Cs Rs) ∈ fs → C ∈ Cs → TermOf fs C.c.name C.c.lparams C.c.type

open BoundedFragment.SetLib in
/-- **In the model `M`, what stands in the file's declarations for a projection record is the field.** Take a declared constant `d` with level values `φ` it is covered at, one of its terms `t` (`TermOf`), and a part `e` of `t`
that stands for the projection record `i` of the file, `s.k`, with the values `ρ'` its variables have there. Then the record names a structure of the file with one constructor `c`; `e` is an application to a term `E` that
the file says for `s`; the value of `E` is that of `c` at levels `us`, as many as `c` has level parameters and such that `c` is covered there, and at some parameters `as` and fields `vs`, each in the value of its domain in `c`'s type (`TeleFitV`); `k` is the
number of one of these fields; and the value of `e` is `vs[k]`, or `e` is a proof there. -/
def FileProjections (N : Nat) (V : Type w) [BoundedChain.IndLibB N V] (T : ExportFile.Tables) (fs : List Rec) (M : Name → List Nat → V) : Prop :=
  letI : BoundedFragment.IndLib V := BoundedFragment.IndLib.ofIndLibB N V
    ∀ (d : Name) (ps : List Name) (t : Expr), TermOf fs d ps t → ∀ φ : Name → Nat, CoveredA fs N d (ps.map φ) →
    ∀ (ρ : Nat → V) (e : Expr) (ρ' : Nat → V), PartAt M φ t ρ e ρ' →
    ∀ i n k s : Nat, T.terms[i]? = some (.proj n k s) → T.TermSays i e →
      ∃ (S : IndSpec) (c : CtorSpec) (f E : Expr) (us : List Level) (as vs : List V),
        Decl.ind S ∈ fileDeclsA fs ∧ T.NameSays n S.name ∧ S.ctors = [c] ∧ S.indices = [] ∧ e = .app f E ∧ T.TermSays s E ∧
        as.length = S.nP ∧ vs.length = c.fields.length ∧ k < vs.length ∧ us.length = S.lparams.length ∧ CoveredA fs N c.name (us.map (Level.eval φ)) ∧
        (∀ ρ₂, BoundedFragment.TeleFitV M φ ρ₂ ((S.ctorType c).instL S.lparams us) (as ++ vs)) ∧
        BoundedFragment.interp M φ ρ' E = BoundedFragment.appList (M c.name (us.map (Level.eval φ))) (as ++ vs) ∧
        (vs[k]? = some (BoundedFragment.interp M φ ρ' e) ∨ ∃ P, P ∈ˢ BoundedFragment.SetLib.univ 0 ∧ BoundedFragment.interp M φ ρ' e ∈ˢ P)

/-! ## A projection record -/

/-- **What stands for a projection record meets the conditions of `ProjectionsAreFields`**: it is a `projectionTerm` of a block of the file with one constructor and no indices, with as many parameters as the block and as many
binders as its recursor's premise. `hb` is `GoodWith.blocks`. -/
theorem projection_record {T : ExportFile.Tables} {fs : List Rec} (h : T.DeclsSay T.decls.toList fs)
    (hb : ∀ types ctors rs, Rec.decl (.induct types ctors rs) ∈ fs → ∃ S, specOfE types ctors rs = .ok S ∧ Decl.ind S ∈ fileDeclsA fs ∧ BlockMatches types ctors rs S)
    {i n k s : Nat} {e : Expr} (hi : T.terms[i]? = some (.proj n k s)) (he : T.TermSays i e) :
    ∃ (S : IndSpec) (c : CtorSpec) (us : List Level) (params binders : List Expr) (motive E : Expr), Decl.ind S ∈ fileDeclsA fs ∧ T.NameSays n S.name ∧ S.ctors = [c] ∧ S.indices = [] ∧
      T.TermSays s E ∧ e = projectionTerm S us params motive binders k E ∧ params.length = S.nP ∧ binders.length = c.fields.length + c.recFields.length ∧ k < c.fields.length := by
  cases he with
  | @proj _ _ _ _ I np nf nb E us params motive binders h' h1 h2 h3 h4 h5 h6 =>
    rw [hi] at h'
    cases h'
    obtain ⟨S, c, hS, hn, hr, hc, hx, h7, h8, h9⟩ := ExportFile.structure_spec h hb h2
    exact ⟨S, c, us, params, binders, motive, E, hS, hn ▸ h1, hc, hx, h3, by rw [projectionTerm, hr]; rfl, h5.trans h7.symm, h6.trans h9.symm, h8 ▸ h4⟩
  | _ h' => rw [hi] at h'; cases h'

/-- Terms put in for variables leave a `projectionTerm` one. -/
theorem putIn_projectionTerm (σ : List (Nat × Expr)) (S : IndSpec) (us : List Level) (params : List Expr) (motive : Expr) (binders : List Expr) (k : Nat) (s : Expr) (hk : k < binders.length) :
    ∃ binders' : List Expr, binders'.length = binders.length ∧
      putIn σ (projectionTerm S us params motive binders k s) = projectionTerm S us (params.map (putIn σ)) (putIn σ motive) binders' k (putIn σ s) := by
  obtain ⟨bs, h1, h2⟩ := putIn_lams binders (.bvar (binders.length - 1 - k)) σ
  refine ⟨bs, h1, ?_⟩
  rw [putIn_bvar _ _ (by omega)] at h2
  rw [projectionTerm, putIn_mkAppN, putIn_const, projectionTerm, h1]
  simp [h2]

/-! ## The terms of the declarations are well typed -/

theorem below_of_ci {adm : Name → List Nat → Prop} {N : Nat} {c : Name} {ci : ConstInfo} (h : BoundedFragment.CIBelow adm N c ci) {φ : Name → Nat} (ha : adm c (ci.lparams.map φ)) :
    BoundedFragment.Below adm N φ ci.type ∧ ∀ v, ci.value? = some v → BoundedFragment.Below adm N φ v := by
  have h1 := h φ (ci.lparams.map .param) (by simp) (by rw [List.map_map]; exact ha)
  refine ⟨?_, fun v hv => ?_⟩
  · have h2 := h1.1; rwa [BoundedFragment.below_instL, Level.substVal_self] at h2
  · have h2 := h1.2.1 v hv; rwa [BoundedFragment.below_instL, Level.substVal_self] at h2

/-- Each constructor's record is the one the block was read off. -/
theorem ctor_of_block {Cs : List Checker.Translate.FCtor} {cs : List CtorSpec} (hl : Cs.length = cs.length) (hn : (cs.map (·.name)).Nodup)
    (h : ∀ c ∈ cs, ∃ cr, Cs.find? (·.c.name == c.name) = some cr) {C : Checker.Translate.FCtor} (hC : C ∈ Cs) : ∃ c ∈ cs, Cs.find? (·.c.name == c.name) = some C := by
  have h1 : cs.map (·.name) ⊆ Cs.map (·.c.name) := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    obtain ⟨cr, h2⟩ := h c hc
    exact List.mem_map.2 ⟨cr, List.mem_of_find?_eq_some h2, by simpa using List.find?_some h2⟩
  have h2 : (cs.map (·.name)).Perm (Cs.map (·.c.name)) := (List.Nodup.subperm hn h1).perm_of_length_le (by simp [hl])
  obtain ⟨c, hc, h3⟩ := List.mem_map.1 (h2.mem_iff.2 (List.mem_map.2 ⟨C, hC, rfl⟩))
  refine ⟨c, hc, ?_⟩
  obtain ⟨cr, h4⟩ := h c hc
  have h5 : cr.c.name = C.c.name := by rw [← h3]; simpa using List.find?_some h4
  rw [h4]
  exact congrArg some (List.inj_on_of_nodup_map (h2.nodup_iff.1 hn) (List.mem_of_find?_eq_some h4) hC h5)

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
    rw [toDecls_ind hS] at h2
    cases h2 with
    | cons h2 _ =>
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
      refine ⟨S, hSd, hBM, ((List.nodup_cons.1 hnd).2 |> List.nodup_cons.1).2, ⟨T, @Grows.infer classicalOracle _ _ hg _ _ _ hT⟩, fun c hc => ?_⟩
      obtain ⟨⟨T, -, hT, -⟩, -⟩ := hcs c hc
      exact ⟨T, @Grows.infer classicalOracle _ _ hgi _ _ _ hT⟩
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
      (∀ {d : Decl} {n : Name} {ci : ConstInfo}, d ∈ fileDeclsA fs → (n, ci) ∈ d.stores → (fileEnvA fs).find? n = some ci) → ProjectionsAreFields N V fs m.M := by
  letI : BoundedFragment.IndLib V := BoundedFragment.IndLib.ofIndLibB N V
  intro m hsc hE hfind S c hS hone hidx o φ us params binders motive s k hp hb' hk Γ T hi hΓ hbe ρ hsat
  have hpl := mem_fileDeclsA_ind hS
  exact @projection_value V _ o _ _ φ m hE hsc S c (hfind hS ((mem_stores_plain hpl).2 (.inr (.inr rfl)))) hpl
    (hfind hS ((mem_stores_plain hpl).2 (.inl rfl))) hone hidx us params binders motive s k hp hb' hk Γ T hi hΓ hbe ρ hsat

set_option linter.style.haveILetI false in
theorem fileProjections (N : Nat) (V : Type w) [BoundedChain.IndLibB N V] (T : ExportFile.Tables) (fs : List Rec) (hsay : T.DeclsSay T.decls.toList fs) (hok : FileOk false Env.empty fs)
    (hb : ∀ types ctors rs, Rec.decl (.induct types ctors rs) ∈ fs → ∃ S, specOfE types ctors rs = .ok S ∧ Decl.ind S ∈ fileDeclsA fs ∧ BlockMatches types ctors rs S) :
    letI : BoundedFragment.IndLib V := BoundedFragment.IndLib.ofIndLibB N V
    ∀ m : BoundedFragment.BlockModel V (CoveredA fs N) (fileEnvA fs), Env.Scoped (fileEnvA fs) → BoundedFragment.EnvBelow (CoveredA fs N) (BoundedFragment.SetLib.bound (V := V)) (fileEnvA fs) →
      BoundedFragment.DeclsBelow (CoveredA fs N) N (fileDeclsA fs) →
      (∀ {d : Decl} {n : Name} {ci : ConstInfo}, d ∈ fileDeclsA fs → (n, ci) ∈ d.stores → (fileEnvA fs).find? n = some ci) → FileProjections N V T fs m.M := by
  letI : BoundedFragment.IndLib V := BoundedFragment.IndLib.ofIndLibB N V
  intro m hsc hE hbelow hfind d ps t ht φ hφ ρ e ρ' hpart i n k s hi he
  obtain ⟨S, c, us, params, binders, motive, E, hS, hn, hc, hx, hE', rfl, hp, hbn, hk⟩ := projection_record hsay hb hi he
  obtain ⟨⟨T₀, hT⟩, hbe⟩ := termOf_typed (N := N) hok hbelow hfind ht
  obtain ⟨σ, ρ₀, Γ, T₁, h1, h2, h3, h4, h5⟩ := @typed_part V _ φ classicalOracle _ _ m.toEnvModel hE t ρ _ ρ' hpart [] ρ [] T₀ rfl hT BoundedFragment.ctxBelow_nil (hbe φ hφ) (BoundedFragment.Sat_nil m.M φ ρ)
  obtain ⟨bs, hbs, hput⟩ := putIn_projectionTerm σ S us params motive binders k E (by omega)
  rw [hput] at h2 h4
  obtain ⟨vs, hv, ⟨hul, hcov, hfit⟩, hval, hor⟩ := projectionsAreFields N V fs m hsc hE hfind S c hS hc hx classicalOracle φ us (params.map (putIn σ)) bs (putIn σ motive) (putIn σ E) k (by simpa using hp) (hbs.trans hbn) hk Γ T₁ h2 h3 h4 ρ₀ h5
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
    · exact .inr ⟨_, h, (@BoundedFragment.infer_sound V _ _ _ m.toEnvModel φ classicalOracle hE _ _ _ h2 h3 h4 ρ₀ h5).2.2.2⟩

end BoundedFragmentLink
