/-
SPDX-License-Identifier: Apache-2.0
Copied from con-leche (github.com/leanprover/con-leche), whitepaper/Fragment/InstallInd.lean at commit
4d3983423b57b7aa127118e1677517e5b40b959e,
Apache License 2.0, a copy in zf-stages/LICENSE-con-leche;
by way of bounded-fragment 0.1.0 (bounded-fragment/BoundedFragment/InstallInd.lean); part of zf-stages 0.1.0.
CHANGED: classic file in namespace ZfStages, over the stage interface; class-free names are imported from the unchanged
`Fragment.InstallInd`, `Fragment.InstallScope`. The section takes the shape of the stored syntax: `hE : EnvShape env` and
`hD : DeclShape (.ind S)`. The generated types are read through `infer_sound` and `type_sound` as well-denoted types, never
as members of a sort. `univ_of_sort_of`, `univ_of_sort` (a domain is a member of the universe its sort names) ask that
the domain is a value (`Val`); new beside them: `typeSem_of_sort_of`, which asks `Typ` and says what holds of every domain.
`ordinary_univ` says that membership of a `Val` domain, and of every domain that it is a truth value where its sort is
zero, which is all `uniq_of` reads. `domsBounded_of` speaks of ordinary fields, whose domains are values above a
proposition (`FieldsShape`). `reader₃`, `reader₂` ask no more than the checker's verdict; `readerF` asks that the family is
one of types. Every other statement is con-leche's text.
-/

import ZfStages.InstallRead1
import ZfStages.InstallRead3
import Fragment.InstallScope
import Fragment.InstallInd

/-!
# Installing an inductive block, part 1: the block's model and the
types of its constants

From the checker's verdict `IndOk env S` (`Decl.lean`) and a model of
`env`: the final assignment `M₃` (`IndSem.lean`) is a reader of the
block at every valuation; the environments holding the former, then
the constructors, have models at `M₃`; the two facts the constructor
checks supply beyond the types' invariants — the universe bound on the
fields at every family of the universe (`domsBounded_of`: the
checker's sort facts, read in a model in which the former denotes the
one-fibre family, a family of types, `mIndF`; every other family by
`domsBounded_of_fam`) and, under the subsingleton criterion, the uniqueness
of decodings (`uniq_of`) — and the three `type_ok` laws: the former's set is in
its type (`type_ok_ind`), each constructor's in its (`type_ok_ctor`),
the recursor's in its (`type_ok_rec`: the recursor's typing,
`recSem_mem`, or at a proposition the motive's inhabitation,
`motive_inhabited`, through the recursor's context read in both the
block's own reader and the final one).
-/

namespace ZfStages
open Fragment
open ZfStages.SetLib ZfStages.IndLib

universe u

variable {V : Type u} [IndLib V] [LevelOracle]

namespace IndSpec
open Fragment.IndSpec

variable {env : Env} {S : IndSpec}

/-! ## The setting

Class-free, so not copied (imported from the unchanged `Fragment.InstallInd`, `Fragment.InstallScope`): what the
checker's verdict `S.Ok env` says of names (`Ok.fresh`, `Ok.scoped`, `Ok.nodup_ctors`, `Ok.ctorOf?_name`, …),
`noCont_of_plain`, `lparams_map_substVal`, `fieldCtx_drop`, `noRecDep`, `large_of_q_false`, `recVal_agree`,
`block_levels_eq`, `recAgree_of`. -/

/-- The final assignment agrees with the old one on the stored
constants. -/
theorem agree_M₃ (hok : S.Ok env) (M : Name → List Nat → V) : AgreeOn env M (IndSpec.M₃ (S := S) M) := by
  intro n hn ls
  have hne : ∀ x ∈ S.name :: S.recName :: S.ctors.map (·.name), n ≠ x := by
    intro x hx h
    subst h
    rw [hok.fresh n hx] at hn
    simp at hn
  simp only [M₃, M₂, M₁, M₁F]
  rw [ite_eq_right (hne _ (by simp))]
  rw [S.ctorOf?_none fun c hc h => hne c.name
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c, hc, rfl⟩))) h.symm]
  rw [ite_eq_right (hne _ (by simp))]

/-- The final assignment reads the former and the constructors. -/
theorem reader₃ (hok : S.Ok env) (M : Name → List Nat → V) (φ : Name → Nat) :
    IndSpec.Reader₂ (S := S) (env := env) M φ (IndSpec.M₃ (S := S) M) φ where
  R :=
    { agree := agree_M₃ hok M
      fam := fun ls' => by
        simp [M₃, M₂, M₁, M₁F, hok.name_ne_rec, hok.ctorOf?_name]
      val := fun _ _ => rfl
      adm := fun ps is _ _ => IndSpec.adm_Fam S M _ ps is
      bdd := ⟨_, fun ps is => IndSpec.Fam_mem_univ S M _ ps is⟩ }
  ctor := fun j c hc ls' => by
    simp [M₃, M₂, hok.ctor_ne_rec hc, S.ctorOf?_of_getElem? hok.nodup_ctors hc]

/-- The model with the former, as a reader of the constructors' sets
too (it does not read them, but the reader structure asks). -/
theorem reader₂ (hok : S.Ok env) (M : Name → List Nat → V) (φ : Name → Nat)
    {φ' : Name → Nat} (hφ : ∀ n ∈ S.lparams, φ' n = φ n) :
    IndSpec.Reader₂ (S := S) (env := env) M φ (IndSpec.M₂ (S := S) M) φ' where
  R :=
    { agree := fun n hn ls => by
        have h₃ := agree_M₃ hok M n hn ls
        simp only [M₃] at h₃
        have hne : n ≠ S.recName := fun h => by
          subst h; rw [hok.fresh _ (by simp)] at hn; simp at hn
        rwa [ite_eq_right hne] at h₃
      fam := fun ls' => by
        simp [M₂, M₁, M₁F, hok.ctorOf?_name]
      val := hφ
      adm := fun ps is _ _ => IndSpec.adm_Fam S M _ ps is
      bdd := ⟨_, fun ps is => IndSpec.Fam_mem_univ S M _ ps is⟩ }
  ctor := fun j c hc ls' => by
    simp [M₂, S.ctorOf?_of_getElem? hok.nodup_ctors hc]

omit [LevelOracle] in
/-- **The fibre law of a former read by readers**: an
assignment that reads the block at every valuation, with a family in
the result universe (`Reader.adm` makes it admissible), satisfies
`IndFibLaw` at the former — at the use's levels the reader's valuation
evaluates the stored sort as the use does (`Level.eval_subst`), and the
family applied has the fibres that sort says (`Reader.fib_app`).
Every installation stage that stores the former reads it so (`mIndF`,
`mInd`). -/
theorem indFib_of_readers {M M' : Name → List Nat → V}
    {F : List Nat → List V → List V → V}
    (hS : S.Scoped env)
    (hR : ∀ φ, IndSpec.Reader (S := S) (env := env) M φ F M' φ)
    (hF : ∀ φ ps is, FitsVals M (S.ψ (S.lparams.map φ)) base S.params ps →
      FitsVals M (S.ψ (S.lparams.map φ)) (envP ps) S.indices is →
      F (S.lparams.map φ) ps is ∈ˢ (typeU (S.u₀ (S.lparams.map φ)) : V)) :
    IndFibLaw M' S.name S.indInfo S.nP S.nI S := by
  intro φ ρ ls vs hls hvs hfit
  simp only [indInfo] at hls hfit ⊢
  have R := hR (Level.substVal φ S.lparams ls)
  rw [TeleFitV_instL] at hfit
  rw [R.fam, ← map_substVal_eq φ hS.2.2.2.2.2.1 hls]
  have hz : S.z (S.lparams.map (Level.substVal φ S.lparams ls))
      = (Level.eval φ (S.sort.subst S.lparams ls) == 0) := by
    rw [Level.eval_subst, ← R.u₀_eq hS.2.2.1]
    unfold z
    cases h : S.u₀ (S.lparams.map (Level.substVal φ S.lparams ls)) <;> simp
  rw [← hz]
  exact R.fib_app hS (fun ps is => hF _ ps is) hvs hfit

/-! ## The model of the environment with the former -/

variable (hpl : S.nest = none) (hs : Env.Scoped env) (m : EnvModel V env) (hok : S.Ok env)
  (hE : EnvShape env) (hD : DeclShape (.ind S))
include hpl hs m hok hE hD

/-! ## The model with the former assigned any family of types

The former's type `∀ params indices, Sort u` is inhabited by the graph
of ANY family of types of the result universe (`Sort u` denotes the
universe of types `typeU`), so the environment holding the former
has a model for each such family (`mIndF`).  In such a model the
checker's typing of the constructors reads as facts about instances of
that family — which is how the universe bound on the fields is
obtained at the one-fibre family, a family of types, and from it at
every family (`domsBounded_of`, `domsBounded_of_fam`), the fact
`closedFam` consumes.  (An arbitrary family of the universe need
not be one of types, so it cannot be the former's denotation.)  Con-leche checks the constructor with the
holes in context (`nestCtors`, `Positivity.lean`) and records
`FieldsOkB` at every hole frame; the fragment gets the same from the
ordinary typing, read in these models. -/

omit hpl hs m hE hD in
/-- The assignment with the former the graph of `F` agrees with the
old model on the stored constants. -/
theorem agree_M₁F (M : Name → List Nat → V) (F : List Nat → List V → List V → V) :
    AgreeOn env M (IndSpec.M₁F (S := S) M F) := by
  intro n hn ls
  have hne : n ≠ S.name := fun h => by subst h; rw [hok.freshI] at hn; simp at hn
  simp [M₁F, hne]

omit hpl hs m hE hD in
/-- That assignment is a reader of the block at the family `F`, a family of types of the result universe. -/
theorem readerF (M : Name → List Nat → V) (F : List Nat → List V → List V → V)
    (hF : ∀ ls' ps is, F ls' ps is ∈ˢ (typeU (S.u₀ ls') : V))
    (hFa : ∀ ls' ps is, IndSpec.adm (S := S) ls' (F ls' ps is) = F ls' ps is) (φ : Name → Nat) :
    IndSpec.Reader (S := S) (env := env) M φ F (IndSpec.M₁F (S := S) M F) φ where
  agree := agree_M₁F hok M F
  fam := fun ls' => by simp [M₁F]
  val := fun _ _ => rfl
  adm := fun ps is _ _ => hFa _ ps is
  bdd := ⟨_, fun ps is => mem_univ_of_mem_typeU (hF _ ps is)⟩

omit [LevelOracle] hpl hs m hok hE hD in
/-- The former's type denotes a type: a function space, or a sort's universe. -/
theorem IsTy_indType (S : IndSpec) (M' : Name → List Nat → V) (φ : Name → Nat) (ρ : Nat → V) :
    IsTy (interp M' φ ρ S.indType) := by
  unfold indType
  exact IsTy_interp_mkPis M' φ fun _ => by rw [interp_sort]; exact IsTy_typeU _

omit hpl in
/-- **The former's type law at any family of types.** -/
theorem type_ok_indF (F : List Nat → List V → List V → V)
    (hF : ∀ ls' ps is, F ls' ps is ∈ˢ (typeU (S.u₀ ls') : V))
    (hFa : ∀ ls' ps is, IndSpec.adm (S := S) ls' (F ls' ps is) = F ls' ps is) (φ : Name → Nat) (ρ : Nat → V)
    {ls : List Level} (hls : ls.length = S.indInfo.lparams.length) :
    WellDenoted (IndSpec.M₁F (S := S) m.M F) φ ρ (S.indInfo.type.instL S.indInfo.lparams ls) ∧
    IsTy (interp (IndSpec.M₁F (S := S) m.M F) φ ρ (S.indInfo.type.instL S.indInfo.lparams ls)) ∧
    IndSpec.M₁F (S := S) m.M F S.name (ls.map (Level.eval φ)) ∈ˢ
      interp (IndSpec.M₁F (S := S) m.M F) φ ρ (S.indInfo.type.instL S.indInfo.lparams ls) := by
  obtain ⟨T, hT⟩ := hok.2.2.2.1
  simp only [indInfo] at hls ⊢
  have hsound := ((infer_sound (m := m.transport hs (IndSpec.M₁F (S := S) m.M F) (agree_M₁F hok m.M F))
    (φ := Level.substVal φ S.lparams ls) hE hT ctxTyp_nil (indType_typ hD)).wd ρ (Sat_nil _ _ _)).1
  refine ⟨(WellDenoted_instL _ _ _ _ _ _).mpr hsound, by rw [interp_instL]; exact IsTy_indType _ _ _ _,
    ?_⟩
  rw [interp_instL, (readerF hok m.M F hF hFa φ).fam, ← lparams_map_substVal hok φ hls]
  exact (readerF hok m.M F hF hFa (Level.substVal φ S.lparams ls)).famSet_mem hok.scoped
    (fun ps is _ _ => hF _ ps is) ρ

/-- **The environment with the former has a model for every family of
the universe**, the former its graph. -/
noncomputable def mIndF (F : List Nat → List V → List V → V)
    (hF : ∀ ls' ps is, F ls' ps is ∈ˢ (typeU (S.u₀ ls') : V))
    (hFa : ∀ ls' ps is, IndSpec.adm (S := S) ls' (F ls' ps is) = F ls' ps is) :
    EnvModel V (S.envInd env) where
  M := IndSpec.M₁F (S := S) m.M F
  type_ok := fun c ci hfind φ ρ ls hls => by
    rw [S.envInd_find?] at hfind
    split at hfind
    · rename_i h
      subst h
      cases hfind
      exact type_ok_indF hs m hok hE hD F hF hFa φ ρ hls
    · exact (m.transport hs (IndSpec.M₁F (S := S) m.M F) (agree_M₁F hok m.M F)).type_ok c ci hfind φ ρ ls hls
  unfold := fun c ci v hfind hv φ ρ ls hls => by
    rw [S.envInd_find?] at hfind
    split at hfind
    · cases hfind; simp [indInfo, ConstInfo.value?, ConstKind.value?] at hv
    · exact (m.transport hs (IndSpec.M₁F (S := S) m.M F) (agree_M₁F hok m.M F)).unfold c ci v hfind hv φ ρ ls hls
  rec_rules := fun c ci nP nM nMin nI rules hfind hkind rl hrl hinst cij hcij => by
    rw [S.envInd_find?] at hfind
    split at hfind
    · cases hfind; simp [indInfo] at hkind
    · rw [S.envInd_find?] at hcij
      split at hcij
      · rename_i h
        exfalso
        have := ((hs c ci hfind).2.2 nP nM nMin nI rules hkind rl hrl).2
        rw [h, hok.freshI] at this
        simp at this
      · exact (m.transport hs (IndSpec.M₁F (S := S) m.M F) (agree_M₁F hok m.M F)).rec_rules c ci nP nM nMin nI
          rules hfind hkind rl hrl hinst cij hcij
  rec_rules_slot := fun c ci nP nM nMin nI rules hfind hkind rl hrl cij hcij => by
    rw [S.envInd_find?] at hfind
    split at hfind
    · cases hfind; simp [indInfo] at hkind
    · rw [S.envInd_find?] at hcij
      split at hcij
      · rename_i h
        exfalso
        have := ((hs c ci hfind).2.2 nP nM nMin nI rules hkind rl hrl).2
        rw [h, hok.freshI] at this
        simp at this
      · exact (m.transport hs (IndSpec.M₁F (S := S) m.M F) (agree_M₁F hok m.M F)).rec_rules_slot c ci nP nM nMin nI
          rules hfind hkind rl hrl cij hcij
  ind_fib := fun I ci nP nI cs S' hfind hkind => by
    rw [S.envInd_find?] at hfind
    split at hfind
    · rename_i h
      subst h
      cases hfind
      simp only [indInfo, ConstKind.induct.injEq] at hkind
      obtain ⟨rfl, rfl, -, rfl⟩ := hkind
      exact indFib_of_readers hok.scoped (fun φ => readerF hok m.M F hF hFa φ)
        fun _ ps is _ _ => hF _ ps is
    · exact (m.transport hs (IndSpec.M₁F (S := S) m.M F) (agree_M₁F hok m.M F)).ind_fib I ci nP nI cs S'
        hfind hkind
  rec_rules_k := fun c ci nP nM nMin nI rules hfind hkind rl hrl hk => by
    rw [S.envInd_find?] at hfind
    split at hfind
    · cases hfind; simp [indInfo] at hkind
    · exact (m.transport hs (IndSpec.M₁F (S := S) m.M F) (agree_M₁F hok m.M F)).rec_rules_k c ci nP nM nMin nI rules hfind hkind rl hrl hk

omit hpl in
theorem mIndF_M (F : List Nat → List V → List V → V)
    (hF : ∀ ls' ps is, F ls' ps is ∈ˢ (typeU (S.u₀ ls') : V))
    (hFa : ∀ ls' ps is, IndSpec.adm (S := S) ls' (F ls' ps is) = F ls' ps is) :
    (mIndF hs m hok hE hD F hF hFa).M = IndSpec.M₁F (S := S) m.M F := rfl

omit hpl hs m in
/-- A constructor's type is well-denoted at every valuation, in any
model of the environment with the former. -/
theorem wd_ctorType_of (mX : EnvModel V (S.envInd env)) {c : CtorSpec} (hc : c ∈ S.ctors)
    (φ : Name → Nat) (ρ : Nat → V) :
    WellDenoted mX.M φ ρ (S.ctorType c) := by
  obtain ⟨T, u, hT, -⟩ := (hok.2.2.2.2.1 c hc).1
  exact ((infer_sound (m := mX) (φ := φ) (hD.env_ind hE) hT ctxTyp_nil
    (ctorType_typ hD hc)).wd ρ (Sat_nil _ _ _)).1

omit hpl hs m in
/-- A constructor's type is a type: the checker found it a sort. -/
theorem ty_ctorType_of (mX : EnvModel V (S.envInd env)) {c : CtorSpec} (hc : c ∈ S.ctors)
    (φ : Name → Nat) (ρ : Nat → V) :
    IsTy (interp mX.M φ ρ (S.ctorType c)) := by
  obtain ⟨T, u, hT, hR⟩ := (hok.2.2.2.2.1 c hc).1
  exact (type_sound mX φ (hD.env_ind hE) ctxTyp_nil (ctorType_typ hD hc) hT hR).ty ρ (Sat_nil _ _ _)

/-! ## The domains met along a fitting instance are members -/

omit [LevelOracle] hpl hs m hok hE hD in
theorem FitsVals_drop (M' : Name → List Nat → V) (φ : Name → Nat) {ρ : Nat → V} :
    ∀ {Γ : List Expr} {vs : List V} (n : Nat), FitsVals M' φ ρ Γ vs → FitsVals M' φ ρ (Γ.drop n) (vs.drop n)
  | _, _, 0, h => h
  | [], [], _ + 1, _ => trivial
  | _ :: Γ, _ :: vs, n + 1, h => FitsVals_drop M' φ (Γ := Γ) (vs := vs) n h.1
  | [], _ :: _, _ + 1, h => h.elim
  | _ :: _, [], _ + 1, h => h.elim

omit [LevelOracle] hpl hs m hok hE hD in
theorem Sat_drop (M' : Name → List Nat → V) (φ : Name → Nat) :
    ∀ {Γ : List Expr} {ρ : Nat → V} (n : Nat), Sat M' φ Γ ρ → Sat M' φ (Γ.drop n) (shiftE n 0 ρ)
  | _, ρ, 0, h => by rwa [shiftE_zero_zero]
  | [], _, _ + 1, _ => trivial
  | _ :: Γ, ρ, n + 1, h => by
    have := Sat_drop M' φ (Γ := Γ) (ρ := fun i => ρ (i + 1)) n h.1
    rw [List.drop_succ_cons]
    rw [shiftE_zero] at this ⊢
    have e : (fun i => ρ (i + (n + 1))) = fun i => ρ (i + n + 1) := by
      funext i; rw [Nat.add_assoc]
    rw [e]; exact this

omit [LevelOracle] hpl hs m hok hE hD in
theorem CtxWD_append_of (M' : Name → List Nat → V) (φ : Name → Nat) {ρ : Nat → V} {Δ : List Expr}
    (hΔ : CtxWD M' φ ρ Δ) :
    ∀ {Γ : List Expr}, (∀ ws, FitsVals M' φ ρ Δ ws → CtxWD M' φ (consList ws ρ) Γ) →
      CtxWD M' φ ρ (Γ ++ Δ)
  | [], _ => hΔ
  | A :: Γ, h => by
    rw [List.cons_append, CtxWD_cons]
    refine ⟨CtxWD_append_of M' φ hΔ fun ws hws => by
      have h' := h ws hws; rw [CtxWD_cons] at h'; exact h'.1, ?_⟩
    intro vs hvs
    have hl := FitsVals_length M' φ hvs
    obtain ⟨vs₁, ws, rfl, hlen⟩ : ∃ vs₁ ws, vs = vs₁ ++ ws ∧ vs₁.length = Γ.length := by
      refine ⟨vs.take Γ.length, vs.drop Γ.length, (List.take_append_drop _ _).symm, ?_⟩
      simp at hl; simp [hl]
    obtain ⟨hws, hvs₁⟩ := (FitsVals_append M' φ hlen).mp hvs
    rw [consList_append]
    have h' := h ws hws; rw [CtxWD_cons] at h'
    exact h'.2 vs₁ hvs₁

omit [LevelOracle] hpl hs m hok hE hD in
theorem CtxWD_getElem? (M' : Name → List Nat → V) (φ : Name → Nat) {ρ : Nat → V} :
    ∀ {Γ : List Expr} {i : Nat} {A : Expr}, CtxWD M' φ ρ Γ → Γ[i]? = some A →
      ∀ vs, FitsVals M' φ ρ (Γ.drop (i + 1)) vs → WellDenoted M' φ (consList vs ρ) A
  | [], _, _, _, h, _, _ => by simp at h
  | B :: Γ, 0, A, hwd, hA, vs, hvs => by
    simp at hA; subst hA
    rw [CtxWD_cons] at hwd
    exact (hwd.2 vs hvs).1
  | _ :: Γ, i + 1, A, hwd, hA, vs, hvs => by
    rw [CtxWD_cons] at hwd
    exact CtxWD_getElem? M' φ (Γ := Γ) (i := i) hwd.1 (by simpa using hA) vs hvs

omit [LevelOracle] hpl hs m hok hE hD in
theorem CtxAgree_drop {M₁ M₂ : Name → List Nat → V} {φ₁ φ₂ : Name → Nat} {ρ₁ ρ₂ : Nat → V}
    {Γ : List Expr} (h : CtxAgree M₁ M₂ φ₁ φ₂ ρ₁ ρ₂ Γ) (n : Nat) :
    CtxAgree M₁ M₂ φ₁ φ₂ ρ₁ ρ₂ (Γ.drop n) := by
  intro i A hA vs hvs
  rw [List.getElem?_drop] at hA
  refine h (n + i) A hA vs ?_
  rw [List.drop_drop] at hvs
  rw [show n + i + 1 = n + (i + 1) by omega]
  exact hvs

omit hpl hs m hok in
/-- **The checker's sort fact on a domain, read** (new): the domain is a well-denoted type at every satisfying
environment, a truth value where the sort is zero, and a member of the sort's set if it is a value; in any model of the
environment with the former. -/
theorem typeSem_of_sort_of (mX : EnvModel V (S.envInd env)) {Γ : List Expr} {A s : Expr} {v : Level}
    (hI : Infer (S.envInd env) Γ A s) (hR : Red (S.envInd env) Γ s (.sort v)) (φ : Name → Nat)
    (hΓ : CtxTyp Γ) (hA : Typ A) : TypeSem mX φ Γ A v :=
  type_sound mX φ (hD.env_ind hE) hΓ hA hI hR

omit hpl hs m hok in
/-- The sort of a field's domain bounds its set (the universe bound), for a domain that is a value,
read off the checker's sort facts at a satisfying environment, in any
model of the environment with the former. -/
theorem univ_of_sort_of (mX : EnvModel V (S.envInd env)) {Γ : List Expr} {A s : Expr} {v : Level}
    (hI : Infer (S.envInd env) Γ A s) (hR : Red (S.envInd env) Γ s (.sort v)) (φ : Name → Nat)
    (hΓ : CtxTyp Γ) (hA : Val A)
    {ρ : Nat → V} (hsat : Sat mX.M φ Γ ρ) :
    interp mX.M φ ρ A ∈ˢ (univ (Level.eval φ v) : V) :=
  mem_univ_of_mem_typeU ((typeSem_of_sort_of hE hD mX hI hR φ hΓ (typ_of_val hA)).mem hA ρ hsat)

/-- **The universe bound on the fields, at every family of the result
universe**: the one-fibre family (`oneSet`, a family of types) is the
former's denotation in the model `mIndF`; the checker's sort fact on
every ordinary field, whose domain is a value above a proposition (`ordinary_val`), read
there at the values fitting the earlier fields, bounds the field's set
at that family, hence at every family (`domsBounded_of_fam`: no field
reads an earlier recursive field).  Con-leche:
`FieldsOkB` at every hole frame, from the holes-in-context check. -/
theorem domsBounded_of (φ : Name → Nat) (ρ : Nat → V) {ps : List V}
    (hps : ps.length = S.nP)
    (hp : FitsVals m.M (S.ψ (S.lparams.map φ)) base S.params ps) :
    IndSpec.DomsBounded (S := S) m.M (S.lparams.map φ) ps := by
  refine IndSpec.domsBounded_of_fam (S := S) m.M _ (fun c hc => (hok.scoped.2.2.2.1 c hc).2.1)
    (Y := IndSpec.oneSet (S := S) _) (y := IndSpec.oneVal (S := S) _) (IndSpec.oneVal_mem_adm (S := S) _) ?_
  intro hz c hc k A hpos hk fs hfs
  -- the one-fibre family, at every level list: a family of types
  let F : List Nat → List V → List V → V := fun ls' _ _ => IndSpec.oneSet (S := S) ls'
  have hF : ∀ ls' ps' is, F ls' ps' is ∈ˢ (typeU (S.u₀ ls') : V) :=
    fun ls' _ _ => IndSpec.oneSet_mem_typeU (S := S) ls'
  have hFa : ∀ ls' ps' is, IndSpec.adm (S := S) ls' (F ls' ps' is) = F ls' ps' is := fun ls' _ _ => IndSpec.adm_oneSet (S := S) ls'
  have hFps : F (S.lparams.map φ) ps = constFam (IndSpec.oneSet (S := S) (S.lparams.map φ)) := rfl
  have R := readerF hok m.M F hF hFa φ
  have hS := hok.scoped
  -- the constructor's type is well-denoted in that model: its contexts are
  have hwd := wd_ctorType_of hok hE hD (mIndF hs m hok hE hD F hF hFa) hc φ ρ
  obtain ⟨hFld, hPar⟩ := ctorType_ctx_typ hD hc
  unfold ctorType at hwd
  rw [WellDenoted_mkPis] at hwd
  obtain ⟨hctx, -⟩ := hwd
  obtain ⟨hpar, hfld⟩ := CtxWD_append' hctx
  have hp' : FitsVals (mIndF hs m hok hE hD F hF hFa).M φ ρ S.params ps := (R.fits_params hS).mpr hp
  have hwdF := hfld ps hp'
  have hsc := (hS.2.2.2.1 c hc).1
  -- the fields before position `k`, in scope and well-denoted; the values fit them
  have hscD : ∀ i f', (c.fields.drop (c.fields.length - k))[i]? = some f' →
      S.fieldScoped env ((c.fields.drop (c.fields.length - k)).length - 1 - i) f' := by
    intro i f' hf'
    rw [List.getElem?_drop] at hf'
    have := hsc _ f' hf'
    rwa [List.length_drop, show c.fields.length - (c.fields.length - k) - 1 - i
      = c.fields.length - 1 - (c.fields.length - k + i) by omega]
  have hwdD : CtxWD (mIndF hs m hok hE hD F hF hFa).M φ (consList ps ρ) (S.fieldCtx (c.fields.drop (c.fields.length - k))) := by
    rw [← S.fieldCtx_drop]; exact CtxWD_drop _ _ _ hwdF
  have hfs' : FitsVals (mIndF hs m hok hE hD F hF hFa).M φ (consList ps ρ) (S.fieldCtx (c.fields.drop (c.fields.length - k))) fs := by
    refine (R.fits_fieldCtx hS hpl hscD hps hp hwdD).1.mpr ?_
    rwa [hFps]
  have hl : fs.length = k := by
    have := IndSpec.FitsFields_length (S := S) m.M _ hfs
    rw [this, List.length_drop]; omega
  -- the position, and the field's own context satisfied
  have hki : c.fields.length - 1 - k + 1 = c.fields.length - k := by omega
  have hkk : c.fields.length - 1 - (c.fields.length - 1 - k) = k := by omega
  have hget : (S.fieldCtx c.fields)[c.fields.length - 1 - k]? = some A := by
    rw [S.fieldCtx_getElem?, hpos, hkk]; rfl
  have hsc' : S.fieldScoped env k (.ordinary A) := by
    have := hsc _ _ hpos
    rw [hkk] at this
    exact this
  have hfsE : FitsVals (mIndF hs m hok hE hD F hF hFa).M φ (consList ps ρ)
      ((S.fieldCtx c.fields).drop (c.fields.length - 1 - k + 1)) fs := by
    rw [hki, S.fieldCtx_drop]; exact hfs'
  have hsatF : Sat (mIndF hs m hok hE hD F hF hFa).M φ ((S.fieldCtx c.fields).drop (c.fields.length - 1 - k + 1) ++ S.params)
      (consList (fs ++ ps) ρ) := by
    refine Sat_of_fits _ _ (CtxWD_append_of _ _ hpar fun ws hws => CtxWD_drop _ _ _ (hfld ws hws)) ?_
    exact (FitsVals_append _ _ (by simp [hl, S.length_fieldCtx]; omega)).mpr ⟨hp', hfsE⟩
  -- the universe bound on the field
  have hz' : S.u₀ (S.lparams.map φ) ≠ 0 := S.u₀_ne_zero _ hz
  have hu₀ := R.u₀_eq hS.2.2.1
  have hbound : ∀ {v : Level}, S.FieldBound v → Level.eval φ v ≤ S.u₀ (S.lparams.map φ) := by
    intro v hb
    rcases hb with h | h
    · exfalso
      have := (LevelOracle.eq_iff _ _).mp h φ
      simp only [Level.eval_zero] at this
      exact hz' (by rw [hu₀, this])
    · rw [hu₀]; exact (LevelOracle.le_iff _ _).mp h φ
  obtain ⟨s, v, hI, hR, hb, -⟩ := (hok.2.2.2.2.1 c hc).2.1 _ A hget
  have hmem := univ_of_sort_of hE hD (mIndF hs m hok hE hD F hF hFa) hI hR φ
    (ctxTyp_append.2 ⟨ctxTyp_drop hFld _, hPar⟩) (ordinary_val hD hz hc hpos) hsatF
  rw [mIndF_M, consList_append] at hmem
  rw [R.read hsc' (vs := fs) (ps := ps) (ρ := ρ) (by simp [hl, hps]; omega)] at hmem
  exact univ_mono (hbound hb) hmem

/-! ## The model of the environment with the former, at the final assignment -/

/-- The old model at the final assignment. -/
noncomputable def m₃ : EnvModel V env := m.transport hs (IndSpec.M₃ (S := S) m.M) (agree_M₃ hok m.M)

omit hpl hE hD in
theorem m₃_M : (m₃ hs m hok).M = IndSpec.M₃ (S := S) m.M := rfl

omit hpl in
/-- **The former's type law**: its type is a well-denoted type and its
set is a member — the fibres are types (`Fam_mem_typeU`). -/
theorem type_ok_ind (φ : Name → Nat) (ρ : Nat → V) {ls : List Level}
    (hls : ls.length = S.indInfo.lparams.length) :
    WellDenoted (IndSpec.M₃ (S := S) m.M) φ ρ (S.indInfo.type.instL S.indInfo.lparams ls) ∧
    IsTy (interp (IndSpec.M₃ (S := S) m.M) φ ρ (S.indInfo.type.instL S.indInfo.lparams ls)) ∧
    IndSpec.M₃ (S := S) m.M S.name (ls.map (Level.eval φ)) ∈ˢ
      interp (IndSpec.M₃ (S := S) m.M) φ ρ (S.indInfo.type.instL S.indInfo.lparams ls) := by
  obtain ⟨T, hT⟩ := hok.2.2.2.1
  simp only [indInfo] at hls ⊢
  have hsound := ((infer_sound (m := m₃ hs m hok) (φ := Level.substVal φ S.lparams ls) hE hT ctxTyp_nil
    (indType_typ hD)).wd ρ (Sat_nil _ _ _)).1
  rw [m₃_M] at hsound
  refine ⟨(WellDenoted_instL _ _ _ _ _ _).mpr hsound, by rw [interp_instL]; exact IsTy_indType _ _ _ _,
    ?_⟩
  rw [interp_instL, (reader₃ hok m.M φ).R.fam, ← lparams_map_substVal hok φ hls]
  exact (reader₃ hok m.M (Level.substVal φ S.lparams ls)).R.famSet_mem hok.scoped
    (fun ps is _ _ => IndSpec.Fam_mem_typeU (S := S) m.M _ ps is) ρ

/-- The environment with the former has a model at the final
assignment. -/
noncomputable def mInd : EnvModel V (S.envInd env) where
  M := IndSpec.M₃ (S := S) m.M
  type_ok := fun c ci hfind φ ρ ls hls => by
    rw [S.envInd_find?] at hfind
    split at hfind
    · rename_i h
      subst h
      cases hfind
      exact type_ok_ind hs m hok hE hD φ ρ hls
    · exact (m₃ hs m hok).type_ok c ci hfind φ ρ ls hls
  unfold := fun c ci v hfind hv φ ρ ls hls => by
    rw [S.envInd_find?] at hfind
    split at hfind
    · cases hfind; simp [indInfo, ConstInfo.value?, ConstKind.value?] at hv
    · exact (m₃ hs m hok).unfold c ci v hfind hv φ ρ ls hls
  rec_rules := fun c ci nP nM nMin nI rules hfind hkind rl hrl hinst cij hcij => by
    rw [S.envInd_find?] at hfind
    split at hfind
    · cases hfind; simp [indInfo] at hkind
    · rw [S.envInd_find?] at hcij
      split at hcij
      · rename_i h
        -- the constructor of a stored rule is stored, so it is not the fresh former
        exfalso
        have := ((hs c ci hfind).2.2 nP nM nMin nI rules hkind rl hrl).2
        rw [h, hok.freshI] at this
        simp at this
      · exact (m₃ hs m hok).rec_rules c ci nP nM nMin nI rules hfind hkind rl hrl hinst cij hcij
  rec_rules_slot := fun c ci nP nM nMin nI rules hfind hkind rl hrl cij hcij => by
    rw [S.envInd_find?] at hfind
    split at hfind
    · cases hfind; simp [indInfo] at hkind
    · rw [S.envInd_find?] at hcij
      split at hcij
      · rename_i h
        -- the constructor of a stored rule is stored, so it is not the fresh former
        exfalso
        have := ((hs c ci hfind).2.2 nP nM nMin nI rules hkind rl hrl).2
        rw [h, hok.freshI] at this
        simp at this
      · exact (m₃ hs m hok).rec_rules_slot c ci nP nM nMin nI rules hfind hkind rl hrl cij hcij
  ind_fib := fun I ci nP nI cs S' hfind hkind => by
    rw [S.envInd_find?] at hfind
    split at hfind
    · rename_i h
      subst h
      cases hfind
      simp only [indInfo, ConstKind.induct.injEq] at hkind
      obtain ⟨rfl, rfl, -, rfl⟩ := hkind
      exact indFib_of_readers hok.scoped
        (fun φ => (reader₃ hok m.M φ).R)
        fun _ ps is _ _ => IndSpec.Fam_mem_typeU (S := S) m.M _ ps is
    · exact (m₃ hs m hok).ind_fib I ci nP nI cs S' hfind hkind
  rec_rules_k := fun c ci nP nM nMin nI rules hfind hkind rl hrl hk => by
    rw [S.envInd_find?] at hfind
    split at hfind
    · cases hfind; simp [indInfo] at hkind
    · exact (m₃ hs m hok).rec_rules_k c ci nP nM nMin nI rules hfind hkind rl hrl hk

omit hpl in
theorem mInd_M : (mInd hs m hok hE hD).M = IndSpec.M₃ (S := S) m.M := rfl

omit hpl in
/-- A constructor's type is well-denoted at every valuation. -/
theorem wd_ctorType {c : CtorSpec} (hc : c ∈ S.ctors) (φ : Name → Nat) (ρ : Nat → V) :
    WellDenoted (IndSpec.M₃ (S := S) m.M) φ ρ (S.ctorType c) :=
  wd_ctorType_of hok hE hD (mInd hs m hok hE hD) hc φ ρ

omit hpl in
/-- A constructor's type is a type in the final model. -/
theorem ty_ctorType {c : CtorSpec} (hc : c ∈ S.ctors) (φ : Name → Nat) (ρ : Nat → V) :
    IsTy (interp (IndSpec.M₃ (S := S) m.M) φ ρ (S.ctorType c)) :=
  ty_ctorType_of hok hE hD (mInd hs m hok hE hD) hc φ ρ

omit hpl in
/-- The checker's sort fact on a domain in the final model (new). -/
theorem typeSem_of_sort {Γ : List Expr} {A s : Expr} {v : Level}
    (hI : Infer (S.envInd env) Γ A s) (hR : Red (S.envInd env) Γ s (.sort v)) (φ : Name → Nat)
    (hΓ : CtxTyp Γ) (hA : Typ A) : TypeSem (mInd hs m hok hE hD) φ Γ A v :=
  typeSem_of_sort_of hE hD (mInd hs m hok hE hD) hI hR φ hΓ hA

omit hpl in
/-- The universe bound in the final model, for a domain that is a value. -/
theorem univ_of_sort {Γ : List Expr} {A s : Expr} {v : Level}
    (hI : Infer (S.envInd env) Γ A s) (hR : Red (S.envInd env) Γ s (.sort v)) (φ : Name → Nat)
    (hΓ : CtxTyp Γ) (hA : Val A)
    {ρ : Nat → V} (hsat : Sat (IndSpec.M₃ (S := S) m.M) φ Γ ρ) :
    interp (IndSpec.M₃ (S := S) m.M) φ ρ A ∈ˢ (univ (Level.eval φ v) : V) :=
  univ_of_sort_of hE hD (mInd hs m hok hE hD) hI hR φ hΓ hA hsat

/-! ## Uniqueness of decodings under the subsingleton criterion -/

omit [LevelOracle] hpl hs m hok hE hD in
/-- A member of a function space over a context is the point when the
body's members are. -/
theorem eq_pt_of_mem_piCtx_pt (M' : Name → List Nat → V) (φ : Name → Nat) :
    ∀ {Γ : List Expr} {ρ : Nat → V} {G : (Nat → V) → V},
      (∀ ρ' y, y ∈ˢ G ρ' → y = pt) → ∀ {x : V}, x ∈ˢ piCtx M' φ ρ Γ G → x = pt
  | [], _, _, hG, _, hx => hG _ _ hx
  | _ :: Γ, ρ, G, hG, x, hx => by
    rw [piCtx_cons] at hx
    exact eq_pt_of_mem_piCtx_pt M' φ (Γ := Γ)
      (fun _ _ hy => eq_pt_of_mem_piV (fun x _ y hy' => hG _ y hy') hy) hx

/-- An ordinary field's set at fitting fields, and the checker's criteria on its sort: the set is in the universe its
sort names if the domain is a value, and a truth value where that sort is zero whatever the domain is. -/
theorem ordinary_univ (φ : Name → Nat) (ρ : Nat → V) {ps : List V}
    (hps : ps.length = S.nP)
    (hp : FitsVals m.M (S.ψ (S.lparams.map φ)) base S.params ps) {c : CtorSpec} (hc : c ∈ S.ctors)
    {fs : List V} (hfit : IndSpec.FitsFields (S := S) m.M (S.lparams.map φ) (IndSpec.Fam (S := S) m.M (S.lparams.map φ) ps) ps c.fields fs) {k : Nat} {A : Expr}
    (hpos : c.fields[c.fields.length - 1 - k]? = some (.ordinary A)) (hk : k < c.fields.length) :
    ∃ v : Level, S.FieldBound v ∧ S.SubsingletonField v (c.fields.length - 1 - k) c.idx ∧
      (Val A → interp m.M (S.ψ (S.lparams.map φ)) (consList (earlier fs k) (envP ps)) A ∈ˢ
        (univ (Level.eval φ v) : V)) ∧
      (Level.eval φ v = 0 → interp m.M (S.ψ (S.lparams.map φ)) (consList (earlier fs k) (envP ps)) A ∈ˢ
        (univ 0 : V)) := by
  have R := (reader₃ hok m.M φ).R
  obtain ⟨hFld, hPar⟩ := ctorType_ctx_typ hD hc
  have hS := hok.scoped
  have hwd := wd_ctorType hs m hok hE hD hc φ ρ
  unfold ctorType at hwd
  rw [WellDenoted_mkPis] at hwd
  obtain ⟨hctx, -⟩ := hwd
  obtain ⟨hpar, hfld⟩ := CtxWD_append' hctx
  have hp' : FitsVals (IndSpec.M₃ (S := S) m.M) φ ρ S.params ps := (R.fits_params hS).mpr hp
  have hwdF := hfld ps hp'
  have hsc := (hS.2.2.2.1 c hc).1
  have hfs := (R.fits_fieldCtx hS hpl hsc hps hp hwdF (vs := fs)).1.mpr hfit
  have hl := IndSpec.FitsFields_length (S := S) m.M _ hfit
  have hki : c.fields.length - 1 - k + 1 = c.fields.length - k := by omega
  have hkk : c.fields.length - 1 - (c.fields.length - 1 - k) = k := by omega
  have hget : (S.fieldCtx c.fields)[c.fields.length - 1 - k]? = some A := by
    rw [S.fieldCtx_getElem?, hpos, hkk]; rfl
  have hsc' : S.fieldScoped env k (.ordinary A) := by
    have := hsc _ _ hpos
    rw [hkk] at this
    exact this
  have hearlier : earlier fs k = fs.drop (c.fields.length - 1 - k + 1) := by
    rw [earlier, hl, hki]
  have hel : (earlier fs k).length = k := by simp [earlier, hl]; omega
  have hfsE : FitsVals (IndSpec.M₃ (S := S) m.M) φ (consList ps ρ)
      ((S.fieldCtx c.fields).drop (c.fields.length - 1 - k + 1)) (earlier fs k) := by
    rw [hearlier]; exact FitsVals_drop _ _ _ hfs
  have hsatF : Sat (IndSpec.M₃ (S := S) m.M) φ ((S.fieldCtx c.fields).drop (c.fields.length - 1 - k + 1) ++ S.params)
      (consList (earlier fs k ++ ps) ρ) := by
    refine Sat_of_fits _ _ (CtxWD_append_of _ _ hpar fun ws hws => CtxWD_drop _ _ _ (hfld ws hws)) ?_
    exact (FitsVals_append _ _ (by simp [hel, S.length_fieldCtx]; omega)).mpr ⟨hp', hfsE⟩
  obtain ⟨s, v, hI, hR, hb, hsub⟩ := (hok.2.2.2.2.1 c hc).2.1 _ A hget
  have hT := typeSem_of_sort hs m hok hE hD hI hR φ (ctxTyp_append.2 ⟨ctxTyp_drop hFld _, hPar⟩)
    (hFld _ (List.mem_of_getElem? hget))
  have hread : interp (IndSpec.M₃ (S := S) m.M) φ (consList (earlier fs k ++ ps) ρ) A
      = interp m.M (S.ψ (S.lparams.map φ)) (consList (earlier fs k) (envP ps)) A := by
    rw [consList_append, R.read hsc' (vs := earlier fs k) (ps := ps) (ρ := ρ) (by simp [hel, hps]; omega)]
  rw [← hread]
  exact ⟨v, hb, hsub, fun hA => mem_univ_of_mem_typeU (hT.mem hA _ hsatF), fun h0 => hT.zero h0 _ hsatF⟩

/-- **Uniqueness of decodings** under the subsingleton
criterion: at a proposition with a large eliminator the checker admits
at most one constructor, every field of which is a proposition or one
of the indices. -/
theorem uniq_of (φ : Name → Nat) (hz : S.z (S.lparams.map φ) = true)
    (hlarge : S.large = true) :
    IndSpec.Uniq (S := S) m.M (S.lparams.map φ) := by
  have hnp : ¬ S.NeverProp := fun h => by
    have := (LevelOracle.le_iff _ _).mp h (S.ψ (S.lparams.map φ))
    simp only [Level.eval_succ, Level.eval_zero] at this
    have h0 := (S.z_iff _).mp hz
    unfold u₀ at h0
    omega
  refine IndSpec.uniq_of_subsingleton (S := S) m.M _ ⟨hok.2.2.2.2.2.1 hlarge hnp, ?_⟩
  intro c hc ps hp fs hfit k hk
  have hps : ps.length = S.nP := by have := FitsVals_length _ _ hp; simpa [nP] using this
  obtain ⟨f, hpos⟩ : ∃ f, c.fields[c.fields.length - 1 - k]? = some f :=
    ⟨_, List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩⟩
  have hget := IndSpec.FitsFields_get (S := S) m.M _ hfit hpos hk
  cases f with
  | container =>
    have := (hok.scoped.2.2.2.1 c hc).1 _ _ hpos
    simp [fieldScoped, hpl] at this
  | reflexive tele es =>
    left
    simp only [fieldSet] at hget
    exact eq_pt_of_mem_piCtx_pt _ _
      (fun _ _ hy => eq_pt_of_mem_univ_zero (IndSpec.fibre_mem_univ_zero (S := S) _ (IndSpec.Fam_inUniv (S := S) m.M _ ps) hz _)
        (IndSpec.reflBody_sub (S := S) _ _ _ _ hy))
      hget
  | ordinary A =>
    obtain ⟨v, -, hsub, -, hmem⟩ := ordinary_univ hpl hs m hok hE hD φ base hps hp hc hfit hpos hk
    rcases hsub hlarge hnp with hv | hidx
    · left
      have := (LevelOracle.eq_iff _ _).mp hv φ
      simp only [Level.eval_zero] at this
      simp only [fieldSet] at hget
      exact eq_pt_of_mem_univ_zero (hmem this) hget
    · right; exact hidx

/-! ## The constructors' type laws and the model with the constructors -/

/-- **A constructor's type law.** -/
theorem type_ok_ctor {j : Nat} {c : CtorSpec} (hc : S.ctors[j]? = some c) (φ : Name → Nat)
    (ρ : Nat → V) {ls : List Level} (hls : ls.length = (S.ctorInfo c).lparams.length) :
    WellDenoted (IndSpec.M₃ (S := S) m.M) φ ρ ((S.ctorInfo c).type.instL (S.ctorInfo c).lparams ls) ∧
    IsTy (interp (IndSpec.M₃ (S := S) m.M) φ ρ ((S.ctorInfo c).type.instL (S.ctorInfo c).lparams ls)) ∧
    IndSpec.M₃ (S := S) m.M c.name (ls.map (Level.eval φ)) ∈ˢ
      interp (IndSpec.M₃ (S := S) m.M) φ ρ ((S.ctorInfo c).type.instL (S.ctorInfo c).lparams ls) := by
  simp only [ctorInfo] at hls ⊢
  have hcm : c ∈ S.ctors := List.mem_of_getElem? hc
  -- the checker found it a sort
  have hIsTy : IsTy (interp (IndSpec.M₃ (S := S) m.M) (Level.substVal φ S.lparams ls) ρ (S.ctorType c)) :=
    ty_ctorType_of hok hE hD (mInd hs m hok hE hD) hcm _ ρ
  refine ⟨(WellDenoted_instL _ _ _ _ _ _).mpr (wd_ctorType hs m hok hE hD hcm _ ρ),
    by rw [interp_instL]; exact hIsTy, ?_⟩
  rw [interp_instL, (reader₃ hok m.M φ).ctor j c hc, ← lparams_map_substVal hok φ hls]
  exact (reader₃ hok m.M (Level.substVal φ S.lparams ls)).ctorSet_mem hok.scoped hok.freshI hc
    (wd_ctorType hs m hok hE hD hcm _ ρ) hIsTy hD.ind_block
    fun ps hp => domsBounded_of hpl hs m hok hE hD _ ρ (by have := FitsVals_length _ _ hp; simpa [nP] using this) hp

/-- The environment with the former and the constructors has a model
at the final assignment. -/
noncomputable def mCtors : EnvModel V (S.envCtors env) where
  M := IndSpec.M₃ (S := S) m.M
  type_ok := fun c ci hfind φ ρ ls hls => by
    rw [S.envCtors_find? env hok.nodup_ctors] at hfind
    split at hfind
    · rename_i j c' hco
      cases hfind
      obtain ⟨hc', rfl⟩ := S.ctorOf?_some hco
      exact type_ok_ctor hpl hs m hok hE hD hc' φ ρ hls
    · exact (mInd hs m hok hE hD).type_ok c ci hfind φ ρ ls hls
  unfold := fun c ci v hfind hv φ ρ ls hls => by
    rw [S.envCtors_find? env hok.nodup_ctors] at hfind
    split at hfind
    · cases hfind; simp [ctorInfo, ConstInfo.value?, ConstKind.value?] at hv
    · exact (mInd hs m hok hE hD).unfold c ci v hfind hv φ ρ ls hls
  rec_rules := fun c ci nP nM nMin nI rules hfind hkind rl hrl hinst cij hcij => by
    rw [S.envCtors_find? env hok.nodup_ctors] at hfind
    split at hfind
    · cases hfind; simp [ctorInfo] at hkind
    · rw [S.envCtors_find? env hok.nodup_ctors] at hcij
      -- a stored rule's constructor is stored in `env`, so it is not one of the new ones
      have hstored : ((S.envInd env).find? rl.ctor).isSome := by
        rw [S.envInd_find?] at hfind ⊢
        split at hfind
        · cases hfind; simp [indInfo] at hkind
        · have := ((hs c ci hfind).2.2 nP nM nMin nI rules hkind rl hrl).2
          split
          · simp
          · exact this
      have hnone : S.ctorOf? rl.ctor = none := by
        apply S.ctorOf?_none
        intro c' hc' h
        rw [S.envInd_find?] at hstored
        split at hstored
        · rename_i h'
          rw [h'] at h
          exact hok.name_not_mem (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c', hc', h⟩))
        · rw [← h, hok.fresh _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_map.mpr ⟨c', hc', rfl⟩)))] at hstored
          simp at hstored
      rw [hnone] at hcij
      exact (mInd hs m hok hE hD).rec_rules c ci nP nM nMin nI rules hfind hkind rl hrl hinst cij hcij
  rec_rules_slot := fun c ci nP nM nMin nI rules hfind hkind rl hrl cij hcij => by
    rw [S.envCtors_find? env hok.nodup_ctors] at hfind
    split at hfind
    · cases hfind; simp [ctorInfo] at hkind
    · rw [S.envCtors_find? env hok.nodup_ctors] at hcij
      -- a stored rule's constructor is stored in `env`, so it is not one of the new ones
      have hstored : ((S.envInd env).find? rl.ctor).isSome := by
        rw [S.envInd_find?] at hfind ⊢
        split at hfind
        · cases hfind; simp [indInfo] at hkind
        · have := ((hs c ci hfind).2.2 nP nM nMin nI rules hkind rl hrl).2
          split
          · simp
          · exact this
      have hnone : S.ctorOf? rl.ctor = none := by
        apply S.ctorOf?_none
        intro c' hc' h
        rw [S.envInd_find?] at hstored
        split at hstored
        · rename_i h'
          rw [h'] at h
          exact hok.name_not_mem (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c', hc', h⟩))
        · rw [← h, hok.fresh _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_map.mpr ⟨c', hc', rfl⟩)))] at hstored
          simp at hstored
      rw [hnone] at hcij
      exact (mInd hs m hok hE hD).rec_rules_slot c ci nP nM nMin nI rules hfind hkind rl hrl cij hcij
  ind_fib := fun I ci nP nI cs S' hfind hkind => by
    rw [S.envCtors_find? env hok.nodup_ctors] at hfind
    split at hfind
    · cases hfind; simp [ctorInfo] at hkind
    · exact (mInd hs m hok hE hD).ind_fib I ci nP nI cs S' hfind hkind
  rec_rules_k := fun c ci nP nM nMin nI rules hfind hkind rl hrl hk => by
    rw [S.envCtors_find? env hok.nodup_ctors] at hfind
    split at hfind
    · cases hfind; simp [ctorInfo] at hkind
    · exact (mInd hs m hok hE hD).rec_rules_k c ci nP nM nMin nI rules hfind hkind rl hrl hk

theorem mCtors_M : (mCtors hpl hs m hok hE hD).M = IndSpec.M₃ (S := S) m.M := rfl

/-- The recursor's type is well-denoted at every valuation. -/
theorem wd_recType (φ : Name → Nat) (ρ : Nat → V) :
    WellDenoted (IndSpec.M₃ (S := S) m.M) φ ρ S.recType := by
  obtain ⟨T, hT⟩ := hok.2.2.2.2.2.2
  have := ((infer_sound (m := mCtors hpl hs m hok hE hD) (φ := φ) (hD.env_ctors hE) hT
    ctxTyp_nil (recType_typ hD)).wd ρ (Sat_nil _ _ _)).1
  rwa [mCtors_M] at this

/-- A rule's type is well-denoted at every valuation. -/
theorem wd_ruleType {c : CtorSpec} (hc : c ∈ S.ctors) (φ : Name → Nat) (ρ : Nat → V) :
    WellDenoted (IndSpec.M₃ (S := S) m.M) φ ρ (S.ruleType c) := by
  obtain ⟨T, hT⟩ := (hok.2.2.2.2.1 c hc).2.2.2
  have := ((infer_sound (m := mCtors hpl hs m hok hE hD) (φ := φ) (hD.env_ctors hE) hT
    ctxTyp_nil (ruleType_typ hD hc)).wd ρ (Sat_nil _ _ _)).1
  rwa [mCtors_M] at this

/-! ## The recursor's type law -/

omit [LevelOracle] hpl hs m hok hE hD in
/-- The recursor's body, read at values of its context. -/
theorem recF_read (S : IndSpec) (M' : Name → List Nat → V) (ls : List Nat)
    {t : V} {is mins : List V} {m : V} {ps : List V} (hi : is.length = S.nI)
    (hmins : mins.length = S.n) (hps : ps.length = S.nP) (X : Nat → V) :
    IndSpec.recSem (S := S) M' ls (readEnv S.nP (shiftE (1 + S.nI + S.n + 1) 0 (consList (t :: is ++ mins ++ [m] ++ ps) X)))
        (consList (t :: is ++ mins ++ [m] ++ ps) X (1 + S.nI + S.n))
        (readEnv S.n (shiftE (1 + S.nI) 0 (consList (t :: is ++ mins ++ [m] ++ ps) X)))
        (readEnv S.nI (shiftE 1 0 (consList (t :: is ++ mins ++ [m] ++ ps) X)))
        (consList (t :: is ++ mins ++ [m] ++ ps) X 0)
      = IndSpec.recSem (S := S) M' ls ps m mins is t := by
  have e : consList (t :: is ++ mins ++ [m] ++ ps) X
      = consList (t :: is) (consList mins (consList [m] (consList ps X))) := by
    simp [consList_append]
  have hs1 : ∀ Y : Nat → V, shiftE 1 0 (consList (t :: is) Y) = consList is Y :=
    fun Y => shiftE_consList' (vs := [t]) rfl (consList is Y)
  have hs2 : ∀ Y : Nat → V, shiftE (1 + S.nI) 0 (consList (t :: is) Y) = Y :=
    fun Y => shiftE_consList' (by simp [hi]; omega) Y
  have hs3 : ∀ Y : Nat → V,
      shiftE (1 + S.nI + S.n + 1) 0 (consList (t :: is) (consList mins (consList [m] Y))) = Y := by
    intro Y
    rw [← consList_append, ← consList_append]
    exact shiftE_consList' (by simp [hi, hmins]; omega) Y
  have hm : consList (t :: is) (consList mins (consList [m] (consList ps X))) (1 + S.nI + S.n) = m := by
    rw [← consList_append, show 1 + S.nI + S.n = 0 + (t :: is ++ mins).length by simp [hi, hmins]; omega,
      consList_ge]
    rfl
  simp only [e]
  rw [hs1, hs2, hs3, hm, readEnv_consList hi, readEnv_consList hmins, readEnv_consList hps]
  rfl

omit [LevelOracle] hpl hs m hok hE hD in
/-- The recursor type's body `motive indices major`, read at values of
its context. -/
theorem read_recBody (S : IndSpec) (M' : Name → List Nat → V) (φ' : Name → Nat)
    {t : V} {is mins : List V} {m : V} {ps : List V} (hi : is.length = S.nI)
    (hmins : mins.length = S.n) (X : Nat → V) :
    interp M' φ' (consList (t :: is ++ mins ++ [m] ++ ps) X)
        (Expr.mkAppN (.bvar (1 + S.nI + S.n)) (Expr.varsAt 1 S.nI ++ [.bvar 0]))
      = appList m (is.reverse ++ [t]) := by
  have e : consList (t :: is ++ mins ++ [m] ++ ps) X
      = consList (t :: is) (consList mins (consList [m] (consList ps X))) := by
    simp [consList_append]
  have hs1 : ∀ Y : Nat → V, shiftE 1 0 (consList (t :: is) Y) = consList is Y :=
    fun Y => shiftE_consList' (vs := [t]) rfl (consList is Y)
  have hm : consList (t :: is) (consList mins (consList [m] (consList ps X))) (1 + S.nI + S.n) = m := by
    rw [← consList_append, show 1 + S.nI + S.n = 0 + (t :: is ++ mins).length by simp [hi, hmins]; omega,
      consList_ge]
    rfl
  rw [interp_mkAppN_appList, interp_bvar, List.map_append, interp_varsAt, List.map_singleton,
    interp_bvar, e, hm, hs1, readEnv_consList hi]
  rfl

/-- **The minors' typing gives `MinorOk`** for every constructor, from
the minors fitting their context — and the minor's application chain
along the fields and hypotheses is well-formed. -/
theorem minorOk_of_fits (φr : Name → Nat) (ρ : Nat → V)
    {ps : List V} (hps : ps.length = S.nP)
    (hp : FitsVals m.M (S.ψ (S.lparams.map φr)) base S.params ps) {m' : V}
    (hm : m' ∈ˢ interp (IndSpec.M₃ (S := S) m.M) φr (consList ps ρ) S.motiveTy) {mins : List V}
    (hmins : mins.length = S.n)
    (hmn : FitsVals (IndSpec.M₃ (S := S) m.M) φr (cons m' (consList ps ρ)) S.minorsCtx mins) :
    ∀ j c, S.ctors[j]? = some c →
      ∀ fs, IndSpec.FitsFields (S := S) m.M (S.lparams.map φr) (IndSpec.Fam (S := S) m.M (S.lparams.map φr) ps) ps c.fields fs →
        ∀ ihs, ListRel (IndSpec.IhTyped (S := S) m.M (S.lparams.map φr) ps m' fs) c.recFields ihs →
          appList (IndSpec.minorAt (S := S) mins j) (fs.reverse ++ ihs) ∈ˢ
            appList m' ((IndSpec.idxVals (S := S) m.M (S.lparams.map φr) (consList fs (envP ps)) c.idx).reverse ++
              [IndSpec.ctorVal (S := S) (S.lparams.map φr) j fs]) ∧
          SpineOk (IndSpec.minorAt (S := S) mins j) (fs.reverse ++ ihs) := by
  intro j c hc
  have hS := hok.scoped
  have R₃ := reader₃ hok m.M φr
  have hcm : c ∈ S.ctors := List.mem_of_getElem? hc
  have hj : j < S.n := (List.getElem?_eq_some_iff.mp hc).1
  rw [minorsCtx_eq] at hmn
  have hmem := IndSpec.fits_minorsFrom (S := S) S.ctors 0 _ mins hmn j c hc
  rw [Nat.zero_add] at hmem
  have hminsE : (mins.drop (S.n - j)).length = j := by simp [hmins]; omega
  have hidx := R₃.R.idxFit_of_wd hS hcm (wd_ctorType hs m hok hE hD hcm φr ρ)
    (ty_ctorType hs m hok hE hD hcm φr ρ) hpl hps hp
  -- the minor's type is well-denoted: an entry of the recursor's context
  have hwm : WellDenoted (IndSpec.M₃ (S := S) m.M) φr (consList (mins.drop (S.n - j)) (cons m' (consList ps ρ)))
      (S.minorTy c j) := by
    have hrec := wd_recType hpl hs m hok hE hD φr ρ
    rw [recType_eq, WellDenoted_mkPis] at hrec
    have h1 := (CtxWD_append' (Γ := S.famVars (S.n + 1) :: S.indicesAt (S.n + 1) ++ S.minorsCtx ++
      [S.motiveTy]) (Δ := S.params) hrec.1).2 ps ((R₃.R.fits_params hS).mpr hp)
    have h2 := (CtxWD_append' (Γ := S.famVars (S.n + 1) :: S.indicesAt (S.n + 1) ++ S.minorsCtx)
      (Δ := [S.motiveTy]) h1).2 [m'] ⟨trivial, by simpa using hm⟩
    have h3 := (CtxWD_append' (Γ := S.famVars (S.n + 1) :: S.indicesAt (S.n + 1))
      (Δ := S.minorsCtx) h2).1
    rw [minorsCtx_eq] at h3
    have := (wd_minorsFrom (S := S) (M' := IndSpec.M₃ (S := S) m.M) (φ' := φr) S.ctors 0 _ mins h3 hmn j c hc).1
    simpa [n] using this
  exact R₃.minorOk hS hpl hok.freshI hc hminsE hps hp hidx.1 hmem hwm

/-- **The recursor's set is in the recursor's type.** -/
theorem recSet_mem (φ : Name → Nat) (ρ : Nat → V) {lsr : List Level}
    (hlsr : lsr.length = S.recLparams.length) :
    IndSpec.recSet (S := S) m.M (lsr.map (Level.eval φ)) ∈ˢ
      interp (IndSpec.M₃ (S := S) m.M) (Level.substVal φ S.recLparams lsr) ρ S.recType := by
  have hS := hok.scoped
  have hagr := recAgree_of (S := S) φ hlsr
  have hval : ∀ n ∈ S.lparams, valOf S.recLparams (lsr.map (Level.eval φ)) n
      = Level.substVal φ S.recLparams lsr n :=
    fun n hn => recVal_agree φ hlsr n (S.lparams_sub_recLparams hn)
  have hls := block_levels_eq (S := S) φ hlsr
  have R₃ := reader₃ hok m.M (Level.substVal φ S.recLparams lsr)
  have R₂ := reader₂ hok m.M (Level.substVal φ S.recLparams lsr) hval
  have hwdC : ∀ c ∈ S.ctors, ∀ ps, ps.length = S.nP →
      FitsVals m.M (S.ψ (S.lparams.map (Level.substVal φ S.recLparams lsr))) base S.params ps →
      CtxWD (IndSpec.M₃ (S := S) m.M) (Level.substVal φ S.recLparams lsr) (consList ps ρ) (S.fieldCtx c.fields) :=
    fun c hc ps hps hp => (R₃.R.idxFit_of_wd hS hc (wd_ctorType hs m hok hE hD hc _ ρ) (ty_ctorType hs m hok hE hD hc _ ρ) hpl hps hp).1
  have hagree := R₂.agree_recCtx hS R₃ hagr hpl hok.freshI base ρ hwdC
  rw [recType_eq, interp_mkPis]
  show lamCtx (IndSpec.M₂ (S := S) m.M) (valOf S.recLparams (lsr.map (Level.eval φ))) base S.recCtx
      (fun ρ' => if S.qv (valOf S.recLparams (lsr.map (Level.eval φ))) then pt else
        IndSpec.recSem (S := S) m.M (S.lparams.map (valOf S.recLparams (lsr.map (Level.eval φ))))
          (readEnv S.nP (shiftE (1 + S.nI + S.n + 1) 0 ρ')) (ρ' (1 + S.nI + S.n))
          (readEnv S.n (shiftE (1 + S.nI) 0 ρ')) (readEnv S.nI (shiftE 1 0 ρ')) (ρ' 0)) ∈ˢ _
  rw [hls, hagr.q_holds]
  rw [lamCtx_congr₂ hagree (G := fun ρ' => if S.qv (Level.substVal φ S.recLparams lsr) then pt else
      IndSpec.recSem (S := S) m.M (S.lparams.map (Level.substVal φ S.recLparams lsr))
        (readEnv S.nP (shiftE (1 + S.nI + S.n + 1) 0 ρ')) (ρ' (1 + S.nI + S.n))
        (readEnv S.n (shiftE (1 + S.nI) 0 ρ')) (readEnv S.nI (shiftE 1 0 ρ')) (ρ' 0))
    fun vs hvs => by
      obtain ⟨t, is, mins, m', ps, rfl, hi, hmins, hps⟩ := IndSpec.fits_recCtx_split (S := S) hvs
      rw [recF_read S m.M _ hi hmins hps, recF_read S m.M _ hi hmins hps]]
  -- the motive's fibres over the family are types of the elimination universe
  have hmoT : ∀ ps m' (ρ' : Nat → V), ps.length = S.nP →
      FitsVals m.M (S.ψ (S.lparams.map (Level.substVal φ S.recLparams lsr))) base S.params ps →
      m' ∈ˢ interp (IndSpec.M₃ (S := S) m.M) (Level.substVal φ S.recLparams lsr) (consList ps ρ') S.motiveTy →
      ∀ is t, t ∈ˢ IndSpec.Fam (S := S) m.M (S.lparams.map (Level.substVal φ S.recLparams lsr)) ps is →
        appList m' (is.reverse ++ [t]) ∈ˢ
          (typeU (Level.eval (Level.substVal φ S.recLparams lsr) S.ℓ) : V) := by
    intro ps m' _ hps hp hm is t ht
    refine R₃.R.motiveOk_of_mem hS hps hp hm is
      (IndSpec.idx_fits_of_mem_Fam (S := S) m.M _ ?_ ht) t ht
    intro j c hc fs hfit
    have hcm : c ∈ S.ctors := List.mem_of_getElem? hc
    exact ((R₃.R.idxFit_of_wd hS hcm (wd_ctorType hs m hok hE hD hcm _ ρ)
      (ty_ctorType hs m hok hE hD hcm _ ρ) hpl hps hp).2 fs hfit).2.2
  refine lamCtx_mem_piCtx_if _ _ (interp_bddCtx ..) ?_ ?_ ?_
  · intro hq vs hvs
    obtain ⟨t, is, mins, m', ps, rfl, hi, hmins, hps⟩ := IndSpec.fits_recCtx_split (S := S) hvs
    obtain ⟨hp, hm, hmn, his, ht⟩ := (R₃.R.fits_recCtx_iff hS hi hmins hps).mp hvs
    rw [recF_read S m.M _ hi hmins hps, read_recBody S _ _ hi hmins]
    have hu : IndSpec.Uniq (S := S) m.M (S.lparams.map (Level.substVal φ S.recLparams lsr)) :=
      fun hz => uniq_of hpl hs m hok hE hD _ hz (large_of_q_false hq) hz
    exact IndSpec.recSem_mem (S := S) m.M _ hu hp m' mins
      (fun j c hc fs hfit ihs hihs => (minorOk_of_fits hpl hs m hok hE hD _ ρ hps hp hm hmins hmn j c hc fs hfit ihs hihs).1)
      (fun is t ht => IsTy_of_mem_typeU (hmoT ps m' _ hps hp hm is t ht)) ht
  · intro hq vs hvs
    obtain ⟨t, is, mins, m', ps, rfl, hi, hmins, hps⟩ := IndSpec.fits_recCtx_split (S := S) hvs
    obtain ⟨hp, hm, hmn, his, ht⟩ := (R₃.R.fits_recCtx_iff hS hi hmins hps).mp hvs
    rw [read_recBody S _ _ hi hmins]
    -- into `Prop` the motive's fibres are truth values, and inhabited
    have hz := S.q_holds (Level.substVal φ S.recLparams lsr)
    rw [hq, Bool.true_eq, beq_iff_eq] at hz
    have hmo : ∀ is t, t ∈ˢ IndSpec.Fam (S := S) m.M (S.lparams.map (Level.substVal φ S.recLparams lsr)) ps is →
        appList m' (is.reverse ++ [t]) ∈ˢ (univ 0 : V) := fun is t ht => by
      rw [← mem_typeU_zero, ← hz]; exact hmoT ps m' _ hps hp hm is t ht
    obtain ⟨v, hv⟩ := IndSpec.motive_inhabited (S := S) m.M _ m' mins
      (fun j c hc fs hfit ihs hihs => (minorOk_of_fits hpl hs m hok hE hD _ ρ hps hp hm hmins hmn j c hc fs hfit ihs hihs).1)
      (fun is t ht => Or.inl (hmo is t ht)) ht
    rw [← eq_pt_of_mem_univ_zero (hmo is t ht) hv]
    exact hv
  · intro vs hvs
    obtain ⟨t, is, mins, m', ps, rfl, hi, hmins, hps⟩ := IndSpec.fits_recCtx_split (S := S) hvs
    obtain ⟨hp, hm, hmn, his, ht⟩ := (R₃.R.fits_recCtx_iff hS hi hmins hps).mp hvs
    rw [read_recBody S _ _ hi hmins]
    exact IsTy_of_mem_typeU (hmoT ps m' _ hps hp hm is t ht)

/-- **The recursor's type law.** -/
theorem type_ok_rec (φ : Name → Nat) (ρ : Nat → V) {ls : List Level}
    (hls : ls.length = S.recInfo.lparams.length) :
    WellDenoted (IndSpec.M₃ (S := S) m.M) φ ρ (S.recInfo.type.instL S.recInfo.lparams ls) ∧
    IsTy (interp (IndSpec.M₃ (S := S) m.M) φ ρ (S.recInfo.type.instL S.recInfo.lparams ls)) ∧
    IndSpec.M₃ (S := S) m.M S.recName (ls.map (Level.eval φ)) ∈ˢ
      interp (IndSpec.M₃ (S := S) m.M) φ ρ (S.recInfo.type.instL S.recInfo.lparams ls) := by
  simp only [recInfo] at hls ⊢
  refine ⟨(WellDenoted_instL _ _ _ _ _ _).mpr (wd_recType hpl hs m hok hE hD _ ρ), ?_, ?_⟩
  · rw [interp_instL, recType_eq]
    exact IsTy_interp_mkPis _ _ fun h => by simp [recCtx] at h
  rw [interp_instL]
  have : IndSpec.M₃ (S := S) m.M S.recName (ls.map (Level.eval φ)) = IndSpec.recSet (S := S) m.M (ls.map (Level.eval φ)) := by
    simp [M₃]
  rw [this]
  exact recSet_mem hpl hs m hok hE hD φ ρ hls

end IndSpec

end ZfStages
