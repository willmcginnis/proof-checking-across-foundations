/-
SPDX-License-Identifier: Apache-2.0
Copied from con-leche (github.com/leanprover/con-leche), whitepaper/Fragment/InstallInd.lean at commit
4d3983423b57b7aa127118e1677517e5b40b959e,
Apache License 2.0, a copy in bounded-fragment/LICENSE-con-leche;
part of bounded-fragment.
CHANGED: classic file in namespace BoundedFragment (made by this project's unpublished copy script); calls
`S.f` of a copied `IndSpec` declaration written `IndSpec.f (S := S)`; the `IndSpec` block opens
`Fragment.IndSpec` for the class-free names. Over the restricted `EnvModel V adm env`:
the section takes `hE : EnvBelow adm bound env` and the block's level invariant
`hD : DeclBelow adm bound (.ind S)`. Every statement read at a valuation `φ` of the block's level
parameters now asks the family admitted there (`hφ : adm S.name (S.lparams.map φ)`: `wd_ctorType_of`,
`ty_ctorType_of`, `domsBounded_of`, `wd_ctorType`, `ty_ctorType`, `ordinary_univ`, `uniq_of`), or the
recursor (`hφ : adm S.recName (S.recLparams.map φ)`: `wd_recType`, `wd_ruleType`, `minorOk_of_fits`);
the type laws `type_ok_indF`, `type_ok_ind`, `type_ok_ctor`, `type_ok_rec`, `recSet_mem` take `adm` of
their constant at the use (`hadm`), as `EnvModel.type_ok` asks; `univ_of_sort_of`, `univ_of_sort` take
`CtxBelow` of the context and `Below` of the subject; the readers `reader₃`, `reader₂` take the family
level bound `hbd`, which `bd_of_adm` (new) derives from `hD` at an admitted valuation; `IsTy_indType`
takes the sort's bound; `indFib_of_readers` asks the readers and the family's membership only at
admitted valuations; `mIndF`'s family hypothesis `hF` asks membership only where `u₀ ≤ bound`.
Everything `Below` comes from `hD` (`InstallRead1.lean`, section `BlockBelow`). Class-free
declarations deleted (20; the imported `Fragment` ones are used; each marked where it stood).
Text otherwise upstream's.
-/

import Fragment.InstallScope
import BoundedFragment.InstallRead1
import BoundedFragment.InstallRead3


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

namespace BoundedFragment
open Fragment
open BoundedFragment.SetLib BoundedFragment.UnivLib BoundedFragment.IndLib

universe u

variable {V : Type u} [IndLib V] [LevelOracle]

namespace IndSpec
open Fragment.IndSpec

variable {env : Env} {S : IndSpec}

/-! ## The setting -/

-- (class-free, reused by import: Fragment.IndSpec.Ok.fresh)

-- (class-free, reused by import: Fragment.IndSpec.Ok.freshI)

-- (class-free, reused by import: Fragment.IndSpec.Ok.scoped)

-- (class-free, reused by import: Fragment.IndSpec.Ok.nodup)

-- (class-free, reused by import: Fragment.IndSpec.Ok.nodup_ctors)

-- (class-free, reused by import: Fragment.IndSpec.Ok.name_not_mem)

-- (class-free, reused by import: Fragment.IndSpec.Ok.rec_not_mem)

-- (class-free, reused by import: Fragment.IndSpec.Ok.name_ne_rec)

-- (class-free, reused by import: Fragment.IndSpec.Ok.ctorOf?_name)

-- (class-free, reused by import: Fragment.IndSpec.Ok.ctorOf?_rec)

-- (class-free, reused by import: Fragment.IndSpec.Ok.ctor_ne_rec)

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

-- (class-free, reused by import: Fragment.IndSpec.noCont_of_plain)

-- (class-free, reused by import: Fragment.IndSpec.Ok.noCont)

/-- The final assignment reads the former and the constructors. -/
theorem reader₃ (hpl : S.nest = none) (hok : S.Ok env) (M : Name → List Nat → V) (φ : Name → Nat)
    (hbd : S.u₀ (S.lparams.map φ) ≤ SetLib.bound (V := V)) :
    IndSpec.Reader₂ (S := S) (env := env) M φ (IndSpec.M₃ (S := S) M) φ where
  R :=
    { agree := agree_M₃ hok M
      fam := fun ls' => by
        simp [M₃, M₂, M₁, M₁F, hok.name_ne_rec, hok.ctorOf?_name]
      val := fun _ _ => rfl
      adm := fun ps is _ _ => IndSpec.adm_Fam_of (S := S) M _ hbd (fun c hc => (hok.scoped.2.2.2.1 c hc).2.1)
        (IndSpec.contOk_of_plain (S := S) M _ hpl ps) is }
  ctor := fun j c hc ls' => by
    simp [M₃, M₂, hok.ctor_ne_rec hc, S.ctorOf?_of_getElem? hok.nodup_ctors hc]

/-- The model with the former, as a reader of the constructors' sets
too (it does not read them, but the reader structure asks). -/
theorem reader₂ (hpl : S.nest = none) (hok : S.Ok env) (M : Name → List Nat → V) (φ : Name → Nat)
    {φ' : Name → Nat} (hφ : ∀ n ∈ S.lparams, φ' n = φ n) (hbd : S.u₀ (S.lparams.map φ) ≤ SetLib.bound (V := V)) :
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
      adm := fun ps is _ _ => IndSpec.adm_Fam_of (S := S) M _ hbd (fun c hc => (hok.scoped.2.2.2.1 c hc).2.1)
        (IndSpec.contOk_of_plain (S := S) M _ hpl ps) is }
  ctor := fun j c hc ls' => by
    simp [M₂, S.ctorOf?_of_getElem? hok.nodup_ctors hc]

-- (class-free, reused by import: Fragment.IndSpec.lparams_map_substVal)

omit [LevelOracle] in
/-- **The fibre law of a former read by readers**: an
assignment that reads the block at every valuation, with a family in
the result universe (`Reader.adm` makes it admissible), satisfies
`IndFibLaw` at the former — at the use's levels the reader's valuation
evaluates the stored sort as the use does (`Level.eval_subst`), and the
family applied has the fibres that sort says (`Reader.fib_app`).
Every installation stage that stores the former reads it so (`mIndF`,
`mInd`, and the nested stages). -/
theorem indFib_of_readers {adm : Name → List Nat → Prop} {M M' : Name → List Nat → V}
    {F : List Nat → List V → List V → V}
    (hS : S.Scoped env)
    (hR : ∀ φ, adm S.name (S.lparams.map φ) → IndSpec.Reader (S := S) (env := env) M φ F M' φ)
    (hF : ∀ φ ps is, adm S.name (S.lparams.map φ) → FitsVals M (S.ψ (S.lparams.map φ)) base S.params ps →
      FitsVals M (S.ψ (S.lparams.map φ)) (envP ps) S.indices is →
      F (S.lparams.map φ) ps is ∈ˢ (typeU (S.u₀ (S.lparams.map φ)) : V)) :
    IndFibLaw adm M' S.name S.indInfo S.nP S.nI S := by
  intro φ ρ ls vs hls hadm hvs hfit
  simp only [indInfo] at hls hfit ⊢
  have hadm' : adm S.name (S.lparams.map (Level.substVal φ S.lparams ls)) := by
    rw [map_substVal_eq φ hS.2.2.2.2.2.1 hls]; exact hadm
  have R := hR (Level.substVal φ S.lparams ls) hadm'
  rw [TeleFitV_instL] at hfit
  rw [R.fam, ← map_substVal_eq φ hS.2.2.2.2.2.1 hls]
  have hz : S.z (S.lparams.map (Level.substVal φ S.lparams ls))
      = (Level.eval φ (S.sort.subst S.lparams ls) == 0) := by
    rw [Level.eval_subst, ← R.u₀_eq hS.2.2.1]
    unfold z
    cases h : S.u₀ (S.lparams.map (Level.substVal φ S.lparams ls)) <;> simp
  rw [← hz]
  exact R.fib_app hS (fun ps is => hF _ ps is hadm') hvs hfit

/-! ## The model of the environment with the former -/

variable {adm : Name → List Nat → Prop}
variable (hpl : S.nest = none) (hs : Env.Scoped env) (m : EnvModel V adm env) (hok : S.Ok env)
  (hE : EnvBelow adm (SetLib.bound (V := V)) env) (hD : DeclBelow adm (SetLib.bound (V := V)) (.ind S))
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
`closed_of_acc` consumes.  (An arbitrary family of the universe need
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
/-- That assignment is a reader of the block at the family `F`. -/
theorem readerF (M : Name → List Nat → V) (F : List Nat → List V → List V → V)
    (hFa : ∀ ls' ps is, IndSpec.adm (S := S) ls' (F ls' ps is) = F ls' ps is) (φ : Name → Nat) :
    IndSpec.Reader (S := S) (env := env) M φ F (IndSpec.M₁F (S := S) M F) φ where
  agree := agree_M₁F hok M F
  fam := fun ls' => by simp [M₁F]
  val := fun _ _ => rfl
  adm := fun ps is _ _ => hFa _ ps is

omit [LevelOracle] hpl hs m hok hE hD in
/-- The former's type denotes a type: a function space, or a sort's universe. -/
theorem IsTy_indType (S : IndSpec) (M' : Name → List Nat → V) (φ : Name → Nat) (ρ : Nat → V)
    (hsort : Level.eval φ S.sort ≤ SetLib.bound (V := V)) :
    IsTy (interp M' φ ρ S.indType) := by
  unfold indType
  exact IsTy_interp_mkPis M' φ fun _ => by rw [interp_sort]; exact IsTy_typeU _ hsort

omit hs m hE in
/-- **The family's level is below the bound** where the family is admitted (bounded copy, new):
the family's sort is a `sort` node of the former's stored type (`u₀_le_of_adm`). -/
theorem bd_of_adm {φ : Name → Nat} (hφ : adm S.name (S.lparams.map φ)) :
    S.u₀ (S.lparams.map φ) ≤ SetLib.bound (V := V) :=
  u₀_le_of_adm hD hpl hok.scoped.2.2.1 hφ

/-- **The former's type law at any family of types.** -/
theorem type_ok_indF (F : List Nat → List V → List V → V)
    (hF : ∀ ls' ps is, S.u₀ ls' ≤ SetLib.bound (V := V) → F ls' ps is ∈ˢ (typeU (S.u₀ ls') : V))
    (hFa : ∀ ls' ps is, IndSpec.adm (S := S) ls' (F ls' ps is) = F ls' ps is) (φ : Name → Nat) (ρ : Nat → V)
    {ls : List Level} (hls : ls.length = S.indInfo.lparams.length)
    (hadm : adm S.name (ls.map (Level.eval φ))) :
    WellDenoted (IndSpec.M₁F (S := S) m.M F) φ ρ (S.indInfo.type.instL S.indInfo.lparams ls) ∧
    IsTy (interp (IndSpec.M₁F (S := S) m.M F) φ ρ (S.indInfo.type.instL S.indInfo.lparams ls)) ∧
    IndSpec.M₁F (S := S) m.M F S.name (ls.map (Level.eval φ)) ∈ˢ
      interp (IndSpec.M₁F (S := S) m.M F) φ ρ (S.indInfo.type.instL S.indInfo.lparams ls) := by
  obtain ⟨T, hT⟩ := hok.2.2.2.1
  simp only [indInfo] at hls ⊢
  have hφ : adm S.name (S.lparams.map (Level.substVal φ S.lparams ls)) := by
    rw [lparams_map_substVal hok φ hls]; exact hadm
  have hbd := bd_of_adm (V := V) hpl hok hD hφ
  have hsound := (infer_sound (m := m.transport hs (IndSpec.M₁F (S := S) m.M F) (agree_M₁F hok m.M F))
    (φ := Level.substVal φ S.lparams ls) hE hT ctxBelow_nil (indType_below hD hpl hφ) ρ (Sat_nil _ _ _)).1
  refine ⟨(WellDenoted_instL _ _ _ _ _ _).mpr hsound, by rw [interp_instL]; exact IsTy_indType _ _ _ _ (Nat.le_of_lt (indType_sort_lt (indType_below hD hpl hφ))),
    ?_⟩
  rw [interp_instL, (readerF hok m.M F hFa φ).fam, ← lparams_map_substVal hok φ hls]
  exact (readerF hok m.M F hFa (Level.substVal φ S.lparams ls)).famSet_mem hok.scoped
    (fun ps is _ _ => hF _ ps is hbd) hbd ρ

/-- **The environment with the former has a model for every family of
the universe**, the former its graph. -/
noncomputable def mIndF (F : List Nat → List V → List V → V)
    (hF : ∀ ls' ps is, S.u₀ ls' ≤ SetLib.bound (V := V) → F ls' ps is ∈ˢ (typeU (S.u₀ ls') : V))
    (hFa : ∀ ls' ps is, IndSpec.adm (S := S) ls' (F ls' ps is) = F ls' ps is) :
    EnvModel V adm (S.envInd env) where
  M := IndSpec.M₁F (S := S) m.M F
  type_ok := fun c ci hfind φ ρ ls hls hadm => by
    rw [S.envInd_find?] at hfind
    split at hfind
    · rename_i h
      subst h
      cases hfind
      exact type_ok_indF hpl hs m hok hE hD F hF hFa φ ρ hls hadm
    · exact (m.transport hs (IndSpec.M₁F (S := S) m.M F) (agree_M₁F hok m.M F)).type_ok c ci hfind φ ρ ls hls hadm
  unfold := fun c ci v hfind hv φ ρ ls hls hadm => by
    rw [S.envInd_find?] at hfind
    split at hfind
    · cases hfind; simp [indInfo, ConstInfo.value?, ConstKind.value?] at hv
    · exact (m.transport hs (IndSpec.M₁F (S := S) m.M F) (agree_M₁F hok m.M F)).unfold c ci v hfind hv φ ρ ls hls hadm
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
  rec_rules_nested := fun c ci nP nM nMin nI rules hfind hkind rl hrl lvs pinst hinst cij I nPc nf
      hcij hcijk => by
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
      · exact (m.transport hs (IndSpec.M₁F (S := S) m.M F) (agree_M₁F hok m.M F)).rec_rules_nested c ci nP nM nMin
          nI rules hfind hkind rl hrl lvs pinst hinst cij I nPc nf hcij hcijk
  ind_fib := fun I ci nP nI cs S' hfind hkind => by
    rw [S.envInd_find?] at hfind
    split at hfind
    · rename_i h
      subst h
      cases hfind
      simp only [indInfo, ConstKind.induct.injEq] at hkind
      obtain ⟨rfl, rfl, -, rfl⟩ := hkind
      exact indFib_of_readers hok.scoped (fun φ _ => readerF hok m.M F hFa φ)
        fun _ ps is hφ _ _ => hF _ ps is (bd_of_adm (V := V) hpl hok hD hφ)
    · exact (m.transport hs (IndSpec.M₁F (S := S) m.M F) (agree_M₁F hok m.M F)).ind_fib I ci nP nI cs S'
        hfind hkind
  rec_rules_k := fun c ci nP nM nMin nI rules hfind hkind rl hrl hk => by
    rw [S.envInd_find?] at hfind
    split at hfind
    · cases hfind; simp [indInfo] at hkind
    · exact (m.transport hs (IndSpec.M₁F (S := S) m.M F) (agree_M₁F hok m.M F)).rec_rules_k c ci nP nM nMin nI rules hfind hkind rl hrl hk

theorem mIndF_M (F : List Nat → List V → List V → V)
    (hF : ∀ ls' ps is, S.u₀ ls' ≤ SetLib.bound (V := V) → F ls' ps is ∈ˢ (typeU (S.u₀ ls') : V))
    (hFa : ∀ ls' ps is, IndSpec.adm (S := S) ls' (F ls' ps is) = F ls' ps is) :
    (mIndF hpl hs m hok hE hD F hF hFa).M = IndSpec.M₁F (S := S) m.M F := rfl

omit hs m in
/-- A constructor's type is well-denoted at every valuation that admits the family, in any
model of the environment with the former. -/
theorem wd_ctorType_of (mX : EnvModel V adm (S.envInd env)) {c : CtorSpec} (hc : c ∈ S.ctors)
    (φ : Name → Nat) (hφ : adm S.name (S.lparams.map φ)) (ρ : Nat → V) :
    WellDenoted mX.M φ ρ (S.ctorType c) := by
  obtain ⟨T, u, hT, -⟩ := (hok.2.2.2.2.1 c hc).1
  exact (infer_sound (m := mX) (φ := φ) (envBelow_envInd hE hD hpl) hT ctxBelow_nil
    (ctorType_below hD hpl hc hφ) ρ (Sat_nil _ _ _)).1

omit hs m in
/-- A constructor's type is a type: the checker found it a sort. -/
theorem ty_ctorType_of (mX : EnvModel V adm (S.envInd env)) {c : CtorSpec} (hc : c ∈ S.ctors)
    (φ : Name → Nat) (hφ : adm S.name (S.lparams.map φ)) (ρ : Nat → V) :
    IsTy (interp mX.M φ ρ (S.ctorType c)) := by
  obtain ⟨T, u, hT, hR⟩ := (hok.2.2.2.2.1 c hc).1
  have hE' := envBelow_envInd hE hD hpl
  have hb := ctorType_below hD hpl hc hφ
  exact IsTy_of_mem_typeU (Infer.mem_typeU_of (m := mX) (infer_sound hE' hT ctxBelow_nil hb)
    (red_sound hE' hR ctxBelow_nil (infer_belowTy hE' hT ctxBelow_nil hb)) (Sat_nil _ _ ρ)).2

/-! ## The domains met along a fitting instance are members -/

-- (class-free, reused by import: Fragment.IndSpec.fieldCtx_drop)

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

omit hs m hok in
/-- The sort of a field's domain bounds its set (the universe bound),
read off the checker's sort facts at a satisfying environment, in any
model of the environment with the former. -/
theorem univ_of_sort_of (mX : EnvModel V adm (S.envInd env)) {Γ : List Expr} {A s : Expr} {v : Level}
    (hI : Infer (S.envInd env) Γ A s) (hR : Red (S.envInd env) Γ s (.sort v)) (φ : Name → Nat)
    (hΓ : CtxBelow adm (SetLib.bound (V := V)) φ Γ) (hA : Below adm (SetLib.bound (V := V)) φ A)
    {ρ : Nat → V} (hsat : Sat mX.M φ Γ ρ) :
    interp mX.M φ ρ A ∈ˢ (univ (Level.eval φ v) : V) := by
  have hE' := envBelow_envInd hE hD hpl
  obtain ⟨-, hws, hTs, hmem⟩ := infer_sound (m := mX) (φ := φ) hE' hI hΓ hA ρ hsat
  obtain ⟨-, heq⟩ := red_sound (m := mX) (φ := φ) hE' hR hΓ (infer_belowTy hE' hI hΓ hA) ρ hsat hws
    hTs.ne_pt
  rw [heq, interp_sort] at hmem
  exact mem_univ_of_mem_typeU hmem

/-- **The universe bound on the fields, at every family of the result
universe**: the one-fibre family (`oneSet`, a family of types) is the
former's denotation in the model `mIndF`; the checker's sort facts on
every field and every binder of a reflexive field's telescope, read
there at the values fitting the earlier fields, bound the field's set
at that family, hence at every family (`domsBounded_of_fam`: no field
reads an earlier recursive field).  Con-leche:
`FieldsOkB` at every hole frame, from the holes-in-context check. -/
theorem domsBounded_of (φ : Name → Nat) (hφ : adm S.name (S.lparams.map φ)) (ρ : Nat → V) {ps : List V}
    (hps : ps.length = S.nP)
    (hp : FitsVals m.M (S.ψ (S.lparams.map φ)) base S.params ps) :
    IndSpec.DomsBounded (S := S) m.M (S.lparams.map φ) ps := by
  refine IndSpec.domsBounded_of_fam (S := S) m.M _ (fun c hc => (hok.scoped.2.2.2.1 c hc).2.1)
    (IndSpec.contOk_of_plain (S := S) m.M _ hpl ps) (Y := IndSpec.oneSet (S := S) _) (y := IndSpec.oneVal (S := S) _)
    (fun _ => IndSpec.oneSet_mem_univ (S := S) _ (bd_of_adm (V := V) hpl hok hD hφ)) (IndSpec.oneVal_mem_adm (S := S) _) ?_
  intro hz c hc k f hpos hk fs hfs
  -- the one-fibre family, at every level list: a family of types
  let F : List Nat → List V → List V → V := fun ls' _ _ => IndSpec.oneSet (S := S) ls'
  have hF : ∀ ls' ps' is, S.u₀ ls' ≤ SetLib.bound (V := V) → F ls' ps' is ∈ˢ (typeU (S.u₀ ls') : V) :=
    fun ls' _ _ hb => IndSpec.oneSet_mem_typeU (S := S) ls' hb
  have hFa : ∀ ls' ps' is, IndSpec.adm (S := S) ls' (F ls' ps' is) = F ls' ps' is := fun ls' _ _ => IndSpec.adm_oneSet (S := S) ls'
  have hFps : F (S.lparams.map φ) ps = constFam (IndSpec.oneSet (S := S) (S.lparams.map φ)) := rfl
  have R := readerF hok m.M F hFa φ
  have hS := hok.scoped
  -- the constructor's type is well-denoted in that model: its contexts are
  have hwd := wd_ctorType_of hpl hok hE hD (mIndF hpl hs m hok hE hD F hF hFa) hc φ hφ ρ
  have hbd := bd_of_adm (V := V) hpl hok hD hφ
  obtain ⟨hFld, hPar⟩ := ctorType_ctx_below (ctorType_below hD hpl hc hφ)
  unfold ctorType at hwd
  rw [WellDenoted_mkPis] at hwd
  obtain ⟨hctx, -⟩ := hwd
  obtain ⟨hpar, hfld⟩ := CtxWD_append' hctx
  have hp' : FitsVals (mIndF hpl hs m hok hE hD F hF hFa).M φ ρ S.params ps := (R.fits_params hS).mpr hp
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
  have hwdD : CtxWD (mIndF hpl hs m hok hE hD F hF hFa).M φ (consList ps ρ) (S.fieldCtx (c.fields.drop (c.fields.length - k))) := by
    rw [← S.fieldCtx_drop]; exact CtxWD_drop _ _ _ hwdF
  have hfs' : FitsVals (mIndF hpl hs m hok hE hD F hF hFa).M φ (consList ps ρ) (S.fieldCtx (c.fields.drop (c.fields.length - k))) fs := by
    refine (R.fits_fieldCtx hS (NestFit_of_plain hpl) hscD hps hp hwdD).1.mpr ?_
    rwa [hFps]
  have hl : fs.length = k := by
    have := IndSpec.FitsFields_length (S := S) m.M _ hfs
    rw [this, List.length_drop]; omega
  -- the position, and the field's own context satisfied
  have hki : c.fields.length - 1 - k + 1 = c.fields.length - k := by omega
  have hkk : c.fields.length - 1 - (c.fields.length - 1 - k) = k := by omega
  have hget : (S.fieldCtx c.fields)[c.fields.length - 1 - k]? = some (S.fieldDom k f) := by
    rw [S.fieldCtx_getElem?, hpos, hkk]; rfl
  have hsc' : S.fieldScoped env k f := by
    have := hsc _ f hpos
    rw [hkk] at this
    exact this
  have hfsE : FitsVals (mIndF hpl hs m hok hE hD F hF hFa).M φ (consList ps ρ)
      ((S.fieldCtx c.fields).drop (c.fields.length - 1 - k + 1)) fs := by
    rw [hki, S.fieldCtx_drop]; exact hfs'
  have hsatF : Sat (mIndF hpl hs m hok hE hD F hF hFa).M φ ((S.fieldCtx c.fields).drop (c.fields.length - 1 - k + 1) ++ S.params)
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
  cases f with
  | container => simp [fieldScoped, hpl] at hsc'
  | ordinary A =>
    obtain ⟨s, v, hI, hR, hb, -⟩ := (hok.2.2.2.2.1 c hc).2.1 _ A hget
    have hmem := univ_of_sort_of hpl hE hD (mIndF hpl hs m hok hE hD F hF hFa) hI hR φ
      (ctxBelow_append (ctxBelow_drop hFld _) hPar) (hFld _ (List.mem_of_getElem? hget)) hsatF
    rw [mIndF_M, consList_append] at hmem
    rw [R.read hsc' (vs := fs) (ps := ps) (ρ := ρ) (by simp [hl, hps]; omega)] at hmem
    exact univ_mono (hbound hb) hbd hmem
  | reflexive tele es =>
    intro t T hT ys hys
    -- the telescope is well-denoted at every fitting frame
    have hwdT : ∀ ws ws', FitsVals (mIndF hpl hs m hok hE hD F hF hFa).M φ ρ S.params ws →
        FitsVals (mIndF hpl hs m hok hE hD F hF hFa).M φ (consList ws ρ)
          ((S.fieldCtx c.fields).drop (c.fields.length - 1 - k + 1)) ws' →
        CtxWD (mIndF hpl hs m hok hE hD F hF hFa).M φ (consList ws' (consList ws ρ)) tele := by
      intro ws ws' hws hws'
      have := CtxWD_getElem? _ _ (hfld ws hws) hget ws' hws'
      simp only [fieldDom] at this
      rw [WellDenoted_mkPis] at this
      exact this.1
    have hagT := R.agree_tele hsc'.1 hl hps (ρ := ρ)
    have hys' : FitsVals (mIndF hpl hs m hok hE hD F hF hFa).M φ (consList fs (consList ps ρ)) (tele.drop (t + 1)) ys :=
      (FitsVals_congr₂ (CtxAgree_drop hagT _)).mpr hys
    have hyl : ys.length = tele.length - (t + 1) := by
      have := FitsVals_length _ _ hys'; simpa using this
    obtain ⟨s, w, hI, hR, hb⟩ := (hok.2.2.2.2.1 c hc).2.2.1 _ tele es hpos _ T hT
    -- the telescope entry's context, satisfied
    have hsat : Sat (mIndF hpl hs m hok hE hD F hF hFa).M φ (tele.drop (t + 1) ++
        (S.fieldCtx c.fields).drop (c.fields.length - 1 - k + 1) ++ S.params)
        (consList (ys ++ fs ++ ps) ρ) := by
      refine Sat_of_fits _ _ ?_ ?_
      · refine CtxWD_append_of _ _ hpar fun ws hws => ?_
        refine CtxWD_append_of _ _ (CtxWD_drop _ _ _ (hfld ws hws)) fun ws' hws' => ?_
        exact CtxWD_drop _ _ _ (hwdT ws ws' hws hws')
      · refine (FitsVals_append _ _ (by simp [hyl, hl, S.length_fieldCtx]; omega)).mpr ⟨hp', ?_⟩
        exact (FitsVals_append _ _ (by simp [hyl])).mpr ⟨hfsE, hys'⟩
    have hTele := ((below_mkPis _ _).1 (hFld _ (List.mem_of_getElem? hget))).1
    have hmem := univ_of_sort_of hpl hE hD (mIndF hpl hs m hok hE hD F hF hFa) hI hR φ
      (ctxBelow_append (ctxBelow_append (ctxBelow_drop hTele _) (ctxBelow_drop hFld _)) hPar)
      (hTele T (List.mem_of_getElem? hT)) hsat
    rw [mIndF_M, consList_append, consList_append] at hmem
    rw [← consList_append,
      R.read (hsc'.1 _ T hT) (vs := ys ++ fs) (ps := ps) (ρ := ρ)
        (by simp [hyl, hl, hps]; omega), consList_append] at hmem
    exact univ_mono (hbound hb) hbd hmem

/-! ## The model of the environment with the former, at the final assignment -/

/-- The old model at the final assignment. -/
noncomputable def m₃ : EnvModel V adm env := m.transport hs (IndSpec.M₃ (S := S) m.M) (agree_M₃ hok m.M)

omit hpl hE hD in
theorem m₃_M : (m₃ hs m hok).M = IndSpec.M₃ (S := S) m.M := rfl

/-- **The former's type law**: its type is a well-denoted type and its
set is a member — the fibres are types (`Fam_mem_typeU`). -/
theorem type_ok_ind (φ : Name → Nat) (ρ : Nat → V) {ls : List Level}
    (hls : ls.length = S.indInfo.lparams.length) (hadm : adm S.name (ls.map (Level.eval φ))) :
    WellDenoted (IndSpec.M₃ (S := S) m.M) φ ρ (S.indInfo.type.instL S.indInfo.lparams ls) ∧
    IsTy (interp (IndSpec.M₃ (S := S) m.M) φ ρ (S.indInfo.type.instL S.indInfo.lparams ls)) ∧
    IndSpec.M₃ (S := S) m.M S.name (ls.map (Level.eval φ)) ∈ˢ
      interp (IndSpec.M₃ (S := S) m.M) φ ρ (S.indInfo.type.instL S.indInfo.lparams ls) := by
  obtain ⟨T, hT⟩ := hok.2.2.2.1
  simp only [indInfo] at hls ⊢
  have hφ : adm S.name (S.lparams.map (Level.substVal φ S.lparams ls)) := by
    rw [lparams_map_substVal hok φ hls]; exact hadm
  have hbd := bd_of_adm (V := V) hpl hok hD hφ
  have hsound := (infer_sound (m := m₃ hs m hok) (φ := Level.substVal φ S.lparams ls) hE hT ctxBelow_nil
    (indType_below hD hpl hφ) ρ (Sat_nil _ _ _)).1
  rw [m₃_M] at hsound
  refine ⟨(WellDenoted_instL _ _ _ _ _ _).mpr hsound, by rw [interp_instL]; exact IsTy_indType _ _ _ _ (Nat.le_of_lt (indType_sort_lt (indType_below hD hpl hφ))),
    ?_⟩
  rw [interp_instL, (reader₃ hpl hok m.M _ hbd).R.fam, ← lparams_map_substVal hok φ hls]
  refine (reader₃ hpl hok m.M (Level.substVal φ S.lparams ls) hbd).R.famSet_mem hok.scoped
    (fun ps is hp _ => ?_) hbd ρ
  have hps : ps.length = S.nP := by have := FitsVals_length _ _ hp; simpa [nP] using this
  exact IndSpec.Fam_mem_typeU (S := S) m.M _ hbd (fun c hc => (hok.scoped.2.2.2.1 c hc).2.1)
    (domsBounded_of hpl hs m hok hE hD _ hφ ρ hps hp) (IndSpec.contOk_of_plain (S := S) m.M _ hpl ps) is

/-- The environment with the former has a model at the final
assignment. -/
noncomputable def mInd : EnvModel V adm (S.envInd env) where
  M := IndSpec.M₃ (S := S) m.M
  type_ok := fun c ci hfind φ ρ ls hls hadm => by
    rw [S.envInd_find?] at hfind
    split at hfind
    · rename_i h
      subst h
      cases hfind
      exact type_ok_ind hpl hs m hok hE hD φ ρ hls hadm
    · exact (m₃ hs m hok).type_ok c ci hfind φ ρ ls hls hadm
  unfold := fun c ci v hfind hv φ ρ ls hls hadm => by
    rw [S.envInd_find?] at hfind
    split at hfind
    · cases hfind; simp [indInfo, ConstInfo.value?, ConstKind.value?] at hv
    · exact (m₃ hs m hok).unfold c ci v hfind hv φ ρ ls hls hadm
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
  rec_rules_nested := fun c ci nP nM nMin nI rules hfind hkind rl hrl lvs pinst hinst cij I nPc nf
      hcij hcijk => by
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
      · exact (m₃ hs m hok).rec_rules_nested c ci nP nM nMin nI rules hfind hkind rl hrl lvs pinst
          hinst cij I nPc nf hcij hcijk
  ind_fib := fun I ci nP nI cs S' hfind hkind => by
    rw [S.envInd_find?] at hfind
    split at hfind
    · rename_i h
      subst h
      cases hfind
      simp only [indInfo, ConstKind.induct.injEq] at hkind
      obtain ⟨rfl, rfl, -, rfl⟩ := hkind
      exact indFib_of_readers hok.scoped
        (fun φ hφ => (reader₃ hpl hok m.M φ (bd_of_adm (V := V) hpl hok hD hφ)).R)
        fun φ ps is hφ hp _ => IndSpec.Fam_mem_typeU (S := S) m.M _ (bd_of_adm (V := V) hpl hok hD hφ)
          (fun c hc => (hok.scoped.2.2.2.1 c hc).2.1)
          (domsBounded_of hpl hs m hok hE hD φ hφ base
            (by have := FitsVals_length _ _ hp; simpa [nP] using this) hp)
          (IndSpec.contOk_of_plain (S := S) m.M _ hpl ps) is
    · exact (m₃ hs m hok).ind_fib I ci nP nI cs S' hfind hkind
  rec_rules_k := fun c ci nP nM nMin nI rules hfind hkind rl hrl hk => by
    rw [S.envInd_find?] at hfind
    split at hfind
    · cases hfind; simp [indInfo] at hkind
    · exact (m₃ hs m hok).rec_rules_k c ci nP nM nMin nI rules hfind hkind rl hrl hk

theorem mInd_M : (mInd hpl hs m hok hE hD).M = IndSpec.M₃ (S := S) m.M := rfl

/-- A constructor's type is well-denoted at every valuation. -/
theorem wd_ctorType {c : CtorSpec} (hc : c ∈ S.ctors) (φ : Name → Nat)
    (hφ : adm S.name (S.lparams.map φ)) (ρ : Nat → V) :
    WellDenoted (IndSpec.M₃ (S := S) m.M) φ ρ (S.ctorType c) :=
  wd_ctorType_of hpl hok hE hD (mInd hpl hs m hok hE hD) hc φ hφ ρ

/-- A constructor's type is a type in the final model. -/
theorem ty_ctorType {c : CtorSpec} (hc : c ∈ S.ctors) (φ : Name → Nat)
    (hφ : adm S.name (S.lparams.map φ)) (ρ : Nat → V) :
    IsTy (interp (IndSpec.M₃ (S := S) m.M) φ ρ (S.ctorType c)) :=
  ty_ctorType_of hpl hok hE hD (mInd hpl hs m hok hE hD) hc φ hφ ρ

/-- The universe bound in the final model. -/
theorem univ_of_sort {Γ : List Expr} {A s : Expr} {v : Level}
    (hI : Infer (S.envInd env) Γ A s) (hR : Red (S.envInd env) Γ s (.sort v)) (φ : Name → Nat)
    (hΓ : CtxBelow adm (SetLib.bound (V := V)) φ Γ) (hA : Below adm (SetLib.bound (V := V)) φ A)
    {ρ : Nat → V} (hsat : Sat (IndSpec.M₃ (S := S) m.M) φ Γ ρ) :
    interp (IndSpec.M₃ (S := S) m.M) φ ρ A ∈ˢ (univ (Level.eval φ v) : V) :=
  univ_of_sort_of hpl hE hD (mInd hpl hs m hok hE hD) hI hR φ hΓ hA hsat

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

/-- An ordinary field's set is in the universe its sort names, at
fitting fields, and the checker's criteria on that sort hold. -/
theorem ordinary_univ (φ : Name → Nat) (hφ : adm S.name (S.lparams.map φ)) (ρ : Nat → V) {ps : List V}
    (hps : ps.length = S.nP)
    (hp : FitsVals m.M (S.ψ (S.lparams.map φ)) base S.params ps) {c : CtorSpec} (hc : c ∈ S.ctors)
    {fs : List V} (hfit : IndSpec.FitsFields (S := S) m.M (S.lparams.map φ) (IndSpec.Fam (S := S) m.M (S.lparams.map φ) ps) ps c.fields fs) {k : Nat} {A : Expr}
    (hpos : c.fields[c.fields.length - 1 - k]? = some (.ordinary A)) (hk : k < c.fields.length) :
    ∃ v : Level, S.FieldBound v ∧ S.SubsingletonField v (c.fields.length - 1 - k) c.idx ∧
      interp m.M (S.ψ (S.lparams.map φ)) (consList (earlier fs k) (envP ps)) A ∈ˢ
        (univ (Level.eval φ v) : V) := by
  have R := (reader₃ hpl hok m.M φ (bd_of_adm (V := V) hpl hok hD hφ)).R
  obtain ⟨hFld, hPar⟩ := ctorType_ctx_below (ctorType_below hD hpl hc hφ)
  have hS := hok.scoped
  have hwd := wd_ctorType hpl hs m hok hE hD hc φ hφ ρ
  unfold ctorType at hwd
  rw [WellDenoted_mkPis] at hwd
  obtain ⟨hctx, -⟩ := hwd
  obtain ⟨hpar, hfld⟩ := CtxWD_append' hctx
  have hp' : FitsVals (IndSpec.M₃ (S := S) m.M) φ ρ S.params ps := (R.fits_params hS).mpr hp
  have hwdF := hfld ps hp'
  have hsc := (hS.2.2.2.1 c hc).1
  have hfs := (R.fits_fieldCtx hS (NestFit_of_plain hpl) hsc hps hp hwdF (vs := fs)).1.mpr hfit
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
  refine ⟨v, hb, hsub, ?_⟩
  have hmem := univ_of_sort hpl hs m hok hE hD hI hR φ (ctxBelow_append (ctxBelow_drop hFld _) hPar)
    (hFld _ (List.mem_of_getElem? hget)) hsatF
  rw [consList_append] at hmem
  rw [R.read hsc' (vs := earlier fs k) (ps := ps) (ρ := ρ) (by simp [hel, hps]; omega)] at hmem
  exact hmem

/-- **Uniqueness of decodings** under the subsingleton
criterion: at a proposition with a large eliminator the checker admits
at most one constructor, every field of which is a proposition or one
of the indices. -/
theorem uniq_of (φ : Name → Nat) (hφ : adm S.name (S.lparams.map φ)) (hz : S.z (S.lparams.map φ) = true)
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
      (fun _ _ hy => eq_pt_of_mem_univ_zero (IndSpec.fibre_mem_univ_zero (S := S) _ (IndSpec.Fam_inUniv (S := S) m.M _ ps (bd_of_adm (V := V) hpl hok hD hφ)) hz _)
        (IndSpec.reflBody_sub (S := S) _ _ _ _ hy))
      hget
  | ordinary A =>
    obtain ⟨v, -, hsub, hmem⟩ := ordinary_univ hpl hs m hok hE hD φ hφ base hps hp hc hfit hpos hk
    rcases hsub hlarge hnp with hv | hidx
    · left
      have := (LevelOracle.eq_iff _ _).mp hv φ
      simp only [Level.eval_zero] at this
      rw [this] at hmem
      simp only [fieldSet] at hget
      exact eq_pt_of_mem_univ_zero hmem hget
    · right; exact hidx

/-! ## The constructors' type laws and the model with the constructors -/

-- (class-free, reused by import: Fragment.IndSpec.noRecDep)

/-- **A constructor's type law.** -/
theorem type_ok_ctor {j : Nat} {c : CtorSpec} (hc : S.ctors[j]? = some c) (φ : Name → Nat)
    (ρ : Nat → V) {ls : List Level} (hls : ls.length = (S.ctorInfo c).lparams.length)
    (hadm : adm c.name (ls.map (Level.eval φ))) :
    WellDenoted (IndSpec.M₃ (S := S) m.M) φ ρ ((S.ctorInfo c).type.instL (S.ctorInfo c).lparams ls) ∧
    IsTy (interp (IndSpec.M₃ (S := S) m.M) φ ρ ((S.ctorInfo c).type.instL (S.ctorInfo c).lparams ls)) ∧
    IndSpec.M₃ (S := S) m.M c.name (ls.map (Level.eval φ)) ∈ˢ
      interp (IndSpec.M₃ (S := S) m.M) φ ρ ((S.ctorInfo c).type.instL (S.ctorInfo c).lparams ls) := by
  simp only [ctorInfo] at hls ⊢
  -- the family is admitted at the substituted valuation: the constructor's type ends in it
  have hφc : adm c.name (S.lparams.map (Level.substVal φ S.lparams ls)) := by
    rw [lparams_map_substVal hok φ hls]; exact hadm
  have hφ : adm S.name (S.lparams.map (Level.substVal φ S.lparams ls)) :=
    fam_adm_of_ctorType_below ((hD.ind_ctor hpl (List.mem_of_getElem? hc)).below_type_at _ hφc)
  have hbd := bd_of_adm (V := V) hpl hok hD hφ
  have hcm : c ∈ S.ctors := List.mem_of_getElem? hc
  -- the checker found it a sort
  have hIsTy : IsTy (interp (IndSpec.M₃ (S := S) m.M) (Level.substVal φ S.lparams ls) ρ (S.ctorType c)) :=
    ty_ctorType_of hpl hok hE hD (mInd hpl hs m hok hE hD) hcm _ hφ ρ
  refine ⟨(WellDenoted_instL _ _ _ _ _ _).mpr (wd_ctorType hpl hs m hok hE hD hcm _ hφ ρ),
    by rw [interp_instL]; exact hIsTy, ?_⟩
  rw [interp_instL, (reader₃ hpl hok m.M _ hbd).ctor j c hc, ← lparams_map_substVal hok φ hls]
  exact (reader₃ hpl hok m.M (Level.substVal φ S.lparams ls) hbd).ctorSet_mem hok.scoped hok.freshI hc
    (wd_ctorType hpl hs m hok hE hD hcm _ hφ ρ) hIsTy (NestFit_of_plain hpl) hbd (noRecDep hok)
    (fun ps hp => domsBounded_of hpl hs m hok hE hD _ hφ ρ (by have := FitsVals_length _ _ hp; simpa [nP] using this) hp)
    (fun ps _ => IndSpec.contOk_of_plain (S := S) m.M _ hpl ps)

/-- The environment with the former and the constructors has a model
at the final assignment. -/
noncomputable def mCtors : EnvModel V adm (S.envCtors env) where
  M := IndSpec.M₃ (S := S) m.M
  type_ok := fun c ci hfind φ ρ ls hls hadm => by
    rw [S.envCtors_find? env hok.nodup_ctors] at hfind
    split at hfind
    · rename_i j c' hco
      cases hfind
      obtain ⟨hc', rfl⟩ := S.ctorOf?_some hco
      exact type_ok_ctor hpl hs m hok hE hD hc' φ ρ hls hadm
    · exact (mInd hpl hs m hok hE hD).type_ok c ci hfind φ ρ ls hls hadm
  unfold := fun c ci v hfind hv φ ρ ls hls hadm => by
    rw [S.envCtors_find? env hok.nodup_ctors] at hfind
    split at hfind
    · cases hfind; simp [ctorInfo, ConstInfo.value?, ConstKind.value?] at hv
    · exact (mInd hpl hs m hok hE hD).unfold c ci v hfind hv φ ρ ls hls hadm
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
      exact (mInd hpl hs m hok hE hD).rec_rules c ci nP nM nMin nI rules hfind hkind rl hrl hinst cij hcij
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
      exact (mInd hpl hs m hok hE hD).rec_rules_slot c ci nP nM nMin nI rules hfind hkind rl hrl cij hcij
  rec_rules_nested := fun c ci nP nM nMin nI rules hfind hkind rl hrl lvs pinst hinst cij I nPc nf
      hcij hcijk => by
    rw [S.envCtors_find? env hok.nodup_ctors] at hfind
    split at hfind
    · cases hfind; simp [ctorInfo] at hkind
    · rw [S.envCtors_find? env hok.nodup_ctors] at hcij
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
      exact (mInd hpl hs m hok hE hD).rec_rules_nested c ci nP nM nMin nI rules hfind hkind rl hrl lvs pinst
        hinst cij I nPc nf hcij hcijk
  ind_fib := fun I ci nP nI cs S' hfind hkind => by
    rw [S.envCtors_find? env hok.nodup_ctors] at hfind
    split at hfind
    · cases hfind; simp [ctorInfo] at hkind
    · exact (mInd hpl hs m hok hE hD).ind_fib I ci nP nI cs S' hfind hkind
  rec_rules_k := fun c ci nP nM nMin nI rules hfind hkind rl hrl hk => by
    rw [S.envCtors_find? env hok.nodup_ctors] at hfind
    split at hfind
    · cases hfind; simp [ctorInfo] at hkind
    · exact (mInd hpl hs m hok hE hD).rec_rules_k c ci nP nM nMin nI rules hfind hkind rl hrl hk

theorem mCtors_M : (mCtors hpl hs m hok hE hD).M = IndSpec.M₃ (S := S) m.M := rfl

/-- The recursor's type is well-denoted at every valuation that admits the recursor. -/
theorem wd_recType (φ : Name → Nat) (hφ : adm S.recName (S.recLparams.map φ)) (ρ : Nat → V) :
    WellDenoted (IndSpec.M₃ (S := S) m.M) φ ρ S.recType := by
  obtain ⟨T, hT⟩ := hok.2.2.2.2.2.2
  have := (infer_sound (m := mCtors hpl hs m hok hE hD) (φ := φ) (envBelow_envCtors hE hD hpl) hT
    ctxBelow_nil (recType_below hD hpl hφ) ρ (Sat_nil _ _ _)).1
  rwa [mCtors_M] at this

/-- A rule's type is well-denoted at every valuation that admits the recursor. -/
theorem wd_ruleType {c : CtorSpec} (hc : c ∈ S.ctors) (φ : Name → Nat)
    (hφ : adm S.recName (S.recLparams.map φ)) (ρ : Nat → V) :
    WellDenoted (IndSpec.M₃ (S := S) m.M) φ ρ (S.ruleType c) := by
  obtain ⟨T, hT⟩ := (hok.2.2.2.2.1 c hc).2.2.2
  have hrec := recType_below hD hpl hφ
  have hfam := fam_adm_of_recType_below hrec
  have hb := ruleType_below hrec (ctorType_below hD hpl hc hfam) (hD.ind_uniform hfam hc)
  have := (infer_sound (m := mCtors hpl hs m hok hE hD) (φ := φ) (envBelow_envCtors hE hD hpl) hT
    ctxBelow_nil hb ρ (Sat_nil _ _ _)).1
  rwa [mCtors_M] at this

/-! ## The recursor's type law -/

-- (class-free, reused by import: Fragment.IndSpec.large_of_q_false)

-- (class-free, reused by import: Fragment.IndSpec.recVal_agree)

-- (class-free, reused by import: Fragment.IndSpec.block_levels_eq)

-- (class-free, reused by import: Fragment.IndSpec.recAgree_of)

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
theorem minorOk_of_fits (φr : Name → Nat) (hφr : adm S.recName (S.recLparams.map φr)) (ρ : Nat → V)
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
  have hfam := fam_adm_of_recType_below (recType_below hD hpl hφr)
  have R₃ := reader₃ hpl hok m.M φr (bd_of_adm (V := V) hpl hok hD hfam)
  have hcm : c ∈ S.ctors := List.mem_of_getElem? hc
  have hj : j < S.n := (List.getElem?_eq_some_iff.mp hc).1
  rw [minorsCtx_eq] at hmn
  have hmem := IndSpec.fits_minorsFrom (S := S) S.ctors 0 _ mins hmn j c hc
  rw [Nat.zero_add] at hmem
  have hminsE : (mins.drop (S.n - j)).length = j := by simp [hmins]; omega
  have hidx := R₃.R.idxFit_of_wd hS hcm (wd_ctorType hpl hs m hok hE hD hcm φr hfam ρ)
    (ty_ctorType hpl hs m hok hE hD hcm φr hfam ρ) (NestFit_of_plain hpl) hps hp
  -- the minor's type is well-denoted: an entry of the recursor's context
  have hwm : WellDenoted (IndSpec.M₃ (S := S) m.M) φr (consList (mins.drop (S.n - j)) (cons m' (consList ps ρ)))
      (S.minorTy c j) := by
    have hrec := wd_recType hpl hs m hok hE hD φr hφr ρ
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
    (hlsr : lsr.length = S.recLparams.length) (hadm : adm S.recName (lsr.map (Level.eval φ))) :
    IndSpec.recSet (S := S) m.M (lsr.map (Level.eval φ)) ∈ˢ
      interp (IndSpec.M₃ (S := S) m.M) (Level.substVal φ S.recLparams lsr) ρ S.recType := by
  have hS := hok.scoped
  have hφr : adm S.recName (S.recLparams.map (Level.substVal φ S.recLparams lsr)) := by
    rw [map_substVal_eq φ (recLparams_nodup_of hS) hlsr]; exact hadm
  have hfam := fam_adm_of_recType_below (recType_below hD hpl hφr)
  have hbd := bd_of_adm (V := V) hpl hok hD hfam
  have hagr := recAgree_of (S := S) φ hlsr
  have hval : ∀ n ∈ S.lparams, valOf S.recLparams (lsr.map (Level.eval φ)) n
      = Level.substVal φ S.recLparams lsr n :=
    fun n hn => recVal_agree φ hlsr n (S.lparams_sub_recLparams hn)
  have hls := block_levels_eq (S := S) φ hlsr
  have R₃ := reader₃ hpl hok m.M (Level.substVal φ S.recLparams lsr) hbd
  have R₂ := reader₂ hpl hok m.M (Level.substVal φ S.recLparams lsr) hval hbd
  have hwdC : ∀ c ∈ S.ctors, ∀ ps, ps.length = S.nP →
      FitsVals m.M (S.ψ (S.lparams.map (Level.substVal φ S.recLparams lsr))) base S.params ps →
      CtxWD (IndSpec.M₃ (S := S) m.M) (Level.substVal φ S.recLparams lsr) (consList ps ρ) (S.fieldCtx c.fields) :=
    fun c hc ps hps hp => (R₃.R.idxFit_of_wd hS hc (wd_ctorType hpl hs m hok hE hD hc _ hfam ρ) (ty_ctorType hpl hs m hok hE hD hc _ hfam ρ) (NestFit_of_plain hpl) hps hp).1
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
      (IndSpec.idx_fits_of_mem_Fam (S := S) m.M _ hbd (noRecDep hok) (domsBounded_of hpl hs m hok hE hD _ hfam ρ hps hp)
        (IndSpec.contOk_of_plain (S := S) m.M _ hpl ps) ?_ ht) t ht
    intro j c hc fs hfit
    have hcm : c ∈ S.ctors := List.mem_of_getElem? hc
    exact ((R₃.R.idxFit_of_wd hS hcm (wd_ctorType hpl hs m hok hE hD hcm _ hfam ρ)
      (ty_ctorType hpl hs m hok hE hD hcm _ hfam ρ) (NestFit_of_plain hpl) hps hp).2 fs hfit).2.2
  refine lamCtx_mem_piCtx_if _ _ ?_ ?_ ?_
  · intro hq vs hvs
    obtain ⟨t, is, mins, m', ps, rfl, hi, hmins, hps⟩ := IndSpec.fits_recCtx_split (S := S) hvs
    obtain ⟨hp, hm, hmn, his, ht⟩ := (R₃.R.fits_recCtx_iff hS hi hmins hps).mp hvs
    rw [recF_read S m.M _ hi hmins hps, read_recBody S _ _ hi hmins]
    have hu : IndSpec.Uniq (S := S) m.M (S.lparams.map (Level.substVal φ S.recLparams lsr)) :=
      fun hz => uniq_of hpl hs m hok hE hD _ hfam hz (large_of_q_false hq) hz
    exact IndSpec.recSem_mem (S := S) m.M _ hbd hpl (noRecDep hok) (domsBounded_of hpl hs m hok hE hD _ hfam ρ hps hp) hu hp m' mins
      (fun j c hc fs hfit ihs hihs => (minorOk_of_fits hpl hs m hok hE hD _ hφr ρ hps hp hm hmins hmn j c hc fs hfit ihs hihs).1)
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
    obtain ⟨v, hv⟩ := IndSpec.motive_inhabited (S := S) m.M _ hpl hbd (noRecDep hok) (domsBounded_of hpl hs m hok hE hD _ hfam ρ hps hp) m' mins
      (fun j c hc fs hfit ihs hihs => (minorOk_of_fits hpl hs m hok hE hD _ hφr ρ hps hp hm hmins hmn j c hc fs hfit ihs hihs).1)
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
    (hls : ls.length = S.recInfo.lparams.length) (hadm : adm S.recName (ls.map (Level.eval φ))) :
    WellDenoted (IndSpec.M₃ (S := S) m.M) φ ρ (S.recInfo.type.instL S.recInfo.lparams ls) ∧
    IsTy (interp (IndSpec.M₃ (S := S) m.M) φ ρ (S.recInfo.type.instL S.recInfo.lparams ls)) ∧
    IndSpec.M₃ (S := S) m.M S.recName (ls.map (Level.eval φ)) ∈ˢ
      interp (IndSpec.M₃ (S := S) m.M) φ ρ (S.recInfo.type.instL S.recInfo.lparams ls) := by
  simp only [recInfo] at hls ⊢
  have hφr : adm S.recName (S.recLparams.map (Level.substVal φ S.recLparams ls)) := by
    rw [map_substVal_eq φ (recLparams_nodup_of hok.scoped) hls]; exact hadm
  refine ⟨(WellDenoted_instL _ _ _ _ _ _).mpr (wd_recType hpl hs m hok hE hD _ hφr ρ), ?_, ?_⟩
  · rw [interp_instL, recType_eq]
    exact IsTy_interp_mkPis _ _ fun h => by simp [recCtx] at h
  rw [interp_instL]
  have : IndSpec.M₃ (S := S) m.M S.recName (ls.map (Level.eval φ)) = IndSpec.recSet (S := S) m.M (ls.map (Level.eval φ)) := by
    simp [M₃]
  rw [this]
  exact recSet_mem hpl hs m hok hE hD φ ρ hls hadm

end IndSpec

end BoundedFragment
