/-
SPDX-License-Identifier: Apache-2.0
Changed copy, by way of zf-stages/ZfStages/InstallInd.lean, of con-leche's whitepaper/Fragment/InstallInd.lean (github.com/leanprover/con-leche at 4d39834,
Apache License 2.0). Part of finite-tower 0.4.0.
-/
import FiniteTower.Model.InstallRead1
import FiniteTower.Model.InstallRead3
import Fragment.InstallScope
import FiniteTower.Model.Scope
import FiniteTower.Model.Extend
import Fragment.InstallIota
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

namespace FiniteTower
open Fragment
open TowerLib TowerIndLib

universe u

variable {V : Type u} [TowerIndLib V] {adm : Name → List Nat → Prop} [LevelOracle]

/-! ## What an accepted block says of its names

con-leche's `IndSpec.Ok.fresh`, … over `IndOk`. -/

section Names

variable {N : Nat} {env : Env} {S : IndSpec}

theorem IndOk.plain (hok : IndOk N adm env S) : S.nest = none := hok.1

theorem IndOk.lparams_nil (hok : IndOk N adm env S) : S.lparams = [] := hok.2.1

theorem IndOk.nodup (hok : IndOk N adm env S) : (S.name :: S.recName :: S.ctors.map (·.name)).Nodup := hok.2.2.1

theorem IndOk.fresh (hok : IndOk N adm env S) : ∀ m ∈ S.name :: S.recName :: S.ctors.map (·.name), env.find? m = none := hok.2.2.2.1

theorem IndOk.freshI (hok : IndOk N adm env S) : env.find? S.name = none := hok.fresh _ (by simp)

theorem IndOk.scoped (hok : IndOk N adm env S) : S.Scoped env := hok.2.2.2.2.1

theorem IndOk.nodup_ctors (hok : IndOk N adm env S) : (S.ctors.map (·.name)).Nodup := hok.nodup.of_cons.of_cons

theorem IndOk.name_not_mem (hok : IndOk N adm env S) : S.name ∉ S.recName :: S.ctors.map (·.name) :=
  (List.nodup_cons.mp hok.nodup).1

theorem IndOk.rec_not_mem (hok : IndOk N adm env S) : S.recName ∉ S.ctors.map (·.name) :=
  (List.nodup_cons.mp (List.nodup_cons.mp hok.nodup).2).1

theorem IndOk.name_ne_rec (hok : IndOk N adm env S) : S.name ≠ S.recName :=
  fun h => hok.name_not_mem (by rw [h]; exact List.mem_cons_self)

theorem IndOk.ctorOf?_name (hok : IndOk N adm env S) : S.ctorOf? S.name = none := by
  apply S.ctorOf?_none
  intro c hc h
  exact hok.name_not_mem (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c, hc, h⟩))

theorem IndOk.ctorOf?_rec (hok : IndOk N adm env S) : S.ctorOf? S.recName = none := by
  apply S.ctorOf?_none
  intro c hc h
  exact hok.rec_not_mem (List.mem_map.mpr ⟨c, hc, h⟩)

theorem IndOk.ctor_ne_rec (hok : IndOk N adm env S) {j : Nat} {c : CtorSpec} (hc : S.ctors[j]? = some c) : c.name ≠ S.recName :=
  fun h => hok.rec_not_mem (List.mem_map.mpr ⟨c, List.mem_of_getElem? hc, h⟩)

/-- **The block's sort lies strictly within the levels** (new): the type of the former has a type, `Infer.pi` types its last body, the sort, and
`Infer.sort` asks for a sort above it within `N`. Read off the derivation, so it holds with empty parameters or indices too. -/
theorem IndOk.sort_lt (hok : IndOk N adm env S) (φ : Name → Nat) : S.sort.eval φ < N := by
  have body : ∀ (Γ : List Expr) (b T : Expr), Infer N adm env [] (Expr.mkPis Γ b) T →
      ∃ U, Infer N adm env Γ b U := by
    intro Γ
    induction Γ with
    | nil => exact fun _ T h => ⟨T, h⟩
    | cons A Γ ih =>
      intro b T h
      obtain ⟨_, hp⟩ := ih (.pi A b) T h
      cases hp with
      | pi _ _ hb _ _ => exact ⟨_, hb⟩
  obtain ⟨T, ht⟩ := hok.2.2.2.2.2.1
  obtain ⟨_, h⟩ := body (S.indices ++ S.params) (.sort S.sort) T ht
  cases h with
  | sort hlt hle =>
    have hw := hle φ
    rw [Infer.typing_eval_num] at hw
    exact Nat.lt_of_lt_of_le (hlt φ) hw

theorem IndOk.u₀_le (hok : IndOk N adm env S) (ls : List Nat) : S.u₀ ls ≤ N := Nat.le_of_lt (hok.sort_lt _)

end Names

namespace IndSpec
open Fragment.IndSpec

variable {env : Env} {S : IndSpec}

/-! ## The setting

Class-free, so not copied (imported from the unchanged `Fragment.InstallInd`, `Fragment.InstallScope`): what the
checker's verdict `IndOk (top (V := V)) adm env S` says of names (`Ok.fresh`, `Ok.scoped`, `Ok.nodup_ctors`, `Ok.ctorOf?_name`, …),
`noCont_of_plain`, `lparams_map_substVal`, `fieldCtx_drop`, `noRecDep`, `large_of_q_false`, `recVal_agree`,
`block_levels_eq`, `recAgree_of`. -/

theorem lparams_map_substVal {N : Nat} (hok : IndOk N adm env S) (φ : Name → Nat) {ls : List Level} (hls : ls.length = S.lparams.length) :
    S.lparams.map (Level.substVal φ S.lparams ls) = ls.map (Level.eval φ) :=
  map_substVal_eq φ hok.scoped.2.2.2.2.2.1 hls

/-- The final assignment agrees with the old one on the stored
constants. -/
theorem agree_M₃ (hok : IndOk (top (V := V)) adm env S) (M : Name → List Nat → V) : AgreeOn env M (IndSpec.M₃ (S := S) M) := by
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

/-- The universe bound on the fields holds at every list that fits the parameters. -/
def Bounded (S : IndSpec) (M : Name → List Nat → V) (φ : Name → Nat) : Prop :=
  ∀ ps, FitsVals M (S.ψ (S.lparams.map φ)) base S.params ps → IndSpec.DomsBounded S M (S.lparams.map φ) ps

/-- The final assignment reads the former and the constructors. -/
theorem reader₃ (hok : IndOk (top (V := V)) adm env S) (M : Name → List Nat → V) (φ : Name → Nat) (hb : IndSpec.Bounded S M φ) :
    IndSpec.Reader₂ (S := S) (env := env) M φ (IndSpec.M₃ (S := S) M) φ where
  R :=
    { agree := agree_M₃ hok M
      fam := fun ls' => by
        simp [M₃, M₂, M₁, M₁F, hok.name_ne_rec, hok.ctorOf?_name]
      val := fun _ _ => rfl
      adm := fun ps is hp _ => IndSpec.adm_Fam S M _ (hok.u₀_le _) (hb ps hp) is }
  ctor := fun j c hc ls' => by
    simp [M₃, M₂, hok.ctor_ne_rec hc, S.ctorOf?_of_getElem? hok.nodup_ctors hc]

/-- The model with the former, as a reader of the constructors' sets
too (it does not read them, but the reader structure asks). -/
theorem reader₂ (hok : IndOk (top (V := V)) adm env S) (M : Name → List Nat → V) (φ : Name → Nat) (hb : IndSpec.Bounded S M φ)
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
      adm := fun ps is hp _ => IndSpec.adm_Fam S M _ (hok.u₀_le _) (hb ps hp) is }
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
    IndFibLaw adm M' S.name S.indInfo S.nP S.nI S := by
  intro φ ρ ls vs hls _ hvs hfit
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

/-- At a field position, the reader sees the generated domain and the preceding values fit its context. -/
theorem install_field_prefix {M M' : Name → List Nat → V} {φ : Name → Nat}
    {F : List Nat → List V → List V → V} (hok : IndOk (top (V := V)) adm env S)
    (R : IndSpec.Reader S (env := env) M φ F M' φ)
    {ps fs : List V} (hp : FitsVals M (S.ψ (S.lparams.map φ)) base S.params ps)
    {c : CtorSpec} (hc : c ∈ S.ctors) {k : Nat} {f : Field}
    (hpos : c.fields[c.fields.length - 1 - k]? = some f) (hk : k < c.fields.length)
    (hwd : CtxWD adm M' φ (consList ps base) (S.fieldCtx c.fields))
    (hfs : IndSpec.FitsFields S M (S.lparams.map φ) (F (S.lparams.map φ) ps) ps
      (c.fields.drop (c.fields.length - k)) fs) :
    (S.fieldCtx c.fields)[c.fields.length - 1 - k]? = some (S.fieldDom k f) ∧
    S.fieldScoped env k f ∧ fs.length = k ∧
    FitsVals M' φ (consList ps base) ((S.fieldCtx c.fields).drop (c.fields.length - 1 - k + 1)) fs := by
  have hsc := (hok.scoped.2.2.2.1 c hc).1
  have hkk : c.fields.length - 1 - (c.fields.length - 1 - k) = k := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [S.fieldCtx_getElem?, hpos, hkk]; rfl
  · simpa only [hkk] using hsc _ f hpos
  · rw [IndSpec.FitsFields_length S M _ hfs, List.length_drop]; omega
  · rw [show c.fields.length - 1 - k + 1 = c.fields.length - k by omega, S.fieldCtx_drop]
    have hps : ps.length = S.nP := FitsVals_length _ _ hp
    have hwd' := CtxWD_drop adm _ _ (c.fields.length - k) hwd
    rw [S.fieldCtx_drop] at hwd'
    refine (R.fits_fieldCtx hok.scoped hok.plain ?_ hps hp hwd').1.mpr hfs
    intro i g hg
    rw [List.getElem?_drop] at hg
    rw [List.length_drop, show c.fields.length - (c.fields.length - k) - 1 - i
      = c.fields.length - 1 - (c.fields.length - k + i) by omega]
    exact hsc _ g hg

/-! ## The model of the environment with the former -/

variable (hs : Env.Scoped env) (m : EnvModel V adm env) (hok : IndOk (top (V := V)) adm env S)
include hs m hok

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

omit hs m in
/-- The assignment with the former the graph of `F` agrees with the
old model on the stored constants. -/
theorem agree_M₁F (M : Name → List Nat → V) (F : List Nat → List V → List V → V) :
    AgreeOn env M (IndSpec.M₁F (S := S) M F) := by
  intro n hn ls
  have hne : n ≠ S.name := fun h => by subst h; rw [hok.freshI] at hn; simp at hn
  simp [M₁F, hne]

omit hs m in
/-- That assignment is a reader of the block at the family `F`, a family of types of the result universe. -/
theorem readerF (M : Name → List Nat → V) (F : List Nat → List V → List V → V)
    (hF : ∀ ls' ps is, F ls' ps is ∈ˢ (typeU (S.u₀ ls') : V))
    (hFa : ∀ ls' ps is, IndSpec.adm (S := S) ls' (F ls' ps is) = F ls' ps is) (φ : Name → Nat) :
    IndSpec.Reader (S := S) (env := env) M φ F (IndSpec.M₁F (S := S) M F) φ where
  agree := agree_M₁F hok M F
  fam := fun ls' => by simp [M₁F]
  val := fun _ _ => rfl
  adm := fun ps is _ _ => hFa _ ps is

omit [LevelOracle] hs m hok in
/-- The former's type denotes a type: a function space, or a sort's universe. -/
theorem IsTy_indType {S : IndSpec} (hl : ∀ φ : Name → Nat, S.sort.eval φ ≤ top (V := V)) (M' : Name → List Nat → V) (φ : Name → Nat) (ρ : Nat → V) :
    IsTy (interp M' φ ρ S.indType) := by
  unfold indType
  exact IsTy_interp_mkPis M' φ fun _ => by rw [interp_sort]; exact IsTy_typeU _ (hl _)

/-- **The former's type law at any family of types.** -/
theorem type_ok_indF (F : List Nat → List V → List V → V)
    (hF : ∀ ls' ps is, F ls' ps is ∈ˢ (typeU (S.u₀ ls') : V))
    (hFa : ∀ ls' ps is, IndSpec.adm (S := S) ls' (F ls' ps is) = F ls' ps is) (φ : Name → Nat) (ρ : Nat → V)
    {ls : List Level} (hls : ls.length = S.indInfo.lparams.length) :
    WellDenoted adm (IndSpec.M₁F (S := S) m.M F) φ ρ (S.indInfo.type.instL S.indInfo.lparams ls) ∧
    IsTy (interp (IndSpec.M₁F (S := S) m.M F) φ ρ (S.indInfo.type.instL S.indInfo.lparams ls)) ∧
    IndSpec.M₁F (S := S) m.M F S.name (ls.map (Level.eval φ)) ∈ˢ
      interp (IndSpec.M₁F (S := S) m.M F) φ ρ (S.indInfo.type.instL S.indInfo.lparams ls) := by
  obtain ⟨T, hT⟩ := hok.2.2.2.2.2.1
  simp only [indInfo] at hls ⊢
  have hsound := (infer_sound (m := m.transport hs (IndSpec.M₁F (S := S) m.M F) (agree_M₁F hok m.M F))
    (φ := Level.substVal φ S.lparams ls) hT ρ (Sat_nil adm _ _ _)).1
  refine ⟨(WellDenoted_instL adm _ _ _ _ _ _).mpr hsound, by rw [interp_instL]; exact IsTy_indType (fun φ => Nat.le_of_lt (hok.sort_lt φ)) _ _ _,
    ?_⟩
  rw [interp_instL, (readerF hok m.M F hF hFa φ).fam, ← lparams_map_substVal hok φ hls]
  exact (readerF hok m.M F hF hFa (Level.substVal φ S.lparams ls)).famSet_mem hok.scoped
    (fun ps is _ _ => hF _ ps is) ρ (hok.u₀_le _) (((WellDenoted_mkPis _ _ adm _ _ _).mp hsound).1.small _ _)

/-- **The environment with the former has a model for every family of
the universe**, the former its graph. -/
noncomputable def mIndF (F : List Nat → List V → List V → V)
    (hF : ∀ ls' ps is, F ls' ps is ∈ˢ (typeU (S.u₀ ls') : V))
    (hFa : ∀ ls' ps is, IndSpec.adm (S := S) ls' (F ls' ps is) = F ls' ps is) :
    EnvModel V adm (S.envInd env) where
  M := IndSpec.M₁F (S := S) m.M F
  type_ok := fun c ci hfind φ ρ ls hls hadm => by
    rw [S.envInd_find?] at hfind
    split at hfind
    · rename_i h
      subst h
      cases hfind
      exact type_ok_indF hs m hok F hF hFa φ ρ hls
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

theorem mIndF_M (F : List Nat → List V → List V → V)
    (hF : ∀ ls' ps is, F ls' ps is ∈ˢ (typeU (S.u₀ ls') : V))
    (hFa : ∀ ls' ps is, IndSpec.adm (S := S) ls' (F ls' ps is) = F ls' ps is) :
    (mIndF hs m hok F hF hFa).M = IndSpec.M₁F (S := S) m.M F := rfl

omit hs m in
/-- A constructor's type is well-denoted at every valuation, in any
model of the environment with the former. -/
theorem wd_ctorType_of (mX : EnvModel V adm (S.envInd env)) {c : CtorSpec} (hc : c ∈ S.ctors)
    (φ : Name → Nat) (ρ : Nat → V) :
    WellDenoted adm mX.M φ ρ (S.ctorType c) := by
  obtain ⟨T, u, hT, -⟩ := (hok.2.2.2.2.2.2.1 c hc).1
  exact (infer_sound (m := mX) (φ := φ) hT ρ (Sat_nil adm _ _ _)).1

omit hs m in
/-- A constructor's type is a type: the checker found it a sort. -/
theorem ty_ctorType_of (mX : EnvModel V adm (S.envInd env)) {c : CtorSpec} (hc : c ∈ S.ctors)
    (φ : Name → Nat) (ρ : Nat → V) :
    IsTy (interp mX.M φ ρ (S.ctorType c)) := by
  obtain ⟨T, u, hT, hR⟩ := (hok.2.2.2.2.2.2.1 c hc).1
  exact IsTy_of_mem_typeU (Infer.mem_typeU_of (m := mX) (infer_sound hT) (red_sound hR) (Sat_nil adm _ _ _)).2

/-! ## The domains met along a fitting instance are members -/

omit [LevelOracle] hs m hok in
theorem FitsVals_drop (M' : Name → List Nat → V) (φ : Name → Nat) {ρ : Nat → V} :
    ∀ {Γ : List Expr} {vs : List V} (n : Nat), FitsVals M' φ ρ Γ vs → FitsVals M' φ ρ (Γ.drop n) (vs.drop n)
  | _, _, 0, h => h
  | [], [], _ + 1, _ => trivial
  | _ :: Γ, _ :: vs, n + 1, h => FitsVals_drop M' φ (Γ := Γ) (vs := vs) n h.1
  | [], _ :: _, _ + 1, h => h.elim
  | _ :: _, [], _ + 1, h => h.elim

omit [LevelOracle] hs m hok in
theorem Sat_drop (adm : Name → List Nat → Prop) (M' : Name → List Nat → V) (φ : Name → Nat) :
    ∀ {Γ : List Expr} {ρ : Nat → V} (n : Nat), Sat adm M' φ Γ ρ → Sat adm M' φ (Γ.drop n) (shiftE n 0 ρ)
  | _, ρ, 0, h => by rwa [shiftE_zero_zero]
  | [], _, _ + 1, _ => trivial
  | _ :: Γ, ρ, n + 1, h => by
    have := Sat_drop adm M' φ (Γ := Γ) (ρ := fun i => ρ (i + 1)) n h.1
    rw [List.drop_succ_cons]
    rw [shiftE_zero] at this ⊢
    have e : (fun i => ρ (i + (n + 1))) = fun i => ρ (i + n + 1) := by
      funext i; rw [Nat.add_assoc]
    rw [e]; exact this

omit [LevelOracle] hs m hok in
theorem CtxWD_append_of (adm : Name → List Nat → Prop) (M' : Name → List Nat → V) (φ : Name → Nat) {ρ : Nat → V} {Δ : List Expr}
    (hΔ : CtxWD adm M' φ ρ Δ) :
    ∀ {Γ : List Expr}, (∀ ws, FitsVals M' φ ρ Δ ws → CtxWD adm M' φ (consList ws ρ) Γ) →
      CtxWD adm M' φ ρ (Γ ++ Δ)
  | [], _ => hΔ
  | A :: Γ, h => by
    rw [List.cons_append, CtxWD_cons]
    refine ⟨CtxWD_append_of adm M' φ hΔ fun ws hws => by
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

omit [LevelOracle] hs m hok in
theorem CtxWD_getElem? (adm : Name → List Nat → Prop) (M' : Name → List Nat → V) (φ : Name → Nat) {ρ : Nat → V} :
    ∀ {Γ : List Expr} {i : Nat} {A : Expr}, CtxWD adm M' φ ρ Γ → Γ[i]? = some A →
      ∀ vs, FitsVals M' φ ρ (Γ.drop (i + 1)) vs → WellDenoted adm M' φ (consList vs ρ) A
  | [], _, _, _, h, _, _ => by simp at h
  | B :: Γ, 0, A, hwd, hA, vs, hvs => by
    simp at hA; subst hA
    rw [CtxWD_cons] at hwd
    exact (hwd.2 vs hvs).1
  | _ :: Γ, i + 1, A, hwd, hA, vs, hvs => by
    rw [CtxWD_cons] at hwd
    exact CtxWD_getElem? adm M' φ (Γ := Γ) (i := i) hwd.1 (by simpa using hA) vs hvs

omit [LevelOracle] hs m hok in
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
/-- The sort of a field's domain bounds its set (the universe bound), read off the checker's sort facts at a satisfying environment, in any
model of the environment with the former. -/
theorem univ_of_sort_of (mX : EnvModel V adm (S.envInd env)) {Γ : List Expr} {A s : Expr} {v : Level}
    (hI : Infer (top (V := V)) adm (S.envInd env) Γ A s) (hR : Red (top (V := V)) adm (S.envInd env) Γ s (.sort v)) (φ : Name → Nat)
    {ρ : Nat → V} (hsat : Sat adm mX.M φ Γ ρ) :
    interp mX.M φ ρ A ∈ˢ (univ (Level.eval φ v) : V) :=
  mem_univ_of_mem_typeU (Infer.mem_typeU_of (m := mX) (infer_sound hI) (red_sound hR) hsat).2

/-- **The universe bound on the fields, at every family of the result
universe**: the one-fibre family (`oneSet`, a family of types) is the
former's denotation in the model `mIndF`; the checker's sort fact on
every ordinary field, whose domain is a value above a proposition (`ordinary_val`), read
there at the values fitting the earlier fields, bounds the field's set
at that family, hence at every family (`domsBounded_of_fam`: no field
reads an earlier recursive field).  Con-leche:
`FieldsOkB` at every hole frame, from the holes-in-context check. -/
theorem domsBounded_of (φ : Name → Nat) : IndSpec.Bounded S m.M φ := by
  intro ps hp
  have hps : ps.length = S.nP := FitsVals_length _ _ hp
  refine IndSpec.domsBounded_of_fam S m.M _ (hok.u₀_le _) (fun c hc => (hok.scoped.2.2.2.1 c hc).2.1)
    (IndSpec.oneVal_mem_adm S _) ?_
  intro hz c hc k f hpos hk fs hfs
  let F : List Nat → List V → List V → V := fun ls _ _ => IndSpec.oneSet S ls
  have hF : ∀ ls ps' is, F ls ps' is ∈ˢ (typeU (S.u₀ ls) : V) :=
    fun ls _ _ => IndSpec.oneSet_mem_typeU S ls (hok.u₀_le ls)
  have hFa : ∀ ls ps' is, IndSpec.adm S ls (F ls ps' is) = F ls ps' is :=
    fun ls _ _ => IndSpec.adm_oneSet S ls
  let mX := mIndF hs m hok F hF hFa
  have R := readerF hok m.M F hF hFa φ
  have hwd := wd_ctorType_of hok mX hc φ base
  rw [ctorType, WellDenoted_mkPis] at hwd
  obtain ⟨hpar, hfld⟩ := CtxWD_append' hwd.1
  have hp' : FitsVals mX.M φ base S.params ps := (R.fits_params hok.scoped).mpr hp
  obtain ⟨hget, hsc, hl, hfit⟩ := install_field_prefix hok R hp hc hpos hk (hfld ps hp') hfs
  -- Extend a satisfying environment one fitting telescope at a time.
  have extend : ∀ {Δ Γ : List Expr} {ρ : Nat → V} {vs : List V}, Sat adm mX.M φ Δ ρ →
      CtxWD adm mX.M φ ρ Γ → FitsVals mX.M φ ρ Γ vs → Sat adm mX.M φ (Γ ++ Δ) (consList vs ρ) := by
    intro Δ Γ ρ vs
    induction Γ generalizing vs with
    | nil =>
      cases vs with
      | nil => exact fun h _ _ => h
      | cons => exact fun _ _ h => h.elim
    | cons A Γ ih =>
      cases vs with
      | nil => exact fun _ _ h => h.elim
      | cons v vs =>
        intro h hw hf
        rw [List.cons_append, consList_cons, Sat_cons]
        exact ⟨ih h hw.1 hf.1, (hw.2 vs hf.1).1, (hw.2 vs hf.1).2, hf.2⟩
  have hsat := extend (Sat_of_fits adm _ _ hpar hp')
    (CtxWD_drop adm _ _ (c.fields.length - 1 - k + 1) (hfld ps hp')) hfit
  have hu := R.u₀_eq hok.scoped.2.2.1
  have hn : ¬ LevelOracle.eq S.sort .zero = true := by
    intro he
    apply S.u₀_ne_zero _ hz
    rw [hu, (LevelOracle.eq_iff _ _).mp he φ, Level.eval_zero]
  cases f with
  | container => trivial
  | ordinary A =>
    obtain ⟨_, v, hI, hR, hb, -⟩ := (hok.2.2.2.2.2.2.1 c hc).2.1 _ A hget
    have hv : v.eval φ ≤ S.u₀ (S.lparams.map φ) := by
      rw [hu]
      exact (LevelOracle.le_iff _ _).mp (hb.resolve_left hn) φ
    change interp m.M (S.ψ (S.lparams.map φ)) (consList fs (envP ps)) A ∈ˢ univ (S.u₀ (S.lparams.map φ))
    rw [← R.read hsc (vs := fs) (ps := ps) (ρ := base) (by simp [hl, hps]; omega)]
    exact univ_mono hv (hok.u₀_le _) (univ_of_sort_of mX hI hR φ hsat)
  | reflexive tele es =>
    intro t T hT ys hys
    have hw := CtxWD_getElem? adm _ _ (hfld ps hp') hget fs hfit
    rw [fieldDom, WellDenoted_mkPis] at hw
    have hag := R.agree_tele (ρ := base) hsc.1 hl hps
    have hys' := (FitsVals_congr₂ (CtxAgree_drop hag (t + 1))).mpr hys
    have hsat' := extend hsat (CtxWD_drop adm _ _ (t + 1) hw.1) hys'
    rw [← List.append_assoc] at hsat'
    obtain ⟨_, w, hI, hR, hb⟩ := (hok.2.2.2.2.2.2.1 c hc).2.2 _ tele es hpos t T hT
    refine ⟨w.eval φ, ?_, ?_⟩
    · rw [hu]
      exact (hb.resolve_left hn) φ
    · rw [← hag t T hT ys hys']
      exact univ_of_sort_of mX hI hR φ hsat'

/-! ## The model of the environment with the former, at the final assignment -/

/-- The old model at the final assignment. -/
noncomputable def m₃ : EnvModel V adm env := m.transport hs (IndSpec.M₃ (S := S) m.M) (agree_M₃ hok m.M)

theorem m₃_M : (m₃ hs m hok).M = IndSpec.M₃ (S := S) m.M := rfl

/-- **The former's type law**: its type is a well-denoted type and its
set is a member — the fibres are types (`Fam_mem_typeU`). -/
theorem type_ok_ind (φ : Name → Nat) (ρ : Nat → V) {ls : List Level}
    (hls : ls.length = S.indInfo.lparams.length) :
    WellDenoted adm (IndSpec.M₃ (S := S) m.M) φ ρ (S.indInfo.type.instL S.indInfo.lparams ls) ∧
    IsTy (interp (IndSpec.M₃ (S := S) m.M) φ ρ (S.indInfo.type.instL S.indInfo.lparams ls)) ∧
    IndSpec.M₃ (S := S) m.M S.name (ls.map (Level.eval φ)) ∈ˢ
      interp (IndSpec.M₃ (S := S) m.M) φ ρ (S.indInfo.type.instL S.indInfo.lparams ls) := by
  obtain ⟨T, hT⟩ := hok.2.2.2.2.2.1
  simp only [indInfo] at hls ⊢
  have hsound := (infer_sound (m := m₃ hs m hok) (φ := Level.substVal φ S.lparams ls) hT ρ (Sat_nil adm _ _ _)).1
  rw [m₃_M] at hsound
  refine ⟨(WellDenoted_instL adm _ _ _ _ _ _).mpr hsound, by rw [interp_instL]; exact IsTy_indType (fun φ => Nat.le_of_lt (hok.sort_lt φ)) _ _ _,
    ?_⟩
  rw [interp_instL, (reader₃ hok m.M φ (domsBounded_of hs m hok _)).R.fam, ← lparams_map_substVal hok φ hls]
  exact (reader₃ hok m.M (Level.substVal φ S.lparams ls) (domsBounded_of hs m hok _)).R.famSet_mem hok.scoped
    (fun ps is hp _ => IndSpec.Fam_mem_typeU (S := S) m.M _ (hok.u₀_le _) (domsBounded_of hs m hok _ ps hp) is) ρ (hok.u₀_le _)
      (((WellDenoted_mkPis _ _ adm _ _ _).mp hsound).1.small _ _)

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
      exact type_ok_ind hs m hok φ ρ hls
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
  ind_fib := fun I ci nP nI cs S' hfind hkind => by
    rw [S.envInd_find?] at hfind
    split at hfind
    · rename_i h
      subst h
      cases hfind
      simp only [indInfo, ConstKind.induct.injEq] at hkind
      obtain ⟨rfl, rfl, -, rfl⟩ := hkind
      exact indFib_of_readers hok.scoped
        (fun φ => (reader₃ hok m.M φ (domsBounded_of hs m hok _)).R)
        fun _ ps is hp _ => IndSpec.Fam_mem_typeU (S := S) m.M _ (hok.u₀_le _) (domsBounded_of hs m hok _ ps hp) is
    · exact (m₃ hs m hok).ind_fib I ci nP nI cs S' hfind hkind
  rec_rules_k := fun c ci nP nM nMin nI rules hfind hkind rl hrl hk => by
    rw [S.envInd_find?] at hfind
    split at hfind
    · cases hfind; simp [indInfo] at hkind
    · exact (m₃ hs m hok).rec_rules_k c ci nP nM nMin nI rules hfind hkind rl hrl hk

theorem mInd_M : (mInd hs m hok).M = IndSpec.M₃ (S := S) m.M := rfl

/-- A constructor's type is well-denoted at every valuation. -/
theorem wd_ctorType {c : CtorSpec} (hc : c ∈ S.ctors) (φ : Name → Nat) (ρ : Nat → V) :
    WellDenoted adm (IndSpec.M₃ (S := S) m.M) φ ρ (S.ctorType c) :=
  wd_ctorType_of hok (mInd hs m hok) hc φ ρ

/-- A constructor's type is a type in the final model. -/
theorem ty_ctorType {c : CtorSpec} (hc : c ∈ S.ctors) (φ : Name → Nat) (ρ : Nat → V) :
    IsTy (interp (IndSpec.M₃ (S := S) m.M) φ ρ (S.ctorType c)) :=
  ty_ctorType_of hok (mInd hs m hok) hc φ ρ

/-- The universe bound in the final model. -/
theorem univ_of_sort {Γ : List Expr} {A s : Expr} {v : Level}
    (hI : Infer (top (V := V)) adm (S.envInd env) Γ A s) (hR : Red (top (V := V)) adm (S.envInd env) Γ s (.sort v)) (φ : Name → Nat)
    {ρ : Nat → V} (hsat : Sat adm (IndSpec.M₃ (S := S) m.M) φ Γ ρ) :
    interp (IndSpec.M₃ (S := S) m.M) φ ρ A ∈ˢ (univ (Level.eval φ v) : V) :=
  univ_of_sort_of (mInd hs m hok) hI hR φ hsat

/-- **The telescopes of the function-valued recursive fields are small** at the block's own family (new): each constructor's type is well-denoted in
the final model, so every telescope entry of a field lies in `typeU top` at values that fit the fields before it. -/
theorem telesSmall_of (φ : Name → Nat) {ps : List V} (hp : FitsVals m.M (S.ψ (S.lparams.map φ)) base S.params ps) :
    IndSpec.TelesSmall S m.M (S.lparams.map φ) (IndSpec.Fam S m.M (S.lparams.map φ) ps) ps := by
  intro c hc k tele es hpos hk fs hfs
  have R := (reader₃ hok m.M φ (domsBounded_of hs m hok φ)).R
  have hwd := wd_ctorType hs m hok hc φ base
  rw [ctorType, WellDenoted_mkPis] at hwd
  have hfld := (CtxWD_append' hwd.1).2 ps ((R.fits_params hok.scoped).mpr hp)
  obtain ⟨hget, hsc, hl, hfit⟩ := install_field_prefix hok R hp hc hpos hk hfld hfs
  have hw := CtxWD_getElem? adm _ _ hfld hget fs hfit
  rw [fieldDom, WellDenoted_mkPis] at hw
  have hps : ps.length = S.nP := FitsVals_length _ _ hp
  have hag := R.agree_tele (ρ := base) hsc.1 hl hps
  have transfer : ∀ Γ, CtxAgree (IndSpec.M₃ S m.M) m.M φ (S.ψ (S.lparams.map φ))
      (consList fs (consList ps base)) (consList fs (envP ps)) Γ →
      CtxSmall (IndSpec.M₃ S m.M) φ (consList fs (consList ps base)) Γ →
      CtxSmall m.M (S.ψ (S.lparams.map φ)) (consList fs (envP ps)) Γ := by
    intro Γ
    induction Γ with
    | nil => exact fun _ _ => trivial
    | cons A Γ ih =>
      intro h hsm
      obtain ⟨hΓ, hA⟩ := CtxAgree_cons h
      refine ⟨ih hΓ hsm.1, fun vs hvs => ?_⟩
      have hvs' := (FitsVals_congr₂ hΓ).mpr hvs
      rw [← hA vs hvs']
      exact hsm.2 vs hvs'
  exact transfer tele hag (hw.1.small _ _)

/-! ## Uniqueness of decodings under the subsingleton criterion -/

omit [LevelOracle] hs m hok in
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

/-- An ordinary field's set at fitting fields is in the universe its sort names, and that sort meets the checker's criteria. -/
theorem ordinary_univ (φ : Name → Nat) (ρ : Nat → V) {ps : List V}
    (hps : ps.length = S.nP)
    (hp : FitsVals m.M (S.ψ (S.lparams.map φ)) base S.params ps) {c : CtorSpec} (hc : c ∈ S.ctors)
    {fs : List V} (hfit : IndSpec.FitsFields (S := S) m.M (S.lparams.map φ) (IndSpec.Fam (S := S) m.M (S.lparams.map φ) ps) ps c.fields fs) {k : Nat} {A : Expr}
    (hpos : c.fields[c.fields.length - 1 - k]? = some (.ordinary A)) (hk : k < c.fields.length) :
    ∃ v : Level, S.FieldBound v ∧ S.SubsingletonField v (c.fields.length - 1 - k) c.idx ∧
      interp m.M (S.ψ (S.lparams.map φ)) (consList (earlier fs k) (envP ps)) A ∈ˢ (univ (Level.eval φ v) : V) := by
  have R := (reader₃ hok m.M φ (domsBounded_of hs m hok _)).R
  have hS := hok.scoped
  have hwd := wd_ctorType hs m hok hc φ ρ
  unfold ctorType at hwd
  rw [WellDenoted_mkPis] at hwd
  obtain ⟨hctx, -⟩ := hwd
  obtain ⟨hpar, hfld⟩ := CtxWD_append' hctx
  have hp' : FitsVals (IndSpec.M₃ (S := S) m.M) φ ρ S.params ps := (R.fits_params hS).mpr hp
  have hwdF := hfld ps hp'
  have hsc := (hS.2.2.2.1 c hc).1
  have hfs := (R.fits_fieldCtx hS hok.plain hsc hps hp hwdF (vs := fs)).1.mpr hfit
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
  have hsatF : Sat adm (IndSpec.M₃ (S := S) m.M) φ ((S.fieldCtx c.fields).drop (c.fields.length - 1 - k + 1) ++ S.params)
      (consList (earlier fs k ++ ps) ρ) := by
    refine Sat_of_fits adm _ _ (CtxWD_append_of adm _ _ hpar fun ws hws => CtxWD_drop adm _ _ _ (hfld ws hws)) ?_
    exact (FitsVals_append _ _ (by simp [hel, S.length_fieldCtx]; omega)).mpr ⟨hp', hfsE⟩
  obtain ⟨s, v, hI, hR, hb, hsub⟩ := (hok.2.2.2.2.2.2.1 c hc).2.1 _ A hget
  have hmem := univ_of_sort hs m hok hI hR φ hsatF
  have hread : interp (IndSpec.M₃ (S := S) m.M) φ (consList (earlier fs k ++ ps) ρ) A
      = interp m.M (S.ψ (S.lparams.map φ)) (consList (earlier fs k) (envP ps)) A := by
    rw [consList_append, R.read hsc' (vs := earlier fs k) (ps := ps) (ρ := ρ) (by simp [hel, hps]; omega)]
  rw [← hread]
  exact ⟨v, hb, hsub, hmem⟩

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
  refine IndSpec.uniq_of_subsingleton (S := S) m.M _ ⟨hok.2.2.2.2.2.2.2.1 hlarge hnp, ?_⟩
  intro c hc ps hp fs hfit k hk
  have hps : ps.length = S.nP := by have := FitsVals_length _ _ hp; simpa [nP] using this
  obtain ⟨f, hpos⟩ : ∃ f, c.fields[c.fields.length - 1 - k]? = some f :=
    ⟨_, List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩⟩
  have hget := IndSpec.FitsFields_get (S := S) m.M _ hfit hpos hk
  cases f with
  | container =>
    have := (hok.scoped.2.2.2.1 c hc).1 _ _ hpos
    simp [fieldScoped, hok.plain] at this
  | reflexive tele es =>
    left
    simp only [fieldSet] at hget
    exact eq_pt_of_mem_piCtx_pt _ _
      (fun _ _ hy => eq_pt_of_mem_univ_zero (IndSpec.fibre_mem_univ_zero (S := S) _ (IndSpec.Fam_inUniv (S := S) m.M _ (hok.u₀_le _) ps) hz _)
        (IndSpec.reflBody_sub (S := S) _ _ _ _ hy))
      hget
  | ordinary A =>
    obtain ⟨v, -, hsub, hmem⟩ := ordinary_univ hs m hok φ base hps hp hc hfit hpos hk
    rcases hsub hlarge hnp with hv | hidx
    · left
      have := (LevelOracle.eq_iff _ _).mp hv φ
      simp only [Level.eval_zero] at this
      simp only [fieldSet] at hget
      rw [this] at hmem
      exact eq_pt_of_mem_univ_zero hmem hget
    · right; exact hidx

/-! ## The constructors' type laws and the model with the constructors -/

/-- **A constructor's type law.** -/
theorem type_ok_ctor {j : Nat} {c : CtorSpec} (hc : S.ctors[j]? = some c) (φ : Name → Nat)
    (ρ : Nat → V) {ls : List Level} (hls : ls.length = (S.ctorInfo c).lparams.length) :
    WellDenoted adm (IndSpec.M₃ (S := S) m.M) φ ρ ((S.ctorInfo c).type.instL (S.ctorInfo c).lparams ls) ∧
    IsTy (interp (IndSpec.M₃ (S := S) m.M) φ ρ ((S.ctorInfo c).type.instL (S.ctorInfo c).lparams ls)) ∧
    IndSpec.M₃ (S := S) m.M c.name (ls.map (Level.eval φ)) ∈ˢ
      interp (IndSpec.M₃ (S := S) m.M) φ ρ ((S.ctorInfo c).type.instL (S.ctorInfo c).lparams ls) := by
  simp only [ctorInfo] at hls ⊢
  have hcm : c ∈ S.ctors := List.mem_of_getElem? hc
  -- the checker found it a sort
  have hIsTy : IsTy (interp (IndSpec.M₃ (S := S) m.M) (Level.substVal φ S.lparams ls) ρ (S.ctorType c)) :=
    ty_ctorType_of hok (mInd hs m hok) hcm _ ρ
  refine ⟨(WellDenoted_instL adm _ _ _ _ _ _).mpr (wd_ctorType hs m hok hcm _ ρ),
    by rw [interp_instL]; exact hIsTy, ?_⟩
  rw [interp_instL, (reader₃ hok m.M φ (domsBounded_of hs m hok _)).ctor j c hc, ← lparams_map_substVal hok φ hls]
  exact (reader₃ hok m.M (Level.substVal φ S.lparams ls) (domsBounded_of hs m hok _)).ctorSet_mem hok.scoped hok.freshI hc
    (wd_ctorType hs m hok hcm _ ρ) hIsTy hok.plain (hok.u₀_le _)
    (domsBounded_of hs m hok _)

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
      exact type_ok_ctor hs m hok hc' φ ρ hls
    · exact (mInd hs m hok).type_ok c ci hfind φ ρ ls hls hadm
  unfold := fun c ci v hfind hv φ ρ ls hls hadm => by
    rw [S.envCtors_find? env hok.nodup_ctors] at hfind
    split at hfind
    · cases hfind; simp [ctorInfo, ConstInfo.value?, ConstKind.value?] at hv
    · exact (mInd hs m hok).unfold c ci v hfind hv φ ρ ls hls hadm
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
      exact (mInd hs m hok).rec_rules c ci nP nM nMin nI rules hfind hkind rl hrl hinst cij hcij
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
      exact (mInd hs m hok).rec_rules_slot c ci nP nM nMin nI rules hfind hkind rl hrl cij hcij
  ind_fib := fun I ci nP nI cs S' hfind hkind => by
    rw [S.envCtors_find? env hok.nodup_ctors] at hfind
    split at hfind
    · cases hfind; simp [ctorInfo] at hkind
    · exact (mInd hs m hok).ind_fib I ci nP nI cs S' hfind hkind
  rec_rules_k := fun c ci nP nM nMin nI rules hfind hkind rl hrl hk => by
    rw [S.envCtors_find? env hok.nodup_ctors] at hfind
    split at hfind
    · cases hfind; simp [ctorInfo] at hkind
    · exact (mInd hs m hok).rec_rules_k c ci nP nM nMin nI rules hfind hkind rl hrl hk

theorem mCtors_M : (mCtors hs m hok).M = IndSpec.M₃ (S := S) m.M := rfl

/-- Checking a type at the numerals supplied by a valuation gives its denotation at that valuation. -/
theorem install_wd_num (φ : Name → Nat) (ρ : Nat → V) {e T : Expr}
    (ht : Infer (top (V := V)) adm (S.envCtors env) []
      (e.instL S.recLparams ((S.recLparams.map φ).map num)) T) :
    WellDenoted adm (IndSpec.M₃ (S := S) m.M) φ ρ e := by
  have hval : ∀ ps : List Name, Level.substVal φ ps ((ps.map φ).map num) = φ := by
    intro ps
    funext n
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      by_cases hn : n = p
      · subst p
        simp [Level.substVal, Level.lookupLevel, Infer.typing_eval_num]
      · have hne : (n == p) = false := by simpa using hn
        simpa [Level.substVal, Level.lookupLevel, List.lookup_cons, hne] using ih
  have hw := (infer_sound (m := mCtors hs m hok) (φ := φ) ht ρ (Sat_nil adm _ _ _)).1
  rwa [mCtors_M, WellDenoted_instL, hval] at hw

/-- The recursor's type is well-denoted at every admitted valuation. The check types it at the numbers themselves (`num`), one admitted list at a
time; the type reads only the level parameters of the recursor (`lparamsIn_recType`). -/
theorem wd_recType (φ : Name → Nat) (hadm : adm S.recName (S.recLparams.map φ)) (ρ : Nat → V) :
    WellDenoted adm (IndSpec.M₃ (S := S) m.M) φ ρ S.recType := by
  obtain ⟨_, ht⟩ := (hok.2.2.2.2.2.2.2.2.2 _ (List.length_map ..) hadm).1
  exact install_wd_num hs m hok φ ρ ht

/-- A rule's type is well-denoted at every admitted valuation, in the same way. -/
theorem wd_ruleType {c : CtorSpec} (hc : c ∈ S.ctors) (φ : Name → Nat) (hadm : adm S.recName (S.recLparams.map φ)) (ρ : Nat → V) :
    WellDenoted adm (IndSpec.M₃ (S := S) m.M) φ ρ (S.ruleType c) := by
  obtain ⟨_, ht⟩ := (hok.2.2.2.2.2.2.2.2.2 _ (List.length_map ..) hadm).2 c hc
  exact install_wd_num hs m hok φ ρ ht

/-! ## The recursor's type law -/

omit [LevelOracle] hs m hok in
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

omit [LevelOracle] hs m hok in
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
theorem minorOk_of_fits (φr : Name → Nat) (hadm : adm S.recName (S.recLparams.map φr)) (ρ : Nat → V)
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
  have R₃ := reader₃ hok m.M φr (domsBounded_of hs m hok _)
  have hcm : c ∈ S.ctors := List.mem_of_getElem? hc
  have hj : j < S.n := (List.getElem?_eq_some_iff.mp hc).1
  rw [minorsCtx_eq] at hmn
  have hmem := IndSpec.fits_minorsFrom (S := S) S.ctors 0 _ mins hmn j c hc
  rw [Nat.zero_add] at hmem
  have hminsE : (mins.drop (S.n - j)).length = j := by simp [hmins]; omega
  have hidx := R₃.R.idxFit_of_wd hS hcm (wd_ctorType hs m hok hcm φr ρ)
    (ty_ctorType hs m hok hcm φr ρ) hok.plain hps hp
  -- the minor's type is well-denoted: an entry of the recursor's context
  have hwm : WellDenoted adm (IndSpec.M₃ (S := S) m.M) φr (consList (mins.drop (S.n - j)) (cons m' (consList ps ρ)))
      (S.minorTy c j) := by
    have hrec := wd_recType hs m hok φr hadm ρ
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
  exact R₃.minorOk hS hok.plain hok.freshI hc hminsE hps hp hidx.1 hmem hwm

/-- **The recursor's set is in the recursor's type.** -/
theorem recSet_mem (φ : Name → Nat) (ρ : Nat → V) {lsr : List Level}
    (hlsr : lsr.length = S.recLparams.length) (hadm : adm S.recName (lsr.map (Level.eval φ))) :
    IndSpec.recSet (S := S) m.M (lsr.map (Level.eval φ)) ∈ˢ
      interp (IndSpec.M₃ (S := S) m.M) (Level.substVal φ S.recLparams lsr) ρ S.recType := by
  have hS := hok.scoped
  have hadm' : adm S.recName (S.recLparams.map (Level.substVal φ S.recLparams lsr)) := by
    rw [map_substVal_eq φ (S.recLparams_nodup hok.scoped) hlsr]; exact hadm
  have hagr := recAgree_of (S := S) φ hlsr
  have hval : ∀ n ∈ S.lparams, valOf S.recLparams (lsr.map (Level.eval φ)) n
      = Level.substVal φ S.recLparams lsr n :=
    fun n hn => recVal_agree φ hlsr n (S.lparams_sub_recLparams hn)
  have hls := block_levels_eq (S := S) φ hlsr
  have R₃ := reader₃ hok m.M (Level.substVal φ S.recLparams lsr) (domsBounded_of hs m hok _)
  have R₂ := reader₂ hok m.M (Level.substVal φ S.recLparams lsr) (domsBounded_of hs m hok _) hval
  have hwdC : ∀ c ∈ S.ctors, ∀ ps, ps.length = S.nP →
      FitsVals m.M (S.ψ (S.lparams.map (Level.substVal φ S.recLparams lsr))) base S.params ps →
      CtxWD adm (IndSpec.M₃ (S := S) m.M) (Level.substVal φ S.recLparams lsr) (consList ps ρ) (S.fieldCtx c.fields) :=
    fun c hc ps hps hp => (R₃.R.idxFit_of_wd hS hc (wd_ctorType hs m hok hc _ ρ) (ty_ctorType hs m hok hc _ ρ) hok.plain hps hp).1
  have hagree := R₂.agree_recCtx hS R₃ hagr hok.plain hok.freshI base ρ hwdC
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
      (IndSpec.idx_fits_of_mem_Fam (S := S) m.M _ (hok.u₀_le _) (domsBounded_of hs m hok _ ps hp) ?_ ht) t ht
    intro j c hc fs hfit
    have hcm : c ∈ S.ctors := List.mem_of_getElem? hc
    exact ((R₃.R.idxFit_of_wd hS hcm (wd_ctorType hs m hok hcm _ ρ)
      (ty_ctorType hs m hok hcm _ ρ) hok.plain hps hp).2 fs hfit).2.2
  have hrw := wd_recType hs m hok _ hadm' ρ
  rw [recType_eq, WellDenoted_mkPis] at hrw
  refine lamCtx_mem_piCtx_if _ _ (hrw.1.small _ _) ?_ ?_ ?_
  · intro hq vs hvs
    obtain ⟨t, is, mins, m', ps, rfl, hi, hmins, hps⟩ := IndSpec.fits_recCtx_split (S := S) hvs
    obtain ⟨hp, hm, hmn, his, ht⟩ := (R₃.R.fits_recCtx_iff hS hi hmins hps).mp hvs
    rw [recF_read S m.M _ hi hmins hps, read_recBody S _ _ hi hmins]
    have hu : IndSpec.Uniq (S := S) m.M (S.lparams.map (Level.substVal φ S.recLparams lsr)) :=
      fun hz => uniq_of hs m hok _ hz (large_of_q_false hq) hz
    exact IndSpec.recSem_mem (S := S) m.M _ (hok.u₀_le _) (domsBounded_of hs m hok _ ps hp) (telesSmall_of hs m hok _ hp) hu hp m' mins
      (fun j c hc fs hfit ihs hihs => (minorOk_of_fits hs m hok _ hadm' ρ hps hp hm hmins hmn j c hc fs hfit ihs hihs).1)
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
    obtain ⟨v, hv⟩ := IndSpec.motive_inhabited (S := S) m.M _ (hok.u₀_le _) (domsBounded_of hs m hok _ ps hp) (telesSmall_of hs m hok _ hp) m' mins
      (fun j c hc fs hfit ihs hihs => (minorOk_of_fits hs m hok _ hadm' ρ hps hp hm hmins hmn j c hc fs hfit ihs hihs).1)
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
    WellDenoted adm (IndSpec.M₃ (S := S) m.M) φ ρ (S.recInfo.type.instL S.recInfo.lparams ls) ∧
    IsTy (interp (IndSpec.M₃ (S := S) m.M) φ ρ (S.recInfo.type.instL S.recInfo.lparams ls)) ∧
    IndSpec.M₃ (S := S) m.M S.recName (ls.map (Level.eval φ)) ∈ˢ
      interp (IndSpec.M₃ (S := S) m.M) φ ρ (S.recInfo.type.instL S.recInfo.lparams ls) := by
  simp only [recInfo] at hls ⊢
  refine ⟨(WellDenoted_instL adm _ _ _ _ _ _).mpr (wd_recType hs m hok _ (by rw [map_substVal_eq φ (S.recLparams_nodup hok.scoped) hls]; exact hadm) ρ), ?_, ?_⟩
  · rw [interp_instL, recType_eq]
    exact IsTy_interp_mkPis _ _ fun h => by simp [recCtx] at h
  rw [interp_instL]
  have : IndSpec.M₃ (S := S) m.M S.recName (ls.map (Level.eval φ)) = IndSpec.recSet (S := S) m.M (ls.map (Level.eval φ)) := by
    simp [M₃]
  rw [this]
  exact recSet_mem hs m hok φ ρ hls hadm

end IndSpec

end FiniteTower
