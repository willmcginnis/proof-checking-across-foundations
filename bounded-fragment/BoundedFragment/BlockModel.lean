/-
SPDX-License-Identifier: Apache-2.0
Copied from con-leche (github.com/leanprover/con-leche), whitepaper/Fragment/BlockModel.lean at commit
4d3983423b57b7aa127118e1677517e5b40b959e,
Apache License 2.0, a copy in bounded-fragment/LICENSE-con-leche;
part of bounded-fragment.
CHANGED: classic file in namespace BoundedFragment; imports the unchanged `Fragment.BlockModel` for its
class-free declarations (`IndSpec.ContScoped`, `IndSpec.contScoped_of_plain`, the structure
`IndSpec.Agree` with `Agree.symm`, `.same`, `.z_eq`, `.u₀_eq`, `.lsK_eq`, the scope lemmas
`Scoped.params_in`, `.indices_in`, `.fields_in`, `.fields_rev_in`, `.idx_in`, `tele_in`,
`Expr.Scoped.mono`, `fieldScoped.mono`, `NestScoped.mono`, `Scoped.mono`, `consts_famAt`,
`consts_classTy`, `consts_fieldDom`; each marked where it stood); calls of a copied `IndSpec` or
`Agree` declaration written `IndSpec.f S …` / `Agree.f h …` (dot notation on a `Fragment.IndSpec` or
a `Fragment.IndSpec.Agree` finds only `Fragment.*`). Over the restricted `EnvModel V adm env`
(as restated here): `IndSpec.BlockLaw` takes `adm` and its last clause asks the domains' bound only at a
level list of the family's length that `adm` admits (`ls.length = S.lparams.length → adm S.name ls
→ FitsVals … → DomsBounded …`; the length premise is NOT in the design's list of restatements, which reads `adm
S.name ls →` alone; why it was added is recorded in an unpublished report; the clauses that are equalities of `M` by the
installation's definition keep `∀ ls`); `BlockModel` extends `EnvModel V adm env`;
`BlockModel.empty`, `BlockLaw_transport`, `BlockLaw_add`, `BlockLaw_foldl` carry `adm`;
`install_def'` takes `hE : EnvBelow adm bound env` and `hci : CIBelow adm bound c ci` (as
`install_def`); `install_ind'` takes `hE` and `hD : DeclBelow adm bound (.ind S)` (as `install_ind`)
and proves the new block's equalities of `M` directly from the installation's definition (upstream
read them off `reader₃` at the valuation `fun _ => 0`, whose bounded copy asks the family's level
bound there). New: `IndSpec.lparams_map_ψ` (an admitted level list read back through the block's
valuation). Text otherwise upstream's.
-/

import BoundedFragment.Install
import Fragment.BlockModel
import Fragment.IotaRead


/-!
# The model remembers its blocks

A nested block reads its container's **family** — not just the
container's set in the model, but the fact that this set is the graph
of the least fixed point of the container's operator, whose leastness
and accessibility are what make the container's clause monotone and
accessible (`NestSem.lean`).  So the model of an environment carries,
besides the three laws of `EnvModel`, one law per stored plain block
(`BlockLaw`): the block is in scope, its former's and constructors'
sets are the family's graph and the constructors' graphs of the
block's own installation, and the universe bound on its fields holds
at every fitting parameter list — exactly the facts a later nesting
consumes (`NestFacts`).  A nested block stores no such law: nesting is
at depth one, so it is never a container (the law is conditional on
the block being plain).

The law is stated at the model's own assignment, and survives every
later installation because the block's syntax mentions only constants
stored before it (`EnvModel.transport`'s argument again:
`famSet_congr`, `ctorSet_congr`, `DomsBounded_congr`).

Con-leche: the `lfpBlocks` of `EnvModelM`
(`ConLeche/Model/Env/EnvModelM.lean`), the datum of every installed
block kept with the model.
-/

namespace BoundedFragment
open Fragment
open Fragment.NestInfo (nPK nK memberVar isMember Positive memberLevel)
open BoundedFragment.SetLib BoundedFragment.UnivLib BoundedFragment.IndLib

universe u

variable {V : Type u} [IndLib V]

namespace IndSpec
open Fragment.IndSpec

variable (S : IndSpec) {env : Env}

/-- **The block's law** in a model: for a plain block, its scope, its
constants stored, its former's set the family's graph, its
constructors' sets their graphs, and the universe bound on its fields
at fitting parameters, at every level list of the family's length that `adm` admits.  Vacuous for a
nested block. -/
def BlockLaw (adm : Name → List Nat → Prop) (env : Env) (M : Name → List Nat → V) : Prop :=
  S.nest = none →
    S.Scoped env ∧ S.NoCont ∧
    env.find? S.name = some S.indInfo ∧
    (∀ (j : Nat) (c : CtorSpec), S.ctors[j]? = some c → env.find? c.name = some (S.ctorInfo c)) ∧
    (∀ ls, M S.name ls = IndSpec.famSet S M ls) ∧
    (∀ (j : Nat) (c : CtorSpec), S.ctors[j]? = some c → ∀ ls, M c.name ls = IndSpec.ctorSet S M ls j c) ∧
    (∀ ls ps, ls.length = S.lparams.length → adm S.name ls →
      FitsVals M (S.ψ ls) base S.params ps → IndSpec.DomsBounded S M ls ps)

end IndSpec

/-- **A model of an environment that remembers its blocks**: an
`EnvModel` with the block law of every stored block. -/
structure BlockModel (V : Type u) [IndLib V] (adm : Name → List Nat → Prop) (env : Env)
    extends EnvModel V adm env where
  /-- Every stored block's law. -/
  blocks : ∀ (K : Name) (ci : ConstInfo) (nP nI : Nat) (cs : List Name) (spec : IndSpec),
    env.find? K = some ci → ci.kind = .induct nP nI cs spec → IndSpec.BlockLaw spec adm env M

/-- The empty environment's model remembers nothing. -/
def BlockModel.empty (adm : Name → List Nat → Prop) (M : Name → List Nat → V) :
    BlockModel V adm Env.empty where
  toEnvModel := EnvModel.empty adm M
  blocks := fun _ _ _ _ _ _ h => by simp at h

/-! ## Hygiene: a block's semantic objects read the model at its stored constants only

Every reading of the block's syntax goes through `interp M (S.ψ ls) ρ e`
with `e` an expression of the specification, in scope of `env`
(`S.Scoped env`) — so it mentions only stored constants, on which two
assignments agreeing on `env` agree (`interp_consts`) — and depends on
the levels `ls` only through the valuation `S.ψ ls`.  A nested block's
container field reads the container's set, a stored constant, so it
agrees too.  The two agreements are carried together (`Agree`) and
pushed bottom-up through the definitions of `IndSem.lean`: the
fields, the fitting lists, the operator, the family. -/

namespace IndSpec
open Fragment.IndSpec

variable (S : IndSpec) {env : Env} {M M' : Name → List Nat → V} {ls ls' : List Nat}

-- (class-free, reused by import: Fragment.IndSpec.ContScoped)

-- (class-free, reused by import: Fragment.IndSpec.contScoped_of_plain)

-- (class-free, reused by import: Fragment.IndSpec.Agree)

variable {S}

-- (class-free, reused by import: Fragment.IndSpec.Agree.symm)

-- (class-free, reused by import: Fragment.IndSpec.Agree.same)

/-! ### Scope, in membership form -/

-- (class-free, reused by import: Fragment.IndSpec.Scoped.params_in)

-- (class-free, reused by import: Fragment.IndSpec.Scoped.indices_in)

-- (class-free, reused by import: Fragment.IndSpec.Scoped.fields_in)

-- (class-free, reused by import: Fragment.IndSpec.Scoped.fields_rev_in)

-- (class-free, reused by import: Fragment.IndSpec.Scoped.idx_in)

-- (class-free, reused by import: Fragment.IndSpec.tele_in)

/-! ### Scope survives growing the environment -/

-- (class-free, reused by import: Fragment.Expr.Scoped.mono)

-- (class-free, reused by import: Fragment.IndSpec.fieldScoped.mono)

-- (class-free, reused by import: Fragment.IndSpec.NestScoped.mono)

-- (class-free, reused by import: Fragment.IndSpec.Scoped.mono)

/-! ### Reading an expression -/

/-- An expression in scope reads alike under agreeing assignments, at
any valuation. -/
theorem Agree.read' (h : S.Agree env M M' ls ls') {ps : List Name} {k : Nat} {e : Expr}
    (he : Expr.Scoped env ps k e) (φ : Name → Nat) (ρ : Nat → V) :
    interp M φ ρ e = interp M' φ ρ e :=
  interp_consts fun c hc l => h.agree c (he.2.1 c hc) l

/-- An expression of the specification reads alike in the two
readings. -/
theorem Agree.read (h : S.Agree env M M' ls ls') {ps : List Name} {k : Nat} {e : Expr}
    (he : Expr.Scoped env ps k e) (ρ : Nat → V) :
    interp M (S.ψ ls) ρ e = interp M' (S.ψ ls') ρ e := by
  rw [h.ψ]
  exact Agree.read' h he _ ρ

theorem Agree.ctxAgree (h : S.Agree env M M' ls ls') {Γ : List Expr}
    (hΓ : ∀ A ∈ Γ, ∃ k, Expr.Scoped env S.lparams k A) (ρ : Nat → V) :
    CtxAgree M M' (S.ψ ls) (S.ψ ls') ρ ρ Γ := by
  intro i A hA vs _
  obtain ⟨k, hk⟩ := hΓ A (List.mem_of_getElem? hA)
  exact Agree.read h hk _

theorem Agree.fitsParams_iff (h : S.Agree env M M' ls ls') (ps : List V) :
    FitsVals M (S.ψ ls) base S.params ps ↔ FitsVals M' (S.ψ ls') base S.params ps :=
  FitsVals_congr₂ (Agree.ctxAgree h h.block.params_in base)

/-! ### The regime, the class -/

-- (class-free, reused by import: Fragment.IndSpec.Agree.z_eq)

-- (class-free, reused by import: Fragment.IndSpec.Agree.u₀_eq)

-- (class-free, reused by import: Fragment.IndSpec.Agree.lsK_eq)

theorem Agree.ctorVal_eq (h : S.Agree env M M' ls ls') :
    IndSpec.ctorVal (V := V) S ls = IndSpec.ctorVal (V := V) S ls' := by
  funext j fs
  unfold IndSpec.ctorVal
  rw [h.z_eq]

theorem Agree.idxVals_eq (h : S.Agree env M M' ls ls') {k : Nat} {es : List Expr}
    (hes : ∀ e ∈ es, Expr.Scoped env S.lparams k e) (ρ : Nat → V) :
    IndSpec.idxVals S M ls ρ es = IndSpec.idxVals S M' ls' ρ es := by
  unfold IndSpec.idxVals
  congr 1
  exact List.map_congr_left fun e he => Agree.read h (hes e he) ρ

theorem Agree.classArgsV_eq (h : S.Agree env M M' ls ls') {N : NestInfo} (hN : S.nest = some N)
    (ps : List V) (X : V) : IndSpec.classArgsV S M ls N ps X = IndSpec.classArgsV S M' ls' N ps X := by
  have hNS := h.block.2.2.2.2.2.2 N hN
  unfold IndSpec.classArgsV
  congr 1
  · congr 1
    exact List.map_congr_left fun e he =>
      Agree.read h (hNS.2.2.2.2.2.2.1 e (List.mem_of_mem_take he)) _
  · exact List.map_congr_left fun e he =>
      Agree.read h (hNS.2.2.2.2.2.2.1 e (List.mem_of_mem_drop he)) _

theorem Agree.classSet_eq (h : S.Agree env M M' ls ls') {N : NestInfo} (hN : S.nest = some N) :
    IndSpec.classSet S M ls N = IndSpec.classSet S M' ls' N := by
  funext ps X
  unfold IndSpec.classSet
  rw [IndSpec.adm_congr_ls S ls h.ψ, h.lsK_eq N, h.agree N.K.name (h.block.2.2.2.2.2.2 N hN).1,
    Agree.classArgsV_eq h hN ps]

theorem Agree.memberIdx_eq (h : S.Agree env M M' ls ls') {N : NestInfo} (hN : S.nest = some N) :
    IndSpec.memberIdx S M ls N = IndSpec.memberIdx S M' ls' N := by
  funext ps
  unfold IndSpec.memberIdx
  exact Agree.idxVals_eq h (h.block.2.2.2.2.2.2 N hN).2.2.2.2.2.2.2.1 _

theorem Agree.psK_eq (h : S.Agree env M M' ls ls') {N : NestInfo} (hN : S.nest = some N) :
    IndSpec.psK S M ls N = IndSpec.psK S M' ls' N := by
  funext ps X
  unfold IndSpec.psK
  rw [Agree.classArgsV_eq h hN ps X]

/-! ### Fields, fitting lists, the operator, the family -/

theorem Agree.fieldSet_eq (h : S.Agree env M M' ls ls') (W : List V → V)
    (ps fs : List V) {k : Nat} {f : Field} (hf : S.fieldScoped env k f) :
    IndSpec.fieldSet S M ls W ps fs f = IndSpec.fieldSet S M' ls' W ps fs f := by
  cases f with
  | ordinary A => exact Agree.read h hf _
  | reflexive tele es =>
    simp only [IndSpec.fieldSet]
    have hr : (IndSpec.reflBody S ls : List Expr → V → V) = IndSpec.reflBody S ls' := by
      funext tele X; unfold IndSpec.reflBody; rw [IndSpec.adm_congr_ls S ls h.ψ]
    rw [hr]
    refine piCtx_congr₂ (Agree.ctxAgree h (fun T hT => ?_) _) fun ys _ => ?_
    · obtain ⟨t, ht⟩ := List.mem_iff_getElem?.mp hT
      exact ⟨_, hf.1 t T ht⟩
    · simp only [Agree.idxVals_eq h hf.2.2]
  | container =>
    cases hN : S.nest with
    | none => rw [IndSpec.fieldSet_container_none S M ls hN, IndSpec.fieldSet_container_none S M' ls' hN]
    | some N =>
      rw [IndSpec.fieldSet_container S M ls hN, IndSpec.fieldSet_container S M' ls' hN,
        Agree.memberIdx_eq h hN, Agree.classSet_eq h hN]

theorem Agree.fitsFields_iff (h : S.Agree env M M' ls ls') (W : List V → V)
    (ps : List V) : ∀ {fields : List Field}, (∀ f ∈ fields, ∃ k, S.fieldScoped env k f) →
      ∀ vs : List V, IndSpec.FitsFields S M ls W ps fields vs ↔ IndSpec.FitsFields S M' ls' W ps fields vs
  | [], _, [] => Iff.rfl
  | [], _, _ :: _ => Iff.rfl
  | _ :: _, _, [] => Iff.rfl
  | f :: fields, hsc, v :: vs => by
    obtain ⟨k, hk⟩ := hsc f List.mem_cons_self
    simp only [IndSpec.FitsFields]
    rw [Agree.fieldSet_eq h W ps vs hk,
      Agree.fitsFields_iff h W ps (fun f' hf' => hsc f' (List.mem_cons_of_mem f hf')) vs]

theorem Agree.fitsSet_eq (h : S.Agree env M M' ls ls') (W : List V → V) (ps : List V) :
    ∀ {fields : List Field}, (∀ f ∈ fields, ∃ k, S.fieldScoped env k f) →
      IndSpec.fitsSet S M ls W ps fields = IndSpec.fitsSet S M' ls' W ps fields
  | [], _ => rfl
  | f :: fields, hsc => by
    obtain ⟨k, hk⟩ := hsc f List.mem_cons_self
    simp only [IndSpec.fitsSet]
    rw [Agree.fitsSet_eq h W ps (fun f' hf' => hsc f' (List.mem_cons_of_mem f hf'))]
    refine famUnion_congr fun t _ => ?_
    rw [Agree.fieldSet_eq h W ps _ hk]

/-- **The operator reads the model at the block's constants only.** -/
theorem Agree.famOp_eq (h : S.Agree env M M' ls ls') (ps : List V) :
    IndSpec.famOp S M ls ps = IndSpec.famOp S M' ls' ps := by
  funext W is
  unfold IndSpec.famOp
  congr 1
  refine List.map_congr_left fun j hj => ?_
  have hc := S.getD_mem (List.mem_range.mp hj)
  unfold IndSpec.ctorFibre
  rw [Agree.ctorVal_eq h, Agree.fitsSet_eq h W ps (h.block.fields_in hc)]
  congr 1
  apply ext
  intro t
  rw [mem_sep, mem_sep, Agree.idxVals_eq h (h.block.idx_in hc)]

/-- **The family reads the model at the block's constants only.** -/
theorem Agree.Fam_eq (h : S.Agree env M M' ls ls') : IndSpec.Fam S M ls = IndSpec.Fam S M' ls' := by
  funext ps is
  unfold IndSpec.Fam
  rw [h.u₀_eq, Agree.famOp_eq h ps]

theorem Agree.famSet_eq (h : S.Agree env M M' ls ls') :
    IndSpec.famSet S M ls = IndSpec.famSet S M' ls' := by
  unfold IndSpec.famSet IndSpec.famSetF
  refine lamCtx_congr₂ (Agree.ctxAgree h (fun A hA => ?_) base) fun _ _ => ?_
  · rcases List.mem_append.mp hA with hA | hA
    · exact h.block.indices_in A hA
    · exact h.block.params_in A hA
  · rw [Agree.Fam_eq h]

/-! ### The constructors' sets: the model with the former -/

/-- The model with the former added: the two readings agree at the
former and at the stored constants. -/
theorem Agree.M₁_agree (h : S.Agree env M M' ls ls') (c : Name)
    (hc : c = S.name ∨ (env.find? c).isSome) (l : List Nat) :
    IndSpec.M₁ S M c l = IndSpec.M₁ S M' c l := by
  simp only [IndSpec.M₁, IndSpec.M₁F]
  by_cases hc' : c = S.name
  · rw [ite_eq_left hc', ite_eq_left hc']
    exact Agree.famSet_eq (h.same l)
  · rw [ite_eq_right hc', ite_eq_right hc']
    exact h.agree c (hc.resolve_left hc') l

theorem Agree.M₁_read (h : S.Agree env M M' ls ls') {e : Expr}
    (he : ∀ c ∈ e.consts, c = S.name ∨ (env.find? c).isSome) (ρ : Nat → V) :
    interp (IndSpec.M₁ S M) (S.ψ ls) ρ e = interp (IndSpec.M₁ S M') (S.ψ ls') ρ e := by
  rw [h.ψ]
  exact interp_consts fun c hc l => Agree.M₁_agree h c (he c hc) l

variable (S)

-- (class-free, reused by import: Fragment.IndSpec.consts_famAt)

-- (class-free, reused by import: Fragment.IndSpec.consts_classTy)

-- (class-free, reused by import: Fragment.IndSpec.consts_fieldDom)

variable {S}

theorem Agree.ctorSet_eq (h : S.Agree env M M' ls ls') (j : Nat) {c : CtorSpec}
    (hc : c ∈ S.ctors) : IndSpec.ctorSet S M ls j c = IndSpec.ctorSet S M' ls' j c := by
  unfold IndSpec.ctorSet
  rw [Agree.ctorVal_eq h]
  refine lamCtx_congr₂ ?_ fun _ _ => rfl
  intro i A hA vs _
  rcases List.mem_append.mp (List.mem_of_getElem? hA) with hA | hA
  · obtain ⟨i', f, hf, rfl⟩ := S.mem_fieldCtx hA
    exact Agree.M₁_read h (S.consts_fieldDom h.block ((h.block.2.2.2.1 c hc).1 i' f hf)) _
  · obtain ⟨k, hk⟩ := h.block.params_in A hA
    exact Agree.M₁_read h (fun d hd => Or.inr (hk.2.1 d hd)) _

/-! ### The domains' bound -/

theorem Agree.domsBounded_imp (h : S.Agree env M M' ls ls') (ps : List V) :
    IndSpec.DomsBounded S M ls ps → IndSpec.DomsBounded S M' ls' ps := by
  intro hd hz W hW c hc k f hf hk fs hfs
  rw [← h.z_eq] at hz
  rw [← h.u₀_eq] at hW
  have hfs' := (Agree.fitsFields_iff h W ps (fun f' hf' => h.block.fields_in hc f'
    (List.mem_of_mem_drop hf')) fs).mpr hfs
  have := hd hz W hW c hc k f hf hk fs hfs'
  have hsc := (h.block.2.2.2.1 c hc).1 _ f hf
  cases f with
  | ordinary A =>
    dsimp only at this ⊢
    rwa [Agree.read h hsc, h.u₀_eq] at this
  | reflexive tele es =>
    dsimp only at this ⊢
    intro t T hT ys hys
    have hys' := (FitsVals_congr₂ (Agree.ctxAgree h (fun T' hT' => ?_) _)).mpr hys
    · have := this t T hT ys hys'
      rwa [Agree.read h (hsc.1 t T hT), h.u₀_eq] at this
    · obtain ⟨t', ht'⟩ := List.mem_iff_getElem?.mp (List.mem_of_mem_drop hT')
      exact ⟨_, hsc.1 t' T' ht'⟩
  | container => trivial

/-! ### The hygiene lemmas, at one assignment change -/

variable (S)

/-- The family reads the model at the block's constants only. -/
theorem Fam_congr (hS : S.Scoped env) (hK : S.ContScoped env) (hM : AgreeOn env M M')
    (ls : List Nat) : IndSpec.Fam S M ls = IndSpec.Fam S M' ls :=
  Agree.Fam_eq (⟨hS, hK, hM, rfl⟩ : S.Agree env M M' ls ls)

theorem famSet_congr (hS : S.Scoped env) (hK : S.ContScoped env) (hM : AgreeOn env M M')
    (ls : List Nat) : IndSpec.famSet S M ls = IndSpec.famSet S M' ls :=
  Agree.famSet_eq (⟨hS, hK, hM, rfl⟩ : S.Agree env M M' ls ls)

theorem ctorSet_congr (hS : S.Scoped env) (hK : S.ContScoped env) (hM : AgreeOn env M M')
    (ls : List Nat) (j : Nat) {c : CtorSpec} (hc : c ∈ S.ctors) :
    IndSpec.ctorSet S M ls j c = IndSpec.ctorSet S M' ls j c :=
  Agree.ctorSet_eq (⟨hS, hK, hM, rfl⟩ : S.Agree env M M' ls ls) j hc

theorem DomsBounded_congr (hS : S.Scoped env) (hK : S.ContScoped env) (hM : AgreeOn env M M')
    (ls : List Nat) (ps : List V) : IndSpec.DomsBounded S M ls ps ↔ IndSpec.DomsBounded S M' ls ps :=
  ⟨Agree.domsBounded_imp (⟨hS, hK, hM, rfl⟩ : S.Agree env M M' ls ls) ps,
    Agree.domsBounded_imp (⟨hS, hK, hM, rfl⟩ : S.Agree env M M' ls ls).symm ps⟩

theorem FitsVals_params_congr (hS : S.Scoped env) (hM : AgreeOn env M M') (ls : List Nat)
    (ps : List V) :
    FitsVals M (S.ψ ls) base S.params ps ↔ FitsVals M' (S.ψ ls) base S.params ps :=
  FitsVals_congr₂ (M := M) (M' := M') (φ := S.ψ ls) (φ' := S.ψ ls) (ρ := base) (ρ' := base)
    fun i A hA _ _ => interp_consts fun c hc l => hM c ((hS.1 i A hA).2.1 c hc) l

/-! ### The block law survives -/

variable {adm : Name → List Nat → Prop}

/-- **The block law survives a change of assignment away from the
stored constants.** -/
theorem BlockLaw_transport (hM : AgreeOn env M M') (h : IndSpec.BlockLaw S adm env M) :
    IndSpec.BlockLaw S adm env M' := by
  intro hpl
  obtain ⟨hS, hnc, hfind, hctors, hfam, hcs, hdoms⟩ := h hpl
  have hA : ∀ ls, S.Agree env M M' ls ls :=
    fun ls => ⟨hS, S.contScoped_of_plain hpl, hM, rfl⟩
  refine ⟨hS, hnc, hfind, hctors, fun ls => ?_, fun j c hc ls => ?_, fun ls ps hlen hadm hp => ?_⟩
  · rw [← hM S.name (by rw [hfind]; rfl) ls, hfam ls, Agree.famSet_eq (hA ls)]
  · rw [← hM c.name (by rw [hctors j c hc]; rfl) ls, hcs j c hc ls,
      Agree.ctorSet_eq (hA ls) j (List.mem_of_getElem? hc)]
  · exact Agree.domsBounded_imp (hA ls) ps
      (hdoms ls ps hlen hadm ((Agree.fitsParams_iff (hA ls) ps).mpr hp))

/-- **The block law survives growing the environment** under fresh
names. -/
theorem BlockLaw_add (h : IndSpec.BlockLaw S adm env M) (c : Name) (ci : ConstInfo)
    (hfresh : env.find? c = none) : IndSpec.BlockLaw S adm (env.add c ci) M := by
  intro hpl
  obtain ⟨hS, hnc, hfind, hctors, hfam, hcs, hdoms⟩ := h hpl
  refine ⟨hS.mono fun n hn => Env.isSome_find?_add hn c ci, hnc, ?_, fun j c' hc' => ?_,
    hfam, hcs, hdoms⟩
  · rw [Env.find?_add_of_ne env ci (Env.ne_of_isSome_find? (by rw [hfind]; rfl) hfresh), hfind]
  · rw [Env.find?_add_of_ne env ci (Env.ne_of_isSome_find? (by rw [hctors j c' hc']; rfl) hfresh),
      hctors j c' hc']

/-- The block law survives adding constants in order under fresh,
distinct names. -/
theorem BlockLaw_foldl (val : CtorSpec → ConstInfo) :
    ∀ {cs : List CtorSpec} {env : Env}, IndSpec.BlockLaw S adm env M →
      (∀ c ∈ cs, env.find? c.name = none) →
      (cs.map (·.name)).Nodup →
        IndSpec.BlockLaw S adm (cs.foldl (fun e c => e.add c.name (val c)) env) M
  | [], _, h, _, _ => h
  | c :: cs, env, h, hfresh, hnodup => by
    rw [List.map_cons, List.nodup_cons] at hnodup
    rw [List.foldl_cons]
    refine BlockLaw_foldl val (BlockLaw_add S h c.name (val c) (hfresh c List.mem_cons_self)) ?_
      hnodup.2
    intro c' hc'
    rw [Env.find?_add_of_ne _ _ (fun h' => hnodup.1 (by rw [← h']; exact List.mem_map_of_mem hc'))]
    exact hfresh c' (List.mem_cons_of_mem c hc')

variable {S}

/-- **An admitted level list of the family's length, read back through the block's valuation**
(new in bounded-fragment): the level parameters are distinct, so they read the list back. -/
theorem lparams_map_ψ [LevelOracle] (hok : S.Ok env) {ls : List Nat}
    (hlen : ls.length = S.lparams.length) : S.lparams.map (S.ψ ls) = ls := by
  have h := lparams_map_substVal hok (valOf S.lparams ls) (ls := ls.map Level.ofNat)
    (by simpa using hlen)
  rwa [Level.substVal_ofNat _ _ hlen, Level.map_eval_ofNat] at h

end IndSpec

/-! ## The two installations keep the block laws -/

variable [LevelOracle]

/-- **Installing a definition preserves having a block model**, over bounded valuations (the old
environment's stored syntax and the new constant's `Below` the bound at admissible uses, as
`install_def`). -/
theorem install_def' {adm : Name → List Nat → Prop} {env : Env} {c : Name} {ci : ConstInfo}
    (hs : Env.Scoped env) (m : BlockModel V adm env)
    (hE : EnvBelow adm (SetLib.bound (V := V)) env) (hci : CIBelow adm (SetLib.bound (V := V)) c ci)
    (hok : DefOk env c ci) :
    ∃ m' : BlockModel V adm (env.add c ci), (∀ n, (env.find? n).isSome → ∀ ls, m'.M n ls = m.M n ls) ∧
      ∀ v, ci.kind = .defn v → ∀ ls, m'.M c ls = defVal m.M ci v ls := by
  obtain ⟨m', hm', hval⟩ := install_def hs m.toEnvModel hE hci hok
  refine ⟨{ toEnvModel := m', blocks := ?_ }, hm', hval⟩
  intro K ci' nP nI cs spec hfind hkind
  rw [Env.find?_add] at hfind
  split at hfind
  · cases hfind
    obtain ⟨v, T, hk, -⟩ := hok.2.2.1
    rw [hk] at hkind
    cases hkind
  · exact IndSpec.BlockLaw_add spec
      (IndSpec.BlockLaw_transport spec (fun n hn ls => (hm' n hn ls).symm)
        (m.blocks K ci' nP nI cs spec hfind hkind)) c ci hok.1

/-- **Installing a plain inductive block preserves having a block
model**, and the new block satisfies its law (the model of
`Install.lean`, whose assignment is `S.M₃`); over bounded valuations (the old environment's
`hE` and the block's `hD`, as `install_ind`). -/
theorem install_ind' {adm : Name → List Nat → Prop} {env : Env} {S : IndSpec} (hpl : S.nest = none)
    (hs : Env.Scoped env) (m : BlockModel V adm env) (hok : S.Ok env)
    (hE : EnvBelow adm (SetLib.bound (V := V)) env)
    (hD : DeclBelow adm (SetLib.bound (V := V)) (.ind S)) :
    ∃ m' : BlockModel V adm (S.install env), (∀ n, (env.find? n).isSome → ∀ ls, m'.M n ls = m.M n ls) ∧
      m'.M = IndSpec.M₃ (S := S) m.M := by
  have hagree : AgreeOn env m.M (IndSpec.M₃ (S := S) m.M) := IndSpec.agree_M₃ hok m.M
  have hS := hok.scoped
  have hK := S.contScoped_of_plain (env := env) hpl
  have hA : ∀ ls, S.Agree env m.M (IndSpec.M₃ (S := S) m.M) ls ls := fun ls => ⟨hS, hK, hagree, rfl⟩
  have hmono : ∀ n, (env.find? n).isSome → ((S.install env).find? n).isSome := by
    intro n hn
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hn
    rw [S.find?_mono_install hpl env hok.fresh hci]
    rfl
  have hinst : S.install env = (S.envCtors env).add S.recName S.recInfo := by
    simp only [IndSpec.install, hpl]
  -- the block's names are fresh along the way
  have hfreshC : ∀ c ∈ S.ctors, (S.envInd env).find? c.name = none := by
    intro c hc
    rw [S.envInd_find?, ite_eq_right fun h => hok.name_not_mem (by
      rw [← h]; exact List.mem_cons_of_mem _ (List.mem_map_of_mem hc))]
    exact hok.fresh _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hc)))
  have hfreshR : (S.envCtors env).find? S.recName = none := by
    rw [S.envCtors_find? env hok.nodup_ctors, hok.ctorOf?_rec, S.envInd_find?,
      ite_eq_right hok.name_ne_rec.symm]
    exact hok.fresh _ (List.mem_cons_of_mem _ List.mem_cons_self)
  -- the universe bound on the fields at every admitted level list of the family's length and
  -- fitting parameters, in the old model
  have hnc : S.NoCont := S.noCont_of_plain hpl hS
  have hbO : ∀ ls ps, ls.length = S.lparams.length → adm S.name ls →
      FitsVals m.M (S.ψ ls) base S.params ps → IndSpec.DomsBounded S m.M ls ps := by
    intro ls ps hlen hadm hp
    have hB : S.Agree env m.M m.M ls (S.lparams.map (S.ψ ls)) :=
      ⟨hS, hK, fun _ _ _ => rfl, (valOf_map_valOf S.lparams ls).symm⟩
    have hps : ps.length = S.nP := FitsVals_length m.M (S.ψ ls) hp
    have hφ : adm S.name (S.lparams.map (S.ψ ls)) := by
      rw [IndSpec.lparams_map_ψ hok hlen]; exact hadm
    exact IndSpec.Agree.domsBounded_imp hB.symm ps
      (IndSpec.domsBounded_of hpl hs m.toEnvModel hok hE hD (S.ψ ls) hφ base hps
        ((IndSpec.Agree.fitsParams_iff hB ps).mp hp))
  -- the new block's equalities of `M`, by the installation's definition (at every level list)
  have hfamM : ∀ ls, IndSpec.M₃ (S := S) m.M S.name ls = IndSpec.famSet S m.M ls := by
    intro ls
    rw [IndSpec.famSet_eq_famSetF]
    simp [IndSpec.M₃, IndSpec.M₂, IndSpec.M₁, IndSpec.M₁F, hok.name_ne_rec, hok.ctorOf?_name]
  have hctorM : ∀ (j : Nat) (c : CtorSpec), S.ctors[j]? = some c → ∀ ls,
      IndSpec.M₃ (S := S) m.M c.name ls = IndSpec.ctorSet S m.M ls j c := by
    intro j c hc ls
    simp [IndSpec.M₃, IndSpec.M₂, hok.ctor_ne_rec hc, S.ctorOf?_of_getElem? hok.nodup_ctors hc]
  refine ⟨{ toEnvModel := IndSpec.mInstall hpl hs m.toEnvModel hok hE hD, blocks := ?_ },
    fun n hn ls => (hagree n hn ls).symm, rfl⟩
  intro K ci nP nI cs spec hfind hkind
  show IndSpec.BlockLaw spec adm (S.install env) (IndSpec.M₃ (S := S) m.M)
  rw [S.install_find? hpl] at hfind
  split at hfind
  · -- the new recursor is not a block
    cases hfind
    simp [IndSpec.recInfo] at hkind
  · rw [S.envCtors_find? env hok.nodup_ctors] at hfind
    split at hfind
    · -- a new constructor is not a block
      cases hfind
      simp [IndSpec.ctorInfo] at hkind
    · rw [S.envInd_find?] at hfind
      split at hfind
      · -- the new block: its law
        rename_i hKn
        subst hKn
        cases hfind
        simp only [IndSpec.indInfo, ConstKind.induct.injEq] at hkind
        obtain ⟨-, -, -, rfl⟩ := hkind
        intro _
        refine ⟨hS.mono hmono, hnc, ?_, fun j c hc => ?_, fun ls => ?_,
          fun j c hc ls => ?_, fun ls ps hlen hadm hp => ?_⟩
        · rw [S.install_find? hpl, ite_eq_right hok.name_ne_rec, S.envCtors_find? env hok.nodup_ctors,
            hok.ctorOf?_name, S.envInd_find?, ite_eq_left rfl]
        · rw [S.install_find? hpl, ite_eq_right (hok.ctor_ne_rec hc),
            S.envCtors_find? env hok.nodup_ctors, S.ctorOf?_of_getElem? hok.nodup_ctors hc]
        · rw [hfamM ls, IndSpec.Agree.famSet_eq (hA ls)]
        · rw [hctorM j c hc ls, IndSpec.Agree.ctorSet_eq (hA ls) j (List.mem_of_getElem? hc)]
        · -- the domains' bound: the checker's, at the block's own valuation
          exact IndSpec.Agree.domsBounded_imp (hA ls) ps
            (hbO ls ps hlen hadm ((IndSpec.Agree.fitsParams_iff (hA ls) ps).mpr hp))
      · -- an old block: its law, transported and grown
        have h₁ := IndSpec.BlockLaw_transport spec hagree (m.blocks K ci nP nI cs spec hfind hkind)
        have h₂ := IndSpec.BlockLaw_add spec h₁ S.name S.indInfo hok.freshI
        have h₃ := IndSpec.BlockLaw_foldl spec S.ctorInfo h₂ hfreshC hok.nodup_ctors
        rw [hinst]
        exact IndSpec.BlockLaw_add spec h₃ S.recName S.recInfo hfreshR

end BoundedFragment
