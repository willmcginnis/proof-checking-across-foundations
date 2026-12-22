/-
SPDX-License-Identifier: Apache-2.0
Copied from con-leche (github.com/leanprover/con-leche), whitepaper/Fragment/BlockModel.lean at commit
4d3983423b57b7aa127118e1677517e5b40b959e,
Apache License 2.0, a copy in zf-stages/LICENSE-con-leche;
by way of bounded-fragment 0.1.0 (bounded-fragment/BoundedFragment/BlockModel.lean); part of zf-stages 0.1.0.
CHANGED: classic file in namespace ZfStages, over the stage interface; class-free names are imported from the unchanged
`Fragment.BlockModel`. What reads a nested block's container is gone. The operator is a predicate here, so
`Agree.famOp_eq` follows from `Agree.fitsFields_iff`; `DomsBounded` speaks of ordinary fields. `install_def'`,
`install_ind'` take the shape of the stored syntax (`EnvShape`, `CIShape`, `DeclShape`), as `install_def` and
`install_ind` do. From con-leche's `InstallThm.lean`, whose `EnvModel` half is `InstallThm.lean` here: the block law under
hiding (`BlockLaw_hide`, `BlockLaw_congr`), `BlockModel.hide`, `BlockModel.congr`, and `install_thm'` (con-leche's
`install_thm`). Every other statement is con-leche's text.
-/

import ZfStages.Install
import ZfStages.InstallThm
import Fragment.BlockModel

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

namespace ZfStages
open Fragment
open ZfStages.SetLib ZfStages.IndLib

universe u

variable {V : Type u} [IndLib V]

namespace IndSpec
open Fragment.IndSpec

variable (S : IndSpec) {env : Env}

/-- **The block's law** in a model: for a plain block, its scope, its
constants stored, its former's set the family's graph, its
constructors' sets their graphs, and the universe bound on its fields
at fitting parameters.  Vacuous for a nested block. -/
def BlockLaw (env : Env) (M : Name → List Nat → V) : Prop :=
  S.nest = none →
    S.Scoped env ∧ S.NoCont ∧
    env.find? S.name = some S.indInfo ∧
    (∀ (j : Nat) (c : CtorSpec), S.ctors[j]? = some c → env.find? c.name = some (S.ctorInfo c)) ∧
    (∀ ls, M S.name ls = IndSpec.famSet S M ls) ∧
    (∀ (j : Nat) (c : CtorSpec), S.ctors[j]? = some c → ∀ ls, M c.name ls = IndSpec.ctorSet S M ls j c) ∧
    (∀ ls ps, FitsVals M (S.ψ ls) base S.params ps → IndSpec.DomsBounded S M ls ps)

end IndSpec

/-- **A model of an environment that remembers its blocks**: an
`EnvModel` with the block law of every stored block. -/
structure BlockModel (V : Type u) [IndLib V] (env : Env)
    extends EnvModel V env where
  /-- Every stored block's law. -/
  blocks : ∀ (K : Name) (ci : ConstInfo) (nP nI : Nat) (cs : List Name) (spec : IndSpec),
    env.find? K = some ci → ci.kind = .induct nP nI cs spec → IndSpec.BlockLaw spec env M

/-- The empty environment's model remembers nothing. -/
def BlockModel.empty (M : Name → List Nat → V) :
    BlockModel V Env.empty where
  toEnvModel := EnvModel.empty M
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

variable {S}

/-! ### Scope, in membership form -/

/-! ### Scope survives growing the environment -/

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

/-! ### The regime, the index values -/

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
  | container => rfl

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

/-- **The operator reads the model at the block's constants only.** -/
theorem Agree.famOp_eq (h : S.Agree env M M' ls ls') (ps : List V) :
    IndSpec.famOp S M ls ps = IndSpec.famOp S M' ls' ps := by
  funext W is x
  have key : ∀ (j : Nat) (c : CtorSpec) (fs : List V), S.ctors[j]? = some c →
      (IndSpec.FitsFields S M ls W ps c.fields fs ↔ IndSpec.FitsFields S M' ls' W ps c.fields fs) ∧
      IndSpec.idxVals S M ls (consList fs (envP ps)) c.idx = IndSpec.idxVals S M' ls' (consList fs (envP ps)) c.idx :=
    fun j c fs hc => ⟨Agree.fitsFields_iff h W ps (h.block.fields_in (List.mem_of_getElem? hc)) fs,
      Agree.idxVals_eq h (h.block.idx_in (List.mem_of_getElem? hc)) _⟩
  apply propext
  unfold IndSpec.famOp IndSpec.Inst
  constructor
  · rintro ⟨j, c, fs, hc, hf, his, hx⟩
    exact ⟨j, c, fs, hc, (key j c fs hc).1.mp hf, his.trans (key j c fs hc).2, by rw [hx, Agree.ctorVal_eq h]⟩
  · rintro ⟨j, c, fs, hc, hf, his, hx⟩
    exact ⟨j, c, fs, hc, (key j c fs hc).1.mpr hf, his.trans (key j c fs hc).2.symm, by rw [hx, Agree.ctorVal_eq h]⟩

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
  intro hd hz W hW c hc k A hf hk fs hfs
  rw [← h.z_eq] at hz
  rw [← h.u₀_eq] at hW
  have hfs' := (Agree.fitsFields_iff h W ps (fun f' hf' => h.block.fields_in hc f'
    (List.mem_of_mem_drop hf')) fs).mpr hfs
  have := hd hz W hW c hc k A hf hk fs hfs'
  have hsc := (h.block.2.2.2.1 c hc).1 _ _ hf
  rwa [Agree.read h hsc, h.u₀_eq] at this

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


/-- **The block law survives a change of assignment away from the
stored constants.** -/
theorem BlockLaw_transport (hM : AgreeOn env M M') (h : IndSpec.BlockLaw S env M) :
    IndSpec.BlockLaw S env M' := by
  intro hpl
  obtain ⟨hS, hnc, hfind, hctors, hfam, hcs, hdoms⟩ := h hpl
  have hA : ∀ ls, S.Agree env M M' ls ls :=
    fun ls => ⟨hS, S.contScoped_of_plain hpl, hM, rfl⟩
  refine ⟨hS, hnc, hfind, hctors, fun ls => ?_, fun j c hc ls => ?_, fun ls ps hp => ?_⟩
  · rw [← hM S.name (by rw [hfind]; rfl) ls, hfam ls, Agree.famSet_eq (hA ls)]
  · rw [← hM c.name (by rw [hctors j c hc]; rfl) ls, hcs j c hc ls,
      Agree.ctorSet_eq (hA ls) j (List.mem_of_getElem? hc)]
  · exact Agree.domsBounded_imp (hA ls) ps
      (hdoms ls ps ((Agree.fitsParams_iff (hA ls) ps).mpr hp))

/-- **The block law survives growing the environment** under fresh
names. -/
theorem BlockLaw_add (h : IndSpec.BlockLaw S env M) (c : Name) (ci : ConstInfo)
    (hfresh : env.find? c = none) : IndSpec.BlockLaw S (env.add c ci) M := by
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
    ∀ {cs : List CtorSpec} {env : Env}, IndSpec.BlockLaw S env M →
      (∀ c ∈ cs, env.find? c.name = none) →
      (cs.map (·.name)).Nodup →
        IndSpec.BlockLaw S (cs.foldl (fun e c => e.add c.name (val c)) env) M
  | [], _, h, _, _ => h
  | c :: cs, env, h, hfresh, hnodup => by
    rw [List.map_cons, List.nodup_cons] at hnodup
    rw [List.foldl_cons]
    refine BlockLaw_foldl val (BlockLaw_add S h c.name (val c) (hfresh c List.mem_cons_self)) ?_
      hnodup.2
    intro c' hc'
    rw [Env.find?_add_of_ne _ _ (fun h' => hnodup.1 (by rw [← h']; exact List.mem_map_of_mem hc'))]
    exact hfresh c' (List.mem_cons_of_mem c hc')

end IndSpec

/-! ## Hiding (from con-leche's `InstallThm.lean`) -/

namespace IndSpec
open Fragment.IndSpec

/-- A block's law survives hiding values: its constants are not
definitions, and its scope reads only which names are stored. -/
theorem BlockLaw_hide (S : IndSpec) {E : Env} {M : Name → List Nat → V} (H : Name → Bool)
    (h : IndSpec.BlockLaw S E M) : IndSpec.BlockLaw S (E.hide H) M := by
  intro hpl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h hpl
  refine ⟨h1.mono fun n hn => by rwa [Env.isSome_find?_hide], h2,
    Env.find?_hide_of_not_defn h3 (fun v hv => by simp [indInfo] at hv),
    fun j c hc => Env.find?_hide_of_not_defn (h4 j c hc) (fun v hv => by simp [ctorInfo] at hv),
    h5, h6, h7⟩

/-- A block's law transfers along environments with the same lookups. -/
theorem BlockLaw_congr (S : IndSpec) {E₁ E₂ : Env} {M : Name → List Nat → V}
    (hE : ∀ n, E₁.find? n = E₂.find? n) (h : IndSpec.BlockLaw S E₁ M) : IndSpec.BlockLaw S E₂ M := by
  intro hpl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h hpl
  exact ⟨h1.mono fun n hn => by rwa [← hE], h2, by rwa [← hE], fun j c hc => by rw [← hE]; exact h4 j c hc,
    h5, h6, h7⟩

end IndSpec

/-- **A model survives hiding values**, at the same assignment. -/
def BlockModel.hide {E : Env} (m : BlockModel V E) (H : Name → Bool) : BlockModel V (E.hide H) where
  toEnvModel := m.toEnvModel.hide H
  blocks := fun K ci nP nI cs spec hf hk =>
    IndSpec.BlockLaw_hide spec H
      (m.blocks K ci nP nI cs spec (find?_hide_kind hf (by rw [hk]; exact nofun)) hk)

/-- **A model transfers along environments with the same lookups.** -/
def BlockModel.congr {E₁ E₂ : Env} (m : BlockModel V E₁) (hE : ∀ n, E₁.find? n = E₂.find? n) :
    BlockModel V E₂ where
  toEnvModel := m.toEnvModel.congr hE
  blocks := fun K ci nP nI cs spec hf hk =>
    IndSpec.BlockLaw_congr spec hE (m.blocks K ci nP nI cs spec (by rwa [hE]) hk)

/-! ## The installations keep the block laws -/

variable [LevelOracle]

/-- **Installing a definition preserves having a block model** (the shape of the stored syntax as in
`install_def`). -/
theorem install_def' {env : Env} {c : Name} {ci : ConstInfo}
    (hs : Env.Scoped env) (m : BlockModel V env)
    (hE : EnvShape env) (hci : CIShape ci)
    (hok : DefOk env c ci) :
    ∃ m' : BlockModel V (env.add c ci), (∀ n, (env.find? n).isSome → ∀ ls, m'.M n ls = m.M n ls) ∧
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

/-- **Installing a theorem preserves having a block model** (con-leche's `install_thm`): install its
proof as a definition, then hide the value.  Every stored constant
keeps its set, and the theorem's is its proof's (`defVal`). -/
theorem install_thm' {env : Env} {c : Name} {ci : ConstInfo} {v : Expr}
    (hs : Env.Scoped env) (m : BlockModel V env) (hE : EnvShape env)
    (hD : DeclShape (.thm c ci v)) (hok : ThmOk env c ci v) :
    ∃ m' : BlockModel V (env.add c ci), (∀ n, (env.find? n).isSome → ∀ ls, m'.M n ls = m.M n ls) ∧
      ∀ ls, m'.M c ls = defVal m.M { ci with kind := .defn v } v ls := by
  obtain ⟨m₁, hagree, hval⟩ := install_def' hs m hE (ciShape_defn_of_thm hD) hok.2.1
  exact ⟨(m₁.hide (· == c)).congr (find?_hide_add_defn hok.1), hagree, hval v rfl⟩

/-- **Installing a plain inductive block preserves having a block
model**, and the new block satisfies its law (the model of
`Install.lean`, whose assignment is `S.M₃`). -/
theorem install_ind' {env : Env} {S : IndSpec} (hpl : S.nest = none)
    (hs : Env.Scoped env) (m : BlockModel V env) (hok : S.Ok env)
    (hE : EnvShape env)
    (hD : DeclShape (.ind S)) :
    ∃ m' : BlockModel V (S.install env), (∀ n, (env.find? n).isSome → ∀ ls, m'.M n ls = m.M n ls) ∧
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
  -- the universe bound on the fields at every level list and fitting parameters, in the old model
  have hnc : S.NoCont := S.noCont_of_plain hpl hS
  have hbO : ∀ ls ps, FitsVals m.M (S.ψ ls) base S.params ps → IndSpec.DomsBounded S m.M ls ps := by
    intro ls ps hp
    have hB : S.Agree env m.M m.M ls (S.lparams.map (S.ψ ls)) :=
      ⟨hS, hK, fun _ _ _ => rfl, (valOf_map_valOf S.lparams ls).symm⟩
    have hps : ps.length = S.nP := FitsVals_length m.M (S.ψ ls) hp
    exact IndSpec.Agree.domsBounded_imp hB.symm ps
      (IndSpec.domsBounded_of hpl hs m.toEnvModel hok hE hD (S.ψ ls) base hps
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
  show IndSpec.BlockLaw spec (S.install env) (IndSpec.M₃ (S := S) m.M)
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
          fun j c hc ls => ?_, fun ls ps hp => ?_⟩
        · rw [S.install_find? hpl, ite_eq_right hok.name_ne_rec, S.envCtors_find? env hok.nodup_ctors,
            hok.ctorOf?_name, S.envInd_find?, ite_eq_left rfl]
        · rw [S.install_find? hpl, ite_eq_right (hok.ctor_ne_rec hc),
            S.envCtors_find? env hok.nodup_ctors, S.ctorOf?_of_getElem? hok.nodup_ctors hc]
        · rw [hfamM ls, IndSpec.Agree.famSet_eq (hA ls)]
        · rw [hctorM j c hc ls, IndSpec.Agree.ctorSet_eq (hA ls) j (List.mem_of_getElem? hc)]
        · -- the domains' bound: the checker's, at the block's own valuation
          exact IndSpec.Agree.domsBounded_imp (hA ls) ps
            (hbO ls ps ((IndSpec.Agree.fitsParams_iff (hA ls) ps).mpr hp))
      · -- an old block: its law, transported and grown
        have h₁ := IndSpec.BlockLaw_transport spec hagree (m.blocks K ci nP nI cs spec hfind hkind)
        have h₂ := IndSpec.BlockLaw_add spec h₁ S.name S.indInfo hok.freshI
        have h₃ := IndSpec.BlockLaw_foldl spec S.ctorInfo h₂ hfreshC hok.nodup_ctors
        rw [hinst]
        exact IndSpec.BlockLaw_add spec h₃ S.recName S.recInfo hfreshR

end ZfStages
