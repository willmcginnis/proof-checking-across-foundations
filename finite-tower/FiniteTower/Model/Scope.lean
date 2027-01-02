/-
SPDX-License-Identifier: Apache-2.0
Changed copy of statements of con-leche's whitepaper/Fragment/{ScopeOfInfer,InstallScope}.lean (github.com/leanprover/con-leche at 4d39834,
Apache License 2.0). Part of finite-tower 0.4.0.
-/
import FiniteTower.Checks
import Fragment.InstallScope

/-!
# What is accepted is in scope

A term with a type is closed below its context and mentions stored constants only, and an accepted declaration keeps the environment closed
(con-leche's `Env.Scoped`). No set theory.
-/

namespace FiniteTower
open Fragment

variable [LevelOracle] {N : Nat} {adm : Name → List Nat → Prop} {env : Env}

/-- **A typed term is closed below its context.** -/
theorem Infer.closedAt {Γ : List Expr} {e T : Expr} (h : Infer N adm env Γ e T) : e.closedAt Γ.length = true := by
  match h with
  | .bvar hi =>
    simp only [Expr.closedAt, decide_eq_true_eq]
    exact (List.getElem?_eq_some_iff.mp hi).1
  | .sort _ _ => rfl
  | .const _ _ _ => rfl
  | .pi hA _ hB _ _ =>
    simp only [Expr.closedAt, Bool.and_eq_true]
    exact ⟨Infer.closedAt hA, Infer.closedAt hB⟩
  | .lam hA _ _ hb =>
    simp only [Expr.closedAt, Bool.and_eq_true]
    exact ⟨Infer.closedAt hA, Infer.closedAt hb⟩
  | .app hf _ ha _ =>
    simp only [Expr.closedAt, Bool.and_eq_true]
    exact ⟨Infer.closedAt hf, Infer.closedAt ha⟩
  | .letE hT _ hv _ hb =>
    simp only [Expr.closedAt, Bool.and_eq_true]
    exact ⟨⟨Infer.closedAt hT, Infer.closedAt hv⟩,
      Expr.closedAt_of_inst (Nat.zero_le _) (Infer.closedAt hb)⟩

/-- **Every constant that a typed term mentions is stored.** -/
theorem Infer.consts {Γ : List Expr} {e T : Expr} (h : Infer N adm env Γ e T) : ∀ c ∈ e.consts, (env.find? c).isSome := by
  match h with
  | .bvar _ => simp [Expr.consts]
  | .sort _ _ => simp [Expr.consts]
  | .const hfind _ _ =>
    intro c hc
    simp only [Expr.consts, List.mem_singleton] at hc
    subst hc
    rw [hfind]
    rfl
  | .pi hA _ hB _ _ =>
    intro c hc
    simp only [Expr.consts, List.mem_append] at hc
    exact hc.elim (Infer.consts hA c) (Infer.consts hB c)
  | .lam hA _ _ hb =>
    intro c hc
    simp only [Expr.consts, List.mem_append] at hc
    exact hc.elim (Infer.consts hA c) (Infer.consts hb c)
  | .app hf _ ha _ =>
    intro c hc
    simp only [Expr.consts, List.mem_append] at hc
    exact hc.elim (Infer.consts hf c) (Infer.consts ha c)
  | .letE hT _ hv _ hb =>
    intro c hc
    simp only [Expr.consts, List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · exact Infer.consts hT c hc
    · exact Infer.consts hv c hc
    · exact Infer.consts hb c (Expr.consts_of_inst hc)

/-- A typing derivation at any choice of levels gives closedness and stored
constants for the original expression. -/
theorem scope_of_instL {e T : Expr} {ps : List Name} {ls : List Level}
    (h : Infer N adm env [] (e.instL ps ls) T) :
    e.closedAt 0 = true ∧ ∀ c ∈ e.consts, (env.find? c).isSome := by
  have hclosed := h.closedAt
  have hconsts := h.consts
  rw [Expr.closedAt_instL] at hclosed
  rw [Expr.consts_instL] at hconsts
  exact ⟨hclosed, hconsts⟩

/-- A rule shares its binders with its checked type. Its body uses only
variables and the inductive hypotheses generated from the scoped fields. -/
theorem scope_ruleRhs {S : IndSpec} (hpl : S.nest = none) (hS : S.Scoped env)
    (hfresh : ∀ m ∈ S.name :: S.recName :: S.ctors.map (·.name), env.find? m = none)
    {c : CtorSpec} {j : Nat} (hc : S.ctors[j]? = some c) {ls : List Level} {T : Expr}
    (hty : Infer N adm (S.envCtors env) [] ((S.ruleType c).instL S.recLparams ls) T) :
    Expr.Scoped (S.install env) S.recLparams 0 (S.ruleRhs c j) := by
  obtain ⟨h0, hconsts⟩ := scope_of_instL hty
  rw [IndSpec.ruleType] at h0 hconsts
  have hc' := List.mem_of_getElem? hc
  refine ⟨?_, ?_, S.lparamsIn_ruleRhs hS hc⟩
  · simp only [IndSpec.ruleRhs]
    refine Expr.closedAt_mkLams (Expr.closedAt_mkPis_iff.mp h0).1 ?_
    rw [Nat.zero_add, IndSpec.length_ruleCtx]
    refine Expr.closedAt_mkAppN ?_ fun a ha => ?_
    · rw [Expr.closedAt_bvar, decide_eq_true_eq]
      omega
    · rcases List.mem_append.mp ha with ha | ha
      · exact Expr.closedAt_varsAt (by omega) a ha
      · obtain ⟨kf, hkf, rfl⟩ := List.mem_map.mp ha
        obtain ⟨hf, hk⟩ := S.fieldScoped_of_mem_recFields hS hc' hkf
        exact S.closedAt_ihVal hf (Nat.le_of_lt hk)
  · intro d hd
    simp only [IndSpec.ruleRhs] at hd
    rcases Expr.consts_mkLams _ _ d hd with hd | ⟨A, hA, hd⟩
    · rw [Expr.consts_mkAppN, List.mem_append, List.mem_flatMap] at hd
      rcases hd with hd | ⟨a, ha, hd⟩
      · simp at hd
      · rcases List.mem_append.mp ha with ha | ha
        · rw [Expr.consts_varsAt _ _ a ha] at hd
          simp at hd
        · obtain ⟨kf, hkf, rfl⟩ := List.mem_map.mp ha
          exact S.consts_ihVal hpl hfresh (S.fieldScoped_of_mem_recFields hS hc' hkf).1 _ _ d hd
    · simp only [IndSpec.install, hpl]
      exact Env.isSome_find?_add (hconsts d (Expr.consts_mkPis_of _ _ hA hd)) _ _

/-- **An accepted inductive block keeps the environment closed.** -/
theorem scoped_install {S : IndSpec} (hs : Env.Scoped env) (hok : IndOk N adm env S) : Env.Scoped (S.install env) := by
  obtain ⟨hpl, _, hnodup, hfresh, hS, ⟨_, hind⟩, hctors, _, hadm, hcheck⟩ := hok
  simp only [IndSpec.install, hpl]
  rw [List.nodup_cons, List.nodup_cons] at hnodup
  obtain ⟨hname, hrecName, hcnodup⟩ := hnodup
  -- The former.
  have h₁ : Env.Scoped (S.envInd env) := by
    refine hs.add (c := S.name) (ci := S.indInfo) (hfresh S.name List.mem_cons_self)
      ⟨hind.closedAt, hind.consts, S.lparamsIn_indType hS⟩ ?_ ?_
    · intro v hv
      simp [ConstInfo.value?, IndSpec.indInfo, ConstKind.value?] at hv
    · intro _ _ _ _ _ hk
      simp [IndSpec.indInfo] at hk
  -- The constructors.
  have h₂ : Env.Scoped (S.envCtors env) := by
    refine Env.Scoped.foldl_ctors S h₁ hcnodup ?_ ?_
    · intro c hc
      rw [IndSpec.envInd_find?, ite_eq_right, hfresh c.name
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hc)))]
      intro h
      exact hname (by rw [← h]; exact List.mem_cons_of_mem _ (List.mem_map_of_mem hc))
    · intro c hc
      obtain ⟨_, _, hT, _⟩ := (hctors c hc).1
      exact ⟨hT.closedAt, hT.consts, S.lparamsIn_ctorType hS hc⟩
  -- Check the recursor and its rules at the always admitted zero levels.
  obtain ⟨⟨_, hrec⟩, hrules⟩ := hcheck _ (List.length_map _) hadm
  obtain ⟨hclosed, hconsts⟩ := scope_of_instL hrec
  refine h₂.add (c := S.recName) (ci := S.recInfo) ?_
    ⟨hclosed, hconsts, S.lparamsIn_recType hS⟩ ?_ ?_
  · rw [S.envCtors_find? env hcnodup,
      S.ctorOf?_none (fun c hc h => hrecName (by rw [← h]; exact List.mem_map_of_mem hc)),
      IndSpec.envInd_find?, ite_eq_right (fun h => hname (by rw [← h]; exact List.mem_cons_self))]
    exact hfresh S.recName (List.mem_cons_of_mem _ List.mem_cons_self)
  · intro v hv
    simp [ConstInfo.value?, IndSpec.recInfo, ConstKind.value?] at hv
  · intro nP nM nMin nI rules hk rl hrl
    simp only [IndSpec.recInfo, ConstKind.recursor.injEq] at hk
    obtain ⟨_, _, _, _, rfl⟩ := hk
    obtain ⟨j, c, hj, rfl⟩ := S.mem_rules hrl
    have hcj := List.mem_of_getElem? hj
    obtain ⟨_, hty⟩ := hrules c hcj
    constructor
    · simpa only [IndSpec.install, hpl, IndSpec.recInfo] using scope_ruleRhs hpl hS hfresh hj hty
    · rw [Env.find?_add, ite_eq_right (fun h => hrecName (by rw [← h]; exact List.mem_map_of_mem hcj)),
        S.envCtors_find? env hcnodup, S.ctorOf?_of_getElem? hcnodup hj]
      rfl

/-- **An accepted declaration keeps the environment closed.** -/
theorem scoped_apply {d : Decl} (hs : Env.Scoped env) (hok : DeclOk N adm env d) : Env.Scoped (d.apply env) := by
  cases d with
  | defn c ci =>
    obtain ⟨hfresh, hps, ⟨_, _, hty, _⟩, ⟨v, _, hk, hv, _, hvps⟩, htps⟩ := hok
    refine hs.add (ci := ci) hfresh ⟨hty.closedAt, hty.consts, hps.symm ▸ htps⟩
      (fun v' hv' => ?_) (fun _ _ _ _ _ hk' => ?_)
    · simp only [ConstInfo.value?, hk, ConstKind.value?, Option.some.injEq] at hv'
      rw [← hv']
      exact ⟨hv.closedAt, hv.consts, hps.symm ▸ hvps⟩
    · rw [hk] at hk'
      cases hk'
  | thm c ci v =>
    obtain ⟨hk, ⟨hfresh, hps, ⟨_, _, hty, _⟩, _, htps⟩, _⟩ := hok
    refine hs.add (ci := ci) hfresh ⟨hty.closedAt, hty.consts, hps.symm ▸ htps⟩
      (fun v' hv' => ?_) (fun _ _ _ _ _ hk' => ?_)
    · simp [ConstInfo.value?, hk, ConstKind.value?] at hv'
    · rw [hk] at hk'
      cases hk'
  | ind S => exact scoped_install hs hok
  | hole _ _ _ => exact False.elim hok

/-- What an accepted declaration adds is new: a stored constant stays as it is. -/
theorem stored_apply {d : Decl} (hok : DeclOk N adm env d) {c : Name} {ci : ConstInfo} (h : env.find? c = some ci) :
    (d.apply env).find? c = some ci := by
  have hadd : ∀ {n : Name} (info : ConstInfo), env.find? n = none →
      (env.add n info).find? c = some ci := by
    intro n info hfresh
    rw [Env.find?_add_of_ne env info (Env.ne_of_isSome_find? (by rw [h]; rfl) hfresh)]
    exact h
  cases d with
  | defn n info => exact hadd info hok.1
  | thm n info _ => exact hadd info hok.2.1.1
  | ind S => exact S.find?_mono_install hok.1 env hok.2.2.2.1 h
  | hole _ _ _ => exact False.elim hok

end FiniteTower
