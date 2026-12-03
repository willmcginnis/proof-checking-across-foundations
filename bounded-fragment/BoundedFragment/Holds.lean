/-
SPDX-License-Identifier: Apache-2.0
Copied from con-leche (github.com/leanprover/con-leche), whitepaper/Fragment/Holds.lean at commit
4d3983423b57b7aa127118e1677517e5b40b959e,
Apache License 2.0, a copy in bounded-fragment/LICENSE-con-leche;
part of bounded-fragment.
CHANGED: classic file in namespace BoundedFragment; imports the unchanged `Fragment.Holds` for its
class-free declarations (`consts_piBodyV`, `consts_args`, `ind_stores_recursor`; each marked where it
stood), and the bounded `BlockModel` and `IotaRead` in place of upstream's nested modules
(`Fragment.NestInstall`, `Fragment.NestIotaRead`: nested blocks are out of scope). Over
the restricted `ModelOf adm` and `BlockModel V adm env`: `Holds` takes `adm` (every
stored constant's clause at its admitted valuations); `Holds.empty`, `ModelOf.congr`,
`ModelOf.congr_env`, `Holds.congr`, `Holds.apply` carry it; `EnvModel.modelOf_mem` takes the admission
`adm n vals` of the level list it reads (the environment's typing and unfolding laws are asked at
admitted valuations only); `EnvModel.modelOf` gives `ModelOf adm`. `install_ind_holds` is for a PLAIN
block only: it takes `hpl : S.nest = none` (its nested branch, upstream's `install_nest` with
`IndSpec.rule_holdsN` and `IndSpec.rule_holds1`, is cut: nested blocks, out of scope),
the old environment's `hE : EnvBelow adm bound env` and the block's
`hD : DeclBelow adm bound (.ind S)`, and calls `install_ind'` and the bounded `IndSpec.rule_holds`
(which takes the recursor's admission at the level list it reads). Text otherwise upstream's.
-/

import BoundedFragment.BlockModel
import BoundedFragment.IotaRead
import Fragment.Holds


/-!
# The input's clauses in the models the installation builds

The proof's invariant `EnvModel` carries the laws the soundness proof
reads; the statement's `ModelOf` (`IsModel.lean`) is read off the
input.  This file links them.

* `Holds adm E M`: every constant `E` stores holds in `M` (`ModelOf adm`).
* `ModelOf.congr`: `ModelOf` is local — two assignments agreeing on
  the constant and on every constant its type, its value and its rules'
  right-hand sides read give it alike.  So an installation, which keeps
  every stored constant's set, keeps `Holds` of what was stored before.
* `EnvModel.modelOf`: a stored constant other than a recursor holds in
  every model of the environment, by the typing law (membership) and
  the unfolding law (a definition).
* `install_ind_holds`: installing an accepted plain block gives a model in
  which the block's constants hold — the recursor's rules by
  `IndSpec.rule_holds` (`IotaRead.lean`).
-/

namespace BoundedFragment
open Fragment
open BoundedFragment.SetLib BoundedFragment.IndLib

universe u

variable {V : Type u} [IndLib V]

/-- **Every constant `E` stores holds in `M`**, at its admitted valuations. -/
def Holds (adm : Name → List Nat → Prop) (E : Env) (M : Name → List Nat → V) : Prop :=
  ∀ n ci, E.find? n = some ci → ModelOf adm M n ci

theorem Holds.empty (adm : Name → List Nat → Prop) (M : Name → List Nat → V) :
    Holds adm Env.empty M := fun _ _ h => by simp at h

/-! ## Locality -/

section Locality

variable {M M' : Name → List Nat → V} {φ : Name → Nat}

-- (class-free, reused by import: Fragment.consts_piBodyV)

theorem consts_conclV : ∀ (ρ : Nat → V) (T : Expr), ∀ c ∈ (conclV ρ T).1.consts, c ∈ T.consts
  | ρ, .pi A B => fun c hc => by
    simp only [Expr.consts, List.mem_append]
    exact .inr (consts_conclV _ B c hc)
  | _, .bvar _ => fun _ h => h
  | _, .sort _ => fun _ h => h
  | _, .const _ _ => fun _ h => h
  | _, .app _ _ => fun _ h => h
  | _, .lam _ _ => fun _ h => h
  | _, .letE _ _ _ => fun _ h => h

-- (class-free, reused by import: Fragment.consts_args)

theorem TeleFitV_consts {T : Expr} (h : ∀ c ∈ T.consts, ∀ ls, M c ls = M' c ls) :
    ∀ {ρ : Nat → V} {vs : List V}, TeleFitV M φ ρ T vs ↔ TeleFitV M' φ ρ T vs := by
  induction T with
  | pi A B _ ihB =>
    intro ρ vs
    cases vs with
    | nil => exact ⟨fun _ => TeleFitV_nil _ _ _ _, fun _ => TeleFitV_nil _ _ _ _⟩
    | cons v vs =>
      simp only [Expr.consts, List.mem_append] at h
      rw [TeleFitV_pi_cons, TeleFitV_pi_cons, interp_consts fun c hc => h c (.inl hc),
        ihB fun c hc => h c (.inr hc)]
  | _ =>
    intro ρ vs
    cases vs with
    | nil => exact ⟨fun _ => TeleFitV_nil _ _ _ _, fun _ => TeleFitV_nil _ _ _ _⟩
    | cons v vs => exact Iff.rfl

variable {adm : Name → List Nat → Prop}

/-- **`ModelOf` is local**: it reads the assignment at the constant and
at the constants of its type, its value and its rules' right-hand
sides. -/
theorem ModelOf.congr {n : Name} {ci : ConstInfo} (hn : ∀ ls, M n ls = M' n ls)
    (hT : ∀ c ∈ ci.type.consts, ∀ ls, M c ls = M' c ls)
    (hV : ∀ v, ci.value? = some v → ∀ c ∈ v.consts, ∀ ls, M c ls = M' c ls)
    (hR : ∀ nP nM nMin nI rules, ci.kind = .recursor nP nM nMin nI rules → ∀ rl ∈ rules,
      ∀ c ∈ rl.rhs.consts, ∀ ls, M c ls = M' c ls)
    (h : ModelOf adm M n ci) : ModelOf adm M' n ci := by
  obtain ⟨ps, T, k⟩ := ci
  intro vals hvals hadm
  obtain ⟨hmem, hk⟩ := h vals hvals hadm
  refine ⟨by rw [← hn, ← interp_consts hT]; exact hmem, ?_⟩
  cases k with
  | defn v =>
    exact (hn vals).symm.trans (hk.trans (interp_consts (hV v rfl)))
  | recursor nP nM nMin nI rules =>
    intro i rl hrl mot q hmot hq xs ys D B C ρq ρc hxs hfit hD hys hfitD hC
    have hrl' : rl ∈ rules := List.mem_of_getElem? hrl
    have hDc : ∀ c ∈ D.consts, ∀ ls, M c ls = M' c ls := fun c hc =>
      hT c (consts_piBodyV hD c (by simp [Expr.consts, hc]))
    have hCc : ∀ a ∈ C.args, ∀ c ∈ a.consts, ∀ ls, M c ls = M' c ls := by
      intro a ha c hc
      cases hp : piBodyV ρq D ys with
      | none => rw [hp] at hC; cases hC
      | some p =>
        rw [hp, Option.map_some, Option.some.injEq] at hC
        have h1 := consts_conclV p.2 p.1 c (by rw [hC]; exact consts_args C a ha c hc)
        exact hDc c (consts_piBodyV (B := p.1) (ρ' := p.2) hp c h1)
    have := hk i rl hrl mot q hmot hq xs ys D B C ρq ρc hxs
      ((TeleFitV_consts hT).mpr hfit) hD hys ((TeleFitV_consts hDc).mpr hfitD) hC
    rw [← hn, ← interp_consts (hR nP nM nMin nI rules rfl rl hrl')]
    rw [List.map_congr_left fun a ha => interp_consts (hCc a ha)] at this
    exact this
  | _ => trivial

/-- **`ModelOf` of a stored constant is local to its environment**:
two assignments agreeing on a closed environment give its constants
alike. -/
theorem ModelOf.congr_env {E : Env} (hs : Env.Scoped E) {n : Name} {ci : ConstInfo}
    (hf : E.find? n = some ci) (hag : AgreeOn E M M') (h : ModelOf adm M n ci) :
    ModelOf adm M' n ci := by
  obtain ⟨hT, hV, hR⟩ := hs n ci hf
  exact ModelOf.congr (hag n (by rw [hf]; rfl)) (fun c hc => hag c (hT.2.1 c hc))
    (fun v hv c hc => hag c ((hV v hv).2.1 c hc))
    (fun nP nM nMin nI rules hk rl hrl c hc => hag c ((hR nP nM nMin nI rules hk rl hrl).1.2.1 c hc)) h

theorem Holds.congr {E : Env} (hs : Env.Scoped E) (hag : AgreeOn E M M') (h : Holds adm E M) :
    Holds adm E M' := fun n ci hf => ModelOf.congr_env hs hf hag (h n ci hf)

end Locality

/-! ## Constants other than recursors -/

/-- A natural number list as levels, read back: the valuation of the
values. -/
theorem interp_type_ofNat {M : Name → List Nat → V} (ps : List Name) (vals : List Nat)
    (hl : vals.length = ps.length) (ρ : Nat → V) (e : Expr) :
    interp M (valOf ps vals) ρ (e.instL ps (vals.map Level.ofNat)) = interp M (valOf ps vals) ρ e := by
  rw [interp_instL, Level.substVal_ofNat ps vals hl]

/-- **A stored constant holds by the typing law**: its set is a member
of its type, and a definition's set is its value's (the unfolding
law); a recursor's rules are not read here.  At an admitted level list. -/
theorem EnvModel.modelOf_mem {adm : Name → List Nat → Prop} {E : Env} (m : EnvModel V adm E)
    {n : Name} {ci : ConstInfo}
    (hf : E.find? n = some ci) (vals : List Nat) (hvals : vals.length = ci.lparams.length)
    (hadm : adm n vals) :
    m.M n vals ∈ˢ interp m.M (valOf ci.lparams vals) base ci.type ∧
    ∀ v, ci.kind = .defn v → m.M n vals = interp m.M (valOf ci.lparams vals) base v := by
  have hl : (vals.map Level.ofNat).length = ci.lparams.length := by simpa using hvals
  have hadm' : adm n ((vals.map Level.ofNat).map (Level.eval (valOf ci.lparams vals))) := by
    rw [Level.map_eval_ofNat]; exact hadm
  have h := (m.type_ok n ci hf (valOf ci.lparams vals) base (vals.map Level.ofNat) hl hadm').2.2
  rw [Level.map_eval_ofNat, interp_type_ofNat _ _ hvals] at h
  refine ⟨h, fun v hk => ?_⟩
  have hu := (m.unfold n ci v hf (by simp [ConstInfo.value?, hk, ConstKind.value?])
    (valOf ci.lparams vals) base (vals.map Level.ofNat) hl hadm').2
  rw [Level.map_eval_ofNat, interp_type_ofNat _ _ hvals] at hu
  exact hu.symm

/-- **A stored constant other than a recursor holds** in every model of
the environment. -/
theorem EnvModel.modelOf {adm : Name → List Nat → Prop} {E : Env} (m : EnvModel V adm E)
    {n : Name} {ci : ConstInfo}
    (hf : E.find? n = some ci)
    (hk : ∀ nP nM nMin nI rules, ci.kind ≠ .recursor nP nM nMin nI rules) :
    ModelOf adm m.M n ci := by
  intro vals hvals hadm
  obtain ⟨hmem, hdef⟩ := m.modelOf_mem hf vals hvals hadm
  refine ⟨hmem, ?_⟩
  obtain ⟨ps, T, k⟩ := ci
  cases k with
  | defn v => exact hdef v rfl
  | recursor nP nM nMin nI rules => exact absurd rfl (hk nP nM nMin nI rules)
  | _ => trivial

/-! ## Installing a declaration keeps `Holds` -/

variable [LevelOracle]

omit [LevelOracle] in
/-- **What a checked declaration stores, and what was there.** -/
theorem Holds.apply {adm : Name → List Nat → Prop} {E : Env} {d : Decl} (hs : Env.Scoped E)
    {M : Name → List Nat → V} (hE : Holds adm E M) {M' : Name → List Nat → V} (hag : AgreeOn E M M')
    (hnew : ∀ n ci, d.stores.lookup n = some ci → ModelOf adm M' n ci) : Holds adm (d.apply E) M' := by
  intro n ci hf
  rw [Decl.apply_eq] at hf
  cases hl : d.stores.lookup n with
  | some e =>
    have := lookup_append_of_some (cs := E.consts) hl
    rw [show (d.stores ++ E.consts).lookup n = some ci from hf] at this
    cases this
    exact hnew n _ hl
  | none =>
    have hE' : E.find? n = some ci := by simpa only [Env.find?, lookup_append_of_none hl] using hf
    exact ModelOf.congr_env hs hE' hag (hE n ci hE')

-- (class-free, reused by import: Fragment.ind_stores_recursor)

/-- **Installing an accepted plain block**: a model of the installed
environment, keeping every stored constant's set, in which the block's
constants hold (bounded copy: plain blocks only, `hpl`; over bounded valuations, `hE`, `hD`). -/
theorem install_ind_holds {adm : Name → List Nat → Prop} {env : Env} {S : IndSpec}
    (hpl : S.nest = none) (hs : Env.Scoped env) (m : BlockModel V adm env) (hok : IndOk env S)
    (hE : EnvBelow adm (SetLib.bound (V := V)) env)
    (hD : DeclBelow adm (SetLib.bound (V := V)) (.ind S)) :
    ∃ m' : BlockModel V adm (S.install env), (∀ n, (env.find? n).isSome → ∀ ls, m'.M n ls = m.M n ls) ∧
      ∀ n ci, (Decl.ind S).stores.lookup n = some ci → ModelOf adm m'.M n ci := by
  have hfind : ∀ (m' : BlockModel V adm (S.install env)) n ci, (Decl.ind S).stores.lookup n = some ci →
      (S.install env).find? n = some ci := by
    intro m' n ci hl
    rw [show S.install env = (Decl.ind S).apply env from rfl, Decl.apply_eq]
    exact lookup_append_of_some hl
  -- a recursor's clause: membership, and its rules by the given reading
  have hrec : ∀ (m' : BlockModel V adm (S.install env)) n ci, (S.install env).find? n = some ci →
      (∀ nP nM nMin nI rules, ci.kind = .recursor nP nM nMin nI rules → ∀ vals,
        vals.length = ci.lparams.length → adm n vals → ∀ i rl, rules[i]? = some rl →
          RuleHolds m'.M (valOf ci.lparams vals) (m'.M n vals) ci.type (nP + nM + nMin) i rl) →
      ModelOf adm m'.M n ci := by
    intro m' n ci hf hR vals hvals hadm
    refine ⟨(m'.modelOf_mem hf vals hvals hadm).1, ?_⟩
    obtain ⟨ps, T, k⟩ := ci
    cases k with
    | recursor nP nM nMin nI rules => exact hR nP nM nMin nI rules rfl vals hvals hadm
    | defn v => exact (m'.modelOf_mem hf vals hvals hadm).2 v rfl
    | _ => trivial
  have hok' : S.Ok env := by
    unfold IndOk at hok
    split at hok
    · exact hok
    · rename_i N hN
      rw [hpl] at hN
      cases hN
  obtain ⟨m', hag, hM⟩ := install_ind' hpl hs m hok' hE hD
  refine ⟨m', hag, fun n ci hl => hrec m' n ci (hfind m' n ci hl) ?_⟩
  intro nP nM nMin nI rules hk vals hvals hadm i rl hrl
  obtain ⟨rfl, rfl⟩ := (ind_stores_recursor (key_of_lookup hl) hk).1 hpl
  simp only [IndSpec.recInfo, ConstKind.recursor.injEq] at hk hvals ⊢
  obtain ⟨rfl, rfl, rfl, -, rfl⟩ := hk
  rw [hM]
  exact IndSpec.rule_holds hpl hs m.toEnvModel hok' hE hD vals hvals hadm hrl

end BoundedFragment
