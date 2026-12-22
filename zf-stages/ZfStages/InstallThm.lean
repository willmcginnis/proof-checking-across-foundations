/-
SPDX-License-Identifier: Apache-2.0
Copied from con-leche (github.com/leanprover/con-leche), whitepaper/Fragment/InstallThm.lean at commit
4d3983423b57b7aa127118e1677517e5b40b959e,
Apache License 2.0, a copy in zf-stages/LICENSE-con-leche;
by way of bounded-fragment 0.1.0 (bounded-fragment/BoundedFragment/InstallThm.lean); part of zf-stages 0.1.0.
CHANGED: classic file in namespace ZfStages, over the stage interface; class-free names are imported from the unchanged
`Fragment.InstallThm`. Stated over `EnvModel` (con-leche states it over `BlockModel`, whose block laws hiding does not
touch), so this file comes before `BlockModel.lean`: `EnvModel.hide`, `EnvModel.congr`, `install_thm` stand where
con-leche has `BlockModel.hide`, `BlockModel.congr`, `install_thm`; the lemmas about `BlockLaw` belong to
`BlockModel.lean`. `install_thm` asks the shape of the stored syntax (`EnvShape`, `DeclShape`).
-/

import ZfStages.InstallDef
import Fragment.InstallThm

/-!
# Hiding a value, and installing a theorem

**Hiding** turns some of an environment's definitions into assumptions
of the same level parameters and type (`Env.hide`).  A model of an
environment is a model of it with values hidden, at the same
assignment (`EnvModel.hide`): an assumption's only law is the typing
law, which the definition satisfied, and nothing else changes.

**A theorem** is stored as its statement, an assumption
(`ThmOk`, `Decl.lean`).  Installing it is installing the definition
with its proof as the value (`install_def`) and hiding that value
(`install_thm`).
-/

namespace ZfStages
open Fragment
open ZfStages.SetLib ZfStages.IndLib

universe u

/-! ## Hiding

Class-free, so not copied (imported from the unchanged `Fragment.InstallThm`): `ConstInfo.hide`,
`ConstInfo.hideIf` and its lemmas, `Env.hide`, `Env.find?_hide`, `Env.find?_hide_eq_some`,
`Env.isSome_find?_hide`, `Env.find?_hide_of_not_defn`, `find?_hide_kind`, `kind_ne_of_recursor`,
`Env.Scoped.add_thm`. -/

variable {V : Type u} [IndLib V]

/-! ## The laws survive hiding -/

/-- The ι laws read the rule's constructor through its level
parameters and type alone. -/
theorem RecRuleLaw_hideIf {M : Name → List Nat → V} {c : Name}
    {ci : ConstInfo} {a b d : Nat} {rl : RecRule} {cij : ConstInfo} (x : Bool) :
    RecRuleLaw M c ci a b d rl (cij.hideIf x) ↔ RecRuleLaw M c ci a b d rl cij := by
  rcases ConstInfo.hideIf_cases x cij with h | h
  · rw [h]
  · rw [h]; exact Iff.rfl

theorem RecRuleSlotLaw_hideIf {M : Name → List Nat → V} {c : Name}
    {ci : ConstInfo} {a : Nat} {rl : RecRule} {cij : ConstInfo} (x : Bool) :
    RecRuleSlotLaw M c ci a rl (cij.hideIf x) ↔ RecRuleSlotLaw M c ci a rl cij := by
  rcases ConstInfo.hideIf_cases x cij with h | h
  · rw [h]
  · rw [h]; exact Iff.rfl

/-- **A model survives hiding values**, at the same assignment. -/
def EnvModel.hide {E : Env} (m : EnvModel V E)
    (H : Name → Bool) : EnvModel V (E.hide H) where
  M := m.M
  type_ok := fun c ci' hf φ ρ ls hls => by
    obtain ⟨ci, hci, rfl⟩ := Env.find?_hide_eq_some hf
    simp only [ConstInfo.hideIf_lparams, ConstInfo.hideIf_type] at hls ⊢
    exact m.type_ok c ci hci φ ρ ls hls
  unfold := fun c ci' v hf hv φ ρ ls hls => by
    obtain ⟨ci, hci, rfl⟩ := Env.find?_hide_eq_some hf
    have hne : (ci.hideIf (H c)).kind ≠ .assumed := by
      intro hk; simp [ConstInfo.value?, hk, ConstKind.value?] at hv
    rw [ConstInfo.hideIf_eq_of_ne hne] at hv hls ⊢
    exact m.unfold c ci v hci hv φ ρ ls hls
  rec_rules := fun c ci nP nM nMin nI rules hf hkind rl hrl hinst cij' hcij => by
    have hf' := find?_hide_kind hf (kind_ne_of_recursor hkind)
    obtain ⟨cij, hcij', rfl⟩ := Env.find?_hide_eq_some hcij
    exact (RecRuleLaw_hideIf _).mpr (m.rec_rules c ci nP nM nMin nI rules hf' hkind rl hrl hinst cij hcij')
  ind_fib := fun I ci nP nI cs S hf hk => by
    have hf' := find?_hide_kind hf (by rw [hk]; exact nofun)
    exact m.ind_fib I ci nP nI cs S hf' hk
  rec_rules_slot := fun c ci nP nM nMin nI rules hf hkind rl hrl cij' hcij => by
    have hf' := find?_hide_kind hf (kind_ne_of_recursor hkind)
    obtain ⟨cij, hcij', rfl⟩ := Env.find?_hide_eq_some hcij
    exact (RecRuleSlotLaw_hideIf _).mpr
      (m.rec_rules_slot c ci nP nM nMin nI rules hf' hkind rl hrl cij hcij')
  rec_rules_k := fun c ci nP nM nMin nI rules hf hkind rl hrl hk => by
    have hf' := find?_hide_kind hf (kind_ne_of_recursor hkind)
    exact m.rec_rules_k c ci nP nM nMin nI rules hf' hkind rl hrl hk

/-- **A model transfers along environments with the same lookups.** -/
def EnvModel.congr {E₁ E₂ : Env} (m : EnvModel V E₁)
    (hE : ∀ n, E₁.find? n = E₂.find? n) : EnvModel V E₂ where
  M := m.M
  type_ok := fun c ci hf => m.type_ok c ci (by rwa [hE])
  unfold := fun c ci v hf => m.unfold c ci v (by rwa [hE])
  rec_rules := fun c ci nP nM nMin nI rules hf hk rl hrl hinst cij hcij =>
    m.rec_rules c ci nP nM nMin nI rules (by rwa [hE]) hk rl hrl hinst cij (by rwa [hE])
  ind_fib := fun I ci nP nI cs S hf hk => m.ind_fib I ci nP nI cs S (by rwa [hE]) hk
  rec_rules_slot := fun c ci nP nM nMin nI rules hf hk rl hrl cij hcij =>
    m.rec_rules_slot c ci nP nM nMin nI rules (by rwa [hE]) hk rl hrl cij (by rwa [hE])
  rec_rules_k := fun c ci nP nM nMin nI rules hf hk rl hrl hkr =>
    m.rec_rules_k c ci nP nM nMin nI rules (by rwa [hE]) hk rl hrl hkr

/-! ## Installing a theorem -/

/-- **A theorem's definition has the shape** (new): the definition with the
proof as its value, as `install_thm` installs it. -/
theorem ciShape_defn_of_thm {c : Name} {ci : ConstInfo} {v : Expr} (hD : DeclShape (.thm c ci v)) :
    CIShape { ci with kind := .defn v } := ⟨hD.1.1, hD.2⟩

/-- Hiding the proof of a theorem just installed as a definition leaves the environment with its statement (con-leche
proves this inside `install_thm`; a lemma here because two installations use it). -/
theorem find?_hide_add_defn {env : Env} {c : Name} {ci : ConstInfo} {v : Expr} (hk : ci.kind = .assumed) (n : Name) :
    ((env.add c { ci with kind := .defn v }).hide (· == c)).find? n = (env.add c ci).find? n := by
  rw [Env.find?_hide, Env.find?_add, Env.find?_add]
  by_cases hn : n = c
  · subst hn
    have hci : ci = { ci with kind := .assumed } := by
      obtain ⟨l, t, k⟩ := ci
      have hk : k = .assumed := hk
      subst hk; rfl
    simp only [ite_true, Option.map_some, beq_self_eq_true]
    rw [hci]; rfl
  · have hb : (n == c) = false := beq_eq_false_iff_ne.mpr hn
    simp only [hn, ite_false, hb]
    cases env.find? n <;> rfl

variable [LevelOracle]

/-- **Installing a theorem preserves having a model**: install its
proof as a definition, then hide the value.  Every stored constant
keeps its set, and the theorem's is its proof's (`defVal`). -/
theorem install_thm {env : Env} {c : Name} {ci : ConstInfo} {v : Expr}
    (hs : Env.Scoped env) (m : EnvModel V env)
    (hE : EnvShape env)
    (hD : DeclShape (.thm c ci v)) (hok : ThmOk env c ci v) :
    ∃ m' : EnvModel V (env.add c ci), (∀ n, (env.find? n).isSome → ∀ ls, m'.M n ls = m.M n ls) ∧
      ∀ ls, m'.M c ls = defVal m.M { ci with kind := .defn v } v ls := by
  obtain ⟨m₁, hagree, hval⟩ := install_def hs m hE (ciShape_defn_of_thm hD) hok.2.1
  exact ⟨(m₁.hide (· == c)).congr (find?_hide_add_defn hok.1), hagree, hval v rfl⟩

end ZfStages
