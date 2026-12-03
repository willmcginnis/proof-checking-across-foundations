/-
SPDX-License-Identifier: Apache-2.0
Copied from con-leche (github.com/leanprover/con-leche), whitepaper/Fragment/InstallThm.lean at commit
4d3983423b57b7aa127118e1677517e5b40b959e,
Apache License 2.0, a copy in bounded-fragment/LICENSE-con-leche;
part of bounded-fragment.
CHANGED: classic file in namespace BoundedFragment; imports the unchanged `Fragment.InstallThm` for its
class-free declarations (`ConstInfo.hide`, `ConstInfo.hideIf`, `Env.hide`, the `ConstInfo.hideIf_*`
lemmas, `Env.find?_hide`, `Env.find?_hide_eq_some`, `Env.isSome_find?_hide`,
`Env.find?_hide_of_not_defn`, `not_defn_of_recursor`, `not_defn_of_ctor`, `not_defn_of_induct`,
`find?_hide_kind`, `kind_ne_of_recursor`, `Env.Scoped.add_thm`; each marked where it stood). Over the
restricted `EnvModel V adm env` and `BlockModel V adm env`: `RecRuleLaw_hideIf`,
`RecRuleSlotLaw_hideIf`, `IndSpec.BlockLaw_hide`, `IndSpec.BlockLaw_congr`, `BlockModel.hide`,
`BlockModel.congr` carry `adm` (the laws read the constant's admission, not its kind, so hiding a value
keeps it); `install_thm` takes `hE : EnvBelow adm bound env` and the theorem's
`hD : DeclBelow adm bound (.thm c ci v)`, whose proof part is `Below` the bound at every admissible
use, so the definition with the proof as its value is `CIBelow` (new: `ciBelow_defn_of_thm`), and
calls `install_def'` (as `install_def`'s pattern). Text otherwise upstream's.
-/

import BoundedFragment.BlockModel
import Fragment.InstallThm


/-!
# Hiding a value, and installing a theorem

**Hiding** turns some of an environment's definitions into assumptions
of the same level parameters and type (`Env.hide`).  A model of an
environment is a model of it with values hidden, at the same
assignment (`BlockModel.hide`): an assumption's only law is the typing
law, which the definition satisfied, and nothing else changes.

**A theorem** is stored as its statement, an assumption
(`ThmOk`, `Decl.lean`).  Installing it is installing the definition
with its proof as the value (`install_def'`) and hiding that value
(`install_thm`).
-/

namespace BoundedFragment
open Fragment
open BoundedFragment.SetLib BoundedFragment.IndLib

universe u

/-! ## Hiding -/

-- (class-free, reused by import: Fragment.ConstInfo.hide)

-- (class-free, reused by import: Fragment.ConstInfo.hideIf)

-- (class-free, reused by import: Fragment.Env.hide)

-- (class-free, reused by import: Fragment.ConstInfo.hideIf_cases)

-- (class-free, reused by import: Fragment.ConstInfo.hideIf_lparams)

-- (class-free, reused by import: Fragment.ConstInfo.hideIf_type)

-- (class-free, reused by import: Fragment.ConstInfo.hideIf_eq_of_ne)

-- (class-free, reused by import: Fragment.ConstInfo.hideIf_of_not_defn)

-- (class-free, reused by import: Fragment.Env.find?_hide)

-- (class-free, reused by import: Fragment.Env.find?_hide_eq_some)

-- (class-free, reused by import: Fragment.Env.isSome_find?_hide)

-- (class-free, reused by import: Fragment.Env.find?_hide_of_not_defn)

variable {V : Type u} [IndLib V]

/-! ## The laws survive hiding -/

/-- The ι laws read the rule's constructor through its level
parameters and type alone. -/
theorem RecRuleLaw_hideIf {adm : Name → List Nat → Prop} {M : Name → List Nat → V} {c : Name}
    {ci : ConstInfo} {a b d : Nat} {rl : RecRule} {cij : ConstInfo} (x : Bool) :
    RecRuleLaw adm M c ci a b d rl (cij.hideIf x) ↔ RecRuleLaw adm M c ci a b d rl cij := by
  rcases ConstInfo.hideIf_cases x cij with h | h
  · rw [h]
  · rw [h]; exact Iff.rfl

theorem RecRuleSlotLaw_hideIf {adm : Name → List Nat → Prop} {M : Name → List Nat → V} {c : Name}
    {ci : ConstInfo} {a : Nat} {rl : RecRule} {cij : ConstInfo} (x : Bool) :
    RecRuleSlotLaw adm M c ci a rl (cij.hideIf x) ↔ RecRuleSlotLaw adm M c ci a rl cij := by
  rcases ConstInfo.hideIf_cases x cij with h | h
  · rw [h]
  · rw [h]; exact Iff.rfl

-- (class-free, reused by import: Fragment.not_defn_of_recursor)

-- (class-free, reused by import: Fragment.not_defn_of_ctor)

-- (class-free, reused by import: Fragment.not_defn_of_induct)

-- (class-free, reused by import: Fragment.find?_hide_kind)

-- (class-free, reused by import: Fragment.kind_ne_of_recursor)

namespace IndSpec
open Fragment.IndSpec

/-- A block's law survives hiding values: its constants are not
definitions, and its scope reads only which names are stored. -/
theorem BlockLaw_hide (S : IndSpec) {adm : Name → List Nat → Prop} {E : Env}
    {M : Name → List Nat → V} (H : Name → Bool)
    (h : IndSpec.BlockLaw S adm E M) : IndSpec.BlockLaw S adm (E.hide H) M := by
  intro hpl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h hpl
  refine ⟨h1.mono fun n hn => by rwa [Env.isSome_find?_hide], h2,
    Env.find?_hide_of_not_defn h3 (fun v hv => by simp [indInfo] at hv),
    fun j c hc => Env.find?_hide_of_not_defn (h4 j c hc) (fun v hv => by simp [ctorInfo] at hv),
    h5, h6, h7⟩

/-- A block's law transfers along environments with the same lookups. -/
theorem BlockLaw_congr (S : IndSpec) {adm : Name → List Nat → Prop} {E₁ E₂ : Env}
    {M : Name → List Nat → V}
    (hE : ∀ n, E₁.find? n = E₂.find? n) (h : IndSpec.BlockLaw S adm E₁ M) :
    IndSpec.BlockLaw S adm E₂ M := by
  intro hpl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h hpl
  exact ⟨h1.mono fun n hn => by rwa [← hE], h2, by rwa [← hE], fun j c hc => by rw [← hE]; exact h4 j c hc,
    h5, h6, h7⟩

end IndSpec

/-- **A model survives hiding values**, at the same assignment. -/
def BlockModel.hide {adm : Name → List Nat → Prop} {E : Env} (m : BlockModel V adm E)
    (H : Name → Bool) : BlockModel V adm (E.hide H) where
  M := m.M
  type_ok := fun c ci' hf φ ρ ls hls hadm => by
    obtain ⟨ci, hci, rfl⟩ := Env.find?_hide_eq_some hf
    simp only [ConstInfo.hideIf_lparams, ConstInfo.hideIf_type] at hls ⊢
    exact m.type_ok c ci hci φ ρ ls hls hadm
  unfold := fun c ci' v hf hv φ ρ ls hls hadm => by
    obtain ⟨ci, hci, rfl⟩ := Env.find?_hide_eq_some hf
    have hne : (ci.hideIf (H c)).kind ≠ .assumed := by
      intro hk; simp [ConstInfo.value?, hk, ConstKind.value?] at hv
    rw [ConstInfo.hideIf_eq_of_ne hne] at hv hls ⊢
    exact m.unfold c ci v hci hv φ ρ ls hls hadm
  rec_rules := fun c ci nP nM nMin nI rules hf hkind rl hrl hinst cij' hcij => by
    have hf' := find?_hide_kind hf (kind_ne_of_recursor hkind)
    obtain ⟨cij, hcij', rfl⟩ := Env.find?_hide_eq_some hcij
    exact (RecRuleLaw_hideIf _).mpr (m.rec_rules c ci nP nM nMin nI rules hf' hkind rl hrl hinst cij hcij')
  rec_rules_nested := fun c ci nP nM nMin nI rules hf hkind rl hrl lvs pinst hinst cij I nPc nf hcij
      hcijk => by
    have hf' := find?_hide_kind hf (kind_ne_of_recursor hkind)
    have hcij' := find?_hide_kind hcij (by rw [hcijk]; exact nofun)
    exact m.rec_rules_nested c ci nP nM nMin nI rules hf' hkind rl hrl lvs pinst hinst cij I nPc nf
      hcij' hcijk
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
  blocks := fun K ci nP nI cs spec hf hk => by
    have hf' := find?_hide_kind hf (by rw [hk]; exact nofun)
    exact IndSpec.BlockLaw_hide spec H (m.blocks K ci nP nI cs spec hf' hk)

/-- **A model transfers along environments with the same lookups.** -/
def BlockModel.congr {adm : Name → List Nat → Prop} {E₁ E₂ : Env} (m : BlockModel V adm E₁)
    (hE : ∀ n, E₁.find? n = E₂.find? n) : BlockModel V adm E₂ where
  M := m.M
  type_ok := fun c ci hf => m.type_ok c ci (by rwa [hE])
  unfold := fun c ci v hf => m.unfold c ci v (by rwa [hE])
  rec_rules := fun c ci nP nM nMin nI rules hf hk rl hrl hinst cij hcij =>
    m.rec_rules c ci nP nM nMin nI rules (by rwa [hE]) hk rl hrl hinst cij (by rwa [hE])
  rec_rules_nested := fun c ci nP nM nMin nI rules hf hk rl hrl lvs pinst hinst cij I nPc nf hcij hcijk =>
    m.rec_rules_nested c ci nP nM nMin nI rules (by rwa [hE]) hk rl hrl lvs pinst hinst cij I nPc nf
      (by rwa [hE]) hcijk
  ind_fib := fun I ci nP nI cs S hf hk => m.ind_fib I ci nP nI cs S (by rwa [hE]) hk
  rec_rules_slot := fun c ci nP nM nMin nI rules hf hk rl hrl cij hcij =>
    m.rec_rules_slot c ci nP nM nMin nI rules (by rwa [hE]) hk rl hrl cij (by rwa [hE])
  rec_rules_k := fun c ci nP nM nMin nI rules hf hk rl hrl hkr =>
    m.rec_rules_k c ci nP nM nMin nI rules (by rwa [hE]) hk rl hrl hkr
  blocks := fun K ci nP nI cs spec hf hk =>
    IndSpec.BlockLaw_congr spec hE (m.blocks K ci nP nI cs spec (by rwa [hE]) hk)

/-! ## Installing a theorem -/

-- (class-free, reused by import: Fragment.Env.Scoped.add_thm)

/-- **A theorem's definition is below the bound** (new in bounded-fragment): the definition with the
proof as its value, as `install_thm` installs it, is `CIBelow` where the theorem is `DeclBelow` (its
type is the theorem's; its value is the proof, `Below` at every admissible use; it is no recursor). -/
theorem ciBelow_defn_of_thm {adm : Name → List Nat → Prop} {N : Nat} {c : Name} {ci : ConstInfo}
    {v : Expr} (hD : DeclBelow adm N (.thm c ci v)) : CIBelow adm N c { ci with kind := .defn v } := by
  have hD' : CIBelow adm N c ci ∧ ∀ (φ : Name → Nat) (ls : List Level),
      ls.length = ci.lparams.length → adm c (ls.map (Level.eval φ)) →
        Below adm N φ (v.instL ci.lparams ls) := hD
  intro φ ls hls hadm
  refine ⟨(hD'.1 φ ls hls hadm).1, fun v' hv' => ?_, fun nP nM nm nI rules hk => ?_⟩
  · simp only [ConstInfo.value?, ConstKind.value?, Option.some.injEq] at hv'
    subst hv'
    exact hD'.2 φ ls hls hadm
  · cases hk

variable [LevelOracle]

/-- **Installing a theorem preserves having a model**: install its
proof as a definition, then hide the value.  Every stored constant
keeps its set, and the theorem's is its proof's (`defVal`).  Over bounded valuations: the old
environment's stored syntax and the theorem's (its statement and its proof) are `Below` the bound at
every admissible use. -/
theorem install_thm {adm : Name → List Nat → Prop} {env : Env} {c : Name} {ci : ConstInfo} {v : Expr}
    (hs : Env.Scoped env) (m : BlockModel V adm env)
    (hE : EnvBelow adm (SetLib.bound (V := V)) env)
    (hD : DeclBelow adm (SetLib.bound (V := V)) (.thm c ci v)) (hok : ThmOk env c ci v) :
    ∃ m' : BlockModel V adm (env.add c ci), (∀ n, (env.find? n).isSome → ∀ ls, m'.M n ls = m.M n ls) ∧
      ∀ ls, m'.M c ls = defVal m.M { ci with kind := .defn v } v ls := by
  obtain ⟨m₁, hagree, hval⟩ := install_def' hs m hE (ciBelow_defn_of_thm hD) hok.2.1
  refine ⟨(m₁.hide (· == c)).congr fun n => ?_, hagree, hval v rfl⟩
  rw [Env.find?_hide, Env.find?_add, Env.find?_add]
  by_cases hn : n = c
  · subst hn
    have hci : ci = { ci with kind := .assumed } := by
      obtain ⟨l, t, k⟩ := ci
      have hk : k = .assumed := hok.1
      subst hk; rfl
    simp only [ite_true, Option.map_some, beq_self_eq_true]
    rw [hci]; rfl
  · have hb : (n == c) = false := beq_eq_false_iff_ne.mpr hn
    simp only [hn, ite_false, hb]
    cases env.find? n <;> rfl

end BoundedFragment
