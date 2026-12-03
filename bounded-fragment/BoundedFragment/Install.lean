/-
SPDX-License-Identifier: Apache-2.0
Copied from con-leche (github.com/leanprover/con-leche), whitepaper/Fragment/Install.lean at commit
4d3983423b57b7aa127118e1677517e5b40b959e,
Apache License 2.0, a copy in bounded-fragment/LICENSE-con-leche;
part of bounded-fragment.
CHANGED: classic file in namespace BoundedFragment (made by this project's unpublished copy script); the
`IndSpec` block opens `Fragment.IndSpec`. Over the restricted `EnvModel V adm env`:
`IndSpec.mInstall` is an `EnvModel V adm (S.install env)` (its `type_ok`, `unfold` take `adm` of the
constant at the use), and takes, with upstream's hypotheses, the old environment's level invariant
`hE : EnvBelow adm bound env` and the block's `hD : DeclBelow adm bound (.ind S)`; so does
`install_ind`, whose conclusion is upstream's (the installed environment's invariant is
`envBelow_install hE hD`, `InstallRead1.lean`). Text otherwise upstream's.
-/

import BoundedFragment.InstallDef
import BoundedFragment.InstallIota


/-!
# Installing a declaration preserves having a model

The two environment steps and their models:

* **A definition** (`install_def`, `InstallDef.lean`): the new
  constant's set is its value's denotation; every stored constant
  keeps its set.
* **An inductive block** (`install_ind`, here): the former's set is
  the graph over the parameters and indices of the fibre — the least
  fixed point of the block's operator inside the set theory
  (`IndSem.lean`); each constructor's
  set is the graph of its tagged tuple, the recursor's the graph of
  the model's recursor (the recursion theorem over the fixed point);
  every stored constant keeps its set (`agree_M₃`).  The three laws:
  the types (`InstallInd.lean`), no definition among the new
  constants, and the ι law of every generated rule
  (`InstallIota.lean`).

Con-leche's counterparts: `ConLeche/Model/Install.lean` (definitions)
and `ConLeche/Model/Inductives/DeclBlockStep.lean` (a block,
`declBlock`).
-/

namespace BoundedFragment
open Fragment
open BoundedFragment.SetLib BoundedFragment.IndLib

universe u

variable {V : Type u} [IndLib V] [LevelOracle]

namespace IndSpec
open Fragment.IndSpec

variable {env : Env} {S : IndSpec}
variable {adm : Name → List Nat → Prop}
variable (hpl : S.nest = none) (hs : Env.Scoped env) (m : EnvModel V adm env) (hok : S.Ok env)
  (hE : EnvBelow adm (SetLib.bound (V := V)) env) (hD : DeclBelow adm (SetLib.bound (V := V)) (.ind S))
include hpl hs m hok hE hD

/-- **The model of the installed block**: the final assignment `M₃`
with the three laws, by cases on where a name is found — the new
recursor (`type_ok_rec`, `rec_rule_law`), or a constant of the
environment with the former and the constructors (`mCtors`). -/
noncomputable def mInstall : EnvModel V adm (S.install env) where
  M := IndSpec.M₃ (S := S) m.M
  type_ok := fun c ci hfind φ ρ ls hls hadm => by
    rw [S.install_find? hpl] at hfind
    split at hfind
    · rename_i hc
      subst hc
      cases hfind
      exact type_ok_rec hpl hs m hok hE hD φ ρ hls hadm
    · exact (mCtors hpl hs m hok hE hD).type_ok c ci hfind φ ρ ls hls hadm
  unfold := fun c ci v hfind hv φ ρ ls hls hadm => by
    rw [S.install_find? hpl] at hfind
    split at hfind
    · cases hfind
      simp [recInfo, ConstInfo.value?, ConstKind.value?] at hv
    · exact (mCtors hpl hs m hok hE hD).unfold c ci v hfind hv φ ρ ls hls hadm
  rec_rules := fun c ci nP nM nMin nI rules hfind hkind rl hrl hinst cij hcij => by
    rw [S.install_find? hpl] at hfind
    split at hfind
    · -- the new recursor: one of the generated rules, at its constructor
      rename_i hc
      subst hc
      cases hfind
      simp only [recInfo, ConstKind.recursor.injEq] at hkind
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hkind
      obtain ⟨j, c', hc', rfl⟩ := S.mem_rules hrl
      have hcij' : (S.install env).find? c'.name = some (S.ctorInfo c') := by
        rw [S.install_find? hpl, ite_eq_right (hok.ctor_ne_rec hc'), S.envCtors_find? env hok.nodup_ctors,
          S.ctorOf?_of_getElem? hok.nodup_ctors hc']
      rw [hcij'] at hcij
      cases hcij
      exact rec_rule_law hpl hs m hok hE hD hc'
    · -- a stored recursor: its rule's constructor is stored, hence not the new recursor
      have hstored : (env.find? rl.ctor).isSome := by
        rw [S.envCtors_find? env hok.nodup_ctors] at hfind
        split at hfind
        · cases hfind; simp [ctorInfo] at hkind
        · rw [S.envInd_find?] at hfind
          split at hfind
          · cases hfind; simp [indInfo] at hkind
          · exact ((hs c ci hfind).2.2 nP nM nMin nI rules hkind rl hrl).2
      have hne : rl.ctor ≠ S.recName :=
        Env.ne_of_isSome_find? hstored (hok.fresh _ (by simp))
      rw [S.install_find? hpl, ite_eq_right hne] at hcij
      exact (mCtors hpl hs m hok hE hD).rec_rules c ci nP nM nMin nI rules hfind hkind rl hrl hinst cij hcij
  rec_rules_slot := fun c ci nP nM nMin nI rules hfind hkind rl hrl cij hcij => by
    rw [S.install_find? hpl] at hfind
    split at hfind
    · -- the new recursor: one of the generated rules, at its constructor
      rename_i hc
      subst hc
      cases hfind
      simp only [recInfo, ConstKind.recursor.injEq] at hkind
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hkind
      obtain ⟨j, c', hc', rfl⟩ := S.mem_rules hrl
      have hcij' : (S.install env).find? c'.name = some (S.ctorInfo c') := by
        rw [S.install_find? hpl, ite_eq_right (hok.ctor_ne_rec hc'), S.envCtors_find? env hok.nodup_ctors,
          S.ctorOf?_of_getElem? hok.nodup_ctors hc']
      rw [hcij'] at hcij
      cases hcij
      exact rec_rule_slot hpl hs m hok hE hD hc'
    · -- a stored recursor: its rule's constructor is stored, hence not the new recursor
      have hstored : (env.find? rl.ctor).isSome := by
        rw [S.envCtors_find? env hok.nodup_ctors] at hfind
        split at hfind
        · cases hfind; simp [ctorInfo] at hkind
        · rw [S.envInd_find?] at hfind
          split at hfind
          · cases hfind; simp [indInfo] at hkind
          · exact ((hs c ci hfind).2.2 nP nM nMin nI rules hkind rl hrl).2
      have hne : rl.ctor ≠ S.recName :=
        Env.ne_of_isSome_find? hstored (hok.fresh _ (by simp))
      rw [S.install_find? hpl, ite_eq_right hne] at hcij
      exact (mCtors hpl hs m hok hE hD).rec_rules_slot c ci nP nM nMin nI rules hfind hkind rl hrl cij hcij
  rec_rules_nested := fun c ci nP nM nMin nI rules hfind hkind rl hrl lvs pinst hinst cij I nPc nf
      hcij hcijk => by
    rw [S.install_find? hpl] at hfind
    split at hfind
    · -- the new recursor's rules are plain
      rename_i hc
      subst hc
      cases hfind
      simp only [recInfo, ConstKind.recursor.injEq] at hkind
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hkind
      obtain ⟨j, c', hc', rfl⟩ := S.mem_rules hrl
      cases hinst
    · have hstored : (env.find? rl.ctor).isSome := by
        rw [S.envCtors_find? env hok.nodup_ctors] at hfind
        split at hfind
        · cases hfind; simp [ctorInfo] at hkind
        · rw [S.envInd_find?] at hfind
          split at hfind
          · cases hfind; simp [indInfo] at hkind
          · exact ((hs c ci hfind).2.2 nP nM nMin nI rules hkind rl hrl).2
      have hne : rl.ctor ≠ S.recName :=
        Env.ne_of_isSome_find? hstored (hok.fresh _ (by simp))
      rw [S.install_find? hpl, ite_eq_right hne] at hcij
      exact (mCtors hpl hs m hok hE hD).rec_rules_nested c ci nP nM nMin nI rules hfind hkind rl hrl lvs pinst
        hinst cij I nPc nf hcij hcijk
  ind_fib := fun I ci nP nI cs S' hfind hkind => by
    rw [S.install_find? hpl] at hfind
    split at hfind
    · cases hfind; simp [recInfo] at hkind
    · exact (mCtors hpl hs m hok hE hD).ind_fib I ci nP nI cs S' hfind hkind
  rec_rules_k := fun c ci nP nM nMin nI rules hfind hkind rl hrl hk => by
    rw [S.install_find? hpl] at hfind
    split at hfind
    · -- the new recursor: its rules are flagged K only for a K-like block
      rename_i hc
      subst hc
      cases hfind
      simp only [recInfo, ConstKind.recursor.injEq] at hkind
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hkind
      obtain ⟨j, c', hc', rfl⟩ := S.mem_rules hrl
      obtain ⟨c, hK, hnf⟩ := isK_spec hk
      rw [hK] at hc'
      obtain ⟨rfl, rfl⟩ : j = 0 ∧ c' = c := by
        cases j with
        | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hc'; exact ⟨rfl, hc'.symm⟩
        | succ j => simp at hc'
      exact rec_rule_lawK hpl hs m hok hE hD hK hnf
    · exact (mCtors hpl hs m hok hE hD).rec_rules_k c ci nP nM nMin nI rules hfind hkind rl hrl hk

theorem mInstall_M : (mInstall hpl hs m hok hE hD).M = IndSpec.M₃ (S := S) m.M := rfl

end IndSpec

/-- **Installing a plain inductive block preserves having a model.**
Every stored constant keeps its set. (Bounded copy: over the restricted `EnvModel V adm env`, with
the old environment's level invariant `hE` and the block's `hD`; the installed
environment's invariant is `envBelow_install hE hD`, `InstallRead1.lean`.) -/
theorem install_ind {adm : Name → List Nat → Prop} {env : Env} {S : IndSpec} (hpl : S.nest = none)
    (hs : Env.Scoped env) (m : EnvModel V adm env) (hok : S.Ok env)
    (hE : EnvBelow adm (SetLib.bound (V := V)) env)
    (hD : DeclBelow adm (SetLib.bound (V := V)) (.ind S)) :
    ∃ m' : EnvModel V adm (S.install env), ∀ n, (env.find? n).isSome → ∀ ls, m'.M n ls = m.M n ls :=
  ⟨IndSpec.mInstall hpl hs m hok hE hD, fun n hn ls => (IndSpec.agree_M₃ (S := S) hok m.M n hn ls).symm⟩

end BoundedFragment
