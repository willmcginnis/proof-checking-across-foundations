/-
SPDX-License-Identifier: Apache-2.0
Changed copy of a part of con-leche's whitepaper/Fragment/Holds.lean (github.com/leanprover/con-leche at 4d39834, Apache License 2.0).
Part of finite-tower 0.4.0.
-/
import FiniteTower.Model.Install
import FiniteTower.Model.IotaRead
import FiniteTower.Model.Step

/-!
# One more accepted inductive block

The model of the installed block (`IndSpec.mInstall`) keeps the old sets, and every constant of the block holds in it: the former and the constructors by the
typing law, the recursor by its rules read off its type (`IndSpec.rule_holds`).
-/

namespace FiniteTower
open Fragment
open TowerLib TowerIndLib

universe u

variable {V : Type u} [TowerIndLib V] [LevelOracle] {adm : Name → List Nat → Prop}

/-- **An accepted inductive block.** -/
theorem step_ind {env : Env} {S : IndSpec} (hs : Env.Scoped env) (m : EnvModel V adm env) (hh : Holds adm env m.M)
    (hok : IndOk (top (V := V)) adm env S) : Grows m ((Decl.ind S).apply env) := by
  have hag : AgreeOn env m.M (IndSpec.mInstall hs m hok).M := IndSpec.agree_M₃ (S := S) hok m.M
  refine ⟨IndSpec.mInstall hs m hok, fun n hn ls => (hag n hn ls).symm, Holds.apply hs hh hag fun n ci hl => ?_⟩
  have hf : (S.install env).find? n = some ci := by
    rw [show S.install env = (Decl.ind S).apply env from rfl, Decl.apply_eq]
    exact lookup_append_of_some hl
  intro vals hvals hadm
  refine ⟨((IndSpec.mInstall hs m hok).modelOf_mem hf vals hvals hadm).1, ?_⟩
  cases hk : ci.kind with
  | defn v => exact ((IndSpec.mInstall hs m hok).modelOf_mem hf vals hvals hadm).2 v hk
  | recursor nP nM nMin nI rules =>
    intro i rl hrl
    obtain ⟨rfl, rfl⟩ := (ind_stores_recursor (key_of_lookup hl) hk).1 hok.plain
    simp only [IndSpec.recInfo, ConstKind.recursor.injEq] at hk hvals ⊢
    obtain ⟨rfl, rfl, rfl, -, rfl⟩ := hk
    exact IndSpec.rule_holds hs m hok vals hvals hadm hrl
  | _ => trivial

end FiniteTower
