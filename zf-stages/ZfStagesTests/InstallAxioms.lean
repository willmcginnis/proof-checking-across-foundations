/- SPDX-License-Identifier: Apache-2.0
Part of zf-stages 0.1.0. The axioms of the installation theorems, printed. The two `example`s restate con-leche's theorems, adapted from con-leche's whitepaper/Fragment at 4d39834 (Apache-2.0, a copy in zf-stages/LICENSE-con-leche), modified. Allowed: `propext`,
`Classical.choice`, `Quot.sound`. -/
import ZfStages.InstallThm
import ZfStages.IotaRead
import ZfStages.Install

#print axioms ZfStages.install_def
#print axioms ZfStages.install_thm
#print axioms ZfStages.install_ind
#print axioms ZfStages.IndSpec.rule_holds
#print axioms ZfStages.IndSpec.Reader₂.ctorSet_mem
#print axioms ZfStages.IndSpec.motive_inhabited
#print axioms ZfStages.ruleType_typ

section
open Fragment ZfStages

/-- The statements in one place, checked against the files. -/
example {V : Type} [ZfStages.IndLib V] [LevelOracle] {env : Env} {c : Name} {ci : ConstInfo}
    (hs : Env.Scoped env) (m : ZfStages.EnvModel V env) (hE : EnvShape env) (hci : CIShape ci) (hok : DefOk env c ci) :
    ∃ m' : ZfStages.EnvModel V (env.add c ci), (∀ n, (env.find? n).isSome → ∀ ls, m'.M n ls = m.M n ls) ∧
      ∀ v, ci.kind = .defn v → ∀ ls, m'.M c ls = ZfStages.defVal m.M ci v ls :=
  ZfStages.install_def hs m hE hci hok

example {V : Type} [ZfStages.IndLib V] [LevelOracle] {env : Env} {S : IndSpec} (hpl : S.nest = none)
    (hs : Env.Scoped env) (m : ZfStages.EnvModel V env) (hok : S.Ok env) (hE : EnvShape env)
    (hD : DeclShape (.ind S)) :
    ∃ m' : ZfStages.EnvModel V (S.install env), ∀ n, (env.find? n).isSome → ∀ ls, m'.M n ls = m.M n ls :=
  ZfStages.install_ind hpl hs m hok hE hD

end
