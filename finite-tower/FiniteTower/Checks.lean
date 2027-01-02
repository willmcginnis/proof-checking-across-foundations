/-
SPDX-License-Identifier: Apache-2.0
Changed copy of con-leche's checks (github.com/leanprover/con-leche, whitepaper/Fragment/Decl.lean and Modular.lean at 4d39834,
Apache License 2.0). Part of finite-tower 0.4.0.
-/
import FiniteTower.Rules
import Fragment.Modular

/-!
# What a file has to pass, with heights

con-leche's checks of definitions, theorems and inductive blocks over the judgments of `Rules.lean`. A declaration, what it stores, and
the generated types and rules of an inductive block are con-leche's own (`Fragment.Decl`, `Fragment.IndSpec`), imported.

Changed:

* **No declaration has level parameters.** A declaration of Lean that has some is copied once for each valuation at which it is used. The one
  parameter that stays is the elimination level of a recursor, which con-leche generates; the recursor's type and its rules' types are checked
  at every number that `adm` admits for it, instead of once at the parameter; 0, elimination into `Prop`, is always among them.
* A value's type may be a part of the declared type (`SubTy`).
* The binders of a function-valued recursive field lie strictly below the block's sort, unless that is `Prop`.
* Nested blocks, and declarations without a value (axioms, `sorry`), do not pass.
-/

namespace FiniteTower
open Fragment Fragment.Expr

variable [LevelOracle] (N : Nat) (adm : Name → List Nat → Prop)

/-- **A definition is accepted**: its name is fresh, its type has a sort, and its value has a type that is a part of it. -/
def DefOk (env : Env) (c : Name) (ci : ConstInfo) : Prop :=
  env.find? c = none ∧ ci.lparams = [] ∧
  (∃ s u, Infer N adm env [] ci.type s ∧ Red N adm env [] s (.sort u)) ∧
  (∃ v T, ci.kind = .defn v ∧ Infer N adm env [] v T ∧ SubTy N adm env [] T ci.type ∧ v.lparamsIn [] = true) ∧
  ci.type.lparamsIn [] = true

/-- **A theorem is accepted**: its statement is a proposition and its proof passes as a definition does. Only the statement is stored. -/
def ThmOk (env : Env) (c : Name) (ci : ConstInfo) (v : Expr) : Prop :=
  ci.kind = .assumed ∧
  DefOk N adm env c { ci with kind := .defn v } ∧
  (∃ s u, Infer N adm env [] ci.type s ∧ Red N adm env [] s (.sort u) ∧ LevelOracle.eq u .zero = true)

/-- The bound on a binder of a function-valued recursive field: strictly below the block's sort, or the block is a proposition. -/
def BinderBound (S : IndSpec) (w : Level) : Prop := LevelOracle.eq S.sort .zero = true ∨ LevelLt w S.sort

/-- **An inductive block is accepted**: con-leche's `IndSpec.Ok`, with the changes named above. -/
def IndOk (env : Env) (S : IndSpec) : Prop :=
  S.nest = none ∧ S.lparams = [] ∧
  (S.name :: S.recName :: S.ctors.map (·.name)).Nodup ∧
  (∀ m ∈ S.name :: S.recName :: S.ctors.map (·.name), env.find? m = none) ∧
  S.Scoped env ∧
  (∃ T, Infer N adm env [] S.indType T) ∧
  (∀ c ∈ S.ctors,
    (∃ T u, Infer N adm (S.envInd env) [] (S.ctorType c) T ∧ Red N adm (S.envInd env) [] T (.sort u)) ∧
    (∀ i A, (S.fieldCtx c.fields)[i]? = some A →
      ∃ s v, Infer N adm (S.envInd env) ((S.fieldCtx c.fields).drop (i + 1) ++ S.params) A s ∧
        Red N adm (S.envInd env) ((S.fieldCtx c.fields).drop (i + 1) ++ S.params) s (.sort v) ∧
        S.FieldBound v ∧ S.SubsingletonField v i c.idx) ∧
    (∀ i tele es, c.fields[i]? = some (.reflexive tele es) → ∀ t T, tele[t]? = some T →
      ∃ s w, Infer N adm (S.envInd env) (tele.drop (t + 1) ++ (S.fieldCtx c.fields).drop (i + 1) ++ S.params) T s ∧
        Red N adm (S.envInd env) (tele.drop (t + 1) ++ (S.fieldCtx c.fields).drop (i + 1) ++ S.params) s (.sort w) ∧
        BinderBound S w)) ∧
  (S.large = true → ¬ S.NeverProp → S.ctors.length ≤ 1) ∧
  adm S.recName (S.recLparams.map fun _ => 0) ∧
  (∀ vals : List Nat, vals.length = S.recLparams.length → adm S.recName vals →
    (∃ T, Infer N adm (S.envCtors env) [] (S.recType.instL S.recLparams (vals.map num)) T) ∧
    ∀ c ∈ S.ctors, ∃ T, Infer N adm (S.envCtors env) [] ((S.ruleType c).instL S.recLparams (vals.map num)) T)

/-- **A declaration is accepted.** One without a value never is. -/
def DeclOk (env : Env) : Decl → Prop
  | .defn c ci => DefOk N adm env c ci
  | .thm c ci v => ThmOk N adm env c ci v
  | .ind S => IndOk N adm env S
  | .hole _ _ _ => False

/-- **A list of declarations checks**: each is accepted on top of the environment and the declarations before it. -/
inductive Checks : Env → List Decl → Prop where
  /-- The empty list. -/
  | nil {E : Env} : Checks E []
  /-- One more declaration. -/
  | cons {E : Env} {d : Decl} {ds : List Decl} : DeclOk N adm E d → Checks (d.apply E) ds → Checks E (d :: ds)

/-- The uses that are admitted when `elims c` holds the elimination levels at which the recursor `c` is used: every constant without level
parameters, and a recursor at those numbers. -/
def admits (elims : Name → Nat → Prop) (c : Name) (vals : List Nat) : Prop := vals = [] ∨ ∃ k, vals = [k] ∧ elims c k

/-- **The file `ds` is accepted within `N` levels of types**, its recursors used at the elimination levels `elims`. -/
def TowerChecks (elims : Name → Nat → Prop) (ds : List Decl) : Prop := Checks N (admits elims) Env.empty ds

end FiniteTower
