/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only.) `DefOk`, `ThmOk` and `DeclOk` are copied from con-leche (github.com/leanprover/con-leche), Decl.lean and Modular.lean of its proof fragment at commit 4d3983423b57b7aa127118e1677517e5b40b959e, Apache License 2.0, a copy in
bounded-fragment/LICENSE-con-leche; MODIFIED: their judgments are those with structure eta (Rules.lean). `ChecksGiven` is BoundedFragment/Axioms/Given.lean's, with `DeclOk` for con-leche's `Decl.Ok`.
Parts of this file restate con-leche's text.
New in bounded-fragment.
-/
import BoundedFragment.Eta.OfFragment
import BoundedFragment.Axioms.Given

/-!
# Declarations checked by the rules with structure eta

* `DefOk`, `ThmOk`: a definition and a theorem are accepted as con-leche accepts them, word for word, but by the rules of Rules.lean;
* `DeclOk`: those two for definitions and theorems. **An inductive type is checked by con-leche's own rules, without structure eta**: while its constructors' types are checked, the environment holds a type whose meaning is not settled yet, and
  the soundness of the new rule needs a model that knows what every stored inductive type means (`BlockModel`). No structure eta is lost for terms OF the new type: definitions and theorems come after it.
  What is lost is eta for OLDER structures inside the types of the new inductive type, of its constructors and of its recursor: a field whose type is well formed only because two variables of `Unit` are equal is accepted by Lean and not here;
* `ChecksGiven`: a list of declarations of which each is so accepted on top of the ones before it, or is one of Lean's own axioms or the quotient constants (`Given`, unchanged).

`DeclOk.of_fragment`, `ChecksGiven.of_fragment`: what con-leche's rules accept is accepted here. So each theorem about these lists has the theorem about con-leche's as a special case.
-/

namespace BoundedFragment.Eta
open Fragment

variable [LevelOracle]

/-- con-leche's `DefOk`, by the rules with structure eta: the name is new; the type is a type; the value has a type equal to it; no level parameter but the declared ones. -/
def DefOk (env : Env) (c : Name) (ci : ConstInfo) : Prop :=
  env.find? c = none ∧
  (∃ s u, Infer env [] ci.type s ∧ Red env [] s (.sort u)) ∧
  (∃ v T, ci.kind = .defn v ∧ Infer env [] v T ∧ DefEq env [] T ci.type ∧
    v.lparamsIn ci.lparams = true) ∧
  ci.type.lparamsIn ci.lparams = true

/-- con-leche's `ThmOk`, by the rules with structure eta: the statement is a proposition, and the proof passes the check of a definition. -/
def ThmOk (env : Env) (c : Name) (ci : ConstInfo) (v : Expr) : Prop :=
  ci.kind = .assumed ∧
  DefOk env c { ci with kind := .defn v } ∧
  (∃ s u, Infer env [] ci.type s ∧ Red env [] s (.sort u) ∧ LevelOracle.eq u .zero = true)

/-- **The check a declaration passes**: definitions and theorems by the rules with structure eta, an inductive type by con-leche's. -/
def DeclOk (E : Env) : Decl → Prop
  | .defn c ci => DefOk E c ci
  | .thm c ci v => ThmOk E c ci v
  | .ind S => IndOk E S
  | .hole _ _ _ => False

/-- **A list of declarations passes the check with structure eta, but for what is given**: `BoundedFragment.ChecksGiven`, with `DeclOk`. `q`: is the quotient block stored? -/
inductive ChecksGiven : Bool → Env → List Decl → Prop
  | nil {q : Bool} {E : Env} : ChecksGiven q E []
  | ok {q : Bool} {E : Env} {d : Decl} {ds : List Decl} : DeclOk E d → (q = true → auxFree d = true) → ChecksGiven q (d.apply E) ds →
      ChecksGiven q E (d :: ds)
  | given {q : Bool} {E : Env} {gs ds : List Decl} : Given q E gs → ChecksGiven (q || isQuotBlock gs) (applyAll gs E) ds → ChecksGiven q E (gs ++ ds)

/-! ## con-leche's check is contained in it -/

theorem DefOk.of_fragment {E : Env} {c : Name} {ci : ConstInfo} : Fragment.DefOk E c ci → DefOk E c ci
  | ⟨h1, ⟨s, u, h2, h3⟩, ⟨v, T, h4, h5, h6, h7⟩, h8⟩ =>
    ⟨h1, ⟨s, u, infer_of_fragment h2, red_of_fragment h3⟩, ⟨v, T, h4, infer_of_fragment h5, defeq_of_fragment h6, h7⟩, h8⟩

theorem DeclOk.of_fragment {E : Env} {d : Decl} (h : d.Ok E) : DeclOk E d := by
  cases d with
  | defn c ci => exact DefOk.of_fragment h
  | thm c ci v =>
    obtain ⟨h1, h2, s, u, h3, h4, h5⟩ := h
    exact ⟨h1, DefOk.of_fragment h2, s, u, infer_of_fragment h3, red_of_fragment h4, h5⟩
  | ind S => exact h
  | hole c ps T => exact h

/-- **A list that con-leche's rules accept is accepted with structure eta too.** -/
theorem ChecksGiven.of_fragment {q : Bool} {E : Env} {ds : List Decl} (h : BoundedFragment.ChecksGiven q E ds) : ChecksGiven q E ds := by
  induction h with
  | nil => exact .nil
  | ok h ha _ ih => exact .ok (.of_fragment h) ha ih
  | given h _ ih => exact .given h ih

end BoundedFragment.Eta
