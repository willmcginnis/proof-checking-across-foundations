/-
SPDX-License-Identifier: MIT OR Apache-2.0
New in bounded-fragment. The statement; it is proved in another file.
-/
import BoundedFragment.Axioms.Layer
import BoundedFragment.Eta.Projectors

/-!
# A type with one constructor and no fields has one member

`Unit`, `True`, `PUnit`, and any type of the file with one constructor, no indices and no fields: in every model of the environment, the only member of `S.{ls} ps` is the value of the constructor at `ls` and `ps`. So two members
are equal (`oneValue_unique`, proved below from the statement).

At every level value the model speaks of (`adm`), also where the type is a proposition: there its one member is the point, and so is the constructor's value.

`TeleFitV` asks that the parameters are in the domains of `S`'s own type. Without it the application `S ps` is not the family's, and nothing is known of its members.
-/

namespace BoundedFragment
open Fragment BoundedFragment.SetLib

universe u

/-- **In every model, a member of a type with one constructor and no fields is that constructor.** -/
def OneValueStatement : Prop :=
  ∀ (V : Type u) [IndLib V] (adm : Name → List Nat → Prop) (env : Env) (m : BlockModel V adm env),
    EnvBelow adm (SetLib.bound (V := V)) env → Env.Scoped env →
    ∀ (S : IndSpec) (c : CtorSpec), IsStructure env S c → c.fields = [] →
    ∀ (φ : Name → Nat) (ρ : Nat → V) (ls : List Level) (ps : List V),
      ls.length = S.lparams.length → ps.length = S.nP → adm S.name (ls.map (Level.eval φ)) →
      TeleFitV m.M φ ρ (S.indType.instL S.lparams ls) ps →
      ∀ x, x ∈ˢ appList (m.M S.name (ls.map (Level.eval φ))) ps → x = appList (m.M c.name (ls.map (Level.eval φ))) ps

/-- What it is for: two members are one. -/
theorem oneValue_unique (h : OneValueStatement.{u}) {V : Type u} [IndLib V] {adm : Name → List Nat → Prop} {env : Env} (m : BlockModel V adm env)
    (hE : EnvBelow adm (SetLib.bound (V := V)) env) (hs : Env.Scoped env) {S : IndSpec} {c : CtorSpec} (hS : IsStructure env S c) (hc : c.fields = [])
    {φ : Name → Nat} {ρ : Nat → V} {ls : List Level} {ps : List V} (hl : ls.length = S.lparams.length) (hp : ps.length = S.nP) (ha : adm S.name (ls.map (Level.eval φ)))
    (hfit : TeleFitV m.M φ ρ (S.indType.instL S.lparams ls) ps) {x y : V} (hx : x ∈ˢ appList (m.M S.name (ls.map (Level.eval φ))) ps)
    (hy : y ∈ˢ appList (m.M S.name (ls.map (Level.eval φ))) ps) : x = y :=
  (h V adm env m hE hs S c hS hc φ ρ ls ps hl hp ha hfit x hx).trans (h V adm env m hE hs S c hS hc φ ρ ls ps hl hp ha hfit y hy).symm

end BoundedFragment
