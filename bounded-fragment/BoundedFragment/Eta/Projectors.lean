/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment. New: the projections of a structure, written as terms of the fragment. Definitions alone; no set theory.
-/
import Fragment.Decl

/-!
# The projections of a structure, as terms

The fragment's terms have no projection. `s.k`, for `s` in a structure `S`, is written as `S`'s recursor at a motive, at a function that gives back field `k`, and at `s`. In a file's declarations the
motive is left open (`TermSays.proj`, proved-core/ProvedCore/ExportFile.lean). Here it is not: `projectors S c ls ps us` is one list of terms, made by a function, from

* the structure `S` with its one constructor `c`, as the environment stores them;
* the levels `ls` and the parameters `ps` of the type `S.{ls} ps` that `s` has;
* one level `us[k]` for each field: the sort of its type.

`(projectors S c ls ps us)[k]`, applied to `s`, is what the reader writes for `s.k` (proved-core/ProvedCore/Rewrite.lean, `piecesGo`): the motive is `fun x => (the type of field k, with x.j for each earlier field j)`,
and `x.j` in it is the same construction once more.

For a structure `S` with parameters `ps` and two fields `a : A`, `b : B a`:

    projectors[0] = S.rec.{u₀, ls} ps (fun x : S ps => A)              (fun a b => a)
    projectors[1] = S.rec.{u₁, ls} ps (fun x : S ps => B (projectors[0] x)) (fun a b => b)
    expand t      = S.mk.{ls} ps (projectors[0] t) (projectors[1] t)

All terms stand in the context that `ps` stand in; contexts are innermost first and variables are de Bruijn indices, as everywhere in the fragment.
-/

namespace BoundedFragment
open Fragment

/-- **`S` is a structure of the environment, `c` its constructor**: an inductive type with one constructor and no indices, stored with its constructor and its recursor. (`plain`: not a nested type.) A type without fields, such as `Unit`, is the
case `c.fields = []`. A field may be recursive; Lean's own rule, and `Red.etaStruct` (Rules.lean), ask beside this that none is. -/
structure IsStructure (env : Env) (S : IndSpec) (c : CtorSpec) : Prop where
  type : env.find? S.name = some S.indInfo
  ctor : env.find? c.name = some (S.ctorInfo c)
  recursor : env.find? S.recName = some S.recInfo
  ctors : S.ctors = [c]
  indices : S.indices = []
  plain : S.nest = none

namespace Struct

variable (S : IndSpec) (c : CtorSpec) (ls : List Level)

/-- `S.{ls} ps`. -/
def typeAt (ps : List Expr) : Expr := .mkAppN (.const S.name ls) ps

/-- The first domain of a `∀`. (Of anything else, `Prop`: never met below.) -/
def domOf : Option Expr → Expr
  | some (.pi A _) => A
  | _ => .sort .zero

/-- The first `n` domains of a `∀` telescope, outermost first, each under the ones before it. -/
def doms : Nat → Expr → List Expr
  | 0, _ => []
  | n + 1, .pi A B => A :: doms n B
  | _ + 1, _ => []

/-- `q x`, for `q` moved under one more binder, `x` that binder's variable. -/
def atVar (q : Expr) : Expr := .app (q.liftN 1) (.bvar 0)

/-- The type of the field after the fields `xs`, at the parameters `ps`: the constructor's type, walked along `ps` and `xs`, begins with it. -/
def fieldType (ps xs : List Expr) : Expr := domOf (Expr.piResidual ((S.ctorType c).instL S.lparams ls) (ps ++ xs))

/-- The recursor's levels: with a level for the motive's sort in front, if the recursor has one. -/
def recLevels (u : Level) : List Level := if S.large then u :: ls else ls

/-- The type of the next field, in the context with one more variable `x : S ps`, each earlier field `j` being `x.j`. `done` are the projectors of the earlier fields. -/
def fieldOfVar (ps done : List Expr) : Expr := fieldType S c ls (ps.map (Expr.liftN 1 ·)) (done.map atVar)

/-- `fun x : S ps => (the type of the next field at x)`. -/
def motive (ps done : List Expr) : Expr := .lam (typeAt S ls ps) (fieldOfVar S c ls ps done)

/-- `fun f₀ … h₀ … => f_k`, with the binders of the recursor's own premise: the fields, then an induction hypothesis for each recursive field. -/
def premise (u : Level) (ps : List Expr) (mot : Expr) (k : Nat) : Expr :=
  let n := c.fields.length + c.recFields.length
  (doms n (domOf (Expr.piResidual (S.recType.instL S.recLparams (recLevels S ls u)) (ps ++ [mot])))).foldr Expr.lam (.bvar (n - 1 - k))

/-- The projector of the next field, `done.length`, whose type has the sort `u`. -/
def projector (ps : List Expr) (u : Level) (done : List Expr) : Expr :=
  .mkAppN (.const S.recName (recLevels S ls u)) (ps ++ [motive S c ls ps done, premise S c ls u ps (motive S c ls ps done) done.length])

/-- The projectors after `done`, one for each level. -/
def projectorsFrom (ps : List Expr) : List Level → List Expr → List Expr
  | [], done => done
  | u :: us, done => projectorsFrom ps us (done ++ [projector S c ls ps u done])

/-- **The projectors of `S.{ls} ps`**: number `k` applied to `s` is `s.k`. `us` are the sorts of the fields' types. -/
def projectors (ps : List Expr) (us : List Level) : List Expr := projectorsFrom S c ls ps us []

/-- The types of the fields as they stand in the projectors' motives, in the context with one more variable `x : S ps`. -/
def fieldTypes (ps : List Expr) (us : List Level) : List Expr :=
  (List.range us.length).map fun k => fieldOfVar S c ls ps ((projectors S c ls ps us).take k)

/-- **`c.{ls} ps t.0 … t.(n-1)`**: the constructor at the projections of `t`. -/
def expand (ps : List Expr) (us : List Level) (t : Expr) : Expr :=
  .mkAppN (.const c.name ls) (ps ++ (projectors S c ls ps us).map fun q => .app q t)

end Struct

end BoundedFragment
