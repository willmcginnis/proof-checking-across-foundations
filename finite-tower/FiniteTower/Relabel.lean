/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of finite-tower 0.4.0.
-/
import Fragment.Modular
import Fragment.IsModel

/-!
# A file with other numbers in its sorts

`Relabels ds ds'` says that `ds'` is the file `ds` written out for the rules with heights: each declaration of `ds` is copied once or more, each copy
for one choice of numbers for its level parameters, and in a copy every `Sort` may carry any number, as long as `Prop` stays `Prop` and
nothing else becomes `Prop`. Binders, applications and values stay; a name may change, by one map that takes the new names back to the old ones; and where
a constant is used, the old levels have the values for which the copy used there was made.

The relation says nothing of the numbers being right: that is what `TowerChecks` is for.
-/

namespace FiniteTower
open Fragment

/-- How the names of the new file go back to the old: each new constant is a copy of an old one, at numbers for its level parameters (for a
recursor, those of its inductive type: the elimination level stays a parameter). -/
structure Copies where
  /-- The constant that a new constant is a copy of. -/
  origin : Name → Name
  /-- The numbers for its level parameters. -/
  vals : Name → List Nat
  /-- Is it a recursor that eliminates into any sort? -/
  elim : Name → Bool

/-- Both levels are 0, or neither is. -/
def SameProp (φ : Name → Nat) (u u' : Level) : Prop := ∀ ψ : Name → Nat, u.eval φ = 0 ↔ u'.eval ψ = 0

/-- The levels at a use of a constant, and those at the use of its copy: the old ones have the copy's numbers; before them, at a recursor that
eliminates into any sort, one more, which is `Prop`'s on both sides or on neither. -/
def SameUse (K : Copies) (φ : Name → Nat) (c' : Name) (ls ls' : List Level) : Prop :=
  if K.elim c' then ∃ u u', ls.head? = some u ∧ ls' = [u'] ∧ SameProp φ u u' ∧ ls.tail.map (Level.eval φ) = K.vals c'
  else ls' = [] ∧ ls.map (Level.eval φ) = K.vals c'

/-- **A term and a copy of it**, at the valuation `φ` of the old term's level parameters. -/
inductive ExprCopy (K : Copies) (φ : Name → Nat) : Expr → Expr → Prop where
  /-- A variable. -/
  | bvar {i : Nat} : ExprCopy K φ (.bvar i) (.bvar i)
  /-- A sort: any number, `Prop` for `Prop` alone. -/
  | sort {u u' : Level} : SameProp φ u u' → ExprCopy K φ (.sort u) (.sort u')
  /-- A constant: a copy of it, at the numbers of this use. -/
  | const {c' : Name} {ls ls' : List Level} : SameUse K φ c' ls ls' → ExprCopy K φ (.const (K.origin c') ls) (.const c' ls')
  /-- An application. -/
  | app {f f' a a' : Expr} : ExprCopy K φ f f' → ExprCopy K φ a a' → ExprCopy K φ (.app f a) (.app f' a')
  /-- An abstraction. -/
  | lam {A A' b b' : Expr} : ExprCopy K φ A A' → ExprCopy K φ b b' → ExprCopy K φ (.lam A b) (.lam A' b')
  /-- A function type. -/
  | pi {A A' B B' : Expr} : ExprCopy K φ A A' → ExprCopy K φ B B' → ExprCopy K φ (.pi A B) (.pi A' B')
  /-- A `let`. -/
  | letE {T T' v v' b b' : Expr} : ExprCopy K φ T T' → ExprCopy K φ v v' → ExprCopy K φ b b' → ExprCopy K φ (.letE T v b) (.letE T' v' b')

/-- Two lists, member by member. -/
def Each {α : Type} (R : α → α → Prop) (xs ys : List α) : Prop := xs.length = ys.length ∧ ∀ p ∈ xs.zip ys, R p.1 p.2

/-- A field and a copy of it. A field of a nested block has none. -/
def FieldCopy (K : Copies) (φ : Name → Nat) : Field → Field → Prop
  | .ordinary A, .ordinary A' => ExprCopy K φ A A'
  | .reflexive tele es, .reflexive tele' es' => Each (ExprCopy K φ) tele tele' ∧ Each (ExprCopy K φ) es es'
  | _, _ => False

/-- An inductive block and a copy of it. -/
def IndCopy (K : Copies) (S S' : IndSpec) : Prop :=
  let φ := valOf S.lparams (K.vals S'.name)
  S.nest = none ∧ S'.nest = none ∧ S'.lparams = [] ∧
  S.name = K.origin S'.name ∧ K.elim S'.name = false ∧ (K.vals S'.name).length = S.lparams.length ∧
  S.recName = K.origin S'.recName ∧ K.vals S'.recName = K.vals S'.name ∧ K.elim S'.recName = S.large ∧
  S'.large = S.large ∧ SameProp φ S.sort S'.sort ∧
  Each (ExprCopy K φ) S.params S'.params ∧ Each (ExprCopy K φ) S.indices S'.indices ∧
  Each (fun c c' : CtorSpec => c.name = K.origin c'.name ∧ K.vals c'.name = K.vals S'.name ∧ K.elim c'.name = false ∧
    Each (FieldCopy K φ) c.fields c'.fields ∧ Each (ExprCopy K φ) c.idx c'.idx) S.ctors S'.ctors

/-- A declaration and a copy of it. -/
def DeclCopy (K : Copies) : Decl → Decl → Prop
  | .defn c ci, .defn c' ci' =>
      c = K.origin c' ∧ K.elim c' = false ∧ ci'.lparams = [] ∧ (K.vals c').length = ci.lparams.length ∧
      ExprCopy K (valOf ci.lparams (K.vals c')) ci.type ci'.type ∧
      ∃ v v', ci.kind = .defn v ∧ ci'.kind = .defn v' ∧ ExprCopy K (valOf ci.lparams (K.vals c')) v v'
  | .thm c ci v, .thm c' ci' v' =>
      c = K.origin c' ∧ K.elim c' = false ∧ ci'.lparams = [] ∧ (K.vals c').length = ci.lparams.length ∧
      ci.kind = .assumed ∧ ci'.kind = .assumed ∧
      ExprCopy K (valOf ci.lparams (K.vals c')) ci.type ci'.type ∧ ExprCopy K (valOf ci.lparams (K.vals c')) v v'
  | .ind S, .ind S' => IndCopy K S S'
  | _, _ => False

/-- **`ds'` is `ds` with other numbers in its sorts**: every declaration of `ds'` is a copy of one of `ds`, and every one of `ds` has a copy.
One old constant may have several copies at the same numbers, with other heights inside; that is needed where one definition is used at two heights.
So two uses of it need not have become uses of one copy, and the relation does not say so. -/
def Relabels (ds ds' : List Decl) : Prop :=
  ∃ K : Copies, (∀ d' ∈ ds', ∃ d ∈ ds, DeclCopy K d d') ∧ ∀ d ∈ ds, ∃ d' ∈ ds', DeclCopy K d d'

end FiniteTower
