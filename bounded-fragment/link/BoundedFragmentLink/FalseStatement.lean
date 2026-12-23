/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment, the link package bounded-fragment/link/.
New in link 0.6.0: the false statements the theorem for every file excludes, written out as shapes. It imports only core
packages (no Mathlib, no set theory).
-/
import Fragment.Modular

/-!
# The false statements that are excluded

`FalseStatement ds E` says that the expression `E` has one of four shapes, for a list of declarations `ds`:

* `∀ p : Prop, p`;
* an inductive type of `ds` that has no constructor, applied to all its parameters and indices (Lean's `False`, `Empty`,
  `PEmpty`, whatever they are called in `ds`);
* `a = b` in the form `∀ P : A → Prop, P a → P b`, for two terms `a`, `b` that are `Apart`;
* `a = b` by an equality type `ds` declares itself, with the shape of Lean's `Eq`, for `a`, `b` that are `Apart`.

`Apart ds a b`: `a` and `b` are fully applied terms of constructors of `ds`, and somewhere in the same place the constructors
differ. So `Nat.zero` and `Nat.succ Nat.zero` are apart, `true` and `false`, `[]` and `x :: l`, and `2` and `5` written so (`numeral_apart`). It asks that the
inductive type is never a proposition, whatever its level parameters are, and so of every type on the way to the place: in a
type that is a proposition any two terms are equal. That the terms are well-typed is asked where `Apart` is used.

Everything here is syntax. That none of these statements, if it is a type within the bound, has a closed proof within the bound is in `ConstructorsApart.lean`, where a file's own
types and constants have a model.
-/

namespace BoundedFragmentLink

open Fragment

/-- `∀ p : Prop, p`. -/
abbrev falsehood : Expr := .pi (.sort .zero) (.bvar 0)

/-- **Two fully applied terms of constructors of the declarations `ds` that differ somewhere**, the inductive type there, and
each one on the way there, never a proposition. -/
inductive Apart (ds : List Decl) : Expr → Expr → Prop
  /-- Two different constructors of one inductive type, each applied to all its arguments. -/
  | ctors {S : IndSpec} {j k : Nat} {c d : CtorSpec} {us ws : List Level} {as bs : List Expr} :
      Decl.ind S ∈ ds → (∀ φ, Level.eval φ S.sort ≠ 0) → S.ctors[j]? = some c → S.ctors[k]? = some d → j ≠ k →
      as.length = S.nP + c.fields.length → bs.length = S.nP + d.fields.length →
      Apart ds (.mkAppN (.const c.name us) as) (.mkAppN (.const d.name ws) bs)
  /-- The same constructor applied to all its arguments, one pair of which (field number `i`) is apart. -/
  | field {S : IndSpec} {j i : Nat} {c : CtorSpec} {us ws : List Level} {as bs : List Expr} {a b : Expr} :
      Decl.ind S ∈ ds → (∀ φ, Level.eval φ S.sort ≠ 0) → S.ctors[j]? = some c →
      as.length = S.nP + c.fields.length → bs.length = S.nP + c.fields.length →
      as[S.nP + i]? = some a → bs[S.nP + i]? = some b → Apart ds a b →
      Apart ds (.mkAppN (.const c.name us) as) (.mkAppN (.const c.name ws) bs)

/-- `a = b`, written out: `∀ P : A → Prop, P a → P b`. (The two `liftN` only count the binders passed: on a term with no
free variable, as here, they change nothing.) -/
def leibniz (A a b : Expr) : Expr :=
  .pi (.pi A (.sort .zero)) (.pi (.app (.bvar 0) (a.liftN 1)) (.app (.bvar 1) (b.liftN 2)))

/-- The shape of Lean's `Eq`: parameters `α` and `a : α`, one index of type `α`, one constructor, which has no field and
whose index is `a`. -/
def IsEquality (S : IndSpec) : Prop :=
  ∃ A c, S.params = [.bvar 0, A] ∧ S.indices = [.bvar 1] ∧ S.ctors = [c] ∧ c.fields = [] ∧ c.idx = [.bvar 0]

/-- **A false statement**, in one of the four shapes above. -/
inductive FalseStatement (ds : List Decl) : Expr → Prop
  /-- `∀ p : Prop, p`. -/
  | all : FalseStatement ds falsehood
  /-- An inductive type with no constructor, at all its parameters and indices. -/
  | empty {S : IndSpec} {us : List Level} {as : List Expr} :
      Decl.ind S ∈ ds → S.ctors = [] → as.length = S.nP + S.nI → FalseStatement ds (.mkAppN (.const S.name us) as)
  /-- `∀ P : A → Prop, P a → P b`, for terms that are apart. -/
  | leibniz {A a b : Expr} : Apart ds a b → FalseStatement ds (leibniz A a b)
  /-- `a = b` by the declarations' own equality, for terms that are apart. -/
  | equality {S : IndSpec} {us : List Level} {A a b : Expr} :
      Decl.ind S ∈ ds → IsEquality S → Apart ds a b → FalseStatement ds (.mkAppN (.const S.name us) [A, a, b])

variable {ds : List Decl}

theorem liftN_mkAppN (n k : Nat) : ∀ (as : List Expr) (f : Expr),
    (Expr.mkAppN f as).liftN n k = Expr.mkAppN (f.liftN n k) (as.map (·.liftN n k))
  | [], _ => rfl
  | a :: as, f => by rw [Expr.mkAppN_cons, liftN_mkAppN n k as, List.map_cons, Expr.mkAppN_cons]; rfl

theorem liftN_zero : ∀ (e : Expr) (k : Nat), e.liftN 0 k = e
  | .bvar i, k => by simp [Expr.liftN]
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .app f a, k => by simp only [Expr.liftN, liftN_zero f, liftN_zero a]
  | .lam A b, k => by simp only [Expr.liftN, liftN_zero A, liftN_zero b]
  | .pi A b, k => by simp only [Expr.liftN, liftN_zero A, liftN_zero b]
  | .letE T v b, k => by simp only [Expr.liftN, liftN_zero T, liftN_zero v, liftN_zero b]

/-! ## Numerals and truth values -/

/-- The shape of Lean's `Nat`: no parameter, no index, a sort that is never `Prop`, and two constructors, the first with no
field and the second with one field. -/
structure IsNatural (S : IndSpec) (zero succ : Name) : Prop where
  params : S.params = []
  sort : ∀ φ, Level.eval φ S.sort ≠ 0
  ctors : ∃ f, S.ctors = [⟨zero, [], []⟩, ⟨succ, [f], []⟩]

/-- `succ (succ (… zero))`, `n` times. -/
def numeral (zero succ : Name) : Nat → Expr
  | 0 => .const zero []
  | n + 1 => .app (.const succ []) (numeral zero succ n)

/-- **Two different numerals are apart.** -/
theorem numeral_apart {S : IndSpec} {zero succ : Name} (hS : Decl.ind S ∈ ds) (h : IsNatural S zero succ) :
    ∀ {m n : Nat}, m ≠ n → Apart ds (numeral zero succ m) (numeral zero succ n) := by
  obtain ⟨hp, hs, f, hc⟩ := h
  have hP : S.nP = 0 := by simp [IndSpec.nP, hp]
  have hz : S.ctors[0]? = some ⟨zero, [], []⟩ := by simp [hc]
  have hk : S.ctors[1]? = some ⟨succ, [f], []⟩ := by simp [hc]
  intro m
  induction m with
  | zero =>
    intro n hn
    cases n with
    | zero => exact absurd rfl hn
    | succ n =>
      exact .ctors (as := []) (bs := [numeral zero succ n]) hS hs hz hk (by decide) (by simp [hP]) (by simp [hP])
  | succ m ih =>
    intro n hn
    cases n with
    | zero =>
      exact .ctors (as := [numeral zero succ m]) (bs := []) hS hs hk hz (by decide) (by simp [hP]) (by simp [hP])
    | succ n =>
      exact .field (i := 0) (as := [numeral zero succ m]) (bs := [numeral zero succ n]) (a := numeral zero succ m)
        (b := numeral zero succ n) hS hs hk (by simp [hP]) (by simp [hP]) (by simp [hP]) (by simp [hP])
        (ih fun h => hn (by rw [h]))

/-- **Two different constructors without arguments are apart**, for an inductive type with no parameter: Lean's `true` and
`false`, or two members of any enumeration. -/
theorem members_apart {S : IndSpec} (hS : Decl.ind S ∈ ds) (hp : S.params = []) (hs : ∀ φ, Level.eval φ S.sort ≠ 0)
    {j k : Nat} {c d : CtorSpec} (hc : S.ctors[j]? = some c) (hd : S.ctors[k]? = some d) (hne : j ≠ k)
    (hcf : c.fields = []) (hdf : d.fields = []) : Apart ds (.const c.name []) (.const d.name []) :=
  .ctors (as := []) (bs := []) hS hs hc hd hne (by simp [IndSpec.nP, hp, hcf]) (by simp [IndSpec.nP, hp, hdf])

end BoundedFragmentLink
