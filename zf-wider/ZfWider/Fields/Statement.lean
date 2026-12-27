/-
SPDX-License-Identifier: Apache-2.0
Part of zf-wider 0.1.0. The statement; the proof is in Proof.lean beside it.
-/
import ZfWider.Defs

/-!
# Inductive types with a proof about an earlier field

`Fin`, `Char` and `String` are pairs of a value and a proof about it: `mk (val : N) (h : val < n)`. zf-stages refuses them, since the type of the second field
speaks of the first. But a proof is always the point, so it needs no room.

1. Above `Prop`, `DomsBounded` and `PlainOrProof` give a closed family in the block's stage. That is what the family, its constructors and its recursor are made
   from (`closedFam` in Fam.lean).
2. Where every field is a proof, as in `Decidable`, one member of the stage includes every fibre, for all parameters together. That is what the list `one` asks.

-/

namespace ZfStages.Wider
open Fragment
open ZfStages.SetLib ZfStages.IndLib

universe u

variable {V : Type u} [IndLib V]

/-- The field at position `k` (`k` earlier ones) of a constructor, a datum of type `A`, is a proof at the parameters `ps`, whatever the earlier fields are. -/
def ProofField (S : IndSpec) (M : Name → List Nat → V) (ls : List Nat) (ps : List V) (c : CtorSpec) (k : Nat) (A : Expr) : Prop :=
  ∀ W : List V → V, InUniv (S.u₀ ls) W → ∀ fs, IndSpec.FitsFields S M ls W ps (c.fields.drop (c.fields.length - k)) fs →
    interp M (S.ψ ls) (consList fs (envP ps)) A ∈ˢ (univ 0 : V)

/-- No field is a function into the type itself, and the type of each datum speaks of no earlier field or is a proposition. -/
def PlainOrProof (S : IndSpec) (M : Name → List Nat → V) (ls : List Nat) (ps : List V) : Prop :=
  ∀ c ∈ S.ctors, ∀ k f, c.fields[c.fields.length - 1 - k]? = some f → k < c.fields.length →
    match f with
    | .ordinary A => (∀ j, j < k → A.usesVar j = false) ∨ ProofField S M ls ps c k A
    | .reflexive tele _ => tele = []
    | .container => True

/-- Every field is a proof. -/
def AllProofs (S : IndSpec) (M : Name → List Nat → V) (ls : List Nat) (ps : List V) : Prop :=
  ∀ c ∈ S.ctors, ∀ k f, c.fields[c.fields.length - 1 - k]? = some f → k < c.fields.length →
    ∃ A, f = .ordinary A ∧ ProofField S M ls ps c k A

def FieldsStatement : Prop :=
  ∀ (V : Type u) [IndLib V] (S : IndSpec) (M : Name → List Nat → V) (ls : List Nat), S.z ls = false →
    (∀ ps, IndSpec.DomsBounded S M ls ps → PlainOrProof S M ls ps → ∃ L, IsClosedFam (S.u₀ ls) (IndSpec.famOp S M ls ps) L) ∧
    ∀ P : List V → Prop, (∀ ps, P ps → AllProofs S M ls ps) →
      ∃ C, C ∈ˢ (univ (S.u₀ ls) : V) ∧ ∀ ps, P ps → ∀ is, IndSpec.Fam S M ls ps is ⊆ˢ C

end ZfStages.Wider
