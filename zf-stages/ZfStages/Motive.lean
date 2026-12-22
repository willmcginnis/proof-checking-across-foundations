/-
SPDX-License-Identifier: Apache-2.0
Copied from con-leche (github.com/leanprover/con-leche), whitepaper/Fragment/Motive.lean at commit
4d3983423b57b7aa127118e1677517e5b40b959e,
Apache License 2.0, a copy in zf-stages/LICENSE-con-leche;
by way of bounded-fragment 0.1.0 (bounded-fragment/BoundedFragment/Motive.lean); part of zf-stages 0.1.0.
CHANGED: classic file in namespace ZfStages, over the stage interface. `RedSem`, `DefEqSem`, `LamsSem` and
`DefEqInSem` are con-leche's text. `InferSem` claims membership of the subject in its type for a `Val` subject only,
with "a type, and a truth value at sort zero" where the inferred type is literally a sort.
New: `TypeSem` and `typeSem_of_infer`.
-/

import Fragment.Rules
import ZfStages.EnvModel
import ZfStages.Shape

/-!
# The claims

One motive per relation, at a model `m` of the environment and a level valuation `φ`, for every environment `ρ`
satisfying the context.

* **`RedSem`** — a reduction of a well-denoted term that is not the point yields a well-denoted term with the same
  denotation;
* **`DefEqSem`** — two well-denoted terms that are not the point and that the checker calls equal have equal
  denotations; **`LamsSem`**, the same unconditionally, for the λ-telescope relation; **`DefEqInSem`**, two members
  of one type that the checker compares at that type have equal denotations;
* **`InferSem`** — an inferred term and its type are well-denoted and the type is a type; a term that may stand as a
  value (`Val`) is a member of its type; a term whose type is literally a sort is a type, and a truth value where
  the sort is zero.

The first four are con-leche's, word for word.

## Why membership is not claimed of every subject

The checker infers `Sort w` for every `∀`. con-leche's universes hold every function space formed over their
members, so there the `∀` is a member of `Sort w`'s set. A stage of the cumulative hierarchy does not, and a subject
in type position (`Typ`) may be a `∀` with a body that depends on its variable. What the rules use of a *type* is
that it is one, and that it is a truth value where its sort is zero (λ-congruence and η over a propositional
domain, proof irrelevance). The third clause says that much of every subject; it can be stated on the inferred type
as it stands because the type inferred for a `∀` is a sort syntactically (`infer_pi_inv`), and a sort does not
reduce (`red_sort_inv`). `TypeSem` collects it, and `typeSem_of_infer` proves it from the two premises with which
every rule says "`A` is a type".

No claim speaks of size: that the values of a binder's body lie in one stage holds of every term (`interp_bdd`).
-/

namespace ZfStages
open Fragment
open ZfStages.SetLib

universe u

variable {V : Type u} [SetLib V] {env : Env}

/-- **`Red`'s claim**: on a subject that is not the point, reduction
preserves the invariant and the denotation.  Nothing is claimed of a
proof. -/
def RedSem (m : EnvModel V env) (φ : Name → Nat) (Γ : List Expr) (e e' : Expr) : Prop :=
  ∀ ρ : Nat → V, Sat m.M φ Γ ρ → WellDenoted m.M φ ρ e → interp m.M φ ρ e ≠ pt →
    WellDenoted m.M φ ρ e' ∧ interp m.M φ ρ e = interp m.M φ ρ e'

/-- **`DefEqLams`' claim**: two well-denoted sides have
equal denotations — unconditionally, the point included. -/
def LamsSem (m : EnvModel V env) (φ : Name → Nat) (Γ : List Expr) (a b : Expr) : Prop :=
  ∀ ρ : Nat → V, Sat m.M φ Γ ρ → WellDenoted m.M φ ρ a → WellDenoted m.M φ ρ b →
    interp m.M φ ρ a = interp m.M φ ρ b

/-- **`DefEq`'s claim**: two well-denoted sides that are not the point
have equal denotations.  (Two proofs are the point.) -/
def DefEqSem (m : EnvModel V env) (φ : Name → Nat) (Γ : List Expr) (a b : Expr) : Prop :=
  ∀ ρ : Nat → V, Sat m.M φ Γ ρ → WellDenoted m.M φ ρ a → WellDenoted m.M φ ρ b →
    interp m.M φ ρ a ≠ pt → interp m.M φ ρ b ≠ pt → interp m.M φ ρ a = interp m.M φ ρ b

/-- **`DefEqIn`'s claim**: two well-denoted members of one
well-denoted type have equal denotations — unconditionally, since a
type's members are all the point or none. -/
def DefEqInSem (m : EnvModel V env) (φ : Name → Nat) (Γ : List Expr) (T a b : Expr) : Prop :=
  ∀ ρ : Nat → V, Sat m.M φ Γ ρ → WellDenoted m.M φ ρ T → IsTy (interp m.M φ ρ T) →
    WellDenoted m.M φ ρ a → WellDenoted m.M φ ρ b →
    interp m.M φ ρ a ∈ˢ interp m.M φ ρ T → interp m.M φ ρ b ∈ˢ interp m.M φ ρ T →
    interp m.M φ ρ a = interp m.M φ ρ b

/-- **`Infer`'s claim**, for a subject in type position (`Typ`) in a context of types (`CtxTyp`). -/
structure InferSem (m : EnvModel V env) (φ : Name → Nat) (Γ : List Expr) (e T : Expr) : Prop where
  /-- The term and its type are well-denoted, and the type is a type. -/
  wd : ∀ ρ : Nat → V, Sat m.M φ Γ ρ →
    WellDenoted m.M φ ρ e ∧ WellDenoted m.M φ ρ T ∧ IsTy (interp m.M φ ρ T)
  /-- A term that may stand as a value is a member of its type. -/
  mem : Val e → ∀ ρ : Nat → V, Sat m.M φ Γ ρ → interp m.M φ ρ e ∈ˢ interp m.M φ ρ T
  /-- A term whose type is literally a sort is a type, and a truth value where the sort is zero. -/
  sort : ∀ u, T = .sort u → ∀ ρ : Nat → V, Sat m.M φ Γ ρ →
    IsTy (interp m.M φ ρ e) ∧ (Level.eval φ u = 0 → interp m.M φ ρ e ∈ˢ univ 0)

/-- **What "`A`'s type reduces to `Sort u`" means**, for `A` in type position: `A` is a well-denoted type, a truth
value where `u` is zero, and a member of the sort's set if it may stand as a value. -/
structure TypeSem (m : EnvModel V env) (φ : Name → Nat) (Γ : List Expr) (A : Expr) (u : Level) : Prop where
  /-- Well-denoted. -/
  wd : ∀ ρ : Nat → V, Sat m.M φ Γ ρ → WellDenoted m.M φ ρ A
  /-- A type. -/
  ty : ∀ ρ : Nat → V, Sat m.M φ Γ ρ → IsTy (interp m.M φ ρ A)
  /-- A truth value where the sort is zero. -/
  zero : Level.eval φ u = 0 → ∀ ρ : Nat → V, Sat m.M φ Γ ρ → interp m.M φ ρ A ∈ˢ univ 0
  /-- A member of the sort's set, for a value. -/
  mem : Val A → ∀ ρ : Nat → V, Sat m.M φ Γ ρ → interp m.M φ ρ A ∈ˢ typeU (Level.eval φ u)

variable {m : EnvModel V env} {φ : Name → Nat}

/-- con-leche's claim, in its own shape, for a value. -/
theorem InferSem.val {Γ : List Expr} {e T : Expr} (h : InferSem m φ Γ e T) (hv : Val e) :
    ∀ ρ : Nat → V, Sat m.M φ Γ ρ →
      WellDenoted m.M φ ρ e ∧ WellDenoted m.M φ ρ T ∧ IsTy (interp m.M φ ρ T) ∧
        interp m.M φ ρ e ∈ˢ interp m.M φ ρ T :=
  fun ρ hs => ⟨(h.wd ρ hs).1, (h.wd ρ hs).2.1, (h.wd ρ hs).2.2, h.mem hv ρ hs⟩

/-- **From con-leche's claim**: how every rule but `Infer.pi` proves its case. -/
theorem InferSem.of_val {Γ : List Expr} {e T : Expr}
    (h : ∀ ρ : Nat → V, Sat m.M φ Γ ρ →
      WellDenoted m.M φ ρ e ∧ WellDenoted m.M φ ρ T ∧ IsTy (interp m.M φ ρ T) ∧
        interp m.M φ ρ e ∈ˢ interp m.M φ ρ T) : InferSem m φ Γ e T where
  wd := fun ρ hs => ⟨(h ρ hs).1, (h ρ hs).2.1, (h ρ hs).2.2.1⟩
  mem := fun _ ρ hs => (h ρ hs).2.2.2
  sort := fun u hT ρ hs => by
    subst hT
    exact IsTy_and_zero_of_mem_typeU (h ρ hs).2.2.2

/-- **The combined lemma.** The two premises "`Infer env Γ A S`, `Red env Γ S (.sort u)`" with which every rule
says that `A` is a type, read in the model. For a value this is con-leche's `mem_typeU_of`; for a `∀` the inferred
type is literally a sort (`infer_pi_inv`), a sort does not reduce, and the claim's third clause applies. -/
theorem typeSem_of_infer [LevelOracle] {Γ : List Expr} {A S : Expr} {u : Level} (hA : Typ A)
    (hd : Infer env Γ A S) (hr : Red env Γ S (.sort u))
    (hI : InferSem m φ Γ A S) (hR : RedSem m φ Γ S (.sort u)) : TypeSem m φ Γ A u := by
  have hmem : Val A → ∀ ρ : Nat → V, Sat m.M φ Γ ρ → interp m.M φ ρ A ∈ˢ typeU (Level.eval φ u) := by
    intro hv ρ hs
    obtain ⟨-, hwS, hTS, hm⟩ := hI.val hv ρ hs
    rw [(hR ρ hs hwS hTS.ne_pt).2, interp_sort] at hm
    exact hm
  have hsort : ∀ ρ : Nat → V, Sat m.M φ Γ ρ →
      IsTy (interp m.M φ ρ A) ∧ (Level.eval φ u = 0 → interp m.M φ ρ A ∈ˢ univ 0) := by
    intro ρ hs
    rcases val_or_pi_of_typ hA with hv | ⟨A', B', rfl⟩
    · exact IsTy_and_zero_of_mem_typeU (hmem hv ρ hs)
    · obtain ⟨_, _, u', v', rfl, -⟩ := infer_pi_inv hd
      have he := red_sort_inv hr
      cases he
      exact hI.sort _ rfl ρ hs
  exact ⟨fun ρ hs => (hI.wd ρ hs).1, fun ρ hs => (hsort ρ hs).1, fun h0 ρ hs => (hsort ρ hs).2 h0, hmem⟩

/-- A satisfying environment extends under a binder whose type is a type. -/
theorem TypeSem.sat_cons {Γ : List Expr} {A : Expr} {u : Level} (h : TypeSem m φ Γ A u) {ρ : Nat → V}
    (hs : Sat m.M φ Γ ρ) {x : V} (hx : x ∈ˢ interp m.M φ ρ A) : Sat m.M φ (A :: Γ) (cons x ρ) :=
  (Sat_cons m.M φ).mpr ⟨hs, h.wd ρ hs, h.ty ρ hs, hx⟩

end ZfStages
