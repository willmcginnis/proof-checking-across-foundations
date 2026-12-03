import PM.Replay2
import DerivCert.Formula
import DerivCert.Deriv

/-!
# Fidelity.Translate (derivation-certificates-fidelity)

The link between the subject and the core's mirror, proved rather than read side by side
: a structural translation `tr` of the subject's formulas `PM.F` into the core's
`Formula String`, its inverse `back` (so the two types are in bijection), and

  `thm_iff_deriv : PM.Thm φ ↔ Deriv (tr φ)`

by induction on each derivation, every constructor sent to its namesake. Also `tr_ctx`, the
translation of the subject's context macro `PM.ctx` into the core's `ctxF`, and the two casts
`ofDeriv`, `toDeriv` the re-derivations (Fidelity.Rederive) use: each takes the equation between
a translated subject formula and a certificate's instantiated formula as an argument, which the
re-derivations close by `rfl`.

What a reader checks here: the statements of `tr`, `back`, `thm_iff_deriv` and `tr_ctx`. The
subject's `PM.F` and `PM.Thm` are the subject's own (imported from the source at pin 6b95af9);
the core's `Formula` and `Deriv` are the core's.

As in the core: matches with disjoint, complete rows only, and proofs without `simp`, so nothing
pulls an axiom in (checked by `#print axioms`, FidelityTests/Axioms.lean).
-/

namespace Fidelity
open DerivCert

/-- The subject's formulas into the core's, constructor for constructor. -/
def tr : PM.F → Formula String
  | .var s => .var s
  | .neg p => .neg (tr p)
  | .or p q => .or (tr p) (tr q)

/-- The core's formulas over `String` back into the subject's. -/
def back : Formula String → PM.F
  | .var s => .var s
  | .neg p => .neg (back p)
  | .or p q => .or (back p) (back q)

theorem back_tr : ∀ (φ : PM.F), back (tr φ) = φ
  | .var _ => rfl
  | .neg p =>
    have e := back_tr p
    show PM.F.neg (back (tr p)) = PM.F.neg p by rw [e]
  | .or p q =>
    have e1 := back_tr p
    have e2 := back_tr q
    show PM.F.or (back (tr p)) (back (tr q)) = PM.F.or p q by rw [e1, e2]

theorem tr_back : ∀ (ψ : Formula String), tr (back ψ) = ψ
  | .var _ => rfl
  | .neg p =>
    have e := tr_back p
    show Formula.neg (tr (back p)) = Formula.neg p by rw [e]
  | .or p q =>
    have e1 := tr_back p
    have e2 := tr_back q
    show Formula.or (tr (back p)) (tr (back q)) = Formula.or p q by rw [e1, e2]

/-- A subject derivation translates to a mirror derivation (each `Thm` constructor to its
namesake; `tr (F.imp p q)` is `Formula.imp (tr p) (tr q)` by unfolding). -/
theorem thm_deriv {φ : PM.F} (h : PM.Thm φ) : Deriv (tr φ) := by
  induction h with
  | @mp p q _ _ ih1 ih2 => exact @Deriv.mp String (tr p) (tr q) ih1 ih2
  | taut p => exact Deriv.taut (tr p)
  | add p q => exact Deriv.add (tr p) (tr q)
  | perm p q => exact Deriv.perm (tr p) (tr q)
  | assoc p q r => exact Deriv.assoc (tr p) (tr q) (tr r)
  | sum p q r => exact Deriv.sum (tr p) (tr q) (tr r)

/-- A mirror derivation over `String` translates back to a subject derivation. -/
theorem deriv_thm {ψ : Formula String} (h : Deriv ψ) : PM.Thm (back ψ) := by
  induction h with
  | @mp p q _ _ ih1 ih2 => exact @PM.Thm.mp (back p) (back q) ih1 ih2
  | taut p => exact PM.Thm.taut (back p)
  | add p q => exact PM.Thm.add (back p) (back q)
  | perm p q => exact PM.Thm.perm (back p) (back q)
  | assoc p q r => exact PM.Thm.assoc (back p) (back q) (back r)
  | sum p q r => exact PM.Thm.sum (back p) (back q) (back r)

/-- The mirror is equal in strength to the subject's system. -/
theorem thm_iff_deriv {φ : PM.F} : PM.Thm φ ↔ Deriv (tr φ) :=
  ⟨thm_deriv, fun h => Eq.mp (congrArg PM.Thm (back_tr φ)) (deriv_thm h)⟩

/-- The subject's context macro `PM.ctx` translates to the core's `ctxF`. -/
theorem tr_ctx : ∀ (Γ : List PM.F) (φ : PM.F), tr (PM.ctx Γ φ) = ctxF (Γ.map tr) (tr φ)
  | [], _ => rfl
  | h :: Γ, φ =>
    have e := tr_ctx Γ φ
    show Formula.imp (tr h) (tr (PM.ctx Γ φ)) = Formula.imp (tr h) (ctxF (Γ.map tr) (tr φ)) by rw [e]

/-- From a mirror derivation of `ψ` to the subject theorem `φ`, given `tr φ = ψ`. -/
theorem ofDeriv {ψ : Formula String} {φ : PM.F} (h : Deriv ψ) (e : tr φ = ψ) : PM.Thm φ :=
  thm_iff_deriv.2 (Eq.mpr (congrArg Deriv e) h)

/-- From the subject theorem `φ` to a mirror derivation of `ψ`, given `tr φ = ψ`. -/
theorem toDeriv {φ : PM.F} {ψ : Formula String} (h : PM.Thm φ) (e : tr φ = ψ) : Deriv ψ :=
  Eq.mp (congrArg Deriv e) (thm_iff_deriv.1 h)

end Fidelity
