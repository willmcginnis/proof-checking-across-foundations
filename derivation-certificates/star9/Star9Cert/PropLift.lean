import Star9Cert.Deriv9
import DerivCert.Deriv

/-!
# Star9Cert.PropLift (star9-certificates)

The bridge from the propositional core `DerivCert` to `Deriv9`:

- `toMx`: a propositional formula over elementary matrices (`DerivCert.Formula Mx`) read as one
  elementary matrix;
- `propInstF g f`: the letters `var i` of a `DerivCert.Formula Nat` replaced by the matrices `g i`;
  `propInst σ` is the certificate form, letter `i` ↦ `listGetD σ i (.lt i)`;
- `deriv_lift`: every `DerivCert.Deriv` derivation at atom type `Mx` lifts to `Deriv9` in any
  context (the subject's `elift`, by induction);
- the two equations `prop` lines need in Sound.lean: `toMx_subst_var` and `propInstF_subst`.

`Mx.ren_id` (renaming by the identity changes nothing) gives `imp_el`: the printed reading's
implication between two elementary propositions is the elementary implication.
-/

namespace Star9Cert

/-- A propositional formula over elementary matrices, read as one elementary matrix. -/
def toMx : DerivCert.Formula Mx → Mx
  | .var m => m
  | .neg a => .neg (toMx a)
  | .or a b => .or (toMx a) (toMx b)

/-- The letters `var i` of a propositional formula replaced by the matrices `g i`. -/
def propInstF (g : Nat → Mx) : DerivCert.Formula Nat → Mx
  | .var i => g i
  | .neg a => .neg (propInstF g a)
  | .or a b => .or (propInstF g a) (propInstF g b)

/-- A `prop` step's instantiation: letter `i` ↦ `listGetD σ i (.lt i)`. -/
def propInst (σ : List Mx) (f : DerivCert.Formula Nat) : Mx :=
  propInstF (fun i => DerivCert.listGetD σ i (.lt i)) f

/-! ## Renaming by the identity -/

theorem Tm.ren_ext_id {f : Nat → Nat} (hf : ∀ i, f i = i) : ∀ (t : Tm), t.ren f = t
  | .fv _ => rfl
  | .bv i => congrArg Tm.bv (hf i)

theorem Mx.ren_ext_id {f : Nat → Nat} (hf : ∀ i, f i = i) : ∀ (m : Mx), m.ren f = m
  | .lt _ => rfl
  | .ap k t => congrArg (Mx.ap k) (Tm.ren_ext_id hf t)
  | .neg a => congrArg Mx.neg (Mx.ren_ext_id hf a)
  | .or a b =>
    have e1 := Mx.ren_ext_id hf a
    have e2 := Mx.ren_ext_id hf b
    show Mx.or (a.ren f) (b.ren f) = Mx.or a b by rw [e1, e2]

theorem up_ext_id {f : Nat → Nat} (hf : ∀ i, f i = i) : ∀ i, up f i = i
  | 0 => rfl
  | i + 1 => congrArg Nat.succ (hf i)

theorem Fm.ren_ext_id : ∀ (f : Nat → Nat), (∀ i, f i = i) → ∀ (φ : Fm), φ.ren f = φ
  | _, hf, .el m => congrArg Fm.el (Mx.ren_ext_id hf m)
  | f, hf, .all φ => congrArg Fm.all (Fm.ren_ext_id (up f) (up_ext_id hf) φ)
  | f, hf, .ex φ => congrArg Fm.ex (Fm.ren_ext_id (up f) (up_ext_id hf) φ)

/-- Renaming a matrix by the identity changes nothing. -/
theorem Mx.ren_id (m : Mx) : m.ren (fun i => i) = m := Mx.ren_ext_id (fun _ => rfl) m

/-- Renaming a proposition by the identity changes nothing. -/
theorem Fm.ren_id (φ : Fm) : φ.ren (fun i => i) = φ := Fm.ren_ext_id (fun i => i) (fun _ => rfl) φ

/-- The printed implication between elementary propositions is the elementary implication. -/
theorem imp_el (a b : Mx) : (Fm.el a).imp (Fm.el b) = Fm.el (.or (.neg a) b) :=
  have e1 := Mx.ren_id (Mx.neg a)
  have e2 := Mx.ren_id b
  show Fm.el (.or ((Mx.neg a).ren (fun i => i)) (b.ren (fun i => i))) = Fm.el (.or (.neg a) b) by
    rw [e1, e2]

/-! ## The lift -/

/-- Every propositional derivation at atom type `Mx` is a `Deriv9` derivation of its matrix, in
any context. -/
theorem deriv_lift {Γ : List Nat} {ψ : DerivCert.Formula Mx} (h : DerivCert.Deriv ψ) :
    Deriv9 Γ (.el (toMx ψ)) := by
  induction h with
  | @mp p q _ _ ih1 ih2 =>
    have h2 : Deriv9 Γ ((Fm.el (toMx p)).imp (.el (toMx q))) :=
      Eq.mpr (congrArg (Deriv9 Γ) (imp_el (toMx p) (toMx q))) ih2
    exact Deriv9.mp ih1 h2
  | taut p => exact Deriv9.taut (toMx p)
  | add p q => exact Deriv9.add (toMx p) (toMx q)
  | perm p q => exact Deriv9.perm (toMx p) (toMx q)
  | assoc p q r => exact Deriv9.assoc (toMx p) (toMx q) (toMx r)
  | sum p q r => exact Deriv9.sum (toMx p) (toMx q) (toMx r)

/-! ## Equations for `prop` lines -/

/-- Substituting letters by single matrices, then reading as a matrix, is `propInstF`. -/
theorem toMx_subst_var (g : Nat → Mx) :
    ∀ (f : DerivCert.Formula Nat), toMx (f.subst (fun i => .var (g i))) = propInstF g f
  | .var _ => rfl
  | .neg a => congrArg Mx.neg (toMx_subst_var g a)
  | .or a b =>
    have e1 := toMx_subst_var g a
    have e2 := toMx_subst_var g b
    show Mx.or (toMx (a.subst (fun i => .var (g i)))) (toMx (b.subst (fun i => .var (g i))))
        = Mx.or (propInstF g a) (propInstF g b) by rw [e1, e2]

/-- A substitution of ✱9 commutes with `propInstF`. -/
theorem propInstF_subst (σ : Subst) (g : Nat → Mx) :
    ∀ (f : DerivCert.Formula Nat), (propInstF g f).subst σ = propInstF (fun i => (g i).subst σ) f
  | .var _ => rfl
  | .neg a => congrArg Mx.neg (propInstF_subst σ g a)
  | .or a b =>
    have e1 := propInstF_subst σ g a
    have e2 := propInstF_subst σ g b
    show Mx.or ((propInstF g a).subst σ) ((propInstF g b).subst σ)
        = Mx.or (propInstF (fun i => (g i).subst σ) a) (propInstF (fun i => (g i).subst σ) b) by rw [e1, e2]

end Star9Cert
