import DerivCert.Formula

/-!
# DerivCert.Deriv (derivation-certificates)

`Deriv` mirrors the subject's `PM.Thm` (`PM/Basic.lean` at pin 6b95af9)
constructor for constructor: the same names, binder order, implicitness and conclusions, with
`F.imp` replaced by `Formula.imp`. A unary predicate: modus ponens and five axiom schemes.

```
inductive Thm : F → Prop where
  | mp    {p q : F} : Thm p → Thm (F.imp p q) → Thm q                                  -- ✱1·1
  | taut  (p : F)       : Thm (F.imp (.or p p) p)                                      -- ✱1·2
  | add   (p q : F)     : Thm (F.imp q (.or p q))                                      -- ✱1·3
  | perm  (p q : F)     : Thm (F.imp (.or p q) (.or q p))                              -- ✱1·4
  | assoc (p q r : F)   : Thm (F.imp (.or p (.or q r)) (.or q (.or p r)))              -- ✱1·5
  | sum   (p q r : F)   : Thm (F.imp (F.imp q r) (F.imp (.or p q) (.or p r)))          -- ✱1·6
```
-/

namespace DerivCert

inductive Deriv {α : Type} : Formula α → Prop where
  | mp    {p q : Formula α} : Deriv p → Deriv (Formula.imp p q) → Deriv q                                -- ✱1·1
  | taut  (p : Formula α)       : Deriv (Formula.imp (.or p p) p)                                      -- ✱1·2
  | add   (p q : Formula α)     : Deriv (Formula.imp q (.or p q))                                      -- ✱1·3
  | perm  (p q : Formula α)     : Deriv (Formula.imp (.or p q) (.or q p))                              -- ✱1·4
  | assoc (p q r : Formula α)   : Deriv (Formula.imp (.or p (.or q r)) (.or q (.or p r)))              -- ✱1·5
  | sum   (p q r : Formula α)   : Deriv (Formula.imp (Formula.imp q r) (Formula.imp (.or p q) (.or p r)))  -- ✱1·6

/-- `Deriv` is closed under substitution: each axiom scheme is, and `imp` commutes with `subst`
by definition. -/
theorem Deriv.subst {α : Type} (σ : Nat → Formula α) {φ : Formula Nat} (h : Deriv φ) :
    Deriv (φ.subst σ) := by
  induction h with
  | @mp p q _ _ ih1 ih2 => exact @Deriv.mp α (p.subst σ) (q.subst σ) ih1 ih2
  | taut p => exact Deriv.taut (p.subst σ)
  | add p q => exact Deriv.add (p.subst σ) (q.subst σ)
  | perm p q => exact Deriv.perm (p.subst σ) (q.subst σ)
  | assoc p q r => exact Deriv.assoc (p.subst σ) (q.subst σ) (r.subst σ)
  | sum p q r => exact Deriv.sum (p.subst σ) (q.subst σ) (r.subst σ)

end DerivCert
