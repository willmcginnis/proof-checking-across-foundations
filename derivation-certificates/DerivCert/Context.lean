import DerivCert.Closed

/-!
# DerivCert.Context (derivation-certificates)

The subject's two context-general theorems, stated over `Deriv` with `ctxF` (the
mirror of the subject's `ctx`) and proved by hand, by induction on the context, from closed
theorems of the library. They have no certificate: they are about every context. The subject's
own statements and proofs (`PM/Derived.lean` at pin 6b95af9, quoted):

```
theorem dist (Γ : List F) (a b : F) : Thm (imp (ctx Γ (imp a b)) (imp (ctx Γ a) (ctx Γ b))) := by
  induction Γ with
  | nil => exact t2_08 _
  | cons g Γ ih => exact syl (Thm.mp ih (t2_05 g _ _)) (pm2_77 g _ _)

theorem self_ctx (Γ : List F) (φ : F) : Thm (imp φ (ctx Γ φ)) := by
  induction Γ with
  | nil => exact t2_08 φ
  | cons g Γ ih => exact syl ih (t2_02 g _)
```

The proofs below follow them step for step, with the closed theorems `Closed.PM.t2_08`,
`Closed.PM.t2_05`, `Closed.PM.pm2_77`, `Closed.PM.t2_02` and `Closed.PM.syl` in place of the
subject's. Nothing in the library refers to these two theorems (this file is built after it).
-/

namespace DerivCert

/-- Distribution of a context over an implication (the subject's `Pf.dist`). -/
theorem deriv_dist {α : Type} (Γ : List (Formula α)) (a b : Formula α) :
    Deriv (Formula.imp (ctxF Γ (Formula.imp a b)) (Formula.imp (ctxF Γ a) (ctxF Γ b))) := by
  induction Γ with
  | nil => exact Closed.PM.t2_08 (Formula.imp a b)
  | cons g Γ ih =>
    exact Closed.PM.syl _ _ _
      (Deriv.mp ih (Closed.PM.t2_05 g (ctxF Γ (Formula.imp a b)) (Formula.imp (ctxF Γ a) (ctxF Γ b))))
      (Closed.PM.pm2_77 g (ctxF Γ a) (ctxF Γ b))

/-- A formula implies itself under any context (the subject's `Pf.self_ctx`). -/
theorem deriv_self_ctx {α : Type} (Γ : List (Formula α)) (φ : Formula α) :
    Deriv (Formula.imp φ (ctxF Γ φ)) := by
  induction Γ with
  | nil => exact Closed.PM.t2_08 φ
  | cons g Γ ih => exact Closed.PM.syl _ _ _ ih (Closed.PM.t2_02 g (ctxF Γ φ))

end DerivCert
