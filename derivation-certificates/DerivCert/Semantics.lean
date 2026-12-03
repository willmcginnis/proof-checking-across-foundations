import DerivCert.Deriv

/-!
# DerivCert.Semantics (derivation-certificates)

Two-valued soundness of `Deriv`: every derivable formula is true under every
assignment of truth values to its atoms. Hence no atom is derivable (`not_deriv_var`), so no
library that `check` accepts can hold an entry with no premises whose goal is `var 0`
(`check_sound` would make it derivable).
-/

namespace DerivCert

/-- Truth value under an assignment `v` (`neg` is `!`, `or` is `||`). -/
def Formula.eval {α : Type} (v : α → Bool) : Formula α → Bool
  | .var a => v a
  | .neg p => !(Formula.eval v p)
  | .or p q => Formula.eval v p || Formula.eval v q

theorem b_mp : ∀ (a b : Bool), a = true → (!a || b) = true → b = true
  | true, _, _, h => h
  | false, _, h, _ => absurd h ff_ne_tt

theorem b_taut (a : Bool) : (!(a || a) || a) = true := by cases a <;> rfl
theorem b_add (a b : Bool) : (!b || (a || b)) = true := by cases a <;> cases b <;> rfl
theorem b_perm (a b : Bool) : (!(a || b) || (b || a)) = true := by cases a <;> cases b <;> rfl
theorem b_assoc (a b c : Bool) : (!(a || (b || c)) || (b || (a || c))) = true := by
  cases a <;> cases b <;> cases c <;> rfl
theorem b_sum (a b c : Bool) : (!(!b || c) || (!(a || b) || (a || c))) = true := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Two-valued soundness of `Deriv`. -/
theorem deriv_sound_eval {α : Type} {φ : Formula α} (h : Deriv φ) (v : α → Bool) : φ.eval v = true := by
  induction h with
  | @mp p q _ _ ih1 ih2 => exact b_mp (p.eval v) (q.eval v) ih1 ih2
  | taut p => exact b_taut (p.eval v)
  | add p q => exact b_add (p.eval v) (q.eval v)
  | perm p q => exact b_perm (p.eval v) (q.eval v)
  | assoc p q r => exact b_assoc (p.eval v) (q.eval v) (r.eval v)
  | sum p q r => exact b_sum (p.eval v) (q.eval v) (r.eval v)

theorem not_deriv_var {α} (a : α) : ¬ Deriv (Formula.var a) := fun h =>
  absurd (deriv_sound_eval h (fun _ => false) : false = true) ff_ne_tt

end DerivCert
