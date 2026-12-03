/-!
# DerivCert.Formula (derivation-certificates)

The mirror of the subject's formula type `PM.F` (`PM/Basic.lean` at pin 6b95af9), generic in the
atom type: at `α := Nat` it is the swapped export's, at `α := String` the source's.
`imp`, `and`, `iff` and `ctxF` have the subject's bodies (`F.imp`, `F.and`, `F.iff`, `ctx`).
The data types are fixed: the certificates and the fidelity package depend on them.

Also here: substitution of formulas for the letters `var 0, var 1, …` of a `Formula Nat`, and a
`Bool` equality on `Formula Nat` with its correctness lemma.

Every definition in this package is written with matches whose rows are disjoint: no wildcard
that covers some but not all constructors of a position. Such a wildcard is what made an early
trial version of this checker depend on `propext` (measured with Lean 4.36.0 by this project's
build script, not published): the match compiler then builds an auxiliary
`<f>._sparseCasesOn_N`, which tests the constructor index with `Nat.land`; `Nat.land` is
`Nat.bitwise`, defined by well-founded recursion whose termination proof (`Nat.bitwise_rec_lemma`,
through `Nat.div_lt_self`) uses `eq_true`, `eq_false` and `and_self`, which rest on `propext`.
Proofs avoid `simp`, `split`, `unfold` and the equation lemmas: they go by `rfl`, `change`,
`cases` on variables, `subst` and `Eq.mpr`/`congrArg`, so nothing pulls an axiom in.
-/

namespace DerivCert

inductive Formula (α : Type) where
  | var : α → Formula α
  | neg : Formula α → Formula α
  | or  : Formula α → Formula α → Formula α

def Formula.imp {α : Type} (p q : Formula α) : Formula α := .or (.neg p) q
def Formula.and {α : Type} (p q : Formula α) : Formula α := .neg (.or (.neg p) (.neg q))
def Formula.iff {α : Type} (p q : Formula α) : Formula α := Formula.and (Formula.imp p q) (Formula.imp q p)
def ctxF {α : Type} : List (Formula α) → Formula α → Formula α
  | [], φ => φ
  | h :: Γ, φ => Formula.imp h (ctxF Γ φ)

/-- Substitution: the letter `var i` of a `Formula Nat` becomes `σ i`. -/
def Formula.subst {α : Type} (σ : Nat → Formula α) : Formula Nat → Formula α
  | .var n => σ n
  | .neg a => .neg (Formula.subst σ a)
  | .or a b => .or (Formula.subst σ a) (Formula.subst σ b)

/-! ## Small facts about `Bool` and `Option`, proved without axioms -/

theorem ff_ne_tt : false ≠ true := fun h => Bool.noConfusion h

theorem none_ne_some {β : Type} (x : β) : (none : Option β) ≠ some x := fun h =>
  have k : ∀ o : Option β, none = o → o.isNone = true := fun o e => by subst e; rfl
  absurd (k (some x) h : false = true) ff_ne_tt

theorem and_left : ∀ {x y : Bool}, (x && y) = true → x = true
  | true, _, _ => rfl
  | false, _, h => absurd (h : false = true) ff_ne_tt

theorem and_right : ∀ {x y : Bool}, (x && y) = true → y = true
  | true, _, h => h
  | false, _, h => absurd (h : false = true) ff_ne_tt

/-! ## `Bool` equality on `Formula Nat` -/

theorem natBeq_sound : ∀ (a b : Nat), Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => absurd (h : false = true) ff_ne_tt
  | _ + 1, 0, h => absurd (h : false = true) ff_ne_tt
  | a + 1, b + 1, h => congrArg Nat.succ (natBeq_sound a b h)

theorem natBeq_refl : ∀ (a : Nat), Nat.beq a a = true
  | 0 => rfl
  | a + 1 => natBeq_refl a

/-- Structural equality as a plain `Bool` function, every pair of constructors written out. -/
def Formula.beq : Formula Nat → Formula Nat → Bool
  | .var a, .var b => Nat.beq a b
  | .var _, .neg _ => false
  | .var _, .or _ _ => false
  | .neg _, .var _ => false
  | .neg a, .neg b => Formula.beq a b
  | .neg _, .or _ _ => false
  | .or _ _, .var _ => false
  | .or _ _, .neg _ => false
  | .or a b, .or c d => Formula.beq a c && Formula.beq b d

theorem Formula.beq_sound' : ∀ (a b : Formula Nat), Formula.beq a b = true → a = b
  | .var a, .var b, h => congrArg Formula.var (natBeq_sound a b h)
  | .var _, .neg _, h => absurd (h : false = true) ff_ne_tt
  | .var _, .or _ _, h => absurd (h : false = true) ff_ne_tt
  | .neg _, .var _, h => absurd (h : false = true) ff_ne_tt
  | .neg a, .neg b, h => congrArg Formula.neg (Formula.beq_sound' a b h)
  | .neg _, .or _ _, h => absurd (h : false = true) ff_ne_tt
  | .or _ _, .var _, h => absurd (h : false = true) ff_ne_tt
  | .or _ _, .neg _, h => absurd (h : false = true) ff_ne_tt
  | .or a b, .or c d, h =>
    have h' : (Formula.beq a c && Formula.beq b d) = true := h
    have e1 : a = c := Formula.beq_sound' a c (and_left h')
    have e2 : b = d := Formula.beq_sound' b d (and_right h')
    by subst e1; subst e2; rfl

theorem Formula.beq_sound {a b : Formula Nat} (h : Formula.beq a b = true) : a = b :=
  Formula.beq_sound' a b h

theorem Formula.beq_refl : ∀ (a : Formula Nat), Formula.beq a a = true
  | .var n => natBeq_refl n
  | .neg a => Formula.beq_refl a
  | .or a b =>
    have e1 := Formula.beq_refl a
    have e2 := Formula.beq_refl b
    show (Formula.beq a a && Formula.beq b b) = true by rw [e1, e2]; rfl

/-- The correctness lemma of the `Bool` equality. -/
theorem Formula.beq_iff {a b : Formula Nat} : Formula.beq a b = true ↔ a = b :=
  ⟨Formula.beq_sound, fun h => by subst h; exact Formula.beq_refl a⟩

/-! ## Substitution lemmas -/

theorem Formula.subst_imp {α : Type} (σ : Nat → Formula α) (a b : Formula Nat) :
    (Formula.imp a b).subst σ = Formula.imp (a.subst σ) (b.subst σ) := rfl

theorem Formula.subst_and {α : Type} (σ : Nat → Formula α) (a b : Formula Nat) :
    (Formula.and a b).subst σ = Formula.and (a.subst σ) (b.subst σ) := rfl

theorem Formula.subst_iff {α : Type} (σ : Nat → Formula α) (a b : Formula Nat) :
    (Formula.iff a b).subst σ = Formula.iff (a.subst σ) (b.subst σ) := rfl

/-- Substituting twice is substituting once, by the composed substitution. -/
theorem Formula.subst_subst {α : Type} (τ : Nat → Formula α) (σ : Nat → Formula Nat) :
    ∀ (f : Formula Nat), (f.subst σ).subst τ = f.subst (fun i => (σ i).subst τ)
  | .var _ => rfl
  | .neg a =>
    have e := Formula.subst_subst τ σ a
    show Formula.neg ((a.subst σ).subst τ) = Formula.neg (a.subst (fun i => (σ i).subst τ)) by rw [e]
  | .or a b =>
    have e1 := Formula.subst_subst τ σ a
    have e2 := Formula.subst_subst τ σ b
    show Formula.or ((a.subst σ).subst τ) ((b.subst σ).subst τ)
        = Formula.or (a.subst (fun i => (σ i).subst τ)) (b.subst (fun i => (σ i).subst τ)) by rw [e1, e2]

theorem ctxF_subst {α : Type} (σ : Nat → Formula α) (φ : Formula Nat) :
    ∀ (Γ : List (Formula Nat)), (ctxF Γ φ).subst σ = ctxF (Γ.map (Formula.subst σ)) (φ.subst σ)
  | [] => rfl
  | h :: Γ =>
    have e := ctxF_subst σ φ Γ
    show Formula.imp (h.subst σ) ((ctxF Γ φ).subst σ)
        = Formula.imp (h.subst σ) (ctxF (Γ.map (Formula.subst σ)) (φ.subst σ)) by rw [e]

end DerivCert
