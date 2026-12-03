import PM.Found9.Star9
import Star9Cert.Syntax
import DerivCert.Cert

/-!
# Star9Fidelity.Den (star9-certificates-fidelity)

The interpretation of the ✱9 core's formulas `Star9Cert.Fm` into the subject's propositions
`PM.F9.PF V`, and the
pointwise relation `PEq` (written `≈`) between `PF V` values.

- `Rho V τ`: an assignment of the letters of a formula: proposition letters ↦ `EF V`, function
  letters ↦ `V τ → EF V`, real variables ↦ `Option (V τ)`. `Rho.ofLists` builds one from three
  lists (index k ↦ the k-th element; past the end: `EF.atom "" []`, `fun _ => EF.atom "" []`,
  `none`).
- `Env V τ`: the values of the bound (apparent) variables, by de Bruijn index; `noEnv` has none,
  `cons v env` puts `v` at index 0.
- `den ρ env : Fm → PF V`: by structure; `all φ ↦ .all fun v => den ρ (cons v env) φ`; a variable
  with no value makes `ap k t` denote `EF.atom "" []`.
- `PEq X Y`: same constructors, the functions under `all`/`ex` pointwise related, at the same type.
  It stands in for equality of `PF` values under binders, which would need `funext`.

Proof style as DerivCert/Formula.lean's header: matches with disjoint rows only; no `simp`,
`split`, `unfold` or equation lemmas.
-/

namespace Star9Fidelity
open PM PM.F9 Star9Cert

/-- An assignment of a formula's letters at the type `τ`. -/
structure Rho (V : Ty → Type) (τ : Ty) where
  props : Nat → EF V
  funs : Nat → V τ → EF V
  vars : Nat → Option (V τ)

/-- The `n`-th element of a list, if any. -/
def optGet {β : Type} : List β → Nat → Option β
  | [], _ => none
  | b :: _, 0 => some b
  | _ :: l, n + 1 => optGet l n

/-- The assignment given by three lists: letter k ↦ the k-th element of its list. -/
def Rho.ofLists {V : Ty → Type} {τ : Ty} (ps : List (EF V)) (fs : List (V τ → EF V))
    (xs : List (V τ)) : Rho V τ :=
  ⟨fun k => DerivCert.listGetD ps k (EF.atom "" []),
   fun k => DerivCert.listGetD fs k (fun _ => EF.atom "" []),
   fun k => optGet xs k⟩

/-- `true` exactly for `some _`. -/
def isSomeB {β : Type} : Option β → Bool
  | some _ => true
  | none => false

/-- Every variable listed in `Γ` has a value under `ρ`. -/
def allSome {V : Ty → Type} {τ : Ty} (ρ : Rho V τ) : List Nat → Bool
  | [] => true
  | n :: l => isSomeB (ρ.vars n) && allSome ρ l

/-- `t` or `f`, by a Boolean. -/
def selB {β : Type} (b : Bool) (t f : β) : β :=
  match b with
  | true => t
  | false => f

/-- `ρ` with the variable `z` given the value `v`. -/
def Rho.upd {V : Ty → Type} {τ : Ty} (ρ : Rho V τ) (z : Nat) (v : V τ) : Rho V τ :=
  ⟨ρ.props, ρ.funs, fun n => selB (Nat.beq n z) (some v) (ρ.vars n)⟩

/-- Values of the bound variables, by de Bruijn index. -/
abbrev Env (V : Ty → Type) (τ : Ty) : Type := Nat → Option (V τ)

/-- No bound variable has a value. -/
def noEnv {V : Ty → Type} {τ : Ty} : Env V τ := fun _ => none

/-- `v` at index 0, the rest shifted up by one. -/
def cons {V : Ty → Type} {τ : Ty} (v : V τ) (env : Env V τ) : Env V τ := fun i =>
  match i with
  | 0 => some v
  | j + 1 => env j

/-- The value of a term. -/
def denTm {V : Ty → Type} {τ : Ty} (ρ : Rho V τ) (env : Env V τ) : Tm → Option (V τ)
  | .fv n => ρ.vars n
  | .bv i => env i

/-- A function letter applied to a value, or `EF.atom "" []` when there is none. -/
def denAp {V : Ty → Type} {τ : Ty} (f : V τ → EF V) : Option (V τ) → EF V
  | some v => f v
  | none => EF.atom "" []

/-- The elementary proposition a matrix denotes. -/
def denMx {V : Ty → Type} {τ : Ty} (ρ : Rho V τ) (env : Env V τ) : Mx → EF V
  | .lt k => ρ.props k
  | .ap k t => denAp (ρ.funs k) (denTm ρ env t)
  | .neg a => .neg (denMx ρ env a)
  | .or a b => .or (denMx ρ env a) (denMx ρ env b)

/-- The proposition a formula denotes. -/
def den {V : Ty → Type} {τ : Ty} (ρ : Rho V τ) (env : Env V τ) : Fm → PF V
  | .el m => .el (denMx ρ env m)
  | .all φ => .all (τ := τ) fun v => den ρ (cons v env) φ
  | .ex φ => .ex (τ := τ) fun v => den ρ (cons v env) φ

/-! ## The pointwise relation -/

/-- `PEq X Y`: X and Y have the same constructors, the same elementary parts, and functions
under `all`/`ex` (at the same type) pointwise related. -/
inductive PEq {V : Ty → Type} : PF V → PF V → Prop where
  | el (e : EF V) : PEq (.el e) (.el e)
  | all {σ : Ty} {f g : V σ → PF V} : (∀ v, PEq (f v) (g v)) → PEq (.all f) (.all g)
  | ex {σ : Ty} {f g : V σ → PF V} : (∀ v, PEq (f v) (g v)) → PEq (.ex f) (.ex g)

/-- `X ≈ Y` is `PEq X Y`. -/
instance {V : Ty → Type} : HasEquiv (PF V) := ⟨PEq⟩

section
variable {V : Ty → Type}

theorem PEq.refl : ∀ X : PF V, PEq X X
  | .el e => .el e
  | .all f => .all fun v => PEq.refl (f v)
  | .ex f => .ex fun v => PEq.refl (f v)

theorem PEq.symm {X Y : PF V} (h : PEq X Y) : PEq Y X := by
  induction h with
  | el e => exact .el e
  | all _ ih => exact .all fun v => ih v
  | ex _ ih => exact .ex fun v => ih v

theorem PEq.trans' {X Y : PF V} (h1 : PEq X Y) : ∀ {Z : PF V}, PEq Y Z → PEq X Z := by
  induction h1 with
  | el e => intro Z h2; exact h2
  | all _ ih =>
    intro Z h2
    cases h2 with
    | all h => exact .all fun v => ih v (h v)
  | ex _ ih =>
    intro Z h2
    cases h2 with
    | ex h => exact .ex fun v => ih v (h v)

theorem PEq.trans {X Y Z : PF V} (h1 : PEq X Y) (h2 : PEq Y Z) : PEq X Z := PEq.trans' h1 h2

theorem PEq.ofEq {a b : EF V} (e : a = b) : PEq (.el a) (.el b) := by
  subst e
  exact PEq.el a

/-- Congruence for `PF.neg` (✱9·01, ✱9·02). -/
theorem PEq.neg {X Y : PF V} (h : PEq X Y) : PEq (PF.neg X) (PF.neg Y) := by
  induction h with
  | el e => exact .el _
  | all _ ih => exact .ex fun v => ih v
  | ex _ ih => exact .all fun v => ih v

/-- Congruence for `PF.orEl a` (✱9·04, ✱9·06). -/
theorem PEq.orEl (a : EF V) {X Y : PF V} (h : PEq X Y) : PEq (PF.orEl a X) (PF.orEl a Y) := by
  induction h with
  | el e => exact .el _
  | all _ ih => exact .all fun v => ih v
  | ex _ ih => exact .ex fun v => ih v

/-- Congruence for `PF.orPrinted` (✱9·03–✱9·08 as printed). -/
theorem PEq.orPrinted' {X X' : PF V} (h1 : PEq X X') :
    ∀ {Y Y' : PF V}, PEq Y Y' → PEq (PF.orPrinted X Y) (PF.orPrinted X' Y') := by
  induction h1 with
  | el e => intro Y Y' h2; exact PEq.orEl e h2
  | all _ ih =>
    intro Y Y' h2
    cases h2 with
    | el b => exact .all fun v => ih v (PEq.el b)
    | all h => exact .all fun v => ih v (PEq.all h)
    | ex h => exact .all fun x => .ex fun y => ih x (h y)
  | ex _ ih =>
    intro Y Y' h2
    cases h2 with
    | el b => exact .ex fun v => ih v (PEq.el b)
    | ex h => exact .ex fun v => ih v (PEq.ex h)
    | all h => exact .all fun x => .ex fun y => ih y (h x)

theorem PEq.orPrinted {X X' Y Y' : PF V} (h1 : PEq X X') (h2 : PEq Y Y') :
    PEq (PF.orPrinted X Y) (PF.orPrinted X' Y') := PEq.orPrinted' h1 h2

end

end Star9Fidelity
