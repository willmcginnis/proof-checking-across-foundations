import DerivCert.Cert

/-!
# Star9Cert.Syntax (star9-certificates)

The locally nameless syntax of ✱9 (the design record fixes it; not published):
terms (`Tm`: real variables by
name, apparent variables by de Bruijn index), elementary matrices (`Mx`), propositions (`Fm`);
renaming, the printed reading's defined signs (`Fm.neg`, `orElR`, `orR`, `Fm.or`, `Fm.imp`) as
computed functions; opening a body at a variable (`openAt`, `inst`); local closure (`lcAt`);
occurrence of a real variable (`hasFv`); substitutions (`Subst`, `subst`, `Subst.WF`,
`Subst.id`, the certificate form `SubstD`); list membership `memB`; boolean equalities with their
soundness lemmas.

As in `DerivCert` (Formula.lean's header): every match has disjoint rows (no wildcard covering
some but not all constructors of a position), and proofs avoid `simp`, `split`, `unfold` and
equation lemmas, so that nothing pulls in an axiom.
-/

namespace Star9Cert

inductive Tm where
  | fv : Nat → Tm          -- a real (free) variable, by name
  | bv : Nat → Tm          -- an apparent (bound) variable, by de Bruijn index

inductive Mx where         -- elementary matrices
  | lt  : Nat → Mx         -- proposition letter k (the subject's p, q, r : EF V)
  | ap  : Nat → Tm → Mx    -- function letter k at a variable (the subject's φx, φ : V τ → EF V)
  | neg : Mx → Mx
  | or  : Mx → Mx → Mx

def Mx.imp (p q : Mx) : Mx := .or (.neg p) q                      -- ✱1·01, as EF.imp

inductive Fm where         -- propositions of ✱9
  | el  : Mx → Fm
  | all : Fm → Fm          -- body: index 0 is the bound variable
  | ex  : Fm → Fm

def up (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => f i + 1

def Tm.ren (f : Nat → Nat) : Tm → Tm
  | .fv n => .fv n
  | .bv i => .bv (f i)
def Mx.ren (f : Nat → Nat) : Mx → Mx
  | .lt k => .lt k
  | .ap k t => .ap k (t.ren f)
  | .neg a => .neg (a.ren f)
  | .or a b => .or (a.ren f) (b.ren f)
def Fm.ren (f : Nat → Nat) : Fm → Fm
  | .el m => .el (m.ren f)
  | .all φ => .all (φ.ren (up f))
  | .ex φ => .ex (φ.ren (up f))

def Fm.neg : Fm → Fm                                               -- ✱9·01, ✱9·02 (PF.neg)
  | .el m => .el (.neg m)
  | .all φ => .ex φ.neg
  | .ex φ => .all φ.neg

/-- `PF.orEl a (q renamed by s)`: ✱9·04, ✱9·06. -/
def orElR (a : Mx) (s : Nat → Nat) : Fm → Fm
  | .el b => .el (.or a (b.ren s))
  | .all ψ => .all (orElR (a.ren Nat.succ) (up s) ψ)
  | .ex ψ => .ex (orElR (a.ren Nat.succ) (up s) ψ)

/-- `PF.orPrinted (p renamed by s1) (q renamed by s2)`: ✱9·03–✱9·08 as printed (reading A). -/
def orR (s1 s2 : Nat → Nat) : Fm → Fm → Fm
  | .el a, q => orElR (a.ren s1) s2 q
  | .all φ, .el b => .all (orR (up s1) (fun i => s2 i + 1) φ (.el b))                 -- ✱9·03
  | .all φ, .all ψ => .all (orR (up s1) (fun i => s2 i + 1) φ (.all ψ))               -- ✱9·03 repeated
  | .all φ, .ex ψ => .all (.ex (orR (fun i => up s1 i + 1) (up (fun i => s2 i + 1)) φ ψ))  -- ✱9·07
  | .ex ψ, .el b => .ex (orR (up s1) (fun i => s2 i + 1) ψ (.el b))                   -- ✱9·05
  | .ex ψ, .ex χ => .ex (orR (up s1) (fun i => s2 i + 1) ψ (.ex χ))                   -- ✱9·05 repeated
  | .ex ψ, .all φ => .all (.ex (orR (up (fun i => s1 i + 1)) (fun i => up s2 i + 1) ψ φ))  -- ✱9·08

def Fm.or (p q : Fm) : Fm := orR (fun i => i) (fun i => i) p q      -- Reading.printed.or
def Fm.imp (p q : Fm) : Fm := Fm.or p.neg q                         -- Reading.printed.imp (✱1·01)

def Tm.openAt (d : Nat) (u : Tm) : Tm → Tm
  | .fv n => .fv n
  | .bv i => match Nat.beq i d with
    | true => u
    | false => .bv i
def Mx.openAt (d : Nat) (u : Tm) : Mx → Mx
  | .lt k => .lt k
  | .ap k t => .ap k (Tm.openAt d u t)    -- explicit: `t.openAt d u` would put t in u's place (the first explicit Tm argument)
  | .neg a => .neg (a.openAt d u)
  | .or a b => .or (a.openAt d u) (b.openAt d u)
def Fm.openAt (d : Nat) (u : Tm) : Fm → Fm
  | .el m => .el (m.openAt d u)
  | .all φ => .all (φ.openAt (d + 1) u)
  | .ex φ => .ex (φ.openAt (d + 1) u)
def Fm.inst (φ : Fm) (x : Nat) : Fm := φ.openAt 0 (.fv x)          -- φx, for a body φ

def Tm.lcAt (k : Nat) : Tm → Bool
  | .fv _ => true
  | .bv i => Nat.blt i k
def Mx.lcAt (k : Nat) : Mx → Bool
  | .lt _ => true
  | .ap _ t => t.lcAt k
  | .neg a => a.lcAt k
  | .or a b => a.lcAt k && b.lcAt k
def Fm.lcAt (k : Nat) : Fm → Bool
  | .el m => m.lcAt k
  | .all φ => φ.lcAt (k + 1)
  | .ex φ => φ.lcAt (k + 1)
def Tm.hasFv (z : Nat) : Tm → Bool
  | .fv n => Nat.beq n z
  | .bv _ => false
def Mx.hasFv (z : Nat) : Mx → Bool
  | .lt _ => false
  | .ap _ t => t.hasFv z
  | .neg a => a.hasFv z
  | .or a b => a.hasFv z || b.hasFv z
def Fm.hasFv (z : Nat) : Fm → Bool
  | .el m => m.hasFv z
  | .all φ => φ.hasFv z
  | .ex φ => φ.hasFv z

structure Subst where
  props : Nat → Mx         -- proposition letter k ↦ a matrix with no bound index
  funs  : Nat → Mx         -- function letter k ↦ a body whose only bound index is 0
  vars  : Nat → Nat        -- real variable n ↦ real variable
def Tm.subst (σ : Subst) : Tm → Tm
  | .fv n => .fv (σ.vars n)
  | .bv i => .bv i
def Mx.subst (σ : Subst) : Mx → Mx
  | .lt k => σ.props k
  | .ap k t => (σ.funs k).openAt 0 (t.subst σ)
  | .neg a => .neg (a.subst σ)
  | .or a b => .or (a.subst σ) (b.subst σ)
def Fm.subst (σ : Subst) : Fm → Fm                    -- no shifting: images have no free index
  | .el m => .el (m.subst σ)
  | .all φ => .all (φ.subst σ)
  | .ex φ => .ex (φ.subst σ)
def Subst.WF (σ : Subst) : Prop := ∀ k, (σ.props k).lcAt 0 = true ∧ (σ.funs k).lcAt 1 = true
def Subst.id : Subst := ⟨.lt, fun k => .ap k (.bv 0), fun n => n⟩

structure SubstD where     -- a substitution as certificate data; unlisted entries are the identity
  props : List Mx
  funs  : List Mx
  vars  : List Nat
def SubstD.toSubst (σ : SubstD) : Subst :=      -- DerivCert.listGetD, not core List.getD
  ⟨fun k => DerivCert.listGetD σ.props k (.lt k), fun k => DerivCert.listGetD σ.funs k (.ap k (.bv 0)),
   fun n => DerivCert.listGetD σ.vars n n⟩

def memB (x : Nat) : List Nat → Bool                  -- with memB_sound : memB x l = true → x ∈ l
  | [] => false
  | y :: l => Nat.beq x y || memB x l

/-! ## Boolean equality, every constructor pair written out (as `DerivCert.Formula.beq`) -/

def Tm.beq : Tm → Tm → Bool
  | .fv a, .fv b => Nat.beq a b
  | .fv _, .bv _ => false
  | .bv _, .fv _ => false
  | .bv a, .bv b => Nat.beq a b

def Mx.beq : Mx → Mx → Bool
  | .lt a, .lt b => Nat.beq a b
  | .lt _, .ap _ _ => false
  | .lt _, .neg _ => false
  | .lt _, .or _ _ => false
  | .ap _ _, .lt _ => false
  | .ap k t, .ap l u => Nat.beq k l && Tm.beq t u
  | .ap _ _, .neg _ => false
  | .ap _ _, .or _ _ => false
  | .neg _, .lt _ => false
  | .neg _, .ap _ _ => false
  | .neg a, .neg b => Mx.beq a b
  | .neg _, .or _ _ => false
  | .or _ _, .lt _ => false
  | .or _ _, .ap _ _ => false
  | .or _ _, .neg _ => false
  | .or a b, .or c d => Mx.beq a c && Mx.beq b d

def Fm.beq : Fm → Fm → Bool
  | .el a, .el b => Mx.beq a b
  | .el _, .all _ => false
  | .el _, .ex _ => false
  | .all _, .el _ => false
  | .all a, .all b => Fm.beq a b
  | .all _, .ex _ => false
  | .ex _, .el _ => false
  | .ex _, .all _ => false
  | .ex a, .ex b => Fm.beq a b

open DerivCert (ff_ne_tt and_left and_right natBeq_sound natBeq_refl) in
theorem Tm.beq_sound : ∀ {a b : Tm}, Tm.beq a b = true → a = b
  | .fv a, .fv b, h => congrArg Tm.fv (natBeq_sound a b h)
  | .fv _, .bv _, h => absurd (h : false = true) ff_ne_tt
  | .bv _, .fv _, h => absurd (h : false = true) ff_ne_tt
  | .bv a, .bv b, h => congrArg Tm.bv (natBeq_sound a b h)

open DerivCert (ff_ne_tt and_left and_right natBeq_sound natBeq_refl) in
theorem Mx.beq_sound : ∀ {a b : Mx}, Mx.beq a b = true → a = b
  | .lt a, .lt b, h => congrArg Mx.lt (natBeq_sound a b h)
  | .lt _, .ap _ _, h => absurd (h : false = true) ff_ne_tt
  | .lt _, .neg _, h => absurd (h : false = true) ff_ne_tt
  | .lt _, .or _ _, h => absurd (h : false = true) ff_ne_tt
  | .ap _ _, .lt _, h => absurd (h : false = true) ff_ne_tt
  | .ap k t, .ap l u, h =>
    have h' : (Nat.beq k l && Tm.beq t u) = true := h
    have e1 : k = l := natBeq_sound k l (and_left h')
    have e2 : t = u := Tm.beq_sound (and_right h')
    by subst e1; subst e2; rfl
  | .ap _ _, .neg _, h => absurd (h : false = true) ff_ne_tt
  | .ap _ _, .or _ _, h => absurd (h : false = true) ff_ne_tt
  | .neg _, .lt _, h => absurd (h : false = true) ff_ne_tt
  | .neg _, .ap _ _, h => absurd (h : false = true) ff_ne_tt
  | .neg _, .neg _, h => congrArg Mx.neg (Mx.beq_sound h)
  | .neg _, .or _ _, h => absurd (h : false = true) ff_ne_tt
  | .or _ _, .lt _, h => absurd (h : false = true) ff_ne_tt
  | .or _ _, .ap _ _, h => absurd (h : false = true) ff_ne_tt
  | .or _ _, .neg _, h => absurd (h : false = true) ff_ne_tt
  | .or a b, .or c d, h =>
    have h' : (Mx.beq a c && Mx.beq b d) = true := h
    have e1 : a = c := Mx.beq_sound (and_left h')
    have e2 : b = d := Mx.beq_sound (and_right h')
    by subst e1; subst e2; rfl

open DerivCert (ff_ne_tt) in
theorem Fm.beq_sound : ∀ {a b : Fm}, Fm.beq a b = true → a = b
  | .el _, .el _, h => congrArg Fm.el (Mx.beq_sound h)
  | .el _, .all _, h => absurd (h : false = true) ff_ne_tt
  | .el _, .ex _, h => absurd (h : false = true) ff_ne_tt
  | .all _, .el _, h => absurd (h : false = true) ff_ne_tt
  | .all _, .all _, h => congrArg Fm.all (Fm.beq_sound h)
  | .all _, .ex _, h => absurd (h : false = true) ff_ne_tt
  | .ex _, .el _, h => absurd (h : false = true) ff_ne_tt
  | .ex _, .all _, h => absurd (h : false = true) ff_ne_tt
  | .ex _, .ex _, h => congrArg Fm.ex (Fm.beq_sound h)

theorem Tm.beq_refl : ∀ (a : Tm), Tm.beq a a = true
  | .fv n => DerivCert.natBeq_refl n
  | .bv n => DerivCert.natBeq_refl n

theorem Mx.beq_refl : ∀ (a : Mx), Mx.beq a a = true
  | .lt n => DerivCert.natBeq_refl n
  | .ap k t =>
    have e1 := DerivCert.natBeq_refl k
    have e2 := Tm.beq_refl t
    show (Nat.beq k k && Tm.beq t t) = true by rw [e1, e2]; rfl
  | .neg a => Mx.beq_refl a
  | .or a b =>
    have e1 := Mx.beq_refl a
    have e2 := Mx.beq_refl b
    show (Mx.beq a a && Mx.beq b b) = true by rw [e1, e2]; rfl

theorem Fm.beq_refl : ∀ (a : Fm), Fm.beq a a = true
  | .el m => Mx.beq_refl m
  | .all a => Fm.beq_refl a
  | .ex a => Fm.beq_refl a

/-- `memB` is membership. -/
theorem memB_sound {x : Nat} : ∀ {l : List Nat}, memB x l = true → x ∈ l
  | [], h => absurd (h : false = true) DerivCert.ff_ne_tt
  | y :: l, h => by
    have h' : (Nat.beq x y || memB x l) = true := h
    cases hb : Nat.beq x y with
    | true =>
      have e : x = y := DerivCert.natBeq_sound x y hb
      subst e
      exact List.Mem.head l
    | false =>
      have h2 : (false || memB x l) = true := hb ▸ h'
      exact List.Mem.tail y (memB_sound h2)

end Star9Cert
