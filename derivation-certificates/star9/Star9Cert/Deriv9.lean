import Star9Cert.Syntax

/-!
# Star9Cert.Deriv9 (star9-certificates)

`Deriv9 Γ φ`: the rules of the subject's `Thm9` for reading A, with a
context `Γ` of declared real variables. Modus ponens (✱9·12), the five propositional axiom
schemes at elementary matrices (✱1·2–✱1·6), ✱9·1 and ✱9·11 at declared variables, and ✱9·13
(generalization at an eigenvariable `z` that occurs nowhere in the body, which declares `z`).
-/

namespace Star9Cert

inductive Deriv9 : List Nat → Fm → Prop where
  | mp    {Γ : List Nat} {p q : Fm} : Deriv9 Γ p → Deriv9 Γ (p.imp q) → Deriv9 Γ q                -- ✱9·12
  | taut  {Γ : List Nat} (p : Mx)     : Deriv9 Γ (.el (Mx.imp (.or p p) p))                        -- ✱1·2
  | add   {Γ : List Nat} (p q : Mx)   : Deriv9 Γ (.el (Mx.imp q (.or p q)))                        -- ✱1·3
  | perm  {Γ : List Nat} (p q : Mx)   : Deriv9 Γ (.el (Mx.imp (.or p q) (.or q p)))                -- ✱1·4
  | assoc {Γ : List Nat} (p q r : Mx) : Deriv9 Γ (.el (Mx.imp (.or p (.or q r)) (.or q (.or p r)))) -- ✱1·5
  | sum   {Γ : List Nat} (p q r : Mx) : Deriv9 Γ (.el (Mx.imp (Mx.imp q r) (Mx.imp (.or p q) (.or p r))))  -- ✱1·6
  | ex1   {Γ : List Nat} (φ : Fm) (x : Nat) :
      φ.lcAt 1 = true → x ∈ Γ → Deriv9 Γ ((φ.inst x).imp (.ex φ))                                   -- ✱9·1
  | ex2   {Γ : List Nat} (φ : Fm) (x y : Nat) :
      φ.lcAt 1 = true → x ∈ Γ → y ∈ Γ → Deriv9 Γ (((φ.inst x).or (φ.inst y)).imp (.ex φ))         -- ✱9·11
  | gen   {Γ : List Nat} (φ : Fm) (z : Nat) :
      φ.lcAt 1 = true → φ.hasFv z = false → Deriv9 (z :: Γ) (φ.inst z) → Deriv9 Γ (.all φ)       -- ✱9·13

end Star9Cert
