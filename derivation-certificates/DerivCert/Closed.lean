/-
GENERATED, do not edit. Made by this project's exporter script (not published), version 0.2.0
from star1-5-no-hy-195.string-as-nat.ndjson
(sha256 6fd53cecd4b17387e4a0e9b3755c9515bed13c539742e02c8ff975ff0cc0d7f8).
193 closed theorems, one per library entry, in library order: theorem
`DerivCert.Closed.<subject name>` states, for every atom type α and every formula for
each of the subject theorem's letters (its own binder names, in its binder order), that
the theorem's conclusion is derivable in `Deriv` whenever its premises are. Statements
write every formula out; each proof is `check_sound_get lib_check` at the entry's index
(see the package README).
The generator is untrusted: what a reader checks is each statement below.
-/
import DerivCert.LibraryCheck

namespace DerivCert.Closed

/-- 0: PM.t2_05 (schema) -/
theorem PM.t2_05 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.imp (Formula.imp q r) (Formula.imp (Formula.imp p q) (Formula.imp p r))) :=
  check_sound_get lib_check 0 (lt_lib_length 0 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 1: PM.t2_08 (schema) -/
theorem PM.t2_08 {α : Type}
    (p : Formula α)
    : Deriv (Formula.imp p p) :=
  check_sound_get lib_check 1 (lt_lib_length 1 rfl) (sigmaOf [p] p)
    (allDeriv_mem _ _ True.intro)

/-- 2: PM.t2_1 (schema) -/
theorem PM.t2_1 {α : Type}
    (p : Formula α)
    : Deriv (Formula.or (Formula.neg p) p) :=
  check_sound_get lib_check 2 (lt_lib_length 2 rfl) (sigmaOf [p] p)
    (allDeriv_mem _ _ True.intro)

/-- 3: PM.t2_11 (schema) -/
theorem PM.t2_11 {α : Type}
    (p : Formula α)
    : Deriv (Formula.or p (Formula.neg p)) :=
  check_sound_get lib_check 3 (lt_lib_length 3 rfl) (sigmaOf [p] p)
    (allDeriv_mem _ _ True.intro)

/-- 4: PM.t3_12 (schema) -/
theorem PM.t3_12 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.or (Formula.or (Formula.neg p) (Formula.neg q)) (Formula.and p q)) :=
  check_sound_get lib_check 4 (lt_lib_length 4 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 5: PM.t2_3 (schema) -/
theorem PM.t2_3 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.imp (Formula.or p (Formula.or q r)) (Formula.or p (Formula.or r q))) :=
  check_sound_get lib_check 5 (lt_lib_length 5 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 6: PM.t2_04 (schema) -/
theorem PM.t2_04 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.imp (Formula.imp p (Formula.imp q r)) (Formula.imp q (Formula.imp p r))) :=
  check_sound_get lib_check 6 (lt_lib_length 6 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 7: PM.t2_06 (schema) -/
theorem PM.t2_06 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.imp (Formula.imp p q) (Formula.imp (Formula.imp q r) (Formula.imp p r))) :=
  check_sound_get lib_check 7 (lt_lib_length 7 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 8: PM.t2_32 (schema) -/
theorem PM.t2_32 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.imp (Formula.or (Formula.or p q) r) (Formula.or p (Formula.or q r))) :=
  check_sound_get lib_check 8 (lt_lib_length 8 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 9: PM.t3_2 (schema) -/
theorem PM.t3_2 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp p (Formula.imp q (Formula.and p q))) :=
  check_sound_get lib_check 9 (lt_lib_length 9 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 10: PM.t2_02 (schema) -/
theorem PM.t2_02 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp q (Formula.imp p q)) :=
  check_sound_get lib_check 10 (lt_lib_length 10 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 11: PM.t2_31 (schema) -/
theorem PM.t2_31 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.imp (Formula.or p (Formula.or q r)) (Formula.or (Formula.or p q) r)) :=
  check_sound_get lib_check 11 (lt_lib_length 11 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 12: PM.t2_12 (schema) -/
theorem PM.t2_12 {α : Type}
    (p : Formula α)
    : Deriv (Formula.imp p (Formula.neg (Formula.neg p))) :=
  check_sound_get lib_check 12 (lt_lib_length 12 rfl) (sigmaOf [p] p)
    (allDeriv_mem _ _ True.intro)

/-- 13: PM.t2_37 (schema) -/
theorem PM.t2_37 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.imp (Formula.imp q r) (Formula.imp (Formula.or q p) (Formula.or p r))) :=
  check_sound_get lib_check 13 (lt_lib_length 13 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 14: PM.t2_38 (schema) -/
theorem PM.t2_38 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.imp (Formula.imp q r) (Formula.imp (Formula.or q p) (Formula.or r p))) :=
  check_sound_get lib_check 14 (lt_lib_length 14 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 15: PM.t2_53 (schema) -/
theorem PM.t2_53 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp (Formula.or p q) (Formula.imp (Formula.neg p) q)) :=
  check_sound_get lib_check 15 (lt_lib_length 15 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 16: PM.t3_26 (schema) -/
theorem PM.t3_26 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp (Formula.and p q) p) :=
  check_sound_get lib_check 16 (lt_lib_length 16 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 17: PM.andE1h (rule) -/
theorem PM.andE1h {α : Type}
    (a : Formula α)
    (b : Formula α)
    (h : Deriv (Formula.and a b))
    : Deriv a :=
  check_sound_get lib_check 17 (lt_lib_length 17 rfl) (sigmaOf [a, b] a)
    (allDeriv_mem _ _ (And.intro h True.intro))

/-- 18: PM.iffMph (rule) -/
theorem PM.iffMph {α : Type}
    (a : Formula α)
    (b : Formula α)
    (h : Deriv (Formula.iff a b))
    : Deriv (Formula.imp a b) :=
  check_sound_get lib_check 18 (lt_lib_length 18 rfl) (sigmaOf [a, b] a)
    (allDeriv_mem _ _ (And.intro h True.intro))

/-- 19: PM.andIh (rule) -/
theorem PM.andIh {α : Type}
    (a : Formula α)
    (b : Formula α)
    (ha : Deriv a)
    (hb : Deriv b)
    : Deriv (Formula.and a b) :=
  check_sound_get lib_check 19 (lt_lib_length 19 rfl) (sigmaOf [a, b] a)
    (allDeriv_mem _ _ (And.intro ha (And.intro hb True.intro)))

/-- 20: PM.iffIh (rule) -/
theorem PM.iffIh {α : Type}
    (a : Formula α)
    (b : Formula α)
    (h1 : Deriv (Formula.imp a b))
    (h2 : Deriv (Formula.imp b a))
    : Deriv (Formula.iff a b) :=
  check_sound_get lib_check 20 (lt_lib_length 20 rfl) (sigmaOf [a, b] a)
    (allDeriv_mem _ _ (And.intro h1 (And.intro h2 True.intro)))

/-- 21: PM.sylAnt (rule) -/
theorem PM.sylAnt {α : Type}
    (a : Formula α)
    (b : Formula α)
    (c : Formula α)
    (h : Deriv (Formula.imp a b))
    : Deriv (Formula.imp (Formula.imp b c) (Formula.imp a c)) :=
  check_sound_get lib_check 21 (lt_lib_length 21 rfl) (sigmaOf [a, b, c] a)
    (allDeriv_mem _ _ (And.intro h True.intro))

/-- 22: PM.t2_03 (schema) -/
theorem PM.t2_03 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp (Formula.imp p (Formula.neg q)) (Formula.imp q (Formula.neg p))) :=
  check_sound_get lib_check 22 (lt_lib_length 22 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 23: PM.t2_16 (schema) -/
theorem PM.t2_16 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp (Formula.imp p q) (Formula.imp (Formula.neg q) (Formula.neg p))) :=
  check_sound_get lib_check 23 (lt_lib_length 23 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 24: PM.t3_1 (schema) -/
theorem PM.t3_1 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp (Formula.and p q) (Formula.neg (Formula.or (Formula.neg p) (Formula.neg q)))) :=
  check_sound_get lib_check 24 (lt_lib_length 24 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 25: PM.t2_13 (schema) -/
theorem PM.t2_13 {α : Type}
    (p : Formula α)
    : Deriv (Formula.or p (Formula.neg (Formula.neg (Formula.neg p)))) :=
  check_sound_get lib_check 25 (lt_lib_length 25 rfl) (sigmaOf [p] p)
    (allDeriv_mem _ _ True.intro)

/-- 26: PM.t2_14 (schema) -/
theorem PM.t2_14 {α : Type}
    (p : Formula α)
    : Deriv (Formula.imp (Formula.neg (Formula.neg p)) p) :=
  check_sound_get lib_check 26 (lt_lib_length 26 rfl) (sigmaOf [p] p)
    (allDeriv_mem _ _ True.intro)

/-- 27: PM.t2_15 (schema) -/
theorem PM.t2_15 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp (Formula.imp (Formula.neg p) q) (Formula.imp (Formula.neg q) p)) :=
  check_sound_get lib_check 27 (lt_lib_length 27 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 28: PM.t2_17 (schema) -/
theorem PM.t2_17 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp (Formula.imp (Formula.neg q) (Formula.neg p)) (Formula.imp p q)) :=
  check_sound_get lib_check 28 (lt_lib_length 28 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 29: PM.t3_14 (schema) -/
theorem PM.t3_14 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp (Formula.or (Formula.neg p) (Formula.neg q)) (Formula.neg (Formula.and p q))) :=
  check_sound_get lib_check 29 (lt_lib_length 29 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 30: PM.t3_11 (schema) -/
theorem PM.t3_11 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp (Formula.neg (Formula.or (Formula.neg p) (Formula.neg q))) (Formula.and p q)) :=
  check_sound_get lib_check 30 (lt_lib_length 30 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 31: PM.t3_13 (schema) -/
theorem PM.t3_13 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp (Formula.neg (Formula.and p q)) (Formula.or (Formula.neg p) (Formula.neg q))) :=
  check_sound_get lib_check 31 (lt_lib_length 31 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 32: PM.t3_22 (schema) -/
theorem PM.t3_22 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp (Formula.and p q) (Formula.and q p)) :=
  check_sound_get lib_check 32 (lt_lib_length 32 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 33: PM.t2_36 (schema) -/
theorem PM.t2_36 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.imp (Formula.imp q r) (Formula.imp (Formula.or p q) (Formula.or r p))) :=
  check_sound_get lib_check 33 (lt_lib_length 33 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 34: PM.t3_27 (schema) -/
theorem PM.t3_27 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp (Formula.and p q) q) :=
  check_sound_get lib_check 34 (lt_lib_length 34 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 35: PM.andE2h (rule) -/
theorem PM.andE2h {α : Type}
    (a : Formula α)
    (b : Formula α)
    (h : Deriv (Formula.and a b))
    : Deriv b :=
  check_sound_get lib_check 35 (lt_lib_length 35 rfl) (sigmaOf [a, b] a)
    (allDeriv_mem _ _ (And.intro h True.intro))

/-- 36: PM.iffMprh (rule) -/
theorem PM.iffMprh {α : Type}
    (a : Formula α)
    (b : Formula α)
    (h : Deriv (Formula.iff a b))
    : Deriv (Formula.imp b a) :=
  check_sound_get lib_check 36 (lt_lib_length 36 rfl) (sigmaOf [a, b] a)
    (allDeriv_mem _ _ (And.intro h True.intro))

/-- 37: PM.iffSylAnt (rule) -/
theorem PM.iffSylAnt {α : Type}
    (a : Formula α)
    (b : Formula α)
    (c : Formula α)
    (h : Deriv (Formula.iff a b))
    : Deriv (Formula.iff (Formula.imp a c) (Formula.imp b c)) :=
  check_sound_get lib_check 37 (lt_lib_length 37 rfl) (sigmaOf [a, b, c] a)
    (allDeriv_mem _ _ (And.intro h True.intro))

/-- 38: PM.syl (rule) -/
theorem PM.syl {α : Type}
    (a : Formula α)
    (b : Formula α)
    (c : Formula α)
    (h1 : Deriv (Formula.imp a b))
    (h2 : Deriv (Formula.imp b c))
    : Deriv (Formula.imp a c) :=
  check_sound_get lib_check 38 (lt_lib_length 38 rfl) (sigmaOf [a, b, c] a)
    (allDeriv_mem _ _ (And.intro h1 (And.intro h2 True.intro)))

/-- 39: PM.t3_3 (schema) -/
theorem PM.t3_3 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.imp (Formula.imp (Formula.and p q) r) (Formula.imp p (Formula.imp q r))) :=
  check_sound_get lib_check 39 (lt_lib_length 39 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 40: PM.t3_31 (schema) -/
theorem PM.t3_31 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.imp (Formula.imp p (Formula.imp q r)) (Formula.imp (Formula.and p q) r)) :=
  check_sound_get lib_check 40 (lt_lib_length 40 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 41: PM.t3_37 (schema) -/
theorem PM.t3_37 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.imp (Formula.imp (Formula.and p q) r) (Formula.imp (Formula.and p (Formula.neg r)) (Formula.neg q))) :=
  check_sound_get lib_check 41 (lt_lib_length 41 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 42: PM.sylEnd (rule) -/
theorem PM.sylEnd {α : Type}
    (a : Formula α)
    (x : Formula α)
    (y : Formula α)
    (z : Formula α)
    (h : Deriv (Formula.imp a (Formula.imp x y)))
    (hz : Deriv (Formula.imp y z))
    : Deriv (Formula.imp a (Formula.imp x z)) :=
  check_sound_get lib_check 42 (lt_lib_length 42 rfl) (sigmaOf [a, x, y, z] a)
    (allDeriv_mem _ _ (And.intro h (And.intro hz True.intro)))

/-- 43: PM.t4_13 (schema) -/
theorem PM.t4_13 {α : Type}
    (p : Formula α)
    : Deriv (Formula.iff p (Formula.neg (Formula.neg p))) :=
  check_sound_get lib_check 43 (lt_lib_length 43 rfl) (sigmaOf [p] p)
    (allDeriv_mem _ _ True.intro)

/-- 44: PM.sylCons (rule) -/
theorem PM.sylCons {α : Type}
    (a : Formula α)
    (b : Formula α)
    (c : Formula α)
    (h : Deriv (Formula.imp b c))
    : Deriv (Formula.imp (Formula.imp a b) (Formula.imp a c)) :=
  check_sound_get lib_check 44 (lt_lib_length 44 rfl) (sigmaOf [a, b, c] a)
    (allDeriv_mem _ _ (And.intro h True.intro))

/-- 45: PM.sylMid (rule) -/
theorem PM.sylMid {α : Type}
    (a : Formula α)
    (x : Formula α)
    (y : Formula α)
    (z : Formula α)
    (h : Deriv (Formula.imp a (Formula.imp x y)))
    (hz : Deriv (Formula.imp z x))
    : Deriv (Formula.imp a (Formula.imp z y)) :=
  check_sound_get lib_check 45 (lt_lib_length 45 rfl) (sigmaOf [a, x, y, z] a)
    (allDeriv_mem _ _ (And.intro h (And.intro hz True.intro)))

/-- 46: PM.t4_14 (schema) -/
theorem PM.t4_14 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.iff (Formula.imp (Formula.and p q) r) (Formula.imp (Formula.and p (Formula.neg r)) (Formula.neg q))) :=
  check_sound_get lib_check 46 (lt_lib_length 46 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 47: PM.iffSylCons (rule) -/
theorem PM.iffSylCons {α : Type}
    (a : Formula α)
    (b : Formula α)
    (c : Formula α)
    (h : Deriv (Formula.iff a b))
    : Deriv (Formula.iff (Formula.imp c a) (Formula.imp c b)) :=
  check_sound_get lib_check 47 (lt_lib_length 47 rfl) (sigmaOf [a, b, c] a)
    (allDeriv_mem _ _ (And.intro h True.intro))

/-- 48: PM.iffSymmh (rule) -/
theorem PM.iffSymmh {α : Type}
    (a : Formula α)
    (b : Formula α)
    (h : Deriv (Formula.iff a b))
    : Deriv (Formula.iff b a) :=
  check_sound_get lib_check 48 (lt_lib_length 48 rfl) (sigmaOf [a, b] a)
    (allDeriv_mem _ _ (And.intro h True.intro))

/-- 49: PM.t3_45 (schema) -/
theorem PM.t3_45 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.imp (Formula.imp p q) (Formula.imp (Formula.and p r) (Formula.and q r))) :=
  check_sound_get lib_check 49 (lt_lib_length 49 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 50: PM.t2_8 (schema) -/
theorem PM.t2_8 {α : Type}
    (q : Formula α)
    (r : Formula α)
    (s : Formula α)
    : Deriv (Formula.imp (Formula.or q r) (Formula.imp (Formula.or (Formula.neg r) s) (Formula.or q s))) :=
  check_sound_get lib_check 50 (lt_lib_length 50 rfl) (sigmaOf [q, r, s] q)
    (allDeriv_mem _ _ True.intro)

/-- 51: PM.t2_6 (schema) -/
theorem PM.t2_6 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp (Formula.imp (Formula.neg p) q) (Formula.imp (Formula.imp p q) q)) :=
  check_sound_get lib_check 51 (lt_lib_length 51 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 52: PM.t2_62 (schema) -/
theorem PM.t2_62 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp (Formula.or p q) (Formula.imp (Formula.imp p q) q)) :=
  check_sound_get lib_check 52 (lt_lib_length 52 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 53: PM.t2_621 (schema) -/
theorem PM.t2_621 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp (Formula.imp p q) (Formula.imp (Formula.or p q) q)) :=
  check_sound_get lib_check 53 (lt_lib_length 53 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 54: PM.t2_73 (schema) -/
theorem PM.t2_73 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.imp (Formula.imp p q) (Formula.imp (Formula.or (Formula.or p q) r) (Formula.or q r))) :=
  check_sound_get lib_check 54 (lt_lib_length 54 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 55: PM.t2_74 (schema) -/
theorem PM.t2_74 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.imp (Formula.imp q p) (Formula.imp (Formula.or (Formula.or p q) r) (Formula.or p r))) :=
  check_sound_get lib_check 55 (lt_lib_length 55 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 56: PM.t2_75 (schema) -/
theorem PM.t2_75 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.imp (Formula.or p q) (Formula.imp (Formula.or p (Formula.imp q r)) (Formula.or p r))) :=
  check_sound_get lib_check 56 (lt_lib_length 56 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 57: PM.t2_76 (schema) -/
theorem PM.t2_76 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.imp (Formula.or p (Formula.imp q r)) (Formula.imp (Formula.or p q) (Formula.or p r))) :=
  check_sound_get lib_check 57 (lt_lib_length 57 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 58: PM.t2_81 (schema) -/
theorem PM.t2_81 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    (s : Formula α)
    : Deriv (Formula.imp (Formula.imp q (Formula.imp r s)) (Formula.imp (Formula.or p q) (Formula.imp (Formula.or p r) (Formula.or p s)))) :=
  check_sound_get lib_check 58 (lt_lib_length 58 rfl) (sigmaOf [p, q, r, s] p)
    (allDeriv_mem _ _ True.intro)

/-- 59: PM.t2_82 (schema) -/
theorem PM.t2_82 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    (s : Formula α)
    : Deriv (Formula.imp (Formula.or (Formula.or p q) r) (Formula.imp (Formula.or (Formula.or p (Formula.neg r)) s) (Formula.or (Formula.or p q) s))) :=
  check_sound_get lib_check 59 (lt_lib_length 59 rfl) (sigmaOf [p, q, r, s] p)
    (allDeriv_mem _ _ True.intro)

/-- 60: PM.t2_83 (schema) -/
theorem PM.t2_83 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    (s : Formula α)
    : Deriv (Formula.imp (Formula.imp p (Formula.imp q r)) (Formula.imp (Formula.imp p (Formula.imp r s)) (Formula.imp p (Formula.imp q s)))) :=
  check_sound_get lib_check 60 (lt_lib_length 60 rfl) (sigmaOf [p, q, r, s] p)
    (allDeriv_mem _ _ True.intro)

/-- 61: PM.t3_47 (schema) -/
theorem PM.t3_47 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    (s : Formula α)
    : Deriv (Formula.imp (Formula.and (Formula.imp p r) (Formula.imp q s)) (Formula.imp (Formula.and p q) (Formula.and r s))) :=
  check_sound_get lib_check 61 (lt_lib_length 61 rfl) (sigmaOf [p, q, r, s] p)
    (allDeriv_mem _ _ True.intro)

/-- 62: PM.t4_11 (schema) -/
theorem PM.t4_11 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.iff (Formula.iff p q) (Formula.iff (Formula.neg p) (Formula.neg q))) :=
  check_sound_get lib_check 62 (lt_lib_length 62 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 63: PM.iffTransh (rule) -/
theorem PM.iffTransh {α : Type}
    (a : Formula α)
    (b : Formula α)
    (c : Formula α)
    (h1 : Deriv (Formula.iff a b))
    (h2 : Deriv (Formula.iff b c))
    : Deriv (Formula.iff a c) :=
  check_sound_get lib_check 63 (lt_lib_length 63 rfl) (sigmaOf [a, b, c] a)
    (allDeriv_mem _ _ (And.intro h1 (And.intro h2 True.intro)))

/-- 64: PM.t4_15 (schema) -/
theorem PM.t4_15 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.iff (Formula.imp (Formula.and p q) (Formula.neg r)) (Formula.imp (Formula.and q r) (Formula.neg p))) :=
  check_sound_get lib_check 64 (lt_lib_length 64 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 65: PM.t4_32 (schema) -/
theorem PM.t4_32 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.iff (Formula.and (Formula.and p q) r) (Formula.and p (Formula.and q r))) :=
  check_sound_get lib_check 65 (lt_lib_length 65 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 66: PM.t3_48 (schema) -/
theorem PM.t3_48 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    (s : Formula α)
    : Deriv (Formula.imp (Formula.and (Formula.imp p r) (Formula.imp q s)) (Formula.imp (Formula.or p q) (Formula.or r s))) :=
  check_sound_get lib_check 66 (lt_lib_length 66 rfl) (sigmaOf [p, q, r, s] p)
    (allDeriv_mem _ _ True.intro)

/-- 67: PM.t4_39 (schema) -/
theorem PM.t4_39 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    (s : Formula α)
    : Deriv (Formula.imp (Formula.and (Formula.iff p r) (Formula.iff q s)) (Formula.iff (Formula.or p q) (Formula.or r s))) :=
  check_sound_get lib_check 67 (lt_lib_length 67 rfl) (sigmaOf [p, q, r, s] p)
    (allDeriv_mem _ _ True.intro)

/-- 68: PM.t2_77 (schema) -/
theorem PM.t2_77 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.imp (Formula.imp p (Formula.imp q r)) (Formula.imp (Formula.imp p q) (Formula.imp p r))) :=
  check_sound_get lib_check 68 (lt_lib_length 68 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 69: PM.t3_43 (schema) -/
theorem PM.t3_43 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.imp (Formula.and (Formula.imp p q) (Formula.imp p r)) (Formula.imp p (Formula.and q r))) :=
  check_sound_get lib_check 69 (lt_lib_length 69 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 70: PM.t2_54 (schema) -/
theorem PM.t2_54 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp (Formula.imp (Formula.neg p) q) (Formula.or p q)) :=
  check_sound_get lib_check 70 (lt_lib_length 70 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 71: PM.t4_41 (schema) -/
theorem PM.t4_41 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.iff (Formula.or p (Formula.and q r)) (Formula.and (Formula.or p q) (Formula.or p r))) :=
  check_sound_get lib_check 71 (lt_lib_length 71 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 72: PM.t4_76 (schema) -/
theorem PM.t4_76 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.iff (Formula.and (Formula.imp p q) (Formula.imp p r)) (Formula.imp p (Formula.and q r))) :=
  check_sound_get lib_check 72 (lt_lib_length 72 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 73: PM.t5_3 (schema) -/
theorem PM.t5_3 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.iff (Formula.imp (Formula.and p q) r) (Formula.imp (Formula.and p q) (Formula.and p r))) :=
  check_sound_get lib_check 73 (lt_lib_length 73 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 74: PM.t4_38 (schema) -/
theorem PM.t4_38 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    (s : Formula α)
    : Deriv (Formula.imp (Formula.and (Formula.iff p r) (Formula.iff q s)) (Formula.iff (Formula.and p q) (Formula.and r s))) :=
  check_sound_get lib_check 74 (lt_lib_length 74 rfl) (sigmaOf [p, q, r, s] p)
    (allDeriv_mem _ _ True.intro)

/-- 75: PM.t5_32 (schema) -/
theorem PM.t5_32 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.iff (Formula.imp p (Formula.iff q r)) (Formula.iff (Formula.and p q) (Formula.and p r))) :=
  check_sound_get lib_check 75 (lt_lib_length 75 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 76: PM.t4_22 (schema) -/
theorem PM.t4_22 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.imp (Formula.and (Formula.iff p q) (Formula.iff q r)) (Formula.iff p r)) :=
  check_sound_get lib_check 76 (lt_lib_length 76 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 77: PM.t2_25 (schema) -/
theorem PM.t2_25 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.or p (Formula.imp (Formula.or p q) q)) :=
  check_sound_get lib_check 77 (lt_lib_length 77 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 78: PM.t2_26 (schema) -/
theorem PM.t2_26 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.or (Formula.neg p) (Formula.imp (Formula.imp p q) q)) :=
  check_sound_get lib_check 78 (lt_lib_length 78 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 79: PM.t2_27 (schema) -/
theorem PM.t2_27 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp p (Formula.imp (Formula.imp p q) q)) :=
  check_sound_get lib_check 79 (lt_lib_length 79 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 80: PM.t3_35 (schema) -/
theorem PM.t3_35 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp (Formula.and p (Formula.imp p q)) q) :=
  check_sound_get lib_check 80 (lt_lib_length 80 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 81: PM.t4_3 (schema) -/
theorem PM.t4_3 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.iff (Formula.and p q) (Formula.and q p)) :=
  check_sound_get lib_check 81 (lt_lib_length 81 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 82: PM.t4_12 (schema) -/
theorem PM.t4_12 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.iff (Formula.iff p (Formula.neg q)) (Formula.iff q (Formula.neg p))) :=
  check_sound_get lib_check 82 (lt_lib_length 82 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 83: PM.t2_2 (schema) -/
theorem PM.t2_2 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp p (Formula.or p q)) :=
  check_sound_get lib_check 83 (lt_lib_length 83 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 84: PM.t2_21 (schema) -/
theorem PM.t2_21 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp (Formula.neg p) (Formula.imp p q)) :=
  check_sound_get lib_check 84 (lt_lib_length 84 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 85: PM.t4_2 (schema) -/
theorem PM.t4_2 {α : Type}
    (p : Formula α)
    : Deriv (Formula.iff p p) :=
  check_sound_get lib_check 85 (lt_lib_length 85 rfl) (sigmaOf [p] p)
    (allDeriv_mem _ _ True.intro)

/-- 86: PM.t4_21 (schema) -/
theorem PM.t4_21 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.iff (Formula.iff p q) (Formula.iff q p)) :=
  check_sound_get lib_check 86 (lt_lib_length 86 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 87: PM.t4_86 (schema) -/
theorem PM.t4_86 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.imp (Formula.iff p q) (Formula.iff (Formula.iff p r) (Formula.iff q r))) :=
  check_sound_get lib_check 87 (lt_lib_length 87 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 88: PM.t4_36 (schema) -/
theorem PM.t4_36 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.imp (Formula.iff p q) (Formula.iff (Formula.and p r) (Formula.and q r))) :=
  check_sound_get lib_check 88 (lt_lib_length 88 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 89: PM.ofPf (rule) -/
theorem PM.ofPf {α : Type}
    (φ : Formula α)
    (h : Deriv φ)
    : Deriv φ :=
  check_sound_get lib_check 89 (lt_lib_length 89 rfl) (sigmaOf [φ] φ)
    (allDeriv_mem _ _ (And.intro h True.intro))

/-- 90: PM.comm (rule) -/
theorem PM.comm {α : Type}
    (a : Formula α)
    (b : Formula α)
    (c : Formula α)
    (h : Deriv (Formula.imp a (Formula.imp b c)))
    : Deriv (Formula.imp b (Formula.imp a c)) :=
  check_sound_get lib_check 90 (lt_lib_length 90 rfl) (sigmaOf [a, b, c] a)
    (allDeriv_mem _ _ (And.intro h True.intro))

/-- 91: PM.pm2_73 (schema) -/
theorem PM.pm2_73 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.imp (Formula.imp p q) (Formula.imp (Formula.or (Formula.or p q) r) (Formula.or q r))) :=
  check_sound_get lib_check 91 (lt_lib_length 91 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 92: PM.pm2_74 (schema) -/
theorem PM.pm2_74 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.imp (Formula.imp q p) (Formula.imp (Formula.or (Formula.or p q) r) (Formula.or p r))) :=
  check_sound_get lib_check 92 (lt_lib_length 92 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 93: PM.pm2_75 (schema) -/
theorem PM.pm2_75 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.imp (Formula.or p q) (Formula.imp (Formula.or p (Formula.imp q r)) (Formula.or p r))) :=
  check_sound_get lib_check 93 (lt_lib_length 93 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 94: PM.pm2_76 (schema) -/
theorem PM.pm2_76 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.imp (Formula.or p (Formula.imp q r)) (Formula.imp (Formula.or p q) (Formula.or p r))) :=
  check_sound_get lib_check 94 (lt_lib_length 94 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 95: PM.pm2_77 (schema) -/
theorem PM.pm2_77 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.imp (Formula.imp p (Formula.imp q r)) (Formula.imp (Formula.imp p q) (Formula.imp p r))) :=
  check_sound_get lib_check 95 (lt_lib_length 95 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 96: PM.kI (rule) -/
theorem PM.kI {α : Type}
    (a : Formula α)
    (b : Formula α)
    (h : Deriv b)
    : Deriv (Formula.imp a b) :=
  check_sound_get lib_check 96 (lt_lib_length 96 rfl) (sigmaOf [a, b] a)
    (allDeriv_mem _ _ (And.intro h True.intro))

/-- 97: PM.t4_84 (schema) -/
theorem PM.t4_84 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.imp (Formula.iff p q) (Formula.iff (Formula.imp p r) (Formula.imp q r))) :=
  check_sound_get lib_check 97 (lt_lib_length 97 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 98: PM.t4_85 (schema) -/
theorem PM.t4_85 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.imp (Formula.iff p q) (Formula.iff (Formula.imp r p) (Formula.imp r q))) :=
  check_sound_get lib_check 98 (lt_lib_length 98 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 99: PM.t3_33 (schema) -/
theorem PM.t3_33 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.imp (Formula.and (Formula.imp p q) (Formula.imp q r)) (Formula.imp p r)) :=
  check_sound_get lib_check 99 (lt_lib_length 99 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 100: PM.t3_44 (schema) -/
theorem PM.t3_44 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.imp (Formula.and (Formula.imp q p) (Formula.imp r p)) (Formula.imp (Formula.or q r) p)) :=
  check_sound_get lib_check 100 (lt_lib_length 100 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 101: PM.t4_77 (schema) -/
theorem PM.t4_77 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.iff (Formula.and (Formula.imp q p) (Formula.imp r p)) (Formula.imp (Formula.or q r) p)) :=
  check_sound_get lib_check 101 (lt_lib_length 101 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 102: PM.t4_31 (schema) -/
theorem PM.t4_31 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.iff (Formula.or p q) (Formula.or q p)) :=
  check_sound_get lib_check 102 (lt_lib_length 102 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 103: PM.t4_6 (schema) -/
theorem PM.t4_6 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.iff (Formula.imp p q) (Formula.or (Formula.neg p) q)) :=
  check_sound_get lib_check 103 (lt_lib_length 103 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 104: PM.t4_62 (schema) -/
theorem PM.t4_62 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.iff (Formula.imp p (Formula.neg q)) (Formula.or (Formula.neg p) (Formula.neg q))) :=
  check_sound_get lib_check 104 (lt_lib_length 104 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 105: PM.t4_51 (schema) -/
theorem PM.t4_51 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.iff (Formula.neg (Formula.and p q)) (Formula.or (Formula.neg p) (Formula.neg q))) :=
  check_sound_get lib_check 105 (lt_lib_length 105 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 106: PM.t2_46 (schema) -/
theorem PM.t2_46 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp (Formula.neg (Formula.or p q)) (Formula.neg q)) :=
  check_sound_get lib_check 106 (lt_lib_length 106 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 107: PM.t2_48 (schema) -/
theorem PM.t2_48 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp (Formula.neg (Formula.or p q)) (Formula.or p (Formula.neg q))) :=
  check_sound_get lib_check 107 (lt_lib_length 107 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 108: PM.t2_51 (schema) -/
theorem PM.t2_51 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp (Formula.neg (Formula.imp p q)) (Formula.imp p (Formula.neg q))) :=
  check_sound_get lib_check 108 (lt_lib_length 108 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 109: PM.t3_4 (schema) -/
theorem PM.t3_4 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp (Formula.and p q) (Formula.imp p q)) :=
  check_sound_get lib_check 109 (lt_lib_length 109 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 110: PM.t5_1 (schema) -/
theorem PM.t5_1 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp (Formula.and p q) (Formula.iff p q)) :=
  check_sound_get lib_check 110 (lt_lib_length 110 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 111: PM.t5_501 (schema) -/
theorem PM.t5_501 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp p (Formula.iff q (Formula.iff p q))) :=
  check_sound_get lib_check 111 (lt_lib_length 111 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 112: PM.t4_4 (schema) -/
theorem PM.t4_4 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.iff (Formula.and p (Formula.or q r)) (Formula.or (Formula.and p q) (Formula.and p r))) :=
  check_sound_get lib_check 112 (lt_lib_length 112 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 113: PM.t4_5 (schema) -/
theorem PM.t4_5 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.iff (Formula.and p q) (Formula.neg (Formula.or (Formula.neg p) (Formula.neg q)))) :=
  check_sound_get lib_check 113 (lt_lib_length 113 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 114: PM.t4_52 (schema) -/
theorem PM.t4_52 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.iff (Formula.and p (Formula.neg q)) (Formula.neg (Formula.or (Formula.neg p) q))) :=
  check_sound_get lib_check 114 (lt_lib_length 114 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 115: PM.t4_53 (schema) -/
theorem PM.t4_53 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.iff (Formula.neg (Formula.and p (Formula.neg q))) (Formula.or (Formula.neg p) q)) :=
  check_sound_get lib_check 115 (lt_lib_length 115 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 116: PM.t4_37 (schema) -/
theorem PM.t4_37 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.imp (Formula.iff p q) (Formula.iff (Formula.or p r) (Formula.or q r))) :=
  check_sound_get lib_check 116 (lt_lib_length 116 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 117: PM.t4_25 (schema) -/
theorem PM.t4_25 {α : Type}
    (p : Formula α)
    : Deriv (Formula.iff p (Formula.or p p)) :=
  check_sound_get lib_check 117 (lt_lib_length 117 rfl) (sigmaOf [p] p)
    (allDeriv_mem _ _ True.intro)

/-- 118: PM.t2_4 (schema) -/
theorem PM.t2_4 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp (Formula.or p (Formula.or p q)) (Formula.or p q)) :=
  check_sound_get lib_check 118 (lt_lib_length 118 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 119: PM.t2_42 (schema) -/
theorem PM.t2_42 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp (Formula.or (Formula.neg p) (Formula.imp p q)) (Formula.imp p q)) :=
  check_sound_get lib_check 119 (lt_lib_length 119 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 120: PM.t2_43 (schema) -/
theorem PM.t2_43 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp (Formula.imp p (Formula.imp p q)) (Formula.imp p q)) :=
  check_sound_get lib_check 120 (lt_lib_length 120 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 121: PM.t4_24 (schema) -/
theorem PM.t4_24 {α : Type}
    (p : Formula α)
    : Deriv (Formula.iff p (Formula.and p p)) :=
  check_sound_get lib_check 121 (lt_lib_length 121 rfl) (sigmaOf [p] p)
    (allDeriv_mem _ _ True.intro)

/-- 122: PM.t4_61 (schema) -/
theorem PM.t4_61 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.iff (Formula.neg (Formula.imp p q)) (Formula.and p (Formula.neg q))) :=
  check_sound_get lib_check 122 (lt_lib_length 122 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 123: PM.t5_22 (schema) -/
theorem PM.t5_22 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.iff (Formula.neg (Formula.iff p q)) (Formula.or (Formula.and p (Formula.neg q)) (Formula.and q (Formula.neg p)))) :=
  check_sound_get lib_check 123 (lt_lib_length 123 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 124: PM.t4_8 (schema) -/
theorem PM.t4_8 {α : Type}
    (p : Formula α)
    : Deriv (Formula.iff (Formula.imp p (Formula.neg p)) (Formula.neg p)) :=
  check_sound_get lib_check 124 (lt_lib_length 124 rfl) (sigmaOf [p] p)
    (allDeriv_mem _ _ True.intro)

/-- 125: PM.t4_64 (schema) -/
theorem PM.t4_64 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.iff (Formula.imp (Formula.neg p) q) (Formula.or p q)) :=
  check_sound_get lib_check 125 (lt_lib_length 125 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 126: PM.t5_44 (schema) -/
theorem PM.t5_44 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.imp (Formula.imp p q) (Formula.iff (Formula.imp p r) (Formula.imp p (Formula.and q r)))) :=
  check_sound_get lib_check 126 (lt_lib_length 126 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 127: PM.t5_35 (schema) -/
theorem PM.t5_35 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.imp (Formula.and (Formula.imp p q) (Formula.imp p r)) (Formula.imp p (Formula.iff q r))) :=
  check_sound_get lib_check 127 (lt_lib_length 127 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 128: PM.t5_12 (schema) -/
theorem PM.t5_12 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.or (Formula.imp p q) (Formula.imp p (Formula.neg q))) :=
  check_sound_get lib_check 128 (lt_lib_length 128 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 129: PM.t3_24 (schema) -/
theorem PM.t3_24 {α : Type}
    (p : Formula α)
    : Deriv (Formula.neg (Formula.and p (Formula.neg p))) :=
  check_sound_get lib_check 129 (lt_lib_length 129 rfl) (sigmaOf [p] p)
    (allDeriv_mem _ _ True.intro)

/-- 130: PM.t4_54 (schema) -/
theorem PM.t4_54 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.iff (Formula.and (Formula.neg p) q) (Formula.neg (Formula.or p (Formula.neg q)))) :=
  check_sound_get lib_check 130 (lt_lib_length 130 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 131: PM.t4_56 (schema) -/
theorem PM.t4_56 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.iff (Formula.and (Formula.neg p) (Formula.neg q)) (Formula.neg (Formula.or p q))) :=
  check_sound_get lib_check 131 (lt_lib_length 131 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 132: PM.t4_1 (schema) -/
theorem PM.t4_1 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.iff (Formula.imp p q) (Formula.imp (Formula.neg q) (Formula.neg p))) :=
  check_sound_get lib_check 132 (lt_lib_length 132 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 133: PM.t4_87 (schema) -/
theorem PM.t4_87 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.and (Formula.and (Formula.iff (Formula.imp (Formula.and p q) r) (Formula.imp p (Formula.imp q r))) (Formula.iff (Formula.imp p (Formula.imp q r)) (Formula.imp q (Formula.imp p r)))) (Formula.iff (Formula.imp q (Formula.imp p r)) (Formula.imp (Formula.and q p) r))) :=
  check_sound_get lib_check 133 (lt_lib_length 133 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 134: PM.t2_24 (schema) -/
theorem PM.t2_24 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp p (Formula.imp (Formula.neg p) q)) :=
  check_sound_get lib_check 134 (lt_lib_length 134 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 135: PM.t2_01 (schema) -/
theorem PM.t2_01 {α : Type}
    (p : Formula α)
    : Deriv (Formula.imp (Formula.imp p (Formula.neg p)) (Formula.neg p)) :=
  check_sound_get lib_check 135 (lt_lib_length 135 rfl) (sigmaOf [p] p)
    (allDeriv_mem _ _ True.intro)

/-- 136: PM.t2_18 (schema) -/
theorem PM.t2_18 {α : Type}
    (p : Formula α)
    : Deriv (Formula.imp (Formula.imp (Formula.neg p) p) p) :=
  check_sound_get lib_check 136 (lt_lib_length 136 rfl) (sigmaOf [p] p)
    (allDeriv_mem _ _ True.intro)

/-- 137: PM.t3_42 (schema) -/
theorem PM.t3_42 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.imp (Formula.imp q r) (Formula.imp (Formula.and p q) r)) :=
  check_sound_get lib_check 137 (lt_lib_length 137 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 138: PM.t4_81 (schema) -/
theorem PM.t4_81 {α : Type}
    (p : Formula α)
    : Deriv (Formula.iff (Formula.imp (Formula.neg p) p) p) :=
  check_sound_get lib_check 138 (lt_lib_length 138 rfl) (sigmaOf [p] p)
    (allDeriv_mem _ _ True.intro)

/-- 139: PM.t2_55 (schema) -/
theorem PM.t2_55 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp (Formula.neg p) (Formula.imp (Formula.or p q) q)) :=
  check_sound_get lib_check 139 (lt_lib_length 139 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 140: PM.t2_85 (schema) -/
theorem PM.t2_85 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.imp (Formula.imp (Formula.or p q) (Formula.or p r)) (Formula.or p (Formula.imp q r))) :=
  check_sound_get lib_check 140 (lt_lib_length 140 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 141: PM.t2_86 (schema) -/
theorem PM.t2_86 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.imp (Formula.imp (Formula.imp p q) (Formula.imp p r)) (Formula.imp p (Formula.imp q r))) :=
  check_sound_get lib_check 141 (lt_lib_length 141 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 142: PM.t2_45 (schema) -/
theorem PM.t2_45 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp (Formula.neg (Formula.or p q)) (Formula.neg p)) :=
  check_sound_get lib_check 142 (lt_lib_length 142 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 143: PM.t2_49 (schema) -/
theorem PM.t2_49 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp (Formula.neg (Formula.or p q)) (Formula.or (Formula.neg p) (Formula.neg q))) :=
  check_sound_get lib_check 143 (lt_lib_length 143 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 144: PM.t2_52 (schema) -/
theorem PM.t2_52 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp (Formula.neg (Formula.imp p q)) (Formula.imp (Formula.neg p) (Formula.neg q))) :=
  check_sound_get lib_check 144 (lt_lib_length 144 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 145: PM.link3 (rule) -/
theorem PM.link3 {α : Type}
    (a : Formula α)
    (b : Formula α)
    (c : Formula α)
    (h : Deriv (Formula.and (Formula.and a b) c))
    : Deriv c :=
  check_sound_get lib_check 145 (lt_lib_length 145 rfl) (sigmaOf [a, b, c] a)
    (allDeriv_mem _ _ (And.intro h True.intro))

/-- 146: PM.t2_47 (schema) -/
theorem PM.t2_47 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp (Formula.neg (Formula.or p q)) (Formula.or (Formula.neg p) q)) :=
  check_sound_get lib_check 146 (lt_lib_length 146 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 147: PM.t2_5 (schema) -/
theorem PM.t2_5 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp (Formula.neg (Formula.imp p q)) (Formula.imp (Formula.neg p) q)) :=
  check_sound_get lib_check 147 (lt_lib_length 147 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 148: PM.t5_11 (schema) -/
theorem PM.t5_11 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.or (Formula.imp p q) (Formula.imp (Formula.neg p) q)) :=
  check_sound_get lib_check 148 (lt_lib_length 148 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 149: PM.link1 (rule) -/
theorem PM.link1 {α : Type}
    (a : Formula α)
    (b : Formula α)
    (c : Formula α)
    (h : Deriv (Formula.and (Formula.and a b) c))
    : Deriv a :=
  check_sound_get lib_check 149 (lt_lib_length 149 rfl) (sigmaOf [a, b, c] a)
    (allDeriv_mem _ _ (And.intro h True.intro))

/-- 150: PM.t5_6 (schema) -/
theorem PM.t5_6 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.iff (Formula.imp (Formula.and p (Formula.neg q)) r) (Formula.imp p (Formula.or q r))) :=
  check_sound_get lib_check 150 (lt_lib_length 150 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 151: PM.t3_21 (schema) -/
theorem PM.t3_21 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp q (Formula.imp p (Formula.and p q))) :=
  check_sound_get lib_check 151 (lt_lib_length 151 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 152: PM.t4_42 (schema) -/
theorem PM.t4_42 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.iff p (Formula.or (Formula.and p q) (Formula.and p (Formula.neg q)))) :=
  check_sound_get lib_check 152 (lt_lib_length 152 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 153: PM.t4_57 (schema) -/
theorem PM.t4_57 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.iff (Formula.neg (Formula.and (Formula.neg p) (Formula.neg q))) (Formula.or p q)) :=
  check_sound_get lib_check 153 (lt_lib_length 153 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 154: PM.t2_67 (schema) -/
theorem PM.t2_67 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp (Formula.imp (Formula.or p q) q) (Formula.imp p q)) :=
  check_sound_get lib_check 154 (lt_lib_length 154 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 155: PM.t2_68 (schema) -/
theorem PM.t2_68 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp (Formula.imp (Formula.imp p q) q) (Formula.or p q)) :=
  check_sound_get lib_check 155 (lt_lib_length 155 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 156: PM.t4_55 (schema) -/
theorem PM.t4_55 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.iff (Formula.neg (Formula.and (Formula.neg p) q)) (Formula.or p (Formula.neg q))) :=
  check_sound_get lib_check 156 (lt_lib_length 156 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 157: PM.t2_521 (schema) -/
theorem PM.t2_521 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp (Formula.neg (Formula.imp p q)) (Formula.imp q p)) :=
  check_sound_get lib_check 157 (lt_lib_length 157 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 158: PM.t5_13 (schema) -/
theorem PM.t5_13 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.or (Formula.imp p q) (Formula.imp q p)) :=
  check_sound_get lib_check 158 (lt_lib_length 158 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 159: PM.t2_63 (schema) -/
theorem PM.t2_63 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp (Formula.or p q) (Formula.imp (Formula.or (Formula.neg p) q) q)) :=
  check_sound_get lib_check 159 (lt_lib_length 159 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 160: PM.t2_64 (schema) -/
theorem PM.t2_64 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp (Formula.or p q) (Formula.imp (Formula.or p (Formula.neg q)) p)) :=
  check_sound_get lib_check 160 (lt_lib_length 160 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 161: PM.t2_65 (schema) -/
theorem PM.t2_65 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp (Formula.imp p q) (Formula.imp (Formula.imp p (Formula.neg q)) (Formula.neg p))) :=
  check_sound_get lib_check 161 (lt_lib_length 161 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 162: PM.t4_43 (schema) -/
theorem PM.t4_43 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.iff p (Formula.and (Formula.or p q) (Formula.or p (Formula.neg q)))) :=
  check_sound_get lib_check 162 (lt_lib_length 162 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 163: PM.t5_31 (schema) -/
theorem PM.t5_31 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.imp (Formula.and r (Formula.imp p q)) (Formula.imp p (Formula.and q r))) :=
  check_sound_get lib_check 163 (lt_lib_length 163 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 164: PM.t2_56 (schema) -/
theorem PM.t2_56 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp (Formula.neg q) (Formula.imp (Formula.or p q) p)) :=
  check_sound_get lib_check 164 (lt_lib_length 164 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 165: PM.t2_61 (schema) -/
theorem PM.t2_61 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp (Formula.imp p q) (Formula.imp (Formula.imp (Formula.neg p) q) q)) :=
  check_sound_get lib_check 165 (lt_lib_length 165 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 166: PM.t4_83 (schema) -/
theorem PM.t4_83 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.iff (Formula.and (Formula.imp p q) (Formula.imp (Formula.neg p) q)) q) :=
  check_sound_get lib_check 166 (lt_lib_length 166 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 167: PM.t4_44 (schema) -/
theorem PM.t4_44 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.iff p (Formula.or p (Formula.and p q))) :=
  check_sound_get lib_check 167 (lt_lib_length 167 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 168: PM.sylUnder (rule) -/
theorem PM.sylUnder {α : Type}
    (h : Formula α)
    (y : Formula α)
    (z : Formula α)
    (x : Formula α)
    (d : Deriv (Formula.imp h (Formula.imp y z)))
    : Deriv (Formula.imp h (Formula.imp (Formula.imp x y) (Formula.imp x z))) :=
  check_sound_get lib_check 168 (lt_lib_length 168 rfl) (sigmaOf [h, y, z, x] h)
    (allDeriv_mem _ _ (And.intro d True.intro))

/-- 169: PM.t5_5 (schema) -/
theorem PM.t5_5 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp p (Formula.iff (Formula.imp p q) q)) :=
  check_sound_get lib_check 169 (lt_lib_length 169 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 170: PM.t4_33 (schema) -/
theorem PM.t4_33 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.iff (Formula.or (Formula.or p q) r) (Formula.or p (Formula.or q r))) :=
  check_sound_get lib_check 170 (lt_lib_length 170 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 171: PM.t5_62 (schema) -/
theorem PM.t5_62 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.iff (Formula.or (Formula.and p q) (Formula.neg q)) (Formula.or p (Formula.neg q))) :=
  check_sound_get lib_check 171 (lt_lib_length 171 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 172: PM.t5_36 (schema) -/
theorem PM.t5_36 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.iff (Formula.and p (Formula.iff p q)) (Formula.and q (Formula.iff p q))) :=
  check_sound_get lib_check 172 (lt_lib_length 172 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 173: PM.t5_63 (schema) -/
theorem PM.t5_63 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.iff (Formula.or p q) (Formula.or p (Formula.and (Formula.neg p) q))) :=
  check_sound_get lib_check 173 (lt_lib_length 173 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 174: PM.t4_67 (schema) -/
theorem PM.t4_67 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.iff (Formula.neg (Formula.imp (Formula.neg p) (Formula.neg q))) (Formula.and (Formula.neg p) q)) :=
  check_sound_get lib_check 174 (lt_lib_length 174 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 175: PM.t4_65 (schema) -/
theorem PM.t4_65 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.iff (Formula.neg (Formula.imp (Formula.neg p) q)) (Formula.and (Formula.neg p) (Formula.neg q))) :=
  check_sound_get lib_check 175 (lt_lib_length 175 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 176: PM.t3_41 (schema) -/
theorem PM.t3_41 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.imp (Formula.imp p r) (Formula.imp (Formula.and p q) r)) :=
  check_sound_get lib_check 176 (lt_lib_length 176 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 177: PM.t5_53 (schema) -/
theorem PM.t5_53 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    (s : Formula α)
    : Deriv (Formula.iff (Formula.imp (Formula.or (Formula.or p q) r) s) (Formula.and (Formula.and (Formula.imp p s) (Formula.imp q s)) (Formula.imp r s))) :=
  check_sound_get lib_check 177 (lt_lib_length 177 rfl) (sigmaOf [p, q, r, s] p)
    (allDeriv_mem _ _ True.intro)

/-- 178: PM.t5_41 (schema) -/
theorem PM.t5_41 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.iff (Formula.imp (Formula.imp p q) (Formula.imp p r)) (Formula.imp p (Formula.imp q r))) :=
  check_sound_get lib_check 178 (lt_lib_length 178 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 179: PM.t5_21 (schema) -/
theorem PM.t5_21 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp (Formula.and (Formula.neg p) (Formula.neg q)) (Formula.iff p q)) :=
  check_sound_get lib_check 179 (lt_lib_length 179 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 180: PM.t4_63 (schema) -/
theorem PM.t4_63 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.iff (Formula.neg (Formula.imp p (Formula.neg q))) (Formula.and p q)) :=
  check_sound_get lib_check 180 (lt_lib_length 180 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 181: PM.t5_42 (schema) -/
theorem PM.t5_42 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.iff (Formula.imp p (Formula.imp q r)) (Formula.imp p (Formula.imp q (Formula.and p r)))) :=
  check_sound_get lib_check 181 (lt_lib_length 181 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 182: PM.t3_34 (schema) -/
theorem PM.t3_34 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.imp (Formula.and (Formula.imp q r) (Formula.imp p q)) (Formula.imp p r)) :=
  check_sound_get lib_check 182 (lt_lib_length 182 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 183: PM.link2 (rule) -/
theorem PM.link2 {α : Type}
    (a : Formula α)
    (b : Formula α)
    (c : Formula α)
    (h : Deriv (Formula.and (Formula.and a b) c))
    : Deriv b :=
  check_sound_get lib_check 183 (lt_lib_length 183 rfl) (sigmaOf [a, b, c] a)
    (allDeriv_mem _ _ (And.intro h True.intro))

/-- 184: PM.t4_45 (schema) -/
theorem PM.t4_45 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.iff p (Formula.and p (Formula.or p q))) :=
  check_sound_get lib_check 184 (lt_lib_length 184 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 185: PM.t2_41 (schema) -/
theorem PM.t2_41 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp (Formula.or q (Formula.or p q)) (Formula.or p q)) :=
  check_sound_get lib_check 185 (lt_lib_length 185 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 186: PM.t5_14 (schema) -/
theorem PM.t5_14 {α : Type}
    (p : Formula α)
    (q : Formula α)
    (r : Formula α)
    : Deriv (Formula.or (Formula.imp p q) (Formula.imp q r)) :=
  check_sound_get lib_check 186 (lt_lib_length 186 rfl) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ True.intro)

/-- 187: PM.t2_07 (schema) -/
theorem PM.t2_07 {α : Type}
    (p : Formula α)
    : Deriv (Formula.imp p (Formula.or p p)) :=
  check_sound_get lib_check 187 (lt_lib_length 187 rfl) (sigmaOf [p] p)
    (allDeriv_mem _ _ True.intro)

/-- 188: PM.t5_25 (schema) -/
theorem PM.t5_25 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.iff (Formula.or p q) (Formula.imp (Formula.imp p q) q)) :=
  check_sound_get lib_check 188 (lt_lib_length 188 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 189: PM.t5_4 (schema) -/
theorem PM.t5_4 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.iff (Formula.imp p (Formula.imp p q)) (Formula.imp p q)) :=
  check_sound_get lib_check 189 (lt_lib_length 189 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 190: PM.t4_66 (schema) -/
theorem PM.t4_66 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.iff (Formula.imp (Formula.neg p) (Formula.neg q)) (Formula.or p (Formula.neg q))) :=
  check_sound_get lib_check 190 (lt_lib_length 190 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 191: PM.t2_69 (schema) -/
theorem PM.t2_69 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp (Formula.imp (Formula.imp p q) q) (Formula.imp (Formula.imp q p) p)) :=
  check_sound_get lib_check 191 (lt_lib_length 191 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

/-- 192: PM.t4_82 (schema) -/
theorem PM.t4_82 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.iff (Formula.and (Formula.imp p q) (Formula.imp p (Formula.neg q))) (Formula.neg p)) :=
  check_sound_get lib_check 192 (lt_lib_length 192 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

end DerivCert.Closed
