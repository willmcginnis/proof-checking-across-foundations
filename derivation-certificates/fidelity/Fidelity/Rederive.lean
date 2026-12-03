/-
GENERATED, do not edit. Made by this project's generator script (not published), version 0.2.0
from library-manifest.tsv (sha256 a918069516f0c473fd41a5c5aba560eb4f935a71fde91e4f1cf262232ac0c3fd)
and roots-star1-5-no-hy-195.txt (sha256 81d07788ee11737ab0e75a8e2b2eb85c0275ae0aa38b46709ac1fc242c06e3c8).
195 theorems: 193 re-derived through the closed theorems of DerivCert/Closed.lean (one per library entry), 2 context-general.

Each theorem `Fidelity.<X>` has as its statement the subject theorem `<X>`'s declared type itself
(`type_of% @_root_.<X>`). Each of the 193 is proved from the closed theorem `DerivCert.Closed.<X>` (itself
proved from `DerivCert.check_sound_get DerivCert.lib_check i`) and `Fidelity.thm_iff_deriv`
(through `Fidelity.ofDeriv`, `Fidelity.toDeriv`), applied to the translated binders in order;
the equation between the translated subject formula and the closed theorem's written-out
statement (and each premise) is closed by `rfl`, so Lean checks every
closed statement against the subject's declared type. The 2 context-general ones rewrite with `tr_ctx` and apply `deriv_dist` or `deriv_self_ctx`. The generator is untrusted: Lean checks
each theorem. Fidelity/NoSubjectProof.lean checks that none of them reaches a subject proof.
-/
import Fidelity.Translate
import DerivCert.LibraryCheck
import DerivCert.Closed
import DerivCert.Context

/-- 0: PM.t2_05 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t2_05 : type_of% @_root_.PM.t2_05 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_05 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 1: PM.t2_08 (schema, 1 letter, 0 premises) -/
theorem Fidelity.PM.t2_08 : type_of% @_root_.PM.t2_08 := by
  intro x0
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_08 (Fidelity.tr x0))
    rfl

/-- 2: PM.t2_1 (schema, 1 letter, 0 premises) -/
theorem Fidelity.PM.t2_1 : type_of% @_root_.PM.t2_1 := by
  intro x0
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_1 (Fidelity.tr x0))
    rfl

/-- 3: PM.t2_11 (schema, 1 letter, 0 premises) -/
theorem Fidelity.PM.t2_11 : type_of% @_root_.PM.t2_11 := by
  intro x0
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_11 (Fidelity.tr x0))
    rfl

/-- 4: PM.t3_12 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t3_12 : type_of% @_root_.PM.t3_12 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t3_12 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 5: PM.t2_3 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t2_3 : type_of% @_root_.PM.t2_3 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_3 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 6: PM.t2_04 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t2_04 : type_of% @_root_.PM.t2_04 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_04 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 7: PM.t2_06 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t2_06 : type_of% @_root_.PM.t2_06 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_06 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 8: PM.t2_32 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t2_32 : type_of% @_root_.PM.t2_32 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_32 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 9: PM.t3_2 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t3_2 : type_of% @_root_.PM.t3_2 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t3_2 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 10: PM.t2_02 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t2_02 : type_of% @_root_.PM.t2_02 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_02 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 11: PM.t2_31 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t2_31 : type_of% @_root_.PM.t2_31 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_31 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 12: PM.t2_12 (schema, 1 letter, 0 premises) -/
theorem Fidelity.PM.t2_12 : type_of% @_root_.PM.t2_12 := by
  intro x0
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_12 (Fidelity.tr x0))
    rfl

/-- 13: PM.t2_37 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t2_37 : type_of% @_root_.PM.t2_37 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_37 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 14: PM.t2_38 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t2_38 : type_of% @_root_.PM.t2_38 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_38 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 15: PM.t2_53 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t2_53 : type_of% @_root_.PM.t2_53 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_53 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 16: PM.t3_26 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t3_26 : type_of% @_root_.PM.t3_26 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t3_26 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 17: PM.andE1h (rule, 2 letters, 1 premise) -/
theorem Fidelity.PM.andE1h : type_of% @_root_.PM.andE1h := by
  intro x0 x1 h0
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.andE1h (Fidelity.tr x0) (Fidelity.tr x1)
      (Fidelity.toDeriv h0 rfl))
    rfl

/-- 18: PM.iffMph (rule, 2 letters, 1 premise) -/
theorem Fidelity.PM.iffMph : type_of% @_root_.PM.iffMph := by
  intro x0 x1 h0
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.iffMph (Fidelity.tr x0) (Fidelity.tr x1)
      (Fidelity.toDeriv h0 rfl))
    rfl

/-- 19: PM.andIh (rule, 2 letters, 2 premises) -/
theorem Fidelity.PM.andIh : type_of% @_root_.PM.andIh := by
  intro x0 x1 h0 h1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.andIh (Fidelity.tr x0) (Fidelity.tr x1)
      (Fidelity.toDeriv h0 rfl) (Fidelity.toDeriv h1 rfl))
    rfl

/-- 20: PM.iffIh (rule, 2 letters, 2 premises) -/
theorem Fidelity.PM.iffIh : type_of% @_root_.PM.iffIh := by
  intro x0 x1 h0 h1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.iffIh (Fidelity.tr x0) (Fidelity.tr x1)
      (Fidelity.toDeriv h0 rfl) (Fidelity.toDeriv h1 rfl))
    rfl

/-- 21: PM.sylAnt (rule, 3 letters, 1 premise) -/
theorem Fidelity.PM.sylAnt : type_of% @_root_.PM.sylAnt := by
  intro x0 x1 x2 h0
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.sylAnt (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2)
      (Fidelity.toDeriv h0 rfl))
    rfl

/-- 22: PM.t2_03 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t2_03 : type_of% @_root_.PM.t2_03 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_03 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 23: PM.t2_16 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t2_16 : type_of% @_root_.PM.t2_16 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_16 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 24: PM.t3_1 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t3_1 : type_of% @_root_.PM.t3_1 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t3_1 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 25: PM.t2_13 (schema, 1 letter, 0 premises) -/
theorem Fidelity.PM.t2_13 : type_of% @_root_.PM.t2_13 := by
  intro x0
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_13 (Fidelity.tr x0))
    rfl

/-- 26: PM.t2_14 (schema, 1 letter, 0 premises) -/
theorem Fidelity.PM.t2_14 : type_of% @_root_.PM.t2_14 := by
  intro x0
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_14 (Fidelity.tr x0))
    rfl

/-- 27: PM.t2_15 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t2_15 : type_of% @_root_.PM.t2_15 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_15 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 28: PM.t2_17 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t2_17 : type_of% @_root_.PM.t2_17 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_17 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 29: PM.t3_14 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t3_14 : type_of% @_root_.PM.t3_14 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t3_14 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 30: PM.t3_11 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t3_11 : type_of% @_root_.PM.t3_11 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t3_11 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 31: PM.t3_13 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t3_13 : type_of% @_root_.PM.t3_13 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t3_13 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 32: PM.t3_22 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t3_22 : type_of% @_root_.PM.t3_22 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t3_22 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 33: PM.t2_36 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t2_36 : type_of% @_root_.PM.t2_36 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_36 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 34: PM.t3_27 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t3_27 : type_of% @_root_.PM.t3_27 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t3_27 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 35: PM.andE2h (rule, 2 letters, 1 premise) -/
theorem Fidelity.PM.andE2h : type_of% @_root_.PM.andE2h := by
  intro x0 x1 h0
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.andE2h (Fidelity.tr x0) (Fidelity.tr x1)
      (Fidelity.toDeriv h0 rfl))
    rfl

/-- 36: PM.iffMprh (rule, 2 letters, 1 premise) -/
theorem Fidelity.PM.iffMprh : type_of% @_root_.PM.iffMprh := by
  intro x0 x1 h0
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.iffMprh (Fidelity.tr x0) (Fidelity.tr x1)
      (Fidelity.toDeriv h0 rfl))
    rfl

/-- 37: PM.iffSylAnt (rule, 3 letters, 1 premise) -/
theorem Fidelity.PM.iffSylAnt : type_of% @_root_.PM.iffSylAnt := by
  intro x0 x1 x2 h0
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.iffSylAnt (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2)
      (Fidelity.toDeriv h0 rfl))
    rfl

/-- 38: PM.syl (rule, 3 letters, 2 premises) -/
theorem Fidelity.PM.syl : type_of% @_root_.PM.syl := by
  intro x0 x1 x2 h0 h1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.syl (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2)
      (Fidelity.toDeriv h0 rfl) (Fidelity.toDeriv h1 rfl))
    rfl

/-- 39: PM.t3_3 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t3_3 : type_of% @_root_.PM.t3_3 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t3_3 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 40: PM.t3_31 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t3_31 : type_of% @_root_.PM.t3_31 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t3_31 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 41: PM.t3_37 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t3_37 : type_of% @_root_.PM.t3_37 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t3_37 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 42: PM.sylEnd (rule, 4 letters, 2 premises) -/
theorem Fidelity.PM.sylEnd : type_of% @_root_.PM.sylEnd := by
  intro x0 x1 x2 x3 h0 h1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.sylEnd (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2) (Fidelity.tr x3)
      (Fidelity.toDeriv h0 rfl) (Fidelity.toDeriv h1 rfl))
    rfl

/-- 43: PM.t4_13 (schema, 1 letter, 0 premises) -/
theorem Fidelity.PM.t4_13 : type_of% @_root_.PM.t4_13 := by
  intro x0
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_13 (Fidelity.tr x0))
    rfl

/-- 44: PM.sylCons (rule, 3 letters, 1 premise) -/
theorem Fidelity.PM.sylCons : type_of% @_root_.PM.sylCons := by
  intro x0 x1 x2 h0
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.sylCons (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2)
      (Fidelity.toDeriv h0 rfl))
    rfl

/-- 45: PM.sylMid (rule, 4 letters, 2 premises) -/
theorem Fidelity.PM.sylMid : type_of% @_root_.PM.sylMid := by
  intro x0 x1 x2 x3 h0 h1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.sylMid (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2) (Fidelity.tr x3)
      (Fidelity.toDeriv h0 rfl) (Fidelity.toDeriv h1 rfl))
    rfl

/-- 46: PM.t4_14 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t4_14 : type_of% @_root_.PM.t4_14 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_14 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 47: PM.iffSylCons (rule, 3 letters, 1 premise) -/
theorem Fidelity.PM.iffSylCons : type_of% @_root_.PM.iffSylCons := by
  intro x0 x1 x2 h0
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.iffSylCons (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2)
      (Fidelity.toDeriv h0 rfl))
    rfl

/-- 48: PM.iffSymmh (rule, 2 letters, 1 premise) -/
theorem Fidelity.PM.iffSymmh : type_of% @_root_.PM.iffSymmh := by
  intro x0 x1 h0
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.iffSymmh (Fidelity.tr x0) (Fidelity.tr x1)
      (Fidelity.toDeriv h0 rfl))
    rfl

/-- 49: PM.t3_45 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t3_45 : type_of% @_root_.PM.t3_45 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t3_45 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 50: PM.t2_8 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t2_8 : type_of% @_root_.PM.t2_8 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_8 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 51: PM.t2_6 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t2_6 : type_of% @_root_.PM.t2_6 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_6 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 52: PM.t2_62 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t2_62 : type_of% @_root_.PM.t2_62 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_62 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 53: PM.t2_621 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t2_621 : type_of% @_root_.PM.t2_621 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_621 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 54: PM.t2_73 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t2_73 : type_of% @_root_.PM.t2_73 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_73 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 55: PM.t2_74 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t2_74 : type_of% @_root_.PM.t2_74 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_74 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 56: PM.t2_75 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t2_75 : type_of% @_root_.PM.t2_75 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_75 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 57: PM.t2_76 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t2_76 : type_of% @_root_.PM.t2_76 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_76 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 58: PM.t2_81 (schema, 4 letters, 0 premises) -/
theorem Fidelity.PM.t2_81 : type_of% @_root_.PM.t2_81 := by
  intro x0 x1 x2 x3
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_81 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2) (Fidelity.tr x3))
    rfl

/-- 59: PM.t2_82 (schema, 4 letters, 0 premises) -/
theorem Fidelity.PM.t2_82 : type_of% @_root_.PM.t2_82 := by
  intro x0 x1 x2 x3
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_82 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2) (Fidelity.tr x3))
    rfl

/-- 60: PM.t2_83 (schema, 4 letters, 0 premises) -/
theorem Fidelity.PM.t2_83 : type_of% @_root_.PM.t2_83 := by
  intro x0 x1 x2 x3
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_83 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2) (Fidelity.tr x3))
    rfl

/-- 61: PM.t3_47 (schema, 4 letters, 0 premises) -/
theorem Fidelity.PM.t3_47 : type_of% @_root_.PM.t3_47 := by
  intro x0 x1 x2 x3
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t3_47 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2) (Fidelity.tr x3))
    rfl

/-- 62: PM.t4_11 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t4_11 : type_of% @_root_.PM.t4_11 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_11 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 63: PM.iffTransh (rule, 3 letters, 2 premises) -/
theorem Fidelity.PM.iffTransh : type_of% @_root_.PM.iffTransh := by
  intro x0 x1 x2 h0 h1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.iffTransh (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2)
      (Fidelity.toDeriv h0 rfl) (Fidelity.toDeriv h1 rfl))
    rfl

/-- 64: PM.t4_15 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t4_15 : type_of% @_root_.PM.t4_15 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_15 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 65: PM.t4_32 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t4_32 : type_of% @_root_.PM.t4_32 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_32 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 66: PM.t3_48 (schema, 4 letters, 0 premises) -/
theorem Fidelity.PM.t3_48 : type_of% @_root_.PM.t3_48 := by
  intro x0 x1 x2 x3
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t3_48 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2) (Fidelity.tr x3))
    rfl

/-- 67: PM.t4_39 (schema, 4 letters, 0 premises) -/
theorem Fidelity.PM.t4_39 : type_of% @_root_.PM.t4_39 := by
  intro x0 x1 x2 x3
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_39 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2) (Fidelity.tr x3))
    rfl

/-- 68: PM.t2_77 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t2_77 : type_of% @_root_.PM.t2_77 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_77 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 69: PM.t3_43 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t3_43 : type_of% @_root_.PM.t3_43 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t3_43 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 70: PM.t2_54 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t2_54 : type_of% @_root_.PM.t2_54 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_54 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 71: PM.t4_41 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t4_41 : type_of% @_root_.PM.t4_41 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_41 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 72: PM.t4_76 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t4_76 : type_of% @_root_.PM.t4_76 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_76 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 73: PM.t5_3 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t5_3 : type_of% @_root_.PM.t5_3 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t5_3 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 74: PM.t4_38 (schema, 4 letters, 0 premises) -/
theorem Fidelity.PM.t4_38 : type_of% @_root_.PM.t4_38 := by
  intro x0 x1 x2 x3
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_38 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2) (Fidelity.tr x3))
    rfl

/-- 75: PM.t5_32 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t5_32 : type_of% @_root_.PM.t5_32 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t5_32 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 76: PM.t4_22 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t4_22 : type_of% @_root_.PM.t4_22 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_22 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 77: PM.t2_25 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t2_25 : type_of% @_root_.PM.t2_25 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_25 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 78: PM.t2_26 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t2_26 : type_of% @_root_.PM.t2_26 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_26 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 79: PM.t2_27 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t2_27 : type_of% @_root_.PM.t2_27 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_27 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 80: PM.t3_35 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t3_35 : type_of% @_root_.PM.t3_35 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t3_35 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 81: PM.t4_3 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t4_3 : type_of% @_root_.PM.t4_3 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_3 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 82: PM.t4_12 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t4_12 : type_of% @_root_.PM.t4_12 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_12 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 83: PM.t2_2 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t2_2 : type_of% @_root_.PM.t2_2 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_2 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 84: PM.t2_21 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t2_21 : type_of% @_root_.PM.t2_21 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_21 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 85: PM.t4_2 (schema, 1 letter, 0 premises) -/
theorem Fidelity.PM.t4_2 : type_of% @_root_.PM.t4_2 := by
  intro x0
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_2 (Fidelity.tr x0))
    rfl

/-- 86: PM.t4_21 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t4_21 : type_of% @_root_.PM.t4_21 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_21 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 87: PM.t4_86 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t4_86 : type_of% @_root_.PM.t4_86 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_86 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 88: PM.t4_36 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t4_36 : type_of% @_root_.PM.t4_36 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_36 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 89: PM.ofPf (rule, 1 letter, 1 premise) -/
theorem Fidelity.PM.ofPf : type_of% @_root_.PM.ofPf := by
  intro x0 h0
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.ofPf (Fidelity.tr x0)
      (Fidelity.toDeriv h0 rfl))
    rfl

/-- 90: PM.comm (rule, 3 letters, 1 premise) -/
theorem Fidelity.PM.comm : type_of% @_root_.PM.comm := by
  intro x0 x1 x2 h0
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.comm (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2)
      (Fidelity.toDeriv h0 rfl))
    rfl

/-- 91: PM.pm2_73 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.pm2_73 : type_of% @_root_.PM.pm2_73 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.pm2_73 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 92: PM.pm2_74 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.pm2_74 : type_of% @_root_.PM.pm2_74 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.pm2_74 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 93: PM.pm2_75 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.pm2_75 : type_of% @_root_.PM.pm2_75 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.pm2_75 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 94: PM.pm2_76 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.pm2_76 : type_of% @_root_.PM.pm2_76 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.pm2_76 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 95: PM.pm2_77 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.pm2_77 : type_of% @_root_.PM.pm2_77 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.pm2_77 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 96: PM.kI (rule, 2 letters, 1 premise) -/
theorem Fidelity.PM.kI : type_of% @_root_.PM.kI := by
  intro x0 x1 h0
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.kI (Fidelity.tr x0) (Fidelity.tr x1)
      (Fidelity.toDeriv h0 rfl))
    rfl

/-- 97: PM.t4_84 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t4_84 : type_of% @_root_.PM.t4_84 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_84 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 98: PM.t4_85 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t4_85 : type_of% @_root_.PM.t4_85 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_85 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 99: PM.t3_33 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t3_33 : type_of% @_root_.PM.t3_33 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t3_33 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 100: PM.t3_44 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t3_44 : type_of% @_root_.PM.t3_44 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t3_44 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 101: PM.t4_77 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t4_77 : type_of% @_root_.PM.t4_77 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_77 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 102: PM.t4_31 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t4_31 : type_of% @_root_.PM.t4_31 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_31 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 103: PM.t4_6 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t4_6 : type_of% @_root_.PM.t4_6 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_6 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 104: PM.t4_62 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t4_62 : type_of% @_root_.PM.t4_62 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_62 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 105: PM.t4_51 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t4_51 : type_of% @_root_.PM.t4_51 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_51 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 106: PM.t2_46 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t2_46 : type_of% @_root_.PM.t2_46 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_46 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 107: PM.t2_48 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t2_48 : type_of% @_root_.PM.t2_48 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_48 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 108: PM.t2_51 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t2_51 : type_of% @_root_.PM.t2_51 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_51 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 109: PM.t3_4 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t3_4 : type_of% @_root_.PM.t3_4 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t3_4 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 110: PM.t5_1 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t5_1 : type_of% @_root_.PM.t5_1 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t5_1 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 111: PM.t5_501 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t5_501 : type_of% @_root_.PM.t5_501 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t5_501 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 112: PM.t4_4 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t4_4 : type_of% @_root_.PM.t4_4 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_4 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 113: PM.t4_5 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t4_5 : type_of% @_root_.PM.t4_5 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_5 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 114: PM.t4_52 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t4_52 : type_of% @_root_.PM.t4_52 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_52 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 115: PM.t4_53 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t4_53 : type_of% @_root_.PM.t4_53 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_53 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 116: PM.t4_37 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t4_37 : type_of% @_root_.PM.t4_37 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_37 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 117: PM.t4_25 (schema, 1 letter, 0 premises) -/
theorem Fidelity.PM.t4_25 : type_of% @_root_.PM.t4_25 := by
  intro x0
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_25 (Fidelity.tr x0))
    rfl

/-- 118: PM.t2_4 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t2_4 : type_of% @_root_.PM.t2_4 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_4 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 119: PM.t2_42 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t2_42 : type_of% @_root_.PM.t2_42 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_42 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 120: PM.t2_43 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t2_43 : type_of% @_root_.PM.t2_43 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_43 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 121: PM.t4_24 (schema, 1 letter, 0 premises) -/
theorem Fidelity.PM.t4_24 : type_of% @_root_.PM.t4_24 := by
  intro x0
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_24 (Fidelity.tr x0))
    rfl

/-- 122: PM.t4_61 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t4_61 : type_of% @_root_.PM.t4_61 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_61 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 123: PM.t5_22 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t5_22 : type_of% @_root_.PM.t5_22 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t5_22 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 124: PM.t4_8 (schema, 1 letter, 0 premises) -/
theorem Fidelity.PM.t4_8 : type_of% @_root_.PM.t4_8 := by
  intro x0
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_8 (Fidelity.tr x0))
    rfl

/-- 125: PM.t4_64 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t4_64 : type_of% @_root_.PM.t4_64 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_64 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 126: PM.t5_44 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t5_44 : type_of% @_root_.PM.t5_44 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t5_44 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 127: PM.t5_35 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t5_35 : type_of% @_root_.PM.t5_35 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t5_35 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 128: PM.t5_12 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t5_12 : type_of% @_root_.PM.t5_12 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t5_12 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 129: PM.t3_24 (schema, 1 letter, 0 premises) -/
theorem Fidelity.PM.t3_24 : type_of% @_root_.PM.t3_24 := by
  intro x0
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t3_24 (Fidelity.tr x0))
    rfl

/-- 130: PM.t4_54 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t4_54 : type_of% @_root_.PM.t4_54 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_54 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 131: PM.t4_56 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t4_56 : type_of% @_root_.PM.t4_56 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_56 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 132: PM.t4_1 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t4_1 : type_of% @_root_.PM.t4_1 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_1 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 133: PM.t4_87 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t4_87 : type_of% @_root_.PM.t4_87 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_87 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 134: PM.t2_24 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t2_24 : type_of% @_root_.PM.t2_24 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_24 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 135: PM.t2_01 (schema, 1 letter, 0 premises) -/
theorem Fidelity.PM.t2_01 : type_of% @_root_.PM.t2_01 := by
  intro x0
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_01 (Fidelity.tr x0))
    rfl

/-- 136: PM.t2_18 (schema, 1 letter, 0 premises) -/
theorem Fidelity.PM.t2_18 : type_of% @_root_.PM.t2_18 := by
  intro x0
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_18 (Fidelity.tr x0))
    rfl

/-- 137: PM.t3_42 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t3_42 : type_of% @_root_.PM.t3_42 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t3_42 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 138: PM.t4_81 (schema, 1 letter, 0 premises) -/
theorem Fidelity.PM.t4_81 : type_of% @_root_.PM.t4_81 := by
  intro x0
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_81 (Fidelity.tr x0))
    rfl

/-- 139: PM.t2_55 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t2_55 : type_of% @_root_.PM.t2_55 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_55 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 140: PM.t2_85 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t2_85 : type_of% @_root_.PM.t2_85 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_85 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 141: PM.t2_86 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t2_86 : type_of% @_root_.PM.t2_86 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_86 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 142: PM.t2_45 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t2_45 : type_of% @_root_.PM.t2_45 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_45 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 143: PM.t2_49 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t2_49 : type_of% @_root_.PM.t2_49 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_49 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 144: PM.t2_52 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t2_52 : type_of% @_root_.PM.t2_52 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_52 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 145: PM.link3 (rule, 3 letters, 1 premise) -/
theorem Fidelity.PM.link3 : type_of% @_root_.PM.link3 := by
  intro x0 x1 x2 h0
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.link3 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2)
      (Fidelity.toDeriv h0 rfl))
    rfl

/-- 146: PM.t2_47 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t2_47 : type_of% @_root_.PM.t2_47 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_47 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 147: PM.t2_5 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t2_5 : type_of% @_root_.PM.t2_5 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_5 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 148: PM.t5_11 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t5_11 : type_of% @_root_.PM.t5_11 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t5_11 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 149: PM.link1 (rule, 3 letters, 1 premise) -/
theorem Fidelity.PM.link1 : type_of% @_root_.PM.link1 := by
  intro x0 x1 x2 h0
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.link1 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2)
      (Fidelity.toDeriv h0 rfl))
    rfl

/-- 150: PM.t5_6 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t5_6 : type_of% @_root_.PM.t5_6 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t5_6 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 151: PM.t3_21 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t3_21 : type_of% @_root_.PM.t3_21 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t3_21 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 152: PM.t4_42 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t4_42 : type_of% @_root_.PM.t4_42 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_42 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 153: PM.t4_57 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t4_57 : type_of% @_root_.PM.t4_57 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_57 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 154: PM.t2_67 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t2_67 : type_of% @_root_.PM.t2_67 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_67 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 155: PM.t2_68 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t2_68 : type_of% @_root_.PM.t2_68 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_68 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 156: PM.t4_55 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t4_55 : type_of% @_root_.PM.t4_55 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_55 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 157: PM.t2_521 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t2_521 : type_of% @_root_.PM.t2_521 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_521 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 158: PM.t5_13 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t5_13 : type_of% @_root_.PM.t5_13 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t5_13 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 159: PM.t2_63 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t2_63 : type_of% @_root_.PM.t2_63 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_63 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 160: PM.t2_64 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t2_64 : type_of% @_root_.PM.t2_64 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_64 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 161: PM.t2_65 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t2_65 : type_of% @_root_.PM.t2_65 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_65 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 162: PM.t4_43 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t4_43 : type_of% @_root_.PM.t4_43 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_43 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 163: PM.t5_31 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t5_31 : type_of% @_root_.PM.t5_31 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t5_31 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 164: PM.t2_56 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t2_56 : type_of% @_root_.PM.t2_56 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_56 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 165: PM.t2_61 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t2_61 : type_of% @_root_.PM.t2_61 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_61 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 166: PM.t4_83 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t4_83 : type_of% @_root_.PM.t4_83 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_83 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 167: PM.t4_44 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t4_44 : type_of% @_root_.PM.t4_44 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_44 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 168: PM.sylUnder (rule, 4 letters, 1 premise) -/
theorem Fidelity.PM.sylUnder : type_of% @_root_.PM.sylUnder := by
  intro x0 x1 x2 x3 h0
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.sylUnder (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2) (Fidelity.tr x3)
      (Fidelity.toDeriv h0 rfl))
    rfl

/-- 169: PM.t5_5 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t5_5 : type_of% @_root_.PM.t5_5 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t5_5 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 170: PM.t4_33 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t4_33 : type_of% @_root_.PM.t4_33 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_33 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 171: PM.t5_62 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t5_62 : type_of% @_root_.PM.t5_62 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t5_62 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 172: PM.t5_36 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t5_36 : type_of% @_root_.PM.t5_36 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t5_36 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 173: PM.t5_63 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t5_63 : type_of% @_root_.PM.t5_63 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t5_63 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 174: PM.t4_67 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t4_67 : type_of% @_root_.PM.t4_67 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_67 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 175: PM.t4_65 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t4_65 : type_of% @_root_.PM.t4_65 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_65 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 176: PM.t3_41 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t3_41 : type_of% @_root_.PM.t3_41 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t3_41 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 177: PM.t5_53 (schema, 4 letters, 0 premises) -/
theorem Fidelity.PM.t5_53 : type_of% @_root_.PM.t5_53 := by
  intro x0 x1 x2 x3
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t5_53 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2) (Fidelity.tr x3))
    rfl

/-- 178: PM.t5_41 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t5_41 : type_of% @_root_.PM.t5_41 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t5_41 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 179: PM.t5_21 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t5_21 : type_of% @_root_.PM.t5_21 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t5_21 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 180: PM.t4_63 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t4_63 : type_of% @_root_.PM.t4_63 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_63 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 181: PM.t5_42 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t5_42 : type_of% @_root_.PM.t5_42 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t5_42 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 182: PM.t3_34 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t3_34 : type_of% @_root_.PM.t3_34 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t3_34 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 183: PM.link2 (rule, 3 letters, 1 premise) -/
theorem Fidelity.PM.link2 : type_of% @_root_.PM.link2 := by
  intro x0 x1 x2 h0
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.link2 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2)
      (Fidelity.toDeriv h0 rfl))
    rfl

/-- 184: PM.t4_45 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t4_45 : type_of% @_root_.PM.t4_45 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_45 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 185: PM.t2_41 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t2_41 : type_of% @_root_.PM.t2_41 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_41 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 186: PM.t5_14 (schema, 3 letters, 0 premises) -/
theorem Fidelity.PM.t5_14 : type_of% @_root_.PM.t5_14 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t5_14 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl

/-- 187: PM.t2_07 (schema, 1 letter, 0 premises) -/
theorem Fidelity.PM.t2_07 : type_of% @_root_.PM.t2_07 := by
  intro x0
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_07 (Fidelity.tr x0))
    rfl

/-- 188: PM.t5_25 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t5_25 : type_of% @_root_.PM.t5_25 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t5_25 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 189: PM.t5_4 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t5_4 : type_of% @_root_.PM.t5_4 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t5_4 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 190: PM.t4_66 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t4_66 : type_of% @_root_.PM.t4_66 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_66 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 191: PM.t2_69 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t2_69 : type_of% @_root_.PM.t2_69 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_69 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- 192: PM.t4_82 (schema, 2 letters, 0 premises) -/
theorem Fidelity.PM.t4_82 : type_of% @_root_.PM.t4_82 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t4_82 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl

/-- PM.Pf.dist (context-general: through DerivCert.deriv_dist and Fidelity.tr_ctx) -/
theorem Fidelity.PM.Pf.dist : type_of% @_root_.PM.Pf.dist := by
  intro Γ a b
  apply Fidelity.thm_iff_deriv.2
  show DerivCert.Deriv (DerivCert.Formula.imp (Fidelity.tr (_root_.PM.ctx Γ (_root_.PM.F.imp a b)))
    (DerivCert.Formula.imp (Fidelity.tr (_root_.PM.ctx Γ a)) (Fidelity.tr (_root_.PM.ctx Γ b))))
  rw [Fidelity.tr_ctx Γ (_root_.PM.F.imp a b), Fidelity.tr_ctx Γ a, Fidelity.tr_ctx Γ b]
  exact DerivCert.deriv_dist (Γ.map Fidelity.tr) (Fidelity.tr a) (Fidelity.tr b)

/-- PM.Pf.self_ctx (context-general: through DerivCert.deriv_self_ctx and Fidelity.tr_ctx) -/
theorem Fidelity.PM.Pf.self_ctx : type_of% @_root_.PM.Pf.self_ctx := by
  intro Γ φ
  apply Fidelity.thm_iff_deriv.2
  show DerivCert.Deriv (DerivCert.Formula.imp (Fidelity.tr φ) (Fidelity.tr (_root_.PM.ctx Γ φ)))
  rw [Fidelity.tr_ctx Γ φ]
  exact DerivCert.deriv_self_ctx (Γ.map Fidelity.tr) (Fidelity.tr φ)
