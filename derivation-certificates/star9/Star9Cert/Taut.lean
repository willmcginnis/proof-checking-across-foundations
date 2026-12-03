/-
GENERATED, do not edit. Made by this project's unpublished generator script, version 0.1.0
from derivation-certificates/DerivCert/Library.lean
(sha256 d6e58b4f06537e9c0cdc00d2738696233b53f989c2ca9be27e30d974202f2a6a)
and the goal tautF of PM/Found9/Star9_31Printed.lean at 757ca2d (p q r s as var 0..3, F.imp as Formula.imp).
11 entries (7 schemas, 4 rules), 87 lines, at indices 193..203 of libP = DerivCert.lib ++ taut.
Route: Kalmár's lemma, letter by letter (a decision tree over the letters; each leaf
derives C ⊃ T, C the conjunction of its literals; the inner nodes eliminate the split letters
by ✱3·3 and ✱2·6). The generator is untrusted: DerivCert.check, run by the kernel over libP
(Star9Cert/TautCheck.lean), decides whether each certificate derives its goal.
-/
import DerivCert

namespace Star9Cert

/-- 193: Star9Cert.Taut.andIntroUnder (rule, 3 letters, 2 premises, 5 lines) -/
def t193_Star9Cert_Taut_andIntroUnder : DerivCert.Entry where
  name := "Star9Cert.Taut.andIntroUnder"
  hyps := [(.imp (.var 0) (.var 1)), (.imp (.var 0) (.var 2))]
  goal := (.imp (.var 0) (.and (.var 1) (.var 2)))
  steps := [
    .hyp 0,  -- 0
    .hyp 1,  -- 1
    .lem 19 [(.imp (.var 0) (.var 1)), (.imp (.var 0) (.var 2))] [0, 1],  -- 2
    .lem 69 [(.var 0), (.var 1), (.var 2)] [],  -- 3
    .mp 2 3  -- 4
  ]

/-- 194: Star9Cert.Taut.norUnder (rule, 3 letters, 2 premises, 6 lines) -/
def t194_Star9Cert_Taut_norUnder : DerivCert.Entry where
  name := "Star9Cert.Taut.norUnder"
  hyps := [(.imp (.var 0) (.neg (.var 1))), (.imp (.var 0) (.neg (.var 2)))]
  goal := (.imp (.var 0) (.neg (.or (.var 1) (.var 2))))
  steps := [
    .hyp 0,  -- 0
    .hyp 1,  -- 1
    .lem 193 [(.var 0), (.neg (.var 1)), (.neg (.var 2))] [0, 1],  -- 2
    .lem 131 [(.var 1), (.var 2)] [],  -- 3
    .lem 18 [(.and (.neg (.var 1)) (.neg (.var 2))), (.neg (.or (.var 1) (.var 2)))] [3],  -- 4
    .lem 38 [(.var 0), (.and (.neg (.var 1)) (.neg (.var 2))), (.neg (.or (.var 1) (.var 2)))] [2, 4]  -- 5
  ]

/-- 195: Star9Cert.Taut.cases (rule, 2 letters, 2 premises, 5 lines) -/
def t195_Star9Cert_Taut_cases : DerivCert.Entry where
  name := "Star9Cert.Taut.cases"
  hyps := [(.imp (.var 0) (.var 1)), (.imp (.neg (.var 0)) (.var 1))]
  goal := (.var 1)
  steps := [
    .hyp 0,  -- 0
    .hyp 1,  -- 1
    .lem 51 [(.var 0), (.var 1)] [],  -- 2
    .mp 1 2,  -- 3
    .mp 0 3  -- 4
  ]

/-- 196: Star9Cert.Taut.casesUnder (rule, 3 letters, 2 premises, 7 lines) -/
def t196_Star9Cert_Taut_casesUnder : DerivCert.Entry where
  name := "Star9Cert.Taut.casesUnder"
  hyps := [(.imp (.and (.var 0) (.var 1)) (.var 2)), (.imp (.and (.neg (.var 0)) (.var 1)) (.var 2))]
  goal := (.imp (.var 1) (.var 2))
  steps := [
    .hyp 0,  -- 0
    .hyp 1,  -- 1
    .lem 39 [(.var 0), (.var 1), (.var 2)] [],  -- 2
    .mp 0 2,  -- 3
    .lem 39 [(.neg (.var 0)), (.var 1), (.var 2)] [],  -- 4
    .mp 1 4,  -- 5
    .lem 195 [(.var 0), (.imp (.var 1) (.var 2))] [3, 5]  -- 6
  ]

/-- 197: Star9Cert.Taut.tautF_case_v2 (schema, 4 letters, 0 premises, 6 lines) -/
def t197_Star9Cert_Taut_tautF_case_v2 : DerivCert.Entry where
  name := "Star9Cert.Taut.tautF_case_v2"
  hyps := []
  goal := (.imp (.var 2) (.or (.or (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 0)) (.neg (.var 0))))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2))) (.or (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 1)) (.neg (.var 1))))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2)))))
  steps := [
    .lem 1 [(.var 2)] [],  -- 0
    .add (.neg (.or (.var 0) (.var 1))) (.var 2),  -- 1
    .add (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 0)) (.neg (.var 0))))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2)),  -- 2
    .lem 38 [(.var 2), (.or (.neg (.or (.var 0) (.var 1))) (.var 2)), (.or (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 0)) (.neg (.var 0))))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2)))] [1, 2],  -- 3
    .lem 83 [(.or (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 0)) (.neg (.var 0))))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2))), (.or (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 1)) (.neg (.var 1))))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2)))] [],  -- 4
    .lem 38 [(.var 2), (.or (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 0)) (.neg (.var 0))))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2))), (.or (.or (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 0)) (.neg (.var 0))))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2))) (.or (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 1)) (.neg (.var 1))))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2))))] [3, 4]  -- 5
  ]

/-- 198: Star9Cert.Taut.tautF_case_nv2_v0 (schema, 4 letters, 0 premises, 18 lines) -/
def t198_Star9Cert_Taut_tautF_case_nv2_v0 : DerivCert.Entry where
  name := "Star9Cert.Taut.tautF_case_nv2_v0"
  hyps := []
  goal := (.imp (.and (.var 0) (.neg (.var 2))) (.or (.or (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 0)) (.neg (.var 0))))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2))) (.or (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 1)) (.neg (.var 1))))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2)))))
  steps := [
    .lem 34 [(.var 0), (.neg (.var 2))] [],  -- 0
    .add (.neg (.or (.var 0) (.var 2))) (.neg (.var 2)),  -- 1
    .lem 38 [(.and (.var 0) (.neg (.var 2))), (.neg (.var 2)), (.or (.neg (.or (.var 0) (.var 2))) (.neg (.var 2)))] [0, 1],  -- 2
    .lem 12 [(.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))] [],  -- 3
    .lem 38 [(.and (.var 0) (.neg (.var 2))), (.or (.neg (.or (.var 0) (.var 2))) (.neg (.var 2))), (.neg (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))))] [2, 3],  -- 4
    .lem 16 [(.var 0), (.neg (.var 2))] [],  -- 5
    .add (.var 3) (.var 0),  -- 6
    .lem 38 [(.and (.var 0) (.neg (.var 2))), (.var 0), (.or (.var 3) (.var 0))] [5, 6],  -- 7
    .lem 12 [(.or (.var 3) (.var 0))] [],  -- 8
    .lem 38 [(.and (.var 0) (.neg (.var 2))), (.or (.var 3) (.var 0)), (.neg (.neg (.or (.var 3) (.var 0))))] [7, 8],  -- 9
    .lem 12 [(.var 0)] [],  -- 10
    .lem 38 [(.and (.var 0) (.neg (.var 2))), (.var 0), (.neg (.neg (.var 0)))] [5, 10],  -- 11
    .lem 194 [(.and (.var 0) (.neg (.var 2))), (.neg (.or (.var 3) (.var 0))), (.neg (.var 0))] [9, 11],  -- 12
    .lem 194 [(.and (.var 0) (.neg (.var 2))), (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))), (.imp (.or (.var 3) (.var 0)) (.neg (.var 0)))] [4, 12],  -- 13
    .lem 83 [(.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 0)) (.neg (.var 0))))), (.or (.neg (.or (.var 0) (.var 1))) (.var 2))] [],  -- 14
    .lem 38 [(.and (.var 0) (.neg (.var 2))), (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 0)) (.neg (.var 0))))), (.or (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 0)) (.neg (.var 0))))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2)))] [13, 14],  -- 15
    .lem 83 [(.or (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 0)) (.neg (.var 0))))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2))), (.or (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 1)) (.neg (.var 1))))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2)))] [],  -- 16
    .lem 38 [(.and (.var 0) (.neg (.var 2))), (.or (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 0)) (.neg (.var 0))))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2))), (.or (.or (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 0)) (.neg (.var 0))))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2))) (.or (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 1)) (.neg (.var 1))))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2))))] [15, 16]  -- 17
  ]

/-- 199: Star9Cert.Taut.tautF_case_nv2_nv0_v1 (schema, 4 letters, 0 premises, 20 lines) -/
def t199_Star9Cert_Taut_tautF_case_nv2_nv0_v1 : DerivCert.Entry where
  name := "Star9Cert.Taut.tautF_case_nv2_nv0_v1"
  hyps := []
  goal := (.imp (.and (.var 1) (.and (.neg (.var 0)) (.neg (.var 2)))) (.or (.or (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 0)) (.neg (.var 0))))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2))) (.or (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 1)) (.neg (.var 1))))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2)))))
  steps := [
    .lem 34 [(.neg (.var 0)), (.neg (.var 2))] [],  -- 0
    .lem 34 [(.var 1), (.and (.neg (.var 0)) (.neg (.var 2)))] [],  -- 1
    .lem 38 [(.and (.var 1) (.and (.neg (.var 0)) (.neg (.var 2)))), (.and (.neg (.var 0)) (.neg (.var 2))), (.neg (.var 2))] [1, 0],  -- 2
    .add (.neg (.or (.var 0) (.var 2))) (.neg (.var 2)),  -- 3
    .lem 38 [(.and (.var 1) (.and (.neg (.var 0)) (.neg (.var 2)))), (.neg (.var 2)), (.or (.neg (.or (.var 0) (.var 2))) (.neg (.var 2)))] [2, 3],  -- 4
    .lem 12 [(.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))] [],  -- 5
    .lem 38 [(.and (.var 1) (.and (.neg (.var 0)) (.neg (.var 2)))), (.or (.neg (.or (.var 0) (.var 2))) (.neg (.var 2))), (.neg (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))))] [4, 5],  -- 6
    .lem 16 [(.var 1), (.and (.neg (.var 0)) (.neg (.var 2)))] [],  -- 7
    .add (.var 3) (.var 1),  -- 8
    .lem 38 [(.and (.var 1) (.and (.neg (.var 0)) (.neg (.var 2)))), (.var 1), (.or (.var 3) (.var 1))] [7, 8],  -- 9
    .lem 12 [(.or (.var 3) (.var 1))] [],  -- 10
    .lem 38 [(.and (.var 1) (.and (.neg (.var 0)) (.neg (.var 2)))), (.or (.var 3) (.var 1)), (.neg (.neg (.or (.var 3) (.var 1))))] [9, 10],  -- 11
    .lem 12 [(.var 1)] [],  -- 12
    .lem 38 [(.and (.var 1) (.and (.neg (.var 0)) (.neg (.var 2)))), (.var 1), (.neg (.neg (.var 1)))] [7, 12],  -- 13
    .lem 194 [(.and (.var 1) (.and (.neg (.var 0)) (.neg (.var 2)))), (.neg (.or (.var 3) (.var 1))), (.neg (.var 1))] [11, 13],  -- 14
    .lem 194 [(.and (.var 1) (.and (.neg (.var 0)) (.neg (.var 2)))), (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))), (.imp (.or (.var 3) (.var 1)) (.neg (.var 1)))] [6, 14],  -- 15
    .lem 83 [(.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 1)) (.neg (.var 1))))), (.or (.neg (.or (.var 0) (.var 1))) (.var 2))] [],  -- 16
    .lem 38 [(.and (.var 1) (.and (.neg (.var 0)) (.neg (.var 2)))), (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 1)) (.neg (.var 1))))), (.or (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 1)) (.neg (.var 1))))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2)))] [15, 16],  -- 17
    .add (.or (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 0)) (.neg (.var 0))))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2))) (.or (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 1)) (.neg (.var 1))))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2))),  -- 18
    .lem 38 [(.and (.var 1) (.and (.neg (.var 0)) (.neg (.var 2)))), (.or (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 1)) (.neg (.var 1))))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2))), (.or (.or (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 0)) (.neg (.var 0))))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2))) (.or (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 1)) (.neg (.var 1))))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2))))] [17, 18]  -- 19
  ]

/-- 200: Star9Cert.Taut.tautF_case_nv2_nv0_nv1 (schema, 4 letters, 0 premises, 11 lines) -/
def t200_Star9Cert_Taut_tautF_case_nv2_nv0_nv1 : DerivCert.Entry where
  name := "Star9Cert.Taut.tautF_case_nv2_nv0_nv1"
  hyps := []
  goal := (.imp (.and (.neg (.var 1)) (.and (.neg (.var 0)) (.neg (.var 2)))) (.or (.or (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 0)) (.neg (.var 0))))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2))) (.or (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 1)) (.neg (.var 1))))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2)))))
  steps := [
    .lem 16 [(.neg (.var 0)), (.neg (.var 2))] [],  -- 0
    .lem 34 [(.neg (.var 1)), (.and (.neg (.var 0)) (.neg (.var 2)))] [],  -- 1
    .lem 38 [(.and (.neg (.var 1)) (.and (.neg (.var 0)) (.neg (.var 2)))), (.and (.neg (.var 0)) (.neg (.var 2))), (.neg (.var 0))] [1, 0],  -- 2
    .lem 16 [(.neg (.var 1)), (.and (.neg (.var 0)) (.neg (.var 2)))] [],  -- 3
    .lem 194 [(.and (.neg (.var 1)) (.and (.neg (.var 0)) (.neg (.var 2)))), (.var 0), (.var 1)] [2, 3],  -- 4
    .lem 83 [(.neg (.or (.var 0) (.var 1))), (.var 2)] [],  -- 5
    .lem 38 [(.and (.neg (.var 1)) (.and (.neg (.var 0)) (.neg (.var 2)))), (.neg (.or (.var 0) (.var 1))), (.or (.neg (.or (.var 0) (.var 1))) (.var 2))] [4, 5],  -- 6
    .add (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 0)) (.neg (.var 0))))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2)),  -- 7
    .lem 38 [(.and (.neg (.var 1)) (.and (.neg (.var 0)) (.neg (.var 2)))), (.or (.neg (.or (.var 0) (.var 1))) (.var 2)), (.or (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 0)) (.neg (.var 0))))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2)))] [6, 7],  -- 8
    .lem 83 [(.or (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 0)) (.neg (.var 0))))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2))), (.or (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 1)) (.neg (.var 1))))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2)))] [],  -- 9
    .lem 38 [(.and (.neg (.var 1)) (.and (.neg (.var 0)) (.neg (.var 2)))), (.or (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 0)) (.neg (.var 0))))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2))), (.or (.or (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 0)) (.neg (.var 0))))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2))) (.or (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 1)) (.neg (.var 1))))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2))))] [8, 9]  -- 10
  ]

/-- 201: Star9Cert.Taut.tautF_case_nv2_nv0 (schema, 4 letters, 0 premises, 3 lines) -/
def t201_Star9Cert_Taut_tautF_case_nv2_nv0 : DerivCert.Entry where
  name := "Star9Cert.Taut.tautF_case_nv2_nv0"
  hyps := []
  goal := (.imp (.and (.neg (.var 0)) (.neg (.var 2))) (.or (.or (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 0)) (.neg (.var 0))))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2))) (.or (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 1)) (.neg (.var 1))))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2)))))
  steps := [
    .lem 199 [] [],  -- 0
    .lem 200 [] [],  -- 1
    .lem 196 [(.var 1), (.and (.neg (.var 0)) (.neg (.var 2))), (.or (.or (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 0)) (.neg (.var 0))))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2))) (.or (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 1)) (.neg (.var 1))))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2))))] [0, 1]  -- 2
  ]

/-- 202: Star9Cert.Taut.tautF_case_nv2 (schema, 4 letters, 0 premises, 3 lines) -/
def t202_Star9Cert_Taut_tautF_case_nv2 : DerivCert.Entry where
  name := "Star9Cert.Taut.tautF_case_nv2"
  hyps := []
  goal := (.imp (.neg (.var 2)) (.or (.or (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 0)) (.neg (.var 0))))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2))) (.or (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 1)) (.neg (.var 1))))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2)))))
  steps := [
    .lem 198 [] [],  -- 0
    .lem 201 [] [],  -- 1
    .lem 196 [(.var 0), (.neg (.var 2)), (.or (.or (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 0)) (.neg (.var 0))))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2))) (.or (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 1)) (.neg (.var 1))))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2))))] [0, 1]  -- 2
  ]

/-- 203: PM.F9.Star9_31Printed.tautF_thm (schema, 4 letters, 0 premises, 3 lines) -/
def t203_PM_F9_Star9_31Printed_tautF_thm : DerivCert.Entry where
  name := "PM.F9.Star9_31Printed.tautF_thm"
  hyps := []
  goal := (.or (.or (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 0)) (.neg (.var 0))))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2))) (.or (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 1)) (.neg (.var 1))))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2))))
  steps := [
    .lem 197 [] [],  -- 0
    .lem 202 [] [],  -- 1
    .lem 195 [(.var 2), (.or (.or (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 0)) (.neg (.var 0))))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2))) (.or (.neg (.or (.neg (.imp (.or (.var 0) (.var 2)) (.neg (.var 2)))) (.imp (.or (.var 3) (.var 1)) (.neg (.var 1))))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2))))] [0, 1]  -- 2
  ]

/-- The generated entries, in order (indices 193 onward of `libP`). -/
def taut : List DerivCert.Entry := [
  t193_Star9Cert_Taut_andIntroUnder,
  t194_Star9Cert_Taut_norUnder,
  t195_Star9Cert_Taut_cases,
  t196_Star9Cert_Taut_casesUnder,
  t197_Star9Cert_Taut_tautF_case_v2,
  t198_Star9Cert_Taut_tautF_case_nv2_v0,
  t199_Star9Cert_Taut_tautF_case_nv2_nv0_v1,
  t200_Star9Cert_Taut_tautF_case_nv2_nv0_nv1,
  t201_Star9Cert_Taut_tautF_case_nv2_nv0,
  t202_Star9Cert_Taut_tautF_case_nv2,
  t203_PM_F9_Star9_31Printed_tautF_thm
]

/-- The propositional library the ✱9 certificates cite: the 193 entries, then `taut`. -/
def libP : List DerivCert.Entry := DerivCert.lib ++ taut

end Star9Cert
