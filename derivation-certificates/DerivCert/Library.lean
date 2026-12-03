/-
GENERATED, do not edit. Made by this project's exporter script (not published), version 0.2.0
from star1-5-no-hy-195.string-as-nat.ndjson
(sha256 6fd53cecd4b17387e4a0e9b3755c9515bed13c539742e02c8ff975ff0cc0d7f8)
and the roots list roots-star1-5-no-hy-195.txt
(sha256 81d07788ee11737ab0e75a8e2b2eb85c0275ae0aa38b46709ac1fc242c06e3c8).
193 entries (171 schemas, 22 rules), 1675 lines, in the export's declaration order.
Each entry is a derivation certificate in lemma-node form (a step may cite an earlier
entry as a lemma; see the package README); the exporter is untrusted: the
core's check decides whether each certificate derives its goal.
-/
import DerivCert.Cert

namespace DerivCert

/-- 0: PM.t2_05 (schema, 3 letters, 0 premises, 1 line) -/
def e_PM_t2_05 : Entry where
  name := "PM.t2_05"
  hyps := []
  goal := (.imp (.imp (.var 1) (.var 2)) (.imp (.imp (.var 0) (.var 1)) (.imp (.var 0) (.var 2))))
  steps := [
    .sum (.neg (.var 0)) (.var 1) (.var 2)  -- 0
  ]

/-- 1: PM.t2_08 (schema, 1 letter, 0 premises, 15 lines) -/
def e_PM_t2_08 : Entry where
  name := "PM.t2_08"
  hyps := []
  goal := (.imp (.var 0) (.var 0))
  steps := [
    .add (.or (.neg (.var 0)) (.var 0)) (.var 0),  -- 0
    .assoc (.neg (.var 0)) (.or (.neg (.var 0)) (.var 0)) (.var 0),  -- 1
    .add (.or (.or (.neg (.var 0)) (.var 0)) (.or (.neg (.var 0)) (.var 0))) (.or (.or (.neg (.var 0)) (.var 0)) (.or (.neg (.var 0)) (.var 0))),  -- 2
    .lem 0 [(.or (.neg (.var 0)) (.or (.or (.neg (.var 0)) (.var 0)) (.var 0))), (.or (.or (.neg (.var 0)) (.var 0)) (.or (.neg (.var 0)) (.var 0))), (.or (.or (.or (.neg (.var 0)) (.var 0)) (.or (.neg (.var 0)) (.var 0))) (.or (.or (.neg (.var 0)) (.var 0)) (.or (.neg (.var 0)) (.var 0))))] [],  -- 3
    .mp 2 3,  -- 4
    .mp 1 4,  -- 5
    .mp 0 5,  -- 6
    .add (.or (.or (.or (.neg (.var 0)) (.var 0)) (.or (.neg (.var 0)) (.var 0))) (.or (.or (.neg (.var 0)) (.var 0)) (.or (.neg (.var 0)) (.var 0)))) (.or (.or (.or (.neg (.var 0)) (.var 0)) (.or (.neg (.var 0)) (.var 0))) (.or (.or (.neg (.var 0)) (.var 0)) (.or (.neg (.var 0)) (.var 0)))),  -- 7
    .mp 6 7,  -- 8
    .taut (.or (.or (.or (.neg (.var 0)) (.var 0)) (.or (.neg (.var 0)) (.var 0))) (.or (.or (.neg (.var 0)) (.var 0)) (.or (.neg (.var 0)) (.var 0)))),  -- 9
    .mp 8 9,  -- 10
    .taut (.or (.or (.neg (.var 0)) (.var 0)) (.or (.neg (.var 0)) (.var 0))),  -- 11
    .mp 10 11,  -- 12
    .taut (.or (.neg (.var 0)) (.var 0)),  -- 13
    .mp 12 13  -- 14
  ]

/-- 2: PM.t2_1 (schema, 1 letter, 0 premises, 1 line) -/
def e_PM_t2_1 : Entry where
  name := "PM.t2_1"
  hyps := []
  goal := (.or (.neg (.var 0)) (.var 0))
  steps := [
    .lem 1 [(.var 0)] []  -- 0
  ]

/-- 3: PM.t2_11 (schema, 1 letter, 0 premises, 6 lines) -/
def e_PM_t2_11 : Entry where
  name := "PM.t2_11"
  hyps := []
  goal := (.or (.var 0) (.neg (.var 0)))
  steps := [
    .lem 2 [(.var 0)] [],  -- 0
    .perm (.neg (.var 0)) (.var 0),  -- 1
    .mp 0 1,  -- 2
    .lem 2 [(.or (.var 0) (.neg (.var 0)))] [],  -- 3
    .mp 2 3,  -- 4
    .mp 4 3  -- 5
  ]

/-- 4: PM.t3_12 (schema, 2 letters, 0 premises, 1 line) -/
def e_PM_t3_12 : Entry where
  name := "PM.t3_12"
  hyps := []
  goal := (.or (.or (.neg (.var 0)) (.neg (.var 1))) (.and (.var 0) (.var 1)))
  steps := [
    .lem 3 [(.or (.neg (.var 0)) (.neg (.var 1)))] []  -- 0
  ]

/-- 5: PM.t2_3 (schema, 3 letters, 0 premises, 3 lines) -/
def e_PM_t2_3 : Entry where
  name := "PM.t2_3"
  hyps := []
  goal := (.imp (.or (.var 0) (.or (.var 1) (.var 2))) (.or (.var 0) (.or (.var 2) (.var 1))))
  steps := [
    .perm (.var 1) (.var 2),  -- 0
    .sum (.var 0) (.or (.var 1) (.var 2)) (.or (.var 2) (.var 1)),  -- 1
    .mp 0 1  -- 2
  ]

/-- 6: PM.t2_04 (schema, 3 letters, 0 premises, 1 line) -/
def e_PM_t2_04 : Entry where
  name := "PM.t2_04"
  hyps := []
  goal := (.imp (.imp (.var 0) (.imp (.var 1) (.var 2))) (.imp (.var 1) (.imp (.var 0) (.var 2))))
  steps := [
    .assoc (.neg (.var 0)) (.neg (.var 1)) (.var 2)  -- 0
  ]

/-- 7: PM.t2_06 (schema, 3 letters, 0 premises, 3 lines) -/
def e_PM_t2_06 : Entry where
  name := "PM.t2_06"
  hyps := []
  goal := (.imp (.imp (.var 0) (.var 1)) (.imp (.imp (.var 1) (.var 2)) (.imp (.var 0) (.var 2))))
  steps := [
    .lem 0 [(.var 0), (.var 1), (.var 2)] [],  -- 0
    .lem 6 [(.or (.neg (.var 1)) (.var 2)), (.or (.neg (.var 0)) (.var 1)), (.or (.neg (.var 0)) (.var 2))] [],  -- 1
    .mp 0 1  -- 2
  ]

/-- 8: PM.t2_32 (schema, 3 letters, 0 premises, 25 lines) -/
def e_PM_t2_32 : Entry where
  name := "PM.t2_32"
  hyps := []
  goal := (.imp (.or (.or (.var 0) (.var 1)) (.var 2)) (.or (.var 0) (.or (.var 1) (.var 2))))
  steps := [
    .lem 5 [(.var 0), (.var 2), (.var 1)] [],  -- 0
    .assoc (.neg (.or (.var 0) (.or (.var 2) (.var 1)))) (.var 0) (.or (.var 1) (.var 2)),  -- 1
    .mp 0 1,  -- 2
    .assoc (.var 0) (.neg (.or (.var 0) (.or (.var 2) (.var 1)))) (.or (.var 1) (.var 2)),  -- 3
    .mp 2 3,  -- 4
    .assoc (.var 2) (.var 0) (.var 1),  -- 5
    .lem 7 [(.or (.var 2) (.or (.var 0) (.var 1))), (.or (.var 0) (.or (.var 2) (.var 1))), (.or (.var 0) (.or (.var 1) (.var 2)))] [],  -- 6
    .mp 5 6,  -- 7
    .mp 4 7,  -- 8
    .assoc (.neg (.or (.or (.var 0) (.var 1)) (.var 2))) (.var 0) (.or (.var 1) (.var 2)),  -- 9
    .perm (.or (.var 0) (.var 1)) (.var 2),  -- 10
    .assoc (.neg (.or (.or (.var 0) (.var 1)) (.var 2))) (.var 2) (.or (.var 0) (.var 1)),  -- 11
    .mp 10 11,  -- 12
    .assoc (.var 2) (.neg (.or (.or (.var 0) (.var 1)) (.var 2))) (.or (.var 0) (.var 1)),  -- 13
    .mp 12 13,  -- 14
    .lem 7 [(.or (.or (.var 0) (.var 1)) (.var 2)), (.or (.var 2) (.or (.var 0) (.var 1))), (.or (.var 0) (.or (.var 1) (.var 2)))] [],  -- 15
    .mp 14 15,  -- 16
    .lem 7 [(.or (.neg (.or (.var 2) (.or (.var 0) (.var 1)))) (.or (.var 0) (.or (.var 1) (.var 2)))), (.or (.neg (.or (.or (.var 0) (.var 1)) (.var 2))) (.or (.var 0) (.or (.var 1) (.var 2)))), (.or (.var 0) (.or (.neg (.or (.or (.var 0) (.var 1)) (.var 2))) (.or (.var 1) (.var 2))))] [],  -- 17
    .mp 16 17,  -- 18
    .mp 9 18,  -- 19
    .mp 8 19,  -- 20
    .assoc (.var 0) (.neg (.or (.or (.var 0) (.var 1)) (.var 2))) (.or (.var 1) (.var 2)),  -- 21
    .mp 20 21,  -- 22
    .mp 22 9,  -- 23
    .mp 23 21  -- 24
  ]

/-- 9: PM.t3_2 (schema, 2 letters, 0 premises, 3 lines) -/
def e_PM_t3_2 : Entry where
  name := "PM.t3_2"
  hyps := []
  goal := (.imp (.var 0) (.imp (.var 1) (.and (.var 0) (.var 1))))
  steps := [
    .lem 4 [(.var 0), (.var 1)] [],  -- 0
    .lem 8 [(.neg (.var 0)), (.neg (.var 1)), (.neg (.or (.neg (.var 0)) (.neg (.var 1))))] [],  -- 1
    .mp 0 1  -- 2
  ]

/-- 10: PM.t2_02 (schema, 2 letters, 0 premises, 1 line) -/
def e_PM_t2_02 : Entry where
  name := "PM.t2_02"
  hyps := []
  goal := (.imp (.var 1) (.imp (.var 0) (.var 1)))
  steps := [
    .add (.neg (.var 0)) (.var 1)  -- 0
  ]

/-- 11: PM.t2_31 (schema, 3 letters, 0 premises, 25 lines) -/
def e_PM_t2_31 : Entry where
  name := "PM.t2_31"
  hyps := []
  goal := (.imp (.or (.var 0) (.or (.var 1) (.var 2))) (.or (.or (.var 0) (.var 1)) (.var 2)))
  steps := [
    .assoc (.var 0) (.var 2) (.var 1),  -- 0
    .perm (.neg (.or (.var 0) (.or (.var 2) (.var 1)))) (.or (.var 2) (.or (.var 0) (.var 1))),  -- 1
    .mp 0 1,  -- 2
    .perm (.or (.var 2) (.or (.var 0) (.var 1))) (.neg (.or (.var 0) (.or (.var 2) (.var 1)))),  -- 3
    .mp 2 3,  -- 4
    .lem 5 [(.var 0), (.var 1), (.var 2)] [],  -- 5
    .perm (.neg (.or (.var 0) (.or (.var 1) (.var 2)))) (.or (.var 0) (.or (.var 2) (.var 1))),  -- 6
    .mp 5 6,  -- 7
    .perm (.or (.var 0) (.or (.var 2) (.var 1))) (.neg (.or (.var 0) (.or (.var 1) (.var 2)))),  -- 8
    .mp 7 8,  -- 9
    .lem 7 [(.or (.var 0) (.or (.var 1) (.var 2))), (.or (.var 0) (.or (.var 2) (.var 1))), (.or (.var 2) (.or (.var 0) (.var 1)))] [],  -- 10
    .mp 9 10,  -- 11
    .mp 4 11,  -- 12
    .perm (.neg (.or (.var 0) (.or (.var 1) (.var 2)))) (.or (.var 2) (.or (.var 0) (.var 1))),  -- 13
    .mp 12 13,  -- 14
    .perm (.or (.var 2) (.or (.var 0) (.var 1))) (.neg (.or (.var 0) (.or (.var 1) (.var 2)))),  -- 15
    .mp 14 15,  -- 16
    .perm (.var 2) (.or (.var 0) (.var 1)),  -- 17
    .lem 0 [(.or (.var 0) (.or (.var 1) (.var 2))), (.or (.var 2) (.or (.var 0) (.var 1))), (.or (.or (.var 0) (.var 1)) (.var 2))] [],  -- 18
    .mp 17 18,  -- 19
    .mp 16 19,  -- 20
    .perm (.neg (.or (.var 0) (.or (.var 1) (.var 2)))) (.or (.or (.var 0) (.var 1)) (.var 2)),  -- 21
    .mp 20 21,  -- 22
    .perm (.or (.or (.var 0) (.var 1)) (.var 2)) (.neg (.or (.var 0) (.or (.var 1) (.var 2)))),  -- 23
    .mp 22 23  -- 24
  ]

/-- 12: PM.t2_12 (schema, 1 letter, 0 premises, 1 line) -/
def e_PM_t2_12 : Entry where
  name := "PM.t2_12"
  hyps := []
  goal := (.imp (.var 0) (.neg (.neg (.var 0))))
  steps := [
    .lem 3 [(.neg (.var 0))] []  -- 0
  ]

/-- 13: PM.t2_37 (schema, 3 letters, 0 premises, 11 lines) -/
def e_PM_t2_37 : Entry where
  name := "PM.t2_37"
  hyps := []
  goal := (.imp (.imp (.var 1) (.var 2)) (.imp (.or (.var 1) (.var 0)) (.or (.var 0) (.var 2))))
  steps := [
    .sum (.var 0) (.var 1) (.var 2),  -- 0
    .perm (.var 1) (.var 0),  -- 1
    .lem 7 [(.or (.var 1) (.var 0)), (.or (.var 0) (.var 1)), (.or (.var 0) (.var 2))] [],  -- 2
    .mp 1 2,  -- 3
    .sum (.neg (.or (.neg (.var 1)) (.var 2))) (.or (.neg (.or (.var 0) (.var 1))) (.or (.var 0) (.var 2))) (.or (.neg (.or (.var 1) (.var 0))) (.or (.var 0) (.var 2))),  -- 4
    .mp 3 4,  -- 5
    .mp 0 5,  -- 6
    .perm (.neg (.or (.neg (.var 1)) (.var 2))) (.or (.neg (.or (.var 1) (.var 0))) (.or (.var 0) (.var 2))),  -- 7
    .mp 6 7,  -- 8
    .perm (.or (.neg (.or (.var 1) (.var 0))) (.or (.var 0) (.var 2))) (.neg (.or (.neg (.var 1)) (.var 2))),  -- 9
    .mp 8 9  -- 10
  ]

/-- 14: PM.t2_38 (schema, 3 letters, 0 premises, 7 lines) -/
def e_PM_t2_38 : Entry where
  name := "PM.t2_38"
  hyps := []
  goal := (.imp (.imp (.var 1) (.var 2)) (.imp (.or (.var 1) (.var 0)) (.or (.var 2) (.var 0))))
  steps := [
    .lem 13 [(.var 0), (.var 1), (.var 2)] [],  -- 0
    .lem 11 [(.neg (.or (.neg (.var 1)) (.var 2))), (.neg (.or (.var 1) (.var 0))), (.or (.var 0) (.var 2))] [],  -- 1
    .mp 0 1,  -- 2
    .lem 5 [(.or (.neg (.or (.neg (.var 1)) (.var 2))) (.neg (.or (.var 1) (.var 0)))), (.var 0), (.var 2)] [],  -- 3
    .mp 2 3,  -- 4
    .lem 8 [(.neg (.or (.neg (.var 1)) (.var 2))), (.neg (.or (.var 1) (.var 0))), (.or (.var 2) (.var 0))] [],  -- 5
    .mp 4 5  -- 6
  ]

/-- 15: PM.t2_53 (schema, 2 letters, 0 premises, 3 lines) -/
def e_PM_t2_53 : Entry where
  name := "PM.t2_53"
  hyps := []
  goal := (.imp (.or (.var 0) (.var 1)) (.imp (.neg (.var 0)) (.var 1)))
  steps := [
    .lem 12 [(.var 0)] [],  -- 0
    .lem 14 [(.var 1), (.var 0), (.neg (.neg (.var 0)))] [],  -- 1
    .mp 0 1  -- 2
  ]

/-- 16: PM.t3_26 (schema, 2 letters, 0 premises, 15 lines) -/
def e_PM_t3_26 : Entry where
  name := "PM.t3_26"
  hyps := []
  goal := (.imp (.and (.var 0) (.var 1)) (.var 0))
  steps := [
    .lem 10 [(.var 1), (.var 0)] [],  -- 0
    .lem 11 [(.neg (.var 0)), (.neg (.var 1)), (.var 0)] [],  -- 1
    .mp 0 1,  -- 2
    .lem 10 [(.or (.neg (.var 0)) (.or (.neg (.var 1)) (.var 0))), (.or (.or (.neg (.var 0)) (.neg (.var 1))) (.var 0))] [],  -- 3
    .mp 2 3,  -- 4
    .mp 0 4,  -- 5
    .mp 5 3,  -- 6
    .mp 0 6,  -- 7
    .lem 15 [(.or (.neg (.var 0)) (.neg (.var 1))), (.var 0)] [],  -- 8
    .mp 7 8,  -- 9
    .lem 10 [(.or (.neg (.var 0)) (.or (.neg (.var 1)) (.var 0))), (.or (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))) (.var 0))] [],  -- 10
    .mp 9 10,  -- 11
    .mp 0 11,  -- 12
    .mp 12 10,  -- 13
    .mp 0 13  -- 14
  ]

/-- 17: PM.andE1h (rule, 2 letters, 1 premise, 3 lines) -/
def e_PM_andE1h : Entry where
  name := "PM.andE1h"
  hyps := [(.and (.var 0) (.var 1))]
  goal := (.var 0)
  steps := [
    .hyp 0,  -- 0
    .lem 16 [(.var 0), (.var 1)] [],  -- 1
    .mp 0 1  -- 2
  ]

/-- 18: PM.iffMph (rule, 2 letters, 1 premise, 2 lines) -/
def e_PM_iffMph : Entry where
  name := "PM.iffMph"
  hyps := [(.iff (.var 0) (.var 1))]
  goal := (.imp (.var 0) (.var 1))
  steps := [
    .hyp 0,  -- 0
    .lem 17 [(.imp (.var 0) (.var 1)), (.imp (.var 1) (.var 0))] [0]  -- 1
  ]

/-- 19: PM.andIh (rule, 2 letters, 2 premises, 5 lines) -/
def e_PM_andIh : Entry where
  name := "PM.andIh"
  hyps := [(.var 0), (.var 1)]
  goal := (.and (.var 0) (.var 1))
  steps := [
    .hyp 1,  -- 0
    .hyp 0,  -- 1
    .lem 9 [(.var 0), (.var 1)] [],  -- 2
    .mp 1 2,  -- 3
    .mp 0 3  -- 4
  ]

/-- 20: PM.iffIh (rule, 2 letters, 2 premises, 3 lines) -/
def e_PM_iffIh : Entry where
  name := "PM.iffIh"
  hyps := [(.imp (.var 0) (.var 1)), (.imp (.var 1) (.var 0))]
  goal := (.iff (.var 0) (.var 1))
  steps := [
    .hyp 0,  -- 0
    .hyp 1,  -- 1
    .lem 19 [(.imp (.var 0) (.var 1)), (.imp (.var 1) (.var 0))] [0, 1]  -- 2
  ]

/-- 21: PM.sylAnt (rule, 3 letters, 1 premise, 3 lines) -/
def e_PM_sylAnt : Entry where
  name := "PM.sylAnt"
  hyps := [(.imp (.var 0) (.var 1))]
  goal := (.imp (.imp (.var 1) (.var 2)) (.imp (.var 0) (.var 2)))
  steps := [
    .hyp 0,  -- 0
    .lem 7 [(.var 0), (.var 1), (.var 2)] [],  -- 1
    .mp 0 1  -- 2
  ]

/-- 22: PM.t2_03 (schema, 2 letters, 0 premises, 1 line) -/
def e_PM_t2_03 : Entry where
  name := "PM.t2_03"
  hyps := []
  goal := (.imp (.imp (.var 0) (.neg (.var 1))) (.imp (.var 1) (.neg (.var 0))))
  steps := [
    .perm (.neg (.var 0)) (.neg (.var 1))  -- 0
  ]

/-- 23: PM.t2_16 (schema, 2 letters, 0 premises, 11 lines) -/
def e_PM_t2_16 : Entry where
  name := "PM.t2_16"
  hyps := []
  goal := (.imp (.imp (.var 0) (.var 1)) (.imp (.neg (.var 1)) (.neg (.var 0))))
  steps := [
    .lem 22 [(.var 0), (.neg (.var 1))] [],  -- 0
    .lem 12 [(.var 1)] [],  -- 1
    .lem 22 [(.var 1), (.neg (.var 1))] [],  -- 2
    .mp 1 2,  -- 3
    .lem 22 [(.neg (.var 1)), (.var 1)] [],  -- 4
    .mp 3 4,  -- 5
    .lem 0 [(.var 0), (.var 1), (.neg (.neg (.var 1)))] [],  -- 6
    .mp 5 6,  -- 7
    .lem 7 [(.or (.neg (.var 0)) (.var 1)), (.or (.neg (.var 0)) (.neg (.neg (.var 1)))), (.or (.neg (.neg (.var 1))) (.neg (.var 0)))] [],  -- 8
    .mp 7 8,  -- 9
    .mp 0 9  -- 10
  ]

/-- 24: PM.t3_1 (schema, 2 letters, 0 premises, 1 line) -/
def e_PM_t3_1 : Entry where
  name := "PM.t3_1"
  hyps := []
  goal := (.imp (.and (.var 0) (.var 1)) (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))
  steps := [
    .lem 1 [(.neg (.or (.neg (.var 0)) (.neg (.var 1))))] []  -- 0
  ]

/-- 25: PM.t2_13 (schema, 1 letter, 0 premises, 5 lines) -/
def e_PM_t2_13 : Entry where
  name := "PM.t2_13"
  hyps := []
  goal := (.or (.var 0) (.neg (.neg (.neg (.var 0)))))
  steps := [
    .lem 3 [(.var 0)] [],  -- 0
    .lem 12 [(.neg (.var 0))] [],  -- 1
    .sum (.var 0) (.neg (.var 0)) (.neg (.neg (.neg (.var 0)))),  -- 2
    .mp 1 2,  -- 3
    .mp 0 3  -- 4
  ]

/-- 26: PM.t2_14 (schema, 1 letter, 0 premises, 3 lines) -/
def e_PM_t2_14 : Entry where
  name := "PM.t2_14"
  hyps := []
  goal := (.imp (.neg (.neg (.var 0))) (.var 0))
  steps := [
    .lem 25 [(.var 0)] [],  -- 0
    .perm (.var 0) (.neg (.neg (.neg (.var 0)))),  -- 1
    .mp 0 1  -- 2
  ]

/-- 27: PM.t2_15 (schema, 2 letters, 0 premises, 103 lines) -/
def e_PM_t2_15 : Entry where
  name := "PM.t2_15"
  hyps := []
  goal := (.imp (.imp (.neg (.var 0)) (.var 1)) (.imp (.neg (.var 1)) (.var 0)))
  steps := [
    .lem 12 [(.var 1)] [],  -- 0
    .lem 12 [(.or (.neg (.var 1)) (.neg (.neg (.var 1))))] [],  -- 1
    .lem 12 [(.neg (.neg (.or (.neg (.var 1)) (.neg (.neg (.var 1))))))] [],  -- 2
    .lem 0 [(.or (.neg (.var 1)) (.neg (.neg (.var 1)))), (.neg (.neg (.or (.neg (.var 1)) (.neg (.neg (.var 1)))))), (.neg (.neg (.neg (.neg (.or (.neg (.var 1)) (.neg (.neg (.var 1))))))))] [],  -- 3
    .mp 2 3,  -- 4
    .mp 1 4,  -- 5
    .mp 0 5,  -- 6
    .lem 26 [(.neg (.neg (.or (.neg (.var 1)) (.neg (.neg (.var 1))))))] [],  -- 7
    .mp 6 7,  -- 8
    .lem 26 [(.or (.neg (.var 1)) (.neg (.neg (.var 1))))] [],  -- 9
    .mp 8 9,  -- 10
    .lem 0 [(.neg (.var 0)), (.var 1), (.neg (.neg (.var 1)))] [],  -- 11
    .lem 12 [(.or (.neg (.or (.neg (.var 1)) (.neg (.neg (.var 1))))) (.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.neg (.neg (.var 0))) (.neg (.neg (.var 1))))))] [],  -- 12
    .lem 12 [(.neg (.neg (.or (.neg (.or (.neg (.var 1)) (.neg (.neg (.var 1))))) (.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.neg (.neg (.var 0))) (.neg (.neg (.var 1))))))))] [],  -- 13
    .lem 0 [(.or (.neg (.or (.neg (.var 1)) (.neg (.neg (.var 1))))) (.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.neg (.neg (.var 0))) (.neg (.neg (.var 1)))))), (.neg (.neg (.or (.neg (.or (.neg (.var 1)) (.neg (.neg (.var 1))))) (.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.neg (.neg (.var 0))) (.neg (.neg (.var 1)))))))), (.neg (.neg (.neg (.neg (.or (.neg (.or (.neg (.var 1)) (.neg (.neg (.var 1))))) (.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.neg (.neg (.var 0))) (.neg (.neg (.var 1))))))))))] [],  -- 14
    .mp 13 14,  -- 15
    .mp 12 15,  -- 16
    .mp 11 16,  -- 17
    .lem 26 [(.neg (.neg (.or (.neg (.or (.neg (.var 1)) (.neg (.neg (.var 1))))) (.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.neg (.neg (.var 0))) (.neg (.neg (.var 1))))))))] [],  -- 18
    .mp 17 18,  -- 19
    .lem 26 [(.or (.neg (.or (.neg (.var 1)) (.neg (.neg (.var 1))))) (.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.neg (.neg (.var 0))) (.neg (.neg (.var 1))))))] [],  -- 20
    .mp 19 20,  -- 21
    .lem 22 [(.neg (.var 0)), (.neg (.var 1))] [],  -- 22
    .lem 12 [(.or (.neg (.or (.neg (.neg (.var 0))) (.neg (.neg (.var 1))))) (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0)))))] [],  -- 23
    .lem 12 [(.neg (.neg (.or (.neg (.or (.neg (.neg (.var 0))) (.neg (.neg (.var 1))))) (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0)))))))] [],  -- 24
    .lem 0 [(.or (.neg (.or (.neg (.neg (.var 0))) (.neg (.neg (.var 1))))) (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0))))), (.neg (.neg (.or (.neg (.or (.neg (.neg (.var 0))) (.neg (.neg (.var 1))))) (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0))))))), (.neg (.neg (.neg (.neg (.or (.neg (.or (.neg (.neg (.var 0))) (.neg (.neg (.var 1))))) (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0)))))))))] [],  -- 25
    .mp 24 25,  -- 26
    .mp 23 26,  -- 27
    .mp 22 27,  -- 28
    .lem 26 [(.neg (.neg (.or (.neg (.or (.neg (.neg (.var 0))) (.neg (.neg (.var 1))))) (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0)))))))] [],  -- 29
    .mp 28 29,  -- 30
    .lem 26 [(.or (.neg (.or (.neg (.neg (.var 0))) (.neg (.neg (.var 1))))) (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0)))))] [],  -- 31
    .mp 30 31,  -- 32
    .lem 0 [(.or (.neg (.neg (.var 0))) (.var 1)), (.or (.neg (.neg (.var 0))) (.neg (.neg (.var 1)))), (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0))))] [],  -- 33
    .mp 32 33,  -- 34
    .lem 12 [(.or (.neg (.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.neg (.neg (.var 0))) (.neg (.neg (.var 1)))))) (.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0))))))] [],  -- 35
    .lem 12 [(.neg (.neg (.or (.neg (.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.neg (.neg (.var 0))) (.neg (.neg (.var 1)))))) (.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0))))))))] [],  -- 36
    .lem 0 [(.or (.neg (.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.neg (.neg (.var 0))) (.neg (.neg (.var 1)))))) (.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0)))))), (.neg (.neg (.or (.neg (.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.neg (.neg (.var 0))) (.neg (.neg (.var 1)))))) (.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0)))))))), (.neg (.neg (.neg (.neg (.or (.neg (.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.neg (.neg (.var 0))) (.neg (.neg (.var 1)))))) (.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0))))))))))] [],  -- 37
    .mp 36 37,  -- 38
    .mp 35 38,  -- 39
    .mp 34 39,  -- 40
    .lem 26 [(.neg (.neg (.or (.neg (.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.neg (.neg (.var 0))) (.neg (.neg (.var 1)))))) (.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0))))))))] [],  -- 41
    .mp 40 41,  -- 42
    .lem 26 [(.or (.neg (.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.neg (.neg (.var 0))) (.neg (.neg (.var 1)))))) (.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0))))))] [],  -- 43
    .mp 42 43,  -- 44
    .lem 0 [(.or (.neg (.var 1)) (.neg (.neg (.var 1)))), (.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.neg (.neg (.var 0))) (.neg (.neg (.var 1))))), (.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0)))))] [],  -- 45
    .mp 44 45,  -- 46
    .mp 21 46,  -- 47
    .mp 10 47,  -- 48
    .lem 12 [(.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0)))))] [],  -- 49
    .lem 12 [(.neg (.neg (.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0)))))))] [],  -- 50
    .lem 0 [(.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0))))), (.neg (.neg (.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0))))))), (.neg (.neg (.neg (.neg (.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0)))))))))] [],  -- 51
    .mp 50 51,  -- 52
    .mp 49 52,  -- 53
    .mp 48 53,  -- 54
    .lem 26 [(.neg (.neg (.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0)))))))] [],  -- 55
    .mp 54 55,  -- 56
    .lem 26 [(.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0)))))] [],  -- 57
    .mp 56 57,  -- 58
    .lem 26 [(.var 0)] [],  -- 59
    .lem 0 [(.neg (.var 1)), (.neg (.neg (.var 0))), (.var 0)] [],  -- 60
    .lem 12 [(.or (.neg (.or (.neg (.neg (.neg (.var 0)))) (.var 0))) (.or (.neg (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0))))) (.or (.neg (.neg (.var 1))) (.var 0))))] [],  -- 61
    .lem 12 [(.neg (.neg (.or (.neg (.or (.neg (.neg (.neg (.var 0)))) (.var 0))) (.or (.neg (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0))))) (.or (.neg (.neg (.var 1))) (.var 0))))))] [],  -- 62
    .lem 0 [(.or (.neg (.or (.neg (.neg (.neg (.var 0)))) (.var 0))) (.or (.neg (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0))))) (.or (.neg (.neg (.var 1))) (.var 0)))), (.neg (.neg (.or (.neg (.or (.neg (.neg (.neg (.var 0)))) (.var 0))) (.or (.neg (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0))))) (.or (.neg (.neg (.var 1))) (.var 0)))))), (.neg (.neg (.neg (.neg (.or (.neg (.or (.neg (.neg (.neg (.var 0)))) (.var 0))) (.or (.neg (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0))))) (.or (.neg (.neg (.var 1))) (.var 0))))))))] [],  -- 63
    .mp 62 63,  -- 64
    .mp 61 64,  -- 65
    .mp 60 65,  -- 66
    .lem 26 [(.neg (.neg (.or (.neg (.or (.neg (.neg (.neg (.var 0)))) (.var 0))) (.or (.neg (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0))))) (.or (.neg (.neg (.var 1))) (.var 0))))))] [],  -- 67
    .mp 66 67,  -- 68
    .lem 26 [(.or (.neg (.or (.neg (.neg (.neg (.var 0)))) (.var 0))) (.or (.neg (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0))))) (.or (.neg (.neg (.var 1))) (.var 0))))] [],  -- 69
    .mp 68 69,  -- 70
    .lem 12 [(.or (.neg (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0))))) (.or (.neg (.neg (.var 1))) (.var 0)))] [],  -- 71
    .lem 0 [(.or (.neg (.neg (.neg (.var 0)))) (.var 0)), (.or (.neg (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0))))) (.or (.neg (.neg (.var 1))) (.var 0))), (.neg (.neg (.or (.neg (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0))))) (.or (.neg (.neg (.var 1))) (.var 0)))))] [],  -- 72
    .mp 71 72,  -- 73
    .mp 70 73,  -- 74
    .mp 59 74,  -- 75
    .lem 12 [(.neg (.neg (.or (.neg (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0))))) (.or (.neg (.neg (.var 1))) (.var 0)))))] [],  -- 76
    .lem 12 [(.neg (.neg (.neg (.neg (.or (.neg (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0))))) (.or (.neg (.neg (.var 1))) (.var 0)))))))] [],  -- 77
    .lem 0 [(.neg (.neg (.or (.neg (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0))))) (.or (.neg (.neg (.var 1))) (.var 0))))), (.neg (.neg (.neg (.neg (.or (.neg (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0))))) (.or (.neg (.neg (.var 1))) (.var 0))))))), (.neg (.neg (.neg (.neg (.neg (.neg (.or (.neg (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0))))) (.or (.neg (.neg (.var 1))) (.var 0)))))))))] [],  -- 78
    .mp 77 78,  -- 79
    .mp 76 79,  -- 80
    .lem 26 [(.neg (.neg (.neg (.neg (.or (.neg (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0))))) (.or (.neg (.neg (.var 1))) (.var 0)))))))] [],  -- 81
    .lem 0 [(.neg (.neg (.or (.neg (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0))))) (.or (.neg (.neg (.var 1))) (.var 0))))), (.neg (.neg (.neg (.neg (.neg (.neg (.or (.neg (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0))))) (.or (.neg (.neg (.var 1))) (.var 0))))))))), (.neg (.neg (.neg (.neg (.or (.neg (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0))))) (.or (.neg (.neg (.var 1))) (.var 0)))))))] [],  -- 82
    .mp 81 82,  -- 83
    .mp 80 83,  -- 84
    .mp 75 84,  -- 85
    .lem 26 [(.neg (.neg (.or (.neg (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0))))) (.or (.neg (.neg (.var 1))) (.var 0)))))] [],  -- 86
    .mp 85 86,  -- 87
    .lem 26 [(.or (.neg (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0))))) (.or (.neg (.neg (.var 1))) (.var 0)))] [],  -- 88
    .mp 87 88,  -- 89
    .lem 0 [(.or (.neg (.neg (.var 0))) (.var 1)), (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0)))), (.or (.neg (.neg (.var 1))) (.var 0))] [],  -- 90
    .lem 12 [(.or (.neg (.or (.neg (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0))))) (.or (.neg (.neg (.var 1))) (.var 0)))) (.or (.neg (.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0)))))) (.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.neg (.neg (.var 1))) (.var 0)))))] [],  -- 91
    .lem 12 [(.neg (.neg (.or (.neg (.or (.neg (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0))))) (.or (.neg (.neg (.var 1))) (.var 0)))) (.or (.neg (.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0)))))) (.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.neg (.neg (.var 1))) (.var 0)))))))] [],  -- 92
    .lem 0 [(.or (.neg (.or (.neg (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0))))) (.or (.neg (.neg (.var 1))) (.var 0)))) (.or (.neg (.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0)))))) (.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.neg (.neg (.var 1))) (.var 0))))), (.neg (.neg (.or (.neg (.or (.neg (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0))))) (.or (.neg (.neg (.var 1))) (.var 0)))) (.or (.neg (.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0)))))) (.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.neg (.neg (.var 1))) (.var 0))))))), (.neg (.neg (.neg (.neg (.or (.neg (.or (.neg (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0))))) (.or (.neg (.neg (.var 1))) (.var 0)))) (.or (.neg (.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0)))))) (.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.neg (.neg (.var 1))) (.var 0)))))))))] [],  -- 93
    .mp 92 93,  -- 94
    .mp 91 94,  -- 95
    .mp 90 95,  -- 96
    .lem 26 [(.neg (.neg (.or (.neg (.or (.neg (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0))))) (.or (.neg (.neg (.var 1))) (.var 0)))) (.or (.neg (.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0)))))) (.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.neg (.neg (.var 1))) (.var 0)))))))] [],  -- 97
    .mp 96 97,  -- 98
    .lem 26 [(.or (.neg (.or (.neg (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0))))) (.or (.neg (.neg (.var 1))) (.var 0)))) (.or (.neg (.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.neg (.neg (.var 1))) (.neg (.neg (.var 0)))))) (.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.neg (.neg (.var 1))) (.var 0)))))] [],  -- 99
    .mp 98 99,  -- 100
    .mp 89 100,  -- 101
    .mp 58 101  -- 102
  ]

/-- 28: PM.t2_17 (schema, 2 letters, 0 premises, 31 lines) -/
def e_PM_t2_17 : Entry where
  name := "PM.t2_17"
  hyps := []
  goal := (.imp (.imp (.neg (.var 1)) (.neg (.var 0))) (.imp (.var 0) (.var 1)))
  steps := [
    .lem 26 [(.var 1)] [],  -- 0
    .lem 0 [(.var 0), (.neg (.neg (.var 1))), (.var 1)] [],  -- 1
    .mp 0 1,  -- 2
    .lem 26 [(.neg (.or (.neg (.or (.neg (.var 0)) (.neg (.neg (.var 1))))) (.or (.neg (.var 0)) (.var 1))))] [],  -- 3
    .lem 22 [(.neg (.neg (.neg (.or (.neg (.or (.neg (.var 0)) (.neg (.neg (.var 1))))) (.or (.neg (.var 0)) (.var 1)))))), (.or (.neg (.or (.neg (.var 0)) (.neg (.neg (.var 1))))) (.or (.neg (.var 0)) (.var 1)))] [],  -- 4
    .mp 3 4,  -- 5
    .mp 2 5,  -- 6
    .lem 26 [(.neg (.neg (.or (.neg (.or (.neg (.var 0)) (.neg (.neg (.var 1))))) (.or (.neg (.var 0)) (.var 1)))))] [],  -- 7
    .mp 6 7,  -- 8
    .lem 26 [(.or (.neg (.or (.neg (.var 0)) (.neg (.neg (.var 1))))) (.or (.neg (.var 0)) (.var 1)))] [],  -- 9
    .mp 8 9,  -- 10
    .lem 22 [(.neg (.var 1)), (.var 0)] [],  -- 11
    .lem 26 [(.neg (.or (.neg (.or (.neg (.neg (.var 1))) (.neg (.var 0)))) (.or (.neg (.var 0)) (.neg (.neg (.var 1))))))] [],  -- 12
    .lem 22 [(.neg (.neg (.neg (.or (.neg (.or (.neg (.neg (.var 1))) (.neg (.var 0)))) (.or (.neg (.var 0)) (.neg (.neg (.var 1)))))))), (.or (.neg (.or (.neg (.neg (.var 1))) (.neg (.var 0)))) (.or (.neg (.var 0)) (.neg (.neg (.var 1)))))] [],  -- 13
    .mp 12 13,  -- 14
    .mp 11 14,  -- 15
    .lem 26 [(.neg (.neg (.or (.neg (.or (.neg (.neg (.var 1))) (.neg (.var 0)))) (.or (.neg (.var 0)) (.neg (.neg (.var 1)))))))] [],  -- 16
    .mp 15 16,  -- 17
    .lem 26 [(.or (.neg (.or (.neg (.neg (.var 1))) (.neg (.var 0)))) (.or (.neg (.var 0)) (.neg (.neg (.var 1)))))] [],  -- 18
    .mp 17 18,  -- 19
    .lem 7 [(.or (.neg (.neg (.var 1))) (.neg (.var 0))), (.or (.neg (.var 0)) (.neg (.neg (.var 1)))), (.or (.neg (.var 0)) (.var 1))] [],  -- 20
    .mp 19 20,  -- 21
    .mp 10 21,  -- 22
    .lem 26 [(.neg (.or (.neg (.or (.neg (.neg (.var 1))) (.neg (.var 0)))) (.or (.neg (.var 0)) (.var 1))))] [],  -- 23
    .lem 22 [(.neg (.neg (.neg (.or (.neg (.or (.neg (.neg (.var 1))) (.neg (.var 0)))) (.or (.neg (.var 0)) (.var 1)))))), (.or (.neg (.or (.neg (.neg (.var 1))) (.neg (.var 0)))) (.or (.neg (.var 0)) (.var 1)))] [],  -- 24
    .mp 23 24,  -- 25
    .mp 22 25,  -- 26
    .lem 26 [(.neg (.neg (.or (.neg (.or (.neg (.neg (.var 1))) (.neg (.var 0)))) (.or (.neg (.var 0)) (.var 1)))))] [],  -- 27
    .mp 26 27,  -- 28
    .lem 26 [(.or (.neg (.or (.neg (.neg (.var 1))) (.neg (.var 0)))) (.or (.neg (.var 0)) (.var 1)))] [],  -- 29
    .mp 28 29  -- 30
  ]

/-- 29: PM.t3_14 (schema, 2 letters, 0 premises, 27 lines) -/
def e_PM_t3_14 : Entry where
  name := "PM.t3_14"
  hyps := []
  goal := (.imp (.or (.neg (.var 0)) (.neg (.var 1))) (.neg (.and (.var 0) (.var 1))))
  steps := [
    .lem 24 [(.var 0), (.var 1)] [],  -- 0
    .lem 23 [(.neg (.or (.neg (.var 0)) (.neg (.var 1)))), (.neg (.or (.neg (.var 0)) (.neg (.var 1))))] [],  -- 1
    .mp 0 1,  -- 2
    .lem 27 [(.neg (.or (.neg (.var 0)) (.neg (.var 1)))), (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))] [],  -- 3
    .lem 23 [(.or (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))) (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))), (.or (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))) (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))] [],  -- 4
    .mp 3 4,  -- 5
    .lem 28 [(.or (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))) (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))), (.or (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))) (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))] [],  -- 6
    .mp 5 6,  -- 7
    .mp 2 7,  -- 8
    .lem 23 [(.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))), (.neg (.or (.neg (.var 0)) (.neg (.var 1))))] [],  -- 9
    .lem 23 [(.or (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))) (.neg (.or (.neg (.var 0)) (.neg (.var 1))))), (.or (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))) (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))))] [],  -- 10
    .mp 9 10,  -- 11
    .lem 24 [(.neg (.or (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))) (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))))), (.or (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))) (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))] [],  -- 12
    .lem 24 [(.neg (.or (.neg (.neg (.or (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))) (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))))))) (.neg (.or (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))) (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))))), (.or (.neg (.neg (.or (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))) (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))))))) (.neg (.or (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))) (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))))] [],  -- 13
    .lem 28 [(.or (.neg (.neg (.or (.neg (.neg (.or (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))) (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))))))) (.neg (.or (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))) (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))))) (.neg (.or (.neg (.neg (.or (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))) (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))))))) (.neg (.or (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))) (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))))), (.or (.neg (.neg (.or (.neg (.neg (.or (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))) (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))))))) (.neg (.or (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))) (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))))) (.neg (.or (.neg (.neg (.or (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))) (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))))))) (.neg (.or (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))) (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))))))] [],  -- 14
    .mp 13 14,  -- 15
    .mp 12 15,  -- 16
    .lem 28 [(.or (.neg (.neg (.or (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))) (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))))))) (.neg (.or (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))) (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))), (.or (.neg (.neg (.or (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))) (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))))))) (.neg (.or (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))) (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))))] [],  -- 17
    .mp 16 17,  -- 18
    .mp 11 18,  -- 19
    .lem 28 [(.or (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))) (.neg (.or (.neg (.var 0)) (.neg (.var 1))))), (.or (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))) (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))))] [],  -- 20
    .mp 19 20,  -- 21
    .mp 8 21,  -- 22
    .lem 28 [(.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))), (.neg (.or (.neg (.var 0)) (.neg (.var 1))))] [],  -- 23
    .mp 22 23,  -- 24
    .lem 28 [(.or (.neg (.var 0)) (.neg (.var 1))), (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))] [],  -- 25
    .mp 24 25  -- 26
  ]

/-- 30: PM.t3_11 (schema, 2 letters, 0 premises, 1 line) -/
def e_PM_t3_11 : Entry where
  name := "PM.t3_11"
  hyps := []
  goal := (.imp (.neg (.or (.neg (.var 0)) (.neg (.var 1)))) (.and (.var 0) (.var 1)))
  steps := [
    .lem 1 [(.neg (.or (.neg (.var 0)) (.neg (.var 1))))] []  -- 0
  ]

/-- 31: PM.t3_13 (schema, 2 letters, 0 premises, 27 lines) -/
def e_PM_t3_13 : Entry where
  name := "PM.t3_13"
  hyps := []
  goal := (.imp (.neg (.and (.var 0) (.var 1))) (.or (.neg (.var 0)) (.neg (.var 1))))
  steps := [
    .lem 30 [(.var 0), (.var 1)] [],  -- 0
    .lem 23 [(.neg (.or (.neg (.var 0)) (.neg (.var 1)))), (.neg (.or (.neg (.var 0)) (.neg (.var 1))))] [],  -- 1
    .mp 0 1,  -- 2
    .lem 23 [(.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))), (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))] [],  -- 3
    .lem 23 [(.or (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))) (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))), (.or (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))) (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))))] [],  -- 4
    .mp 3 4,  -- 5
    .lem 28 [(.or (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))) (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))), (.or (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))) (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))))] [],  -- 6
    .mp 5 6,  -- 7
    .mp 2 7,  -- 8
    .lem 27 [(.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))), (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))] [],  -- 9
    .lem 23 [(.or (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))) (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))), (.or (.neg (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))))) (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))] [],  -- 10
    .mp 9 10,  -- 11
    .lem 30 [(.neg (.or (.neg (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))))) (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))), (.or (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))) (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))))] [],  -- 12
    .lem 30 [(.neg (.or (.neg (.neg (.or (.neg (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))))) (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))))) (.neg (.or (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))) (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))))))), (.or (.neg (.neg (.or (.neg (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))))) (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))))) (.neg (.or (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))) (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))))))] [],  -- 13
    .lem 28 [(.or (.neg (.neg (.or (.neg (.neg (.or (.neg (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))))) (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))))) (.neg (.or (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))) (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))))))) (.neg (.or (.neg (.neg (.or (.neg (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))))) (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))))) (.neg (.or (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))) (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))))))), (.or (.neg (.neg (.or (.neg (.neg (.or (.neg (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))))) (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))))) (.neg (.or (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))) (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))))))) (.neg (.or (.neg (.neg (.or (.neg (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))))) (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))))) (.neg (.or (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))) (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))))))))] [],  -- 14
    .mp 13 14,  -- 15
    .mp 12 15,  -- 16
    .lem 28 [(.or (.neg (.neg (.or (.neg (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))))) (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))))) (.neg (.or (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))) (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))))), (.or (.neg (.neg (.or (.neg (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))))) (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))))) (.neg (.or (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))) (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))))))] [],  -- 17
    .mp 16 17,  -- 18
    .mp 11 18,  -- 19
    .lem 28 [(.or (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))) (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))), (.or (.neg (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))))) (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))] [],  -- 20
    .mp 19 20,  -- 21
    .mp 8 21,  -- 22
    .lem 28 [(.neg (.or (.neg (.var 0)) (.neg (.var 1)))), (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))] [],  -- 23
    .mp 22 23,  -- 24
    .lem 28 [(.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))), (.or (.neg (.var 0)) (.neg (.var 1)))] [],  -- 25
    .mp 24 25  -- 26
  ]

/-- 32: PM.t3_22 (schema, 2 letters, 0 premises, 38 lines) -/
def e_PM_t3_22 : Entry where
  name := "PM.t3_22"
  hyps := []
  goal := (.imp (.and (.var 0) (.var 1)) (.and (.var 1) (.var 0)))
  steps := [
    .perm (.neg (.var 1)) (.neg (.var 0)),  -- 0
    .lem 23 [(.or (.neg (.var 1)) (.neg (.var 0))), (.or (.neg (.var 0)) (.neg (.var 1)))] [],  -- 1
    .mp 0 1,  -- 2
    .lem 29 [(.neg (.or (.neg (.var 0)) (.neg (.var 1)))), (.or (.neg (.var 1)) (.neg (.var 0)))] [],  -- 3
    .lem 29 [(.or (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))) (.neg (.or (.neg (.var 1)) (.neg (.var 0))))), (.neg (.or (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))) (.neg (.or (.neg (.var 1)) (.neg (.var 0))))))] [],  -- 4
    .mp 3 4,  -- 5
    .lem 31 [(.or (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))) (.neg (.or (.neg (.var 1)) (.neg (.var 0))))), (.neg (.or (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))) (.neg (.or (.neg (.var 1)) (.neg (.var 0))))))] [],  -- 6
    .mp 5 6,  -- 7
    .mp 2 7,  -- 8
    .lem 31 [(.neg (.or (.neg (.var 0)) (.neg (.var 1)))), (.or (.neg (.var 1)) (.neg (.var 0)))] [],  -- 9
    .mp 8 9,  -- 10
    .lem 28 [(.or (.neg (.var 1)) (.neg (.var 0))), (.or (.neg (.var 0)) (.neg (.var 1)))] [],  -- 11
    .mp 10 11,  -- 12
    .mp 12 1,  -- 13
    .lem 23 [(.neg (.or (.neg (.var 0)) (.neg (.var 1)))), (.neg (.or (.neg (.var 1)) (.neg (.var 0))))] [],  -- 14
    .mp 13 14,  -- 15
    .perm (.neg (.neg (.neg (.or (.neg (.var 1)) (.neg (.var 0)))))) (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))),  -- 16
    .lem 23 [(.or (.neg (.neg (.neg (.or (.neg (.var 1)) (.neg (.var 0)))))) (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))), (.or (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))) (.neg (.neg (.neg (.or (.neg (.var 1)) (.neg (.var 0)))))))] [],  -- 17
    .mp 16 17,  -- 18
    .lem 22 [(.neg (.or (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))) (.neg (.neg (.neg (.or (.neg (.var 1)) (.neg (.var 0)))))))), (.or (.neg (.neg (.neg (.or (.neg (.var 1)) (.neg (.var 0)))))) (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))] [],  -- 19
    .mp 18 19,  -- 20
    .mp 15 20,  -- 21
    .lem 31 [(.neg (.or (.neg (.var 0)) (.neg (.var 1)))), (.neg (.neg (.or (.neg (.var 1)) (.neg (.var 0)))))] [],  -- 22
    .mp 21 22,  -- 23
    .lem 28 [(.neg (.neg (.or (.neg (.var 1)) (.neg (.var 0))))), (.or (.neg (.var 0)) (.neg (.var 1)))] [],  -- 24
    .mp 23 24,  -- 25
    .lem 23 [(.neg (.neg (.or (.neg (.var 1)) (.neg (.var 0))))), (.or (.neg (.var 0)) (.neg (.var 1)))] [],  -- 26
    .mp 25 26,  -- 27
    .perm (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))) (.neg (.neg (.neg (.or (.neg (.var 1)) (.neg (.var 0)))))),  -- 28
    .mp 27 28,  -- 29
    .lem 29 [(.neg (.neg (.or (.neg (.var 1)) (.neg (.var 0))))), (.neg (.or (.neg (.var 0)) (.neg (.var 1))))] [],  -- 30
    .mp 29 30,  -- 31
    .lem 31 [(.neg (.neg (.or (.neg (.var 1)) (.neg (.var 0))))), (.neg (.or (.neg (.var 0)) (.neg (.var 1))))] [],  -- 32
    .mp 31 32,  -- 33
    .lem 28 [(.neg (.or (.neg (.var 0)) (.neg (.var 1)))), (.neg (.or (.neg (.var 1)) (.neg (.var 0))))] [],  -- 34
    .mp 33 34,  -- 35
    .mp 35 3,  -- 36
    .mp 36 9  -- 37
  ]

/-- 33: PM.t2_36 (schema, 3 letters, 0 premises, 15 lines) -/
def e_PM_t2_36 : Entry where
  name := "PM.t2_36"
  hyps := []
  goal := (.imp (.imp (.var 1) (.var 2)) (.imp (.or (.var 0) (.var 1)) (.or (.var 2) (.var 0))))
  steps := [
    .sum (.var 0) (.var 1) (.var 2),  -- 0
    .perm (.var 0) (.var 2),  -- 1
    .sum (.neg (.or (.var 0) (.var 1))) (.or (.var 0) (.var 2)) (.or (.var 2) (.var 0)),  -- 2
    .mp 1 2,  -- 3
    .perm (.neg (.or (.neg (.or (.var 0) (.var 1))) (.or (.var 0) (.var 2)))) (.or (.neg (.or (.var 0) (.var 1))) (.or (.var 2) (.var 0))),  -- 4
    .mp 3 4,  -- 5
    .perm (.or (.neg (.or (.var 0) (.var 1))) (.or (.var 2) (.var 0))) (.neg (.or (.neg (.or (.var 0) (.var 1))) (.or (.var 0) (.var 2)))),  -- 6
    .mp 5 6,  -- 7
    .sum (.neg (.or (.neg (.var 1)) (.var 2))) (.or (.neg (.or (.var 0) (.var 1))) (.or (.var 0) (.var 2))) (.or (.neg (.or (.var 0) (.var 1))) (.or (.var 2) (.var 0))),  -- 8
    .mp 7 8,  -- 9
    .mp 0 9,  -- 10
    .perm (.neg (.or (.neg (.var 1)) (.var 2))) (.or (.neg (.or (.var 0) (.var 1))) (.or (.var 2) (.var 0))),  -- 11
    .mp 10 11,  -- 12
    .perm (.or (.neg (.or (.var 0) (.var 1))) (.or (.var 2) (.var 0))) (.neg (.or (.neg (.var 1)) (.var 2))),  -- 13
    .mp 12 13  -- 14
  ]

/-- 34: PM.t3_27 (schema, 2 letters, 0 premises, 11 lines) -/
def e_PM_t3_27 : Entry where
  name := "PM.t3_27"
  hyps := []
  goal := (.imp (.and (.var 0) (.var 1)) (.var 1))
  steps := [
    .lem 32 [(.var 0), (.var 1)] [],  -- 0
    .lem 16 [(.var 1), (.var 0)] [],  -- 1
    .lem 33 [(.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))), (.neg (.or (.neg (.var 1)) (.neg (.var 0)))), (.var 1)] [],  -- 2
    .mp 1 2,  -- 3
    .mp 0 3,  -- 4
    .perm (.var 1) (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))),  -- 5
    .mp 4 5,  -- 6
    .add (.or (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))) (.var 1)) (.or (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))) (.var 1)),  -- 7
    .mp 6 7,  -- 8
    .taut (.or (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))) (.var 1)),  -- 9
    .mp 8 9  -- 10
  ]

/-- 35: PM.andE2h (rule, 2 letters, 1 premise, 3 lines) -/
def e_PM_andE2h : Entry where
  name := "PM.andE2h"
  hyps := [(.and (.var 0) (.var 1))]
  goal := (.var 1)
  steps := [
    .hyp 0,  -- 0
    .lem 34 [(.var 0), (.var 1)] [],  -- 1
    .mp 0 1  -- 2
  ]

/-- 36: PM.iffMprh (rule, 2 letters, 1 premise, 2 lines) -/
def e_PM_iffMprh : Entry where
  name := "PM.iffMprh"
  hyps := [(.iff (.var 0) (.var 1))]
  goal := (.imp (.var 1) (.var 0))
  steps := [
    .hyp 0,  -- 0
    .lem 35 [(.imp (.var 0) (.var 1)), (.imp (.var 1) (.var 0))] [0]  -- 1
  ]

/-- 37: PM.iffSylAnt (rule, 3 letters, 1 premise, 6 lines) -/
def e_PM_iffSylAnt : Entry where
  name := "PM.iffSylAnt"
  hyps := [(.iff (.var 0) (.var 1))]
  goal := (.iff (.imp (.var 0) (.var 2)) (.imp (.var 1) (.var 2)))
  steps := [
    .hyp 0,  -- 0
    .lem 36 [(.var 0), (.var 1)] [0],  -- 1
    .lem 21 [(.var 1), (.var 0), (.var 2)] [1],  -- 2
    .lem 18 [(.var 0), (.var 1)] [0],  -- 3
    .lem 21 [(.var 0), (.var 1), (.var 2)] [3],  -- 4
    .lem 20 [(.imp (.var 0) (.var 2)), (.imp (.var 1) (.var 2))] [2, 4]  -- 5
  ]

/-- 38: PM.syl (rule, 3 letters, 2 premises, 5 lines) -/
def e_PM_syl : Entry where
  name := "PM.syl"
  hyps := [(.imp (.var 0) (.var 1)), (.imp (.var 1) (.var 2))]
  goal := (.imp (.var 0) (.var 2))
  steps := [
    .hyp 0,  -- 0
    .hyp 1,  -- 1
    .lem 0 [(.var 0), (.var 1), (.var 2)] [],  -- 2
    .mp 1 2,  -- 3
    .mp 0 3  -- 4
  ]

/-- 39: PM.t3_3 (schema, 3 letters, 0 premises, 11 lines) -/
def e_PM_t3_3 : Entry where
  name := "PM.t3_3"
  hyps := []
  goal := (.imp (.imp (.and (.var 0) (.var 1)) (.var 2)) (.imp (.var 0) (.imp (.var 1) (.var 2))))
  steps := [
    .lem 1 [(.imp (.and (.var 0) (.var 1)) (.var 2))] [],  -- 0
    .lem 27 [(.or (.neg (.var 0)) (.neg (.var 1))), (.var 2)] [],  -- 1
    .lem 1 [(.imp (.neg (.var 2)) (.or (.neg (.var 0)) (.neg (.var 1))))] [],  -- 2
    .lem 6 [(.neg (.var 2)), (.var 0), (.neg (.var 1))] [],  -- 3
    .lem 28 [(.var 1), (.var 2)] [],  -- 4
    .lem 0 [(.var 0), (.imp (.neg (.var 2)) (.neg (.var 1))), (.imp (.var 1) (.var 2))] [],  -- 5
    .mp 4 5,  -- 6
    .lem 38 [(.imp (.and (.var 0) (.var 1)) (.var 2)), (.imp (.neg (.or (.neg (.var 0)) (.neg (.var 1)))) (.var 2)), (.imp (.neg (.var 2)) (.or (.neg (.var 0)) (.neg (.var 1))))] [0, 1],  -- 7
    .lem 38 [(.imp (.and (.var 0) (.var 1)) (.var 2)), (.imp (.neg (.var 2)) (.or (.neg (.var 0)) (.neg (.var 1)))), (.imp (.neg (.var 2)) (.imp (.var 0) (.neg (.var 1))))] [7, 2],  -- 8
    .lem 38 [(.imp (.and (.var 0) (.var 1)) (.var 2)), (.imp (.neg (.var 2)) (.imp (.var 0) (.neg (.var 1)))), (.imp (.var 0) (.imp (.neg (.var 2)) (.neg (.var 1))))] [8, 3],  -- 9
    .lem 38 [(.imp (.and (.var 0) (.var 1)) (.var 2)), (.imp (.var 0) (.imp (.neg (.var 2)) (.neg (.var 1)))), (.imp (.var 0) (.imp (.var 1) (.var 2)))] [9, 6]  -- 10
  ]

/-- 40: PM.t3_31 (schema, 3 letters, 0 premises, 9 lines) -/
def e_PM_t3_31 : Entry where
  name := "PM.t3_31"
  hyps := []
  goal := (.imp (.imp (.var 0) (.imp (.var 1) (.var 2))) (.imp (.and (.var 0) (.var 1)) (.var 2)))
  steps := [
    .lem 11 [(.neg (.var 0)), (.neg (.var 1)), (.var 2)] [],  -- 0
    .lem 15 [(.or (.neg (.var 0)) (.neg (.var 1))), (.var 2)] [],  -- 1
    .sum (.neg (.or (.neg (.var 0)) (.or (.neg (.var 1)) (.var 2)))) (.or (.or (.neg (.var 0)) (.neg (.var 1))) (.var 2)) (.or (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))) (.var 2)),  -- 2
    .mp 1 2,  -- 3
    .mp 0 3,  -- 4
    .add (.or (.neg (.or (.neg (.var 0)) (.or (.neg (.var 1)) (.var 2)))) (.or (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))) (.var 2))) (.or (.neg (.or (.neg (.var 0)) (.or (.neg (.var 1)) (.var 2)))) (.or (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))) (.var 2))),  -- 5
    .mp 4 5,  -- 6
    .taut (.or (.neg (.or (.neg (.var 0)) (.or (.neg (.var 1)) (.var 2)))) (.or (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))) (.var 2))),  -- 7
    .mp 6 7  -- 8
  ]

/-- 41: PM.t3_37 (schema, 3 letters, 0 premises, 7 lines) -/
def e_PM_t3_37 : Entry where
  name := "PM.t3_37"
  hyps := []
  goal := (.imp (.imp (.and (.var 0) (.var 1)) (.var 2)) (.imp (.and (.var 0) (.neg (.var 2))) (.neg (.var 1))))
  steps := [
    .lem 23 [(.var 1), (.var 2)] [],  -- 0
    .lem 0 [(.var 0), (.imp (.var 1) (.var 2)), (.imp (.neg (.var 2)) (.neg (.var 1)))] [],  -- 1
    .mp 0 1,  -- 2
    .lem 39 [(.var 0), (.var 1), (.var 2)] [],  -- 3
    .lem 40 [(.var 0), (.neg (.var 2)), (.neg (.var 1))] [],  -- 4
    .lem 38 [(.imp (.and (.var 0) (.var 1)) (.var 2)), (.imp (.var 0) (.imp (.var 1) (.var 2))), (.imp (.var 0) (.imp (.neg (.var 2)) (.neg (.var 1))))] [3, 2],  -- 5
    .lem 38 [(.imp (.and (.var 0) (.var 1)) (.var 2)), (.imp (.var 0) (.imp (.neg (.var 2)) (.neg (.var 1)))), (.imp (.and (.var 0) (.neg (.var 2))) (.neg (.var 1)))] [5, 4]  -- 6
  ]

/-- 42: PM.sylEnd (rule, 4 letters, 2 premises, 5 lines) -/
def e_PM_sylEnd : Entry where
  name := "PM.sylEnd"
  hyps := [(.imp (.var 0) (.imp (.var 1) (.var 2))), (.imp (.var 2) (.var 3))]
  goal := (.imp (.var 0) (.imp (.var 1) (.var 3)))
  steps := [
    .hyp 0,  -- 0
    .hyp 1,  -- 1
    .lem 0 [(.var 1), (.var 2), (.var 3)] [],  -- 2
    .mp 1 2,  -- 3
    .lem 38 [(.var 0), (.imp (.var 1) (.var 2)), (.imp (.var 1) (.var 3))] [0, 3]  -- 4
  ]

/-- 43: PM.t4_13 (schema, 1 letter, 0 premises, 9 lines) -/
def e_PM_t4_13 : Entry where
  name := "PM.t4_13"
  hyps := []
  goal := (.iff (.var 0) (.neg (.neg (.var 0))))
  steps := [
    .lem 26 [(.var 0)] [],  -- 0
    .lem 3 [(.neg (.var 0))] [],  -- 1
    .lem 9 [(.or (.neg (.var 0)) (.neg (.neg (.var 0)))), (.or (.neg (.neg (.neg (.var 0)))) (.var 0))] [],  -- 2
    .mp 1 2,  -- 3
    .mp 0 3,  -- 4
    .add (.neg (.or (.neg (.or (.neg (.var 0)) (.neg (.neg (.var 0))))) (.neg (.or (.neg (.neg (.neg (.var 0)))) (.var 0))))) (.neg (.or (.neg (.or (.neg (.var 0)) (.neg (.neg (.var 0))))) (.neg (.or (.neg (.neg (.neg (.var 0)))) (.var 0))))),  -- 5
    .mp 4 5,  -- 6
    .taut (.neg (.or (.neg (.or (.neg (.var 0)) (.neg (.neg (.var 0))))) (.neg (.or (.neg (.neg (.neg (.var 0)))) (.var 0))))),  -- 7
    .mp 6 7  -- 8
  ]

/-- 44: PM.sylCons (rule, 3 letters, 1 premise, 3 lines) -/
def e_PM_sylCons : Entry where
  name := "PM.sylCons"
  hyps := [(.imp (.var 1) (.var 2))]
  goal := (.imp (.imp (.var 0) (.var 1)) (.imp (.var 0) (.var 2)))
  steps := [
    .hyp 0,  -- 0
    .lem 0 [(.var 0), (.var 1), (.var 2)] [],  -- 1
    .mp 0 1  -- 2
  ]

/-- 45: PM.sylMid (rule, 4 letters, 2 premises, 5 lines) -/
def e_PM_sylMid : Entry where
  name := "PM.sylMid"
  hyps := [(.imp (.var 0) (.imp (.var 1) (.var 2))), (.imp (.var 3) (.var 1))]
  goal := (.imp (.var 0) (.imp (.var 3) (.var 2)))
  steps := [
    .hyp 0,  -- 0
    .hyp 1,  -- 1
    .lem 7 [(.var 3), (.var 1), (.var 2)] [],  -- 2
    .mp 1 2,  -- 3
    .lem 38 [(.var 0), (.imp (.var 1) (.var 2)), (.imp (.var 3) (.var 2))] [0, 3]  -- 4
  ]

/-- 46: PM.t4_14 (schema, 3 letters, 0 premises, 12 lines) -/
def e_PM_t4_14 : Entry where
  name := "PM.t4_14"
  hyps := []
  goal := (.iff (.imp (.and (.var 0) (.var 1)) (.var 2)) (.imp (.and (.var 0) (.neg (.var 2))) (.neg (.var 1))))
  steps := [
    .lem 41 [(.var 0), (.var 1), (.var 2)] [],  -- 0
    .lem 41 [(.var 0), (.neg (.var 2)), (.neg (.var 1))] [],  -- 1
    .lem 43 [(.var 2)] [],  -- 2
    .lem 36 [(.var 2), (.neg (.neg (.var 2)))] [2],  -- 3
    .lem 42 [(.imp (.and (.var 0) (.neg (.var 2))) (.neg (.var 1))), (.and (.var 0) (.neg (.neg (.var 1)))), (.neg (.neg (.var 2))), (.var 2)] [1, 3],  -- 4
    .lem 43 [(.neg (.var 1))] [],  -- 5
    .lem 36 [(.neg (.var 1)), (.neg (.neg (.neg (.var 1))))] [5],  -- 6
    .lem 44 [(.var 0), (.neg (.neg (.neg (.var 1)))), (.neg (.var 1))] [6],  -- 7
    .lem 23 [(.imp (.var 0) (.neg (.neg (.neg (.var 1))))), (.imp (.var 0) (.neg (.var 1)))] [],  -- 8
    .mp 7 8,  -- 9
    .lem 45 [(.imp (.and (.var 0) (.neg (.var 2))) (.neg (.var 1))), (.and (.var 0) (.neg (.neg (.var 1)))), (.var 2), (.and (.var 0) (.var 1))] [4, 9],  -- 10
    .lem 20 [(.imp (.and (.var 0) (.var 1)) (.var 2)), (.imp (.and (.var 0) (.neg (.var 2))) (.neg (.var 1)))] [0, 10]  -- 11
  ]

/-- 47: PM.iffSylCons (rule, 3 letters, 1 premise, 6 lines) -/
def e_PM_iffSylCons : Entry where
  name := "PM.iffSylCons"
  hyps := [(.iff (.var 0) (.var 1))]
  goal := (.iff (.imp (.var 2) (.var 0)) (.imp (.var 2) (.var 1)))
  steps := [
    .hyp 0,  -- 0
    .lem 18 [(.var 0), (.var 1)] [0],  -- 1
    .lem 44 [(.var 2), (.var 0), (.var 1)] [1],  -- 2
    .lem 36 [(.var 0), (.var 1)] [0],  -- 3
    .lem 44 [(.var 2), (.var 1), (.var 0)] [3],  -- 4
    .lem 20 [(.imp (.var 2) (.var 0)), (.imp (.var 2) (.var 1))] [2, 4]  -- 5
  ]

/-- 48: PM.iffSymmh (rule, 2 letters, 1 premise, 4 lines) -/
def e_PM_iffSymmh : Entry where
  name := "PM.iffSymmh"
  hyps := [(.iff (.var 0) (.var 1))]
  goal := (.iff (.var 1) (.var 0))
  steps := [
    .hyp 0,  -- 0
    .lem 36 [(.var 0), (.var 1)] [0],  -- 1
    .lem 18 [(.var 0), (.var 1)] [0],  -- 2
    .lem 20 [(.var 1), (.var 0)] [1, 2]  -- 3
  ]

/-- 49: PM.t3_45 (schema, 3 letters, 0 premises, 9 lines) -/
def e_PM_t3_45 : Entry where
  name := "PM.t3_45"
  hyps := []
  goal := (.imp (.imp (.var 0) (.var 1)) (.imp (.and (.var 0) (.var 2)) (.and (.var 1) (.var 2))))
  steps := [
    .lem 23 [(.or (.neg (.var 1)) (.neg (.var 2))), (.or (.neg (.var 0)) (.neg (.var 2)))] [],  -- 0
    .lem 7 [(.var 0), (.var 1), (.neg (.var 2))] [],  -- 1
    .lem 7 [(.or (.neg (.var 0)) (.var 1)), (.or (.neg (.or (.neg (.var 1)) (.neg (.var 2)))) (.or (.neg (.var 0)) (.neg (.var 2)))), (.or (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 2))))) (.neg (.or (.neg (.var 1)) (.neg (.var 2)))))] [],  -- 2
    .mp 1 2,  -- 3
    .mp 0 3,  -- 4
    .lem 23 [(.or (.neg (.var 0)) (.var 1)), (.or (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 2))))) (.neg (.or (.neg (.var 1)) (.neg (.var 2)))))] [],  -- 5
    .mp 4 5,  -- 6
    .lem 28 [(.or (.neg (.var 0)) (.var 1)), (.or (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 2))))) (.neg (.or (.neg (.var 1)) (.neg (.var 2)))))] [],  -- 7
    .mp 6 7  -- 8
  ]

/-- 50: PM.t2_8 (schema, 3 letters, 0 premises, 20 lines) -/
def e_PM_t2_8 : Entry where
  name := "PM.t2_8"
  hyps := []
  goal := (.imp (.or (.var 0) (.var 1)) (.imp (.or (.neg (.var 1)) (.var 2)) (.or (.var 0) (.var 2))))
  steps := [
    .lem 15 [(.var 1), (.var 0)] [],  -- 0
    .perm (.var 0) (.var 1),  -- 1
    .perm (.neg (.or (.var 0) (.var 1))) (.or (.var 1) (.var 0)),  -- 2
    .mp 1 2,  -- 3
    .lem 15 [(.or (.var 1) (.var 0)), (.neg (.or (.var 0) (.var 1)))] [],  -- 4
    .mp 3 4,  -- 5
    .lem 14 [(.or (.neg (.neg (.var 1))) (.var 0)), (.neg (.or (.var 1) (.var 0))), (.neg (.or (.var 0) (.var 1)))] [],  -- 6
    .mp 5 6,  -- 7
    .mp 0 7,  -- 8
    .perm (.neg (.or (.var 0) (.var 1))) (.or (.neg (.neg (.var 1))) (.var 0)),  -- 9
    .mp 8 9,  -- 10
    .perm (.or (.neg (.neg (.var 1))) (.var 0)) (.neg (.or (.var 0) (.var 1))),  -- 11
    .mp 10 11,  -- 12
    .mp 12 9,  -- 13
    .lem 14 [(.var 2), (.neg (.var 1)), (.var 0)] [],  -- 14
    .lem 14 [(.neg (.or (.var 0) (.var 1))), (.or (.neg (.neg (.var 1))) (.var 0)), (.or (.neg (.or (.neg (.var 1)) (.var 2))) (.or (.var 0) (.var 2)))] [],  -- 15
    .mp 14 15,  -- 16
    .mp 13 16,  -- 17
    .perm (.or (.neg (.or (.neg (.var 1)) (.var 2))) (.or (.var 0) (.var 2))) (.neg (.or (.var 0) (.var 1))),  -- 18
    .mp 17 18  -- 19
  ]

/-- 51: PM.t2_6 (schema, 2 letters, 0 premises, 7 lines) -/
def e_PM_t2_6 : Entry where
  name := "PM.t2_6"
  hyps := []
  goal := (.imp (.imp (.neg (.var 0)) (.var 1)) (.imp (.imp (.var 0) (.var 1)) (.var 1)))
  steps := [
    .taut (.var 1),  -- 0
    .lem 0 [(.or (.neg (.var 0)) (.var 1)), (.or (.var 1) (.var 1)), (.var 1)] [],  -- 1
    .mp 0 1,  -- 2
    .lem 14 [(.var 1), (.neg (.var 0)), (.var 1)] [],  -- 3
    .lem 7 [(.or (.neg (.neg (.var 0))) (.var 1)), (.or (.neg (.or (.neg (.var 0)) (.var 1))) (.or (.var 1) (.var 1))), (.or (.neg (.or (.neg (.var 0)) (.var 1))) (.var 1))] [],  -- 4
    .mp 3 4,  -- 5
    .mp 2 5  -- 6
  ]

/-- 52: PM.t2_62 (schema, 2 letters, 0 premises, 5 lines) -/
def e_PM_t2_62 : Entry where
  name := "PM.t2_62"
  hyps := []
  goal := (.imp (.or (.var 0) (.var 1)) (.imp (.imp (.var 0) (.var 1)) (.var 1)))
  steps := [
    .lem 51 [(.var 0), (.var 1)] [],  -- 0
    .lem 15 [(.var 0), (.var 1)] [],  -- 1
    .lem 7 [(.or (.var 0) (.var 1)), (.or (.neg (.neg (.var 0))) (.var 1)), (.or (.neg (.or (.neg (.var 0)) (.var 1))) (.var 1))] [],  -- 2
    .mp 1 2,  -- 3
    .mp 0 3  -- 4
  ]

/-- 53: PM.t2_621 (schema, 2 letters, 0 premises, 6 lines) -/
def e_PM_t2_621 : Entry where
  name := "PM.t2_621"
  hyps := []
  goal := (.imp (.imp (.var 0) (.var 1)) (.imp (.or (.var 0) (.var 1)) (.var 1)))
  steps := [
    .lem 52 [(.var 0), (.var 1)] [],  -- 0
    .lem 6 [(.or (.var 0) (.var 1)), (.or (.neg (.var 0)) (.var 1)), (.var 1)] [],  -- 1
    .mp 0 1,  -- 2
    .lem 6 [(.or (.neg (.var 0)) (.var 1)), (.or (.var 0) (.var 1)), (.var 1)] [],  -- 3
    .mp 2 3,  -- 4
    .mp 4 1  -- 5
  ]

/-- 54: PM.t2_73 (schema, 3 letters, 0 premises, 3 lines) -/
def e_PM_t2_73 : Entry where
  name := "PM.t2_73"
  hyps := []
  goal := (.imp (.imp (.var 0) (.var 1)) (.imp (.or (.or (.var 0) (.var 1)) (.var 2)) (.or (.var 1) (.var 2))))
  steps := [
    .lem 53 [(.var 0), (.var 1)] [],  -- 0
    .lem 14 [(.var 2), (.or (.var 0) (.var 1)), (.var 1)] [],  -- 1
    .lem 38 [(.imp (.var 0) (.var 1)), (.imp (.or (.var 0) (.var 1)) (.var 1)), (.imp (.or (.or (.var 0) (.var 1)) (.var 2)) (.or (.var 1) (.var 2)))] [0, 1]  -- 2
  ]

/-- 55: PM.t2_74 (schema, 3 letters, 0 premises, 7 lines) -/
def e_PM_t2_74 : Entry where
  name := "PM.t2_74"
  hyps := []
  goal := (.imp (.imp (.var 1) (.var 0)) (.imp (.or (.or (.var 0) (.var 1)) (.var 2)) (.or (.var 0) (.var 2))))
  steps := [
    .lem 54 [(.var 1), (.var 0), (.var 2)] [],  -- 0
    .assoc (.var 0) (.var 1) (.var 2),  -- 1
    .lem 8 [(.var 0), (.var 1), (.var 2)] [],  -- 2
    .lem 38 [(.or (.or (.var 0) (.var 1)) (.var 2)), (.or (.var 0) (.or (.var 1) (.var 2))), (.or (.var 1) (.or (.var 0) (.var 2)))] [2, 1],  -- 3
    .lem 11 [(.var 1), (.var 0), (.var 2)] [],  -- 4
    .lem 38 [(.or (.or (.var 0) (.var 1)) (.var 2)), (.or (.var 1) (.or (.var 0) (.var 2))), (.or (.or (.var 1) (.var 0)) (.var 2))] [3, 4],  -- 5
    .lem 45 [(.imp (.var 1) (.var 0)), (.or (.or (.var 1) (.var 0)) (.var 2)), (.or (.var 0) (.var 2)), (.or (.or (.var 0) (.var 1)) (.var 2))] [0, 5]  -- 6
  ]

/-- 56: PM.t2_75 (schema, 3 letters, 0 premises, 7 lines) -/
def e_PM_t2_75 : Entry where
  name := "PM.t2_75"
  hyps := []
  goal := (.imp (.or (.var 0) (.var 1)) (.imp (.or (.var 0) (.imp (.var 1) (.var 2))) (.or (.var 0) (.var 2))))
  steps := [
    .lem 55 [(.var 0), (.neg (.var 1)), (.var 2)] [],  -- 0
    .perm (.var 0) (.var 1),  -- 1
    .lem 15 [(.var 1), (.var 0)] [],  -- 2
    .lem 38 [(.or (.var 0) (.var 1)), (.or (.var 1) (.var 0)), (.imp (.neg (.var 1)) (.var 0))] [1, 2],  -- 3
    .lem 38 [(.or (.var 0) (.var 1)), (.imp (.neg (.var 1)) (.var 0)), (.imp (.or (.or (.var 0) (.neg (.var 1))) (.var 2)) (.or (.var 0) (.var 2)))] [3, 0],  -- 4
    .lem 11 [(.var 0), (.neg (.var 1)), (.var 2)] [],  -- 5
    .lem 45 [(.or (.var 0) (.var 1)), (.or (.or (.var 0) (.neg (.var 1))) (.var 2)), (.or (.var 0) (.var 2)), (.or (.var 0) (.imp (.var 1) (.var 2)))] [4, 5]  -- 6
  ]

/-- 57: PM.t2_76 (schema, 3 letters, 0 premises, 3 lines) -/
def e_PM_t2_76 : Entry where
  name := "PM.t2_76"
  hyps := []
  goal := (.imp (.or (.var 0) (.imp (.var 1) (.var 2))) (.imp (.or (.var 0) (.var 1)) (.or (.var 0) (.var 2))))
  steps := [
    .lem 56 [(.var 0), (.var 1), (.var 2)] [],  -- 0
    .lem 6 [(.or (.var 0) (.var 1)), (.or (.var 0) (.imp (.var 1) (.var 2))), (.or (.var 0) (.var 2))] [],  -- 1
    .mp 0 1  -- 2
  ]

/-- 58: PM.t2_81 (schema, 4 letters, 0 premises, 5 lines) -/
def e_PM_t2_81 : Entry where
  name := "PM.t2_81"
  hyps := []
  goal := (.imp (.imp (.var 1) (.imp (.var 2) (.var 3))) (.imp (.or (.var 0) (.var 1)) (.imp (.or (.var 0) (.var 2)) (.or (.var 0) (.var 3)))))
  steps := [
    .sum (.var 0) (.var 1) (.imp (.var 2) (.var 3)),  -- 0
    .lem 57 [(.var 0), (.var 2), (.var 3)] [],  -- 1
    .lem 0 [(.or (.var 0) (.var 1)), (.or (.var 0) (.imp (.var 2) (.var 3))), (.imp (.or (.var 0) (.var 2)) (.or (.var 0) (.var 3)))] [],  -- 2
    .mp 1 2,  -- 3
    .lem 38 [(.imp (.var 1) (.imp (.var 2) (.var 3))), (.imp (.or (.var 0) (.var 1)) (.or (.var 0) (.imp (.var 2) (.var 3)))), (.imp (.or (.var 0) (.var 1)) (.imp (.or (.var 0) (.var 2)) (.or (.var 0) (.var 3))))] [0, 3]  -- 4
  ]

/-- 59: PM.t2_82 (schema, 4 letters, 0 premises, 9 lines) -/
def e_PM_t2_82 : Entry where
  name := "PM.t2_82"
  hyps := []
  goal := (.imp (.or (.or (.var 0) (.var 1)) (.var 2)) (.imp (.or (.or (.var 0) (.neg (.var 2))) (.var 3)) (.or (.or (.var 0) (.var 1)) (.var 3))))
  steps := [
    .lem 50 [(.var 1), (.var 2), (.var 3)] [],  -- 0
    .lem 58 [(.var 0), (.or (.var 1) (.var 2)), (.or (.neg (.var 2)) (.var 3)), (.or (.var 1) (.var 3))] [],  -- 1
    .mp 0 1,  -- 2
    .lem 8 [(.var 0), (.var 1), (.var 2)] [],  -- 3
    .lem 11 [(.var 0), (.var 1), (.var 3)] [],  -- 4
    .lem 42 [(.or (.var 0) (.or (.var 1) (.var 2))), (.or (.var 0) (.or (.neg (.var 2)) (.var 3))), (.or (.var 0) (.or (.var 1) (.var 3))), (.or (.or (.var 0) (.var 1)) (.var 3))] [2, 4],  -- 5
    .lem 8 [(.var 0), (.neg (.var 2)), (.var 3)] [],  -- 6
    .lem 45 [(.or (.var 0) (.or (.var 1) (.var 2))), (.or (.var 0) (.or (.neg (.var 2)) (.var 3))), (.or (.or (.var 0) (.var 1)) (.var 3)), (.or (.or (.var 0) (.neg (.var 2))) (.var 3))] [5, 6],  -- 7
    .lem 38 [(.or (.or (.var 0) (.var 1)) (.var 2)), (.or (.var 0) (.or (.var 1) (.var 2))), (.imp (.or (.or (.var 0) (.neg (.var 2))) (.var 3)) (.or (.or (.var 0) (.var 1)) (.var 3)))] [3, 7]  -- 8
  ]

/-- 60: PM.t2_83 (schema, 4 letters, 0 premises, 7 lines) -/
def e_PM_t2_83 : Entry where
  name := "PM.t2_83"
  hyps := []
  goal := (.imp (.imp (.var 0) (.imp (.var 1) (.var 2))) (.imp (.imp (.var 0) (.imp (.var 2) (.var 3))) (.imp (.var 0) (.imp (.var 1) (.var 3)))))
  steps := [
    .lem 59 [(.neg (.var 0)), (.neg (.var 1)), (.var 2), (.var 3)] [],  -- 0
    .lem 11 [(.neg (.var 0)), (.neg (.var 1)), (.var 2)] [],  -- 1
    .lem 8 [(.neg (.var 0)), (.neg (.var 1)), (.var 3)] [],  -- 2
    .lem 42 [(.or (.or (.neg (.var 0)) (.neg (.var 1))) (.var 2)), (.or (.or (.neg (.var 0)) (.neg (.var 2))) (.var 3)), (.or (.or (.neg (.var 0)) (.neg (.var 1))) (.var 3)), (.imp (.var 0) (.imp (.var 1) (.var 3)))] [0, 2],  -- 3
    .lem 11 [(.neg (.var 0)), (.neg (.var 2)), (.var 3)] [],  -- 4
    .lem 45 [(.or (.or (.neg (.var 0)) (.neg (.var 1))) (.var 2)), (.or (.or (.neg (.var 0)) (.neg (.var 2))) (.var 3)), (.imp (.var 0) (.imp (.var 1) (.var 3))), (.imp (.var 0) (.imp (.var 2) (.var 3)))] [3, 4],  -- 5
    .lem 38 [(.imp (.var 0) (.imp (.var 1) (.var 2))), (.or (.or (.neg (.var 0)) (.neg (.var 1))) (.var 2)), (.imp (.imp (.var 0) (.imp (.var 2) (.var 3))) (.imp (.var 0) (.imp (.var 1) (.var 3))))] [1, 5]  -- 6
  ]

/-- 61: PM.t3_47 (schema, 4 letters, 0 premises, 13 lines) -/
def e_PM_t3_47 : Entry where
  name := "PM.t3_47"
  hyps := []
  goal := (.imp (.and (.imp (.var 0) (.var 2)) (.imp (.var 1) (.var 3))) (.imp (.and (.var 0) (.var 1)) (.and (.var 2) (.var 3))))
  steps := [
    .lem 16 [(.imp (.var 0) (.var 2)), (.imp (.var 1) (.var 3))] [],  -- 0
    .lem 49 [(.var 0), (.var 2), (.var 1)] [],  -- 1
    .lem 38 [(.and (.imp (.var 0) (.var 2)) (.imp (.var 1) (.var 3))), (.imp (.var 0) (.var 2)), (.imp (.and (.var 0) (.var 1)) (.and (.var 2) (.var 1)))] [0, 1],  -- 2
    .lem 32 [(.var 2), (.var 1)] [],  -- 3
    .lem 42 [(.and (.imp (.var 0) (.var 2)) (.imp (.var 1) (.var 3))), (.and (.var 0) (.var 1)), (.and (.var 2) (.var 1)), (.and (.var 1) (.var 2))] [2, 3],  -- 4
    .lem 34 [(.imp (.var 0) (.var 2)), (.imp (.var 1) (.var 3))] [],  -- 5
    .lem 49 [(.var 1), (.var 3), (.var 2)] [],  -- 6
    .lem 38 [(.and (.imp (.var 0) (.var 2)) (.imp (.var 1) (.var 3))), (.imp (.var 1) (.var 3)), (.imp (.and (.var 1) (.var 2)) (.and (.var 3) (.var 2)))] [5, 6],  -- 7
    .lem 32 [(.var 3), (.var 2)] [],  -- 8
    .lem 42 [(.and (.imp (.var 0) (.var 2)) (.imp (.var 1) (.var 3))), (.and (.var 1) (.var 2)), (.and (.var 3) (.var 2)), (.and (.var 2) (.var 3))] [7, 8],  -- 9
    .lem 60 [(.and (.imp (.var 0) (.var 2)) (.imp (.var 1) (.var 3))), (.and (.var 0) (.var 1)), (.and (.var 1) (.var 2)), (.and (.var 2) (.var 3))] [],  -- 10
    .mp 4 10,  -- 11
    .mp 9 11  -- 12
  ]

/-- 62: PM.t4_11 (schema, 2 letters, 0 premises, 15 lines) -/
def e_PM_t4_11 : Entry where
  name := "PM.t4_11"
  hyps := []
  goal := (.iff (.iff (.var 0) (.var 1)) (.iff (.neg (.var 0)) (.neg (.var 1))))
  steps := [
    .lem 23 [(.var 0), (.var 1)] [],  -- 0
    .lem 23 [(.var 1), (.var 0)] [],  -- 1
    .lem 19 [(.imp (.imp (.var 0) (.var 1)) (.imp (.neg (.var 1)) (.neg (.var 0)))), (.imp (.imp (.var 1) (.var 0)) (.imp (.neg (.var 0)) (.neg (.var 1))))] [0, 1],  -- 2
    .lem 61 [(.imp (.var 0) (.var 1)), (.imp (.var 1) (.var 0)), (.imp (.neg (.var 1)) (.neg (.var 0))), (.imp (.neg (.var 0)) (.neg (.var 1)))] [],  -- 3
    .mp 2 3,  -- 4
    .lem 32 [(.imp (.neg (.var 1)) (.neg (.var 0))), (.imp (.neg (.var 0)) (.neg (.var 1)))] [],  -- 5
    .lem 38 [(.iff (.var 0) (.var 1)), (.and (.imp (.neg (.var 1)) (.neg (.var 0))) (.imp (.neg (.var 0)) (.neg (.var 1)))), (.iff (.neg (.var 0)) (.neg (.var 1)))] [4, 5],  -- 6
    .lem 28 [(.var 1), (.var 0)] [],  -- 7
    .lem 28 [(.var 0), (.var 1)] [],  -- 8
    .lem 19 [(.imp (.imp (.neg (.var 0)) (.neg (.var 1))) (.imp (.var 1) (.var 0))), (.imp (.imp (.neg (.var 1)) (.neg (.var 0))) (.imp (.var 0) (.var 1)))] [7, 8],  -- 9
    .lem 61 [(.imp (.neg (.var 0)) (.neg (.var 1))), (.imp (.neg (.var 1)) (.neg (.var 0))), (.imp (.var 1) (.var 0)), (.imp (.var 0) (.var 1))] [],  -- 10
    .mp 9 10,  -- 11
    .lem 32 [(.imp (.var 1) (.var 0)), (.imp (.var 0) (.var 1))] [],  -- 12
    .lem 38 [(.iff (.neg (.var 0)) (.neg (.var 1))), (.and (.imp (.var 1) (.var 0)) (.imp (.var 0) (.var 1))), (.iff (.var 0) (.var 1))] [11, 12],  -- 13
    .lem 20 [(.iff (.var 0) (.var 1)), (.iff (.neg (.var 0)) (.neg (.var 1)))] [6, 13]  -- 14
  ]

/-- 63: PM.iffTransh (rule, 3 letters, 2 premises, 9 lines) -/
def e_PM_iffTransh : Entry where
  name := "PM.iffTransh"
  hyps := [(.iff (.var 0) (.var 1)), (.iff (.var 1) (.var 2))]
  goal := (.iff (.var 0) (.var 2))
  steps := [
    .hyp 0,  -- 0
    .lem 18 [(.var 0), (.var 1)] [0],  -- 1
    .hyp 1,  -- 2
    .lem 18 [(.var 1), (.var 2)] [2],  -- 3
    .lem 38 [(.var 0), (.var 1), (.var 2)] [1, 3],  -- 4
    .lem 36 [(.var 1), (.var 2)] [2],  -- 5
    .lem 36 [(.var 0), (.var 1)] [0],  -- 6
    .lem 38 [(.var 2), (.var 1), (.var 0)] [5, 6],  -- 7
    .lem 20 [(.var 0), (.var 2)] [4, 7]  -- 8
  ]

/-- 64: PM.t4_15 (schema, 3 letters, 0 premises, 14 lines) -/
def e_PM_t4_15 : Entry where
  name := "PM.t4_15"
  hyps := []
  goal := (.iff (.imp (.and (.var 0) (.var 1)) (.neg (.var 2))) (.imp (.and (.var 1) (.var 2)) (.neg (.var 0))))
  steps := [
    .lem 32 [(.var 0), (.var 1)] [],  -- 0
    .lem 32 [(.var 1), (.var 0)] [],  -- 1
    .lem 20 [(.and (.var 0) (.var 1)), (.and (.var 1) (.var 0))] [0, 1],  -- 2
    .lem 37 [(.and (.var 0) (.var 1)), (.and (.var 1) (.var 0)), (.neg (.var 2))] [2],  -- 3
    .lem 46 [(.var 1), (.var 0), (.neg (.var 2))] [],  -- 4
    .lem 43 [(.neg (.var 2))] [],  -- 5
    .lem 48 [(.neg (.var 2)), (.neg (.neg (.neg (.var 2))))] [5],  -- 6
    .lem 47 [(.neg (.neg (.neg (.var 2)))), (.neg (.var 2)), (.var 1)] [6],  -- 7
    .lem 62 [(.imp (.var 1) (.neg (.neg (.neg (.var 2))))), (.imp (.var 1) (.neg (.var 2)))] [],  -- 8
    .lem 18 [(.iff (.imp (.var 1) (.neg (.neg (.neg (.var 2))))) (.imp (.var 1) (.neg (.var 2)))), (.iff (.and (.var 1) (.neg (.neg (.var 2)))) (.and (.var 1) (.var 2)))] [8],  -- 9
    .mp 7 9,  -- 10
    .lem 63 [(.imp (.and (.var 0) (.var 1)) (.neg (.var 2))), (.imp (.and (.var 1) (.var 0)) (.neg (.var 2))), (.imp (.and (.var 1) (.neg (.neg (.var 2)))) (.neg (.var 0)))] [3, 4],  -- 11
    .lem 37 [(.and (.var 1) (.neg (.neg (.var 2)))), (.and (.var 1) (.var 2)), (.neg (.var 0))] [10],  -- 12
    .lem 63 [(.imp (.and (.var 0) (.var 1)) (.neg (.var 2))), (.imp (.and (.var 1) (.neg (.neg (.var 2)))) (.neg (.var 0))), (.imp (.and (.var 1) (.var 2)) (.neg (.var 0)))] [11, 12]  -- 13
  ]

/-- 65: PM.t4_32 (schema, 3 letters, 0 premises, 8 lines) -/
def e_PM_t4_32 : Entry where
  name := "PM.t4_32"
  hyps := []
  goal := (.iff (.and (.and (.var 0) (.var 1)) (.var 2)) (.and (.var 0) (.and (.var 1) (.var 2))))
  steps := [
    .lem 64 [(.var 0), (.var 1), (.var 2)] [],  -- 0
    .lem 22 [(.and (.var 1) (.var 2)), (.var 0)] [],  -- 1
    .lem 22 [(.var 0), (.and (.var 1) (.var 2))] [],  -- 2
    .lem 20 [(.imp (.and (.var 1) (.var 2)) (.neg (.var 0))), (.imp (.var 0) (.neg (.and (.var 1) (.var 2))))] [1, 2],  -- 3
    .lem 63 [(.imp (.and (.var 0) (.var 1)) (.neg (.var 2))), (.imp (.and (.var 1) (.var 2)) (.neg (.var 0))), (.imp (.var 0) (.neg (.and (.var 1) (.var 2))))] [0, 3],  -- 4
    .lem 62 [(.imp (.and (.var 0) (.var 1)) (.neg (.var 2))), (.imp (.var 0) (.neg (.and (.var 1) (.var 2))))] [],  -- 5
    .lem 18 [(.iff (.imp (.and (.var 0) (.var 1)) (.neg (.var 2))) (.imp (.var 0) (.neg (.and (.var 1) (.var 2))))), (.iff (.and (.and (.var 0) (.var 1)) (.var 2)) (.and (.var 0) (.and (.var 1) (.var 2))))] [5],  -- 6
    .mp 4 6  -- 7
  ]

/-- 66: PM.t3_48 (schema, 4 letters, 0 premises, 13 lines) -/
def e_PM_t3_48 : Entry where
  name := "PM.t3_48"
  hyps := []
  goal := (.imp (.and (.imp (.var 0) (.var 2)) (.imp (.var 1) (.var 3))) (.imp (.or (.var 0) (.var 1)) (.or (.var 2) (.var 3))))
  steps := [
    .lem 16 [(.imp (.var 0) (.var 2)), (.imp (.var 1) (.var 3))] [],  -- 0
    .sum (.var 1) (.var 0) (.var 2),  -- 1
    .lem 38 [(.and (.imp (.var 0) (.var 2)) (.imp (.var 1) (.var 3))), (.imp (.var 0) (.var 2)), (.imp (.or (.var 1) (.var 0)) (.or (.var 1) (.var 2)))] [0, 1],  -- 2
    .perm (.var 0) (.var 1),  -- 3
    .lem 45 [(.and (.imp (.var 0) (.var 2)) (.imp (.var 1) (.var 3))), (.or (.var 1) (.var 0)), (.or (.var 1) (.var 2)), (.or (.var 0) (.var 1))] [2, 3],  -- 4
    .lem 34 [(.imp (.var 0) (.var 2)), (.imp (.var 1) (.var 3))] [],  -- 5
    .sum (.var 2) (.var 1) (.var 3),  -- 6
    .lem 38 [(.and (.imp (.var 0) (.var 2)) (.imp (.var 1) (.var 3))), (.imp (.var 1) (.var 3)), (.imp (.or (.var 2) (.var 1)) (.or (.var 2) (.var 3)))] [5, 6],  -- 7
    .perm (.var 1) (.var 2),  -- 8
    .lem 45 [(.and (.imp (.var 0) (.var 2)) (.imp (.var 1) (.var 3))), (.or (.var 2) (.var 1)), (.or (.var 2) (.var 3)), (.or (.var 1) (.var 2))] [7, 8],  -- 9
    .lem 60 [(.and (.imp (.var 0) (.var 2)) (.imp (.var 1) (.var 3))), (.or (.var 0) (.var 1)), (.or (.var 1) (.var 2)), (.or (.var 2) (.var 3))] [],  -- 10
    .mp 4 10,  -- 11
    .mp 9 11  -- 12
  ]

/-- 67: PM.t4_39 (schema, 4 letters, 0 premises, 27 lines) -/
def e_PM_t4_39 : Entry where
  name := "PM.t4_39"
  hyps := []
  goal := (.imp (.and (.iff (.var 0) (.var 2)) (.iff (.var 1) (.var 3))) (.iff (.or (.var 0) (.var 1)) (.or (.var 2) (.var 3))))
  steps := [
    .lem 65 [(.imp (.var 0) (.var 2)), (.imp (.var 2) (.var 0)), (.and (.imp (.var 1) (.var 3)) (.imp (.var 3) (.var 1)))] [],  -- 0
    .lem 18 [(.and (.iff (.var 0) (.var 2)) (.iff (.var 1) (.var 3))), (.and (.imp (.var 0) (.var 2)) (.and (.imp (.var 2) (.var 0)) (.and (.imp (.var 1) (.var 3)) (.imp (.var 3) (.var 1)))))] [0],  -- 1
    .lem 65 [(.imp (.var 2) (.var 0)), (.imp (.var 1) (.var 3)), (.imp (.var 3) (.var 1))] [],  -- 2
    .lem 36 [(.and (.and (.imp (.var 2) (.var 0)) (.imp (.var 1) (.var 3))) (.imp (.var 3) (.var 1))), (.and (.imp (.var 2) (.var 0)) (.and (.imp (.var 1) (.var 3)) (.imp (.var 3) (.var 1))))] [2],  -- 3
    .lem 32 [(.imp (.var 2) (.var 0)), (.imp (.var 1) (.var 3))] [],  -- 4
    .lem 1 [(.imp (.var 3) (.var 1))] [],  -- 5
    .lem 19 [(.imp (.and (.imp (.var 2) (.var 0)) (.imp (.var 1) (.var 3))) (.and (.imp (.var 1) (.var 3)) (.imp (.var 2) (.var 0)))), (.imp (.imp (.var 3) (.var 1)) (.imp (.var 3) (.var 1)))] [4, 5],  -- 6
    .lem 61 [(.and (.imp (.var 2) (.var 0)) (.imp (.var 1) (.var 3))), (.imp (.var 3) (.var 1)), (.and (.imp (.var 1) (.var 3)) (.imp (.var 2) (.var 0))), (.imp (.var 3) (.var 1))] [],  -- 7
    .mp 6 7,  -- 8
    .lem 38 [(.and (.imp (.var 2) (.var 0)) (.and (.imp (.var 1) (.var 3)) (.imp (.var 3) (.var 1)))), (.and (.and (.imp (.var 2) (.var 0)) (.imp (.var 1) (.var 3))) (.imp (.var 3) (.var 1))), (.and (.and (.imp (.var 1) (.var 3)) (.imp (.var 2) (.var 0))) (.imp (.var 3) (.var 1)))] [3, 8],  -- 9
    .lem 65 [(.imp (.var 1) (.var 3)), (.imp (.var 2) (.var 0)), (.imp (.var 3) (.var 1))] [],  -- 10
    .lem 18 [(.and (.and (.imp (.var 1) (.var 3)) (.imp (.var 2) (.var 0))) (.imp (.var 3) (.var 1))), (.and (.imp (.var 1) (.var 3)) (.and (.imp (.var 2) (.var 0)) (.imp (.var 3) (.var 1))))] [10],  -- 11
    .lem 38 [(.and (.imp (.var 2) (.var 0)) (.and (.imp (.var 1) (.var 3)) (.imp (.var 3) (.var 1)))), (.and (.and (.imp (.var 1) (.var 3)) (.imp (.var 2) (.var 0))) (.imp (.var 3) (.var 1))), (.and (.imp (.var 1) (.var 3)) (.and (.imp (.var 2) (.var 0)) (.imp (.var 3) (.var 1))))] [9, 11],  -- 12
    .lem 1 [(.imp (.var 0) (.var 2))] [],  -- 13
    .lem 19 [(.imp (.imp (.var 0) (.var 2)) (.imp (.var 0) (.var 2))), (.imp (.and (.imp (.var 2) (.var 0)) (.and (.imp (.var 1) (.var 3)) (.imp (.var 3) (.var 1)))) (.and (.imp (.var 1) (.var 3)) (.and (.imp (.var 2) (.var 0)) (.imp (.var 3) (.var 1)))))] [13, 12],  -- 14
    .lem 61 [(.imp (.var 0) (.var 2)), (.and (.imp (.var 2) (.var 0)) (.and (.imp (.var 1) (.var 3)) (.imp (.var 3) (.var 1)))), (.imp (.var 0) (.var 2)), (.and (.imp (.var 1) (.var 3)) (.and (.imp (.var 2) (.var 0)) (.imp (.var 3) (.var 1))))] [],  -- 15
    .mp 14 15,  -- 16
    .lem 38 [(.and (.iff (.var 0) (.var 2)) (.iff (.var 1) (.var 3))), (.and (.imp (.var 0) (.var 2)) (.and (.imp (.var 2) (.var 0)) (.and (.imp (.var 1) (.var 3)) (.imp (.var 3) (.var 1))))), (.and (.imp (.var 0) (.var 2)) (.and (.imp (.var 1) (.var 3)) (.and (.imp (.var 2) (.var 0)) (.imp (.var 3) (.var 1)))))] [1, 16],  -- 17
    .lem 65 [(.imp (.var 0) (.var 2)), (.imp (.var 1) (.var 3)), (.and (.imp (.var 2) (.var 0)) (.imp (.var 3) (.var 1)))] [],  -- 18
    .lem 36 [(.and (.and (.imp (.var 0) (.var 2)) (.imp (.var 1) (.var 3))) (.and (.imp (.var 2) (.var 0)) (.imp (.var 3) (.var 1)))), (.and (.imp (.var 0) (.var 2)) (.and (.imp (.var 1) (.var 3)) (.and (.imp (.var 2) (.var 0)) (.imp (.var 3) (.var 1)))))] [18],  -- 19
    .lem 38 [(.and (.iff (.var 0) (.var 2)) (.iff (.var 1) (.var 3))), (.and (.imp (.var 0) (.var 2)) (.and (.imp (.var 1) (.var 3)) (.and (.imp (.var 2) (.var 0)) (.imp (.var 3) (.var 1))))), (.and (.and (.imp (.var 0) (.var 2)) (.imp (.var 1) (.var 3))) (.and (.imp (.var 2) (.var 0)) (.imp (.var 3) (.var 1))))] [17, 19],  -- 20
    .lem 66 [(.var 0), (.var 1), (.var 2), (.var 3)] [],  -- 21
    .lem 66 [(.var 2), (.var 3), (.var 0), (.var 1)] [],  -- 22
    .lem 19 [(.imp (.and (.imp (.var 0) (.var 2)) (.imp (.var 1) (.var 3))) (.imp (.or (.var 0) (.var 1)) (.or (.var 2) (.var 3)))), (.imp (.and (.imp (.var 2) (.var 0)) (.imp (.var 3) (.var 1))) (.imp (.or (.var 2) (.var 3)) (.or (.var 0) (.var 1))))] [21, 22],  -- 23
    .lem 61 [(.and (.imp (.var 0) (.var 2)) (.imp (.var 1) (.var 3))), (.and (.imp (.var 2) (.var 0)) (.imp (.var 3) (.var 1))), (.imp (.or (.var 0) (.var 1)) (.or (.var 2) (.var 3))), (.imp (.or (.var 2) (.var 3)) (.or (.var 0) (.var 1)))] [],  -- 24
    .mp 23 24,  -- 25
    .lem 38 [(.and (.iff (.var 0) (.var 2)) (.iff (.var 1) (.var 3))), (.and (.and (.imp (.var 0) (.var 2)) (.imp (.var 1) (.var 3))) (.and (.imp (.var 2) (.var 0)) (.imp (.var 3) (.var 1)))), (.iff (.or (.var 0) (.var 1)) (.or (.var 2) (.var 3)))] [20, 25]  -- 26
  ]

/-- 68: PM.t2_77 (schema, 3 letters, 0 premises, 1 line) -/
def e_PM_t2_77 : Entry where
  name := "PM.t2_77"
  hyps := []
  goal := (.imp (.imp (.var 0) (.imp (.var 1) (.var 2))) (.imp (.imp (.var 0) (.var 1)) (.imp (.var 0) (.var 2))))
  steps := [
    .lem 57 [(.neg (.var 0)), (.var 1), (.var 2)] []  -- 0
  ]

/-- 69: PM.t3_43 (schema, 3 letters, 0 premises, 7 lines) -/
def e_PM_t3_43 : Entry where
  name := "PM.t3_43"
  hyps := []
  goal := (.imp (.and (.imp (.var 0) (.var 1)) (.imp (.var 0) (.var 2))) (.imp (.var 0) (.and (.var 1) (.var 2))))
  steps := [
    .lem 9 [(.var 1), (.var 2)] [],  -- 0
    .lem 0 [(.var 0), (.var 1), (.imp (.var 2) (.and (.var 1) (.var 2)))] [],  -- 1
    .mp 0 1,  -- 2
    .lem 68 [(.var 0), (.var 2), (.and (.var 1) (.var 2))] [],  -- 3
    .lem 38 [(.imp (.var 0) (.var 1)), (.imp (.var 0) (.imp (.var 2) (.and (.var 1) (.var 2)))), (.imp (.imp (.var 0) (.var 2)) (.imp (.var 0) (.and (.var 1) (.var 2))))] [2, 3],  -- 4
    .lem 40 [(.imp (.var 0) (.var 1)), (.imp (.var 0) (.var 2)), (.imp (.var 0) (.and (.var 1) (.var 2)))] [],  -- 5
    .mp 4 5  -- 6
  ]

/-- 70: PM.t2_54 (schema, 2 letters, 0 premises, 3 lines) -/
def e_PM_t2_54 : Entry where
  name := "PM.t2_54"
  hyps := []
  goal := (.imp (.imp (.neg (.var 0)) (.var 1)) (.or (.var 0) (.var 1)))
  steps := [
    .lem 26 [(.var 0)] [],  -- 0
    .lem 14 [(.var 1), (.neg (.neg (.var 0))), (.var 0)] [],  -- 1
    .mp 0 1  -- 2
  ]

/-- 71: PM.t4_41 (schema, 3 letters, 0 premises, 19 lines) -/
def e_PM_t4_41 : Entry where
  name := "PM.t4_41"
  hyps := []
  goal := (.iff (.or (.var 0) (.and (.var 1) (.var 2))) (.and (.or (.var 0) (.var 1)) (.or (.var 0) (.var 2))))
  steps := [
    .lem 16 [(.var 1), (.var 2)] [],  -- 0
    .sum (.var 0) (.and (.var 1) (.var 2)) (.var 1),  -- 1
    .mp 0 1,  -- 2
    .lem 34 [(.var 1), (.var 2)] [],  -- 3
    .sum (.var 0) (.and (.var 1) (.var 2)) (.var 2),  -- 4
    .mp 3 4,  -- 5
    .lem 19 [(.imp (.or (.var 0) (.and (.var 1) (.var 2))) (.or (.var 0) (.var 1))), (.imp (.or (.var 0) (.and (.var 1) (.var 2))) (.or (.var 0) (.var 2)))] [2, 5],  -- 6
    .lem 69 [(.or (.var 0) (.and (.var 1) (.var 2))), (.or (.var 0) (.var 1)), (.or (.var 0) (.var 2))] [],  -- 7
    .mp 6 7,  -- 8
    .lem 15 [(.var 0), (.var 1)] [],  -- 9
    .lem 15 [(.var 0), (.var 2)] [],  -- 10
    .lem 19 [(.imp (.or (.var 0) (.var 1)) (.imp (.neg (.var 0)) (.var 1))), (.imp (.or (.var 0) (.var 2)) (.imp (.neg (.var 0)) (.var 2)))] [9, 10],  -- 11
    .lem 61 [(.or (.var 0) (.var 1)), (.or (.var 0) (.var 2)), (.imp (.neg (.var 0)) (.var 1)), (.imp (.neg (.var 0)) (.var 2))] [],  -- 12
    .mp 11 12,  -- 13
    .lem 69 [(.neg (.var 0)), (.var 1), (.var 2)] [],  -- 14
    .lem 38 [(.and (.or (.var 0) (.var 1)) (.or (.var 0) (.var 2))), (.and (.imp (.neg (.var 0)) (.var 1)) (.imp (.neg (.var 0)) (.var 2))), (.imp (.neg (.var 0)) (.and (.var 1) (.var 2)))] [13, 14],  -- 15
    .lem 70 [(.var 0), (.and (.var 1) (.var 2))] [],  -- 16
    .lem 38 [(.and (.or (.var 0) (.var 1)) (.or (.var 0) (.var 2))), (.imp (.neg (.var 0)) (.and (.var 1) (.var 2))), (.or (.var 0) (.and (.var 1) (.var 2)))] [15, 16],  -- 17
    .lem 20 [(.or (.var 0) (.and (.var 1) (.var 2))), (.and (.or (.var 0) (.var 1)) (.or (.var 0) (.var 2)))] [8, 17]  -- 18
  ]

/-- 72: PM.t4_76 (schema, 3 letters, 0 premises, 2 lines) -/
def e_PM_t4_76 : Entry where
  name := "PM.t4_76"
  hyps := []
  goal := (.iff (.and (.imp (.var 0) (.var 1)) (.imp (.var 0) (.var 2))) (.imp (.var 0) (.and (.var 1) (.var 2))))
  steps := [
    .lem 71 [(.neg (.var 0)), (.var 1), (.var 2)] [],  -- 0
    .lem 48 [(.imp (.var 0) (.and (.var 1) (.var 2))), (.and (.imp (.var 0) (.var 1)) (.imp (.var 0) (.var 2)))] [0]  -- 1
  ]

/-- 73: PM.t5_3 (schema, 3 letters, 0 premises, 12 lines) -/
def e_PM_t5_3 : Entry where
  name := "PM.t5_3"
  hyps := []
  goal := (.iff (.imp (.and (.var 0) (.var 1)) (.var 2)) (.imp (.and (.var 0) (.var 1)) (.and (.var 0) (.var 2))))
  steps := [
    .lem 16 [(.var 0), (.var 1)] [],  -- 0
    .lem 10 [(.imp (.and (.var 0) (.var 1)) (.var 2)), (.imp (.and (.var 0) (.var 1)) (.var 0))] [],  -- 1
    .mp 0 1,  -- 2
    .lem 1 [(.imp (.and (.var 0) (.var 1)) (.var 2))] [],  -- 3
    .lem 19 [(.imp (.imp (.and (.var 0) (.var 1)) (.var 2)) (.imp (.and (.var 0) (.var 1)) (.var 0))), (.imp (.imp (.and (.var 0) (.var 1)) (.var 2)) (.imp (.and (.var 0) (.var 1)) (.var 2)))] [2, 3],  -- 4
    .lem 69 [(.imp (.and (.var 0) (.var 1)) (.var 2)), (.imp (.and (.var 0) (.var 1)) (.var 0)), (.imp (.and (.var 0) (.var 1)) (.var 2))] [],  -- 5
    .mp 4 5,  -- 6
    .lem 69 [(.and (.var 0) (.var 1)), (.var 0), (.var 2)] [],  -- 7
    .lem 38 [(.imp (.and (.var 0) (.var 1)) (.var 2)), (.and (.imp (.and (.var 0) (.var 1)) (.var 0)) (.imp (.and (.var 0) (.var 1)) (.var 2))), (.imp (.and (.var 0) (.var 1)) (.and (.var 0) (.var 2)))] [6, 7],  -- 8
    .lem 34 [(.var 0), (.var 2)] [],  -- 9
    .lem 44 [(.and (.var 0) (.var 1)), (.and (.var 0) (.var 2)), (.var 2)] [9],  -- 10
    .lem 20 [(.imp (.and (.var 0) (.var 1)) (.var 2)), (.imp (.and (.var 0) (.var 1)) (.and (.var 0) (.var 2)))] [8, 10]  -- 11
  ]

/-- 74: PM.t4_38 (schema, 4 letters, 0 premises, 27 lines) -/
def e_PM_t4_38 : Entry where
  name := "PM.t4_38"
  hyps := []
  goal := (.imp (.and (.iff (.var 0) (.var 2)) (.iff (.var 1) (.var 3))) (.iff (.and (.var 0) (.var 1)) (.and (.var 2) (.var 3))))
  steps := [
    .lem 65 [(.imp (.var 0) (.var 2)), (.imp (.var 2) (.var 0)), (.and (.imp (.var 1) (.var 3)) (.imp (.var 3) (.var 1)))] [],  -- 0
    .lem 18 [(.and (.iff (.var 0) (.var 2)) (.iff (.var 1) (.var 3))), (.and (.imp (.var 0) (.var 2)) (.and (.imp (.var 2) (.var 0)) (.and (.imp (.var 1) (.var 3)) (.imp (.var 3) (.var 1)))))] [0],  -- 1
    .lem 65 [(.imp (.var 2) (.var 0)), (.imp (.var 1) (.var 3)), (.imp (.var 3) (.var 1))] [],  -- 2
    .lem 36 [(.and (.and (.imp (.var 2) (.var 0)) (.imp (.var 1) (.var 3))) (.imp (.var 3) (.var 1))), (.and (.imp (.var 2) (.var 0)) (.and (.imp (.var 1) (.var 3)) (.imp (.var 3) (.var 1))))] [2],  -- 3
    .lem 32 [(.imp (.var 2) (.var 0)), (.imp (.var 1) (.var 3))] [],  -- 4
    .lem 1 [(.imp (.var 3) (.var 1))] [],  -- 5
    .lem 19 [(.imp (.and (.imp (.var 2) (.var 0)) (.imp (.var 1) (.var 3))) (.and (.imp (.var 1) (.var 3)) (.imp (.var 2) (.var 0)))), (.imp (.imp (.var 3) (.var 1)) (.imp (.var 3) (.var 1)))] [4, 5],  -- 6
    .lem 61 [(.and (.imp (.var 2) (.var 0)) (.imp (.var 1) (.var 3))), (.imp (.var 3) (.var 1)), (.and (.imp (.var 1) (.var 3)) (.imp (.var 2) (.var 0))), (.imp (.var 3) (.var 1))] [],  -- 7
    .mp 6 7,  -- 8
    .lem 38 [(.and (.imp (.var 2) (.var 0)) (.and (.imp (.var 1) (.var 3)) (.imp (.var 3) (.var 1)))), (.and (.and (.imp (.var 2) (.var 0)) (.imp (.var 1) (.var 3))) (.imp (.var 3) (.var 1))), (.and (.and (.imp (.var 1) (.var 3)) (.imp (.var 2) (.var 0))) (.imp (.var 3) (.var 1)))] [3, 8],  -- 9
    .lem 65 [(.imp (.var 1) (.var 3)), (.imp (.var 2) (.var 0)), (.imp (.var 3) (.var 1))] [],  -- 10
    .lem 18 [(.and (.and (.imp (.var 1) (.var 3)) (.imp (.var 2) (.var 0))) (.imp (.var 3) (.var 1))), (.and (.imp (.var 1) (.var 3)) (.and (.imp (.var 2) (.var 0)) (.imp (.var 3) (.var 1))))] [10],  -- 11
    .lem 38 [(.and (.imp (.var 2) (.var 0)) (.and (.imp (.var 1) (.var 3)) (.imp (.var 3) (.var 1)))), (.and (.and (.imp (.var 1) (.var 3)) (.imp (.var 2) (.var 0))) (.imp (.var 3) (.var 1))), (.and (.imp (.var 1) (.var 3)) (.and (.imp (.var 2) (.var 0)) (.imp (.var 3) (.var 1))))] [9, 11],  -- 12
    .lem 1 [(.imp (.var 0) (.var 2))] [],  -- 13
    .lem 19 [(.imp (.imp (.var 0) (.var 2)) (.imp (.var 0) (.var 2))), (.imp (.and (.imp (.var 2) (.var 0)) (.and (.imp (.var 1) (.var 3)) (.imp (.var 3) (.var 1)))) (.and (.imp (.var 1) (.var 3)) (.and (.imp (.var 2) (.var 0)) (.imp (.var 3) (.var 1)))))] [13, 12],  -- 14
    .lem 61 [(.imp (.var 0) (.var 2)), (.and (.imp (.var 2) (.var 0)) (.and (.imp (.var 1) (.var 3)) (.imp (.var 3) (.var 1)))), (.imp (.var 0) (.var 2)), (.and (.imp (.var 1) (.var 3)) (.and (.imp (.var 2) (.var 0)) (.imp (.var 3) (.var 1))))] [],  -- 15
    .mp 14 15,  -- 16
    .lem 38 [(.and (.iff (.var 0) (.var 2)) (.iff (.var 1) (.var 3))), (.and (.imp (.var 0) (.var 2)) (.and (.imp (.var 2) (.var 0)) (.and (.imp (.var 1) (.var 3)) (.imp (.var 3) (.var 1))))), (.and (.imp (.var 0) (.var 2)) (.and (.imp (.var 1) (.var 3)) (.and (.imp (.var 2) (.var 0)) (.imp (.var 3) (.var 1)))))] [1, 16],  -- 17
    .lem 65 [(.imp (.var 0) (.var 2)), (.imp (.var 1) (.var 3)), (.and (.imp (.var 2) (.var 0)) (.imp (.var 3) (.var 1)))] [],  -- 18
    .lem 36 [(.and (.and (.imp (.var 0) (.var 2)) (.imp (.var 1) (.var 3))) (.and (.imp (.var 2) (.var 0)) (.imp (.var 3) (.var 1)))), (.and (.imp (.var 0) (.var 2)) (.and (.imp (.var 1) (.var 3)) (.and (.imp (.var 2) (.var 0)) (.imp (.var 3) (.var 1)))))] [18],  -- 19
    .lem 38 [(.and (.iff (.var 0) (.var 2)) (.iff (.var 1) (.var 3))), (.and (.imp (.var 0) (.var 2)) (.and (.imp (.var 1) (.var 3)) (.and (.imp (.var 2) (.var 0)) (.imp (.var 3) (.var 1))))), (.and (.and (.imp (.var 0) (.var 2)) (.imp (.var 1) (.var 3))) (.and (.imp (.var 2) (.var 0)) (.imp (.var 3) (.var 1))))] [17, 19],  -- 20
    .lem 61 [(.var 0), (.var 1), (.var 2), (.var 3)] [],  -- 21
    .lem 61 [(.var 2), (.var 3), (.var 0), (.var 1)] [],  -- 22
    .lem 19 [(.imp (.and (.imp (.var 0) (.var 2)) (.imp (.var 1) (.var 3))) (.imp (.and (.var 0) (.var 1)) (.and (.var 2) (.var 3)))), (.imp (.and (.imp (.var 2) (.var 0)) (.imp (.var 3) (.var 1))) (.imp (.and (.var 2) (.var 3)) (.and (.var 0) (.var 1))))] [21, 22],  -- 23
    .lem 61 [(.and (.imp (.var 0) (.var 2)) (.imp (.var 1) (.var 3))), (.and (.imp (.var 2) (.var 0)) (.imp (.var 3) (.var 1))), (.imp (.and (.var 0) (.var 1)) (.and (.var 2) (.var 3))), (.imp (.and (.var 2) (.var 3)) (.and (.var 0) (.var 1)))] [],  -- 24
    .mp 23 24,  -- 25
    .lem 38 [(.and (.iff (.var 0) (.var 2)) (.iff (.var 1) (.var 3))), (.and (.and (.imp (.var 0) (.var 2)) (.imp (.var 1) (.var 3))) (.and (.imp (.var 2) (.var 0)) (.imp (.var 3) (.var 1)))), (.iff (.and (.var 0) (.var 1)) (.and (.var 2) (.var 3)))] [20, 25]  -- 26
  ]

/-- 75: PM.t5_32 (schema, 3 letters, 0 premises, 16 lines) -/
def e_PM_t5_32 : Entry where
  name := "PM.t5_32"
  hyps := []
  goal := (.iff (.imp (.var 0) (.iff (.var 1) (.var 2))) (.iff (.and (.var 0) (.var 1)) (.and (.var 0) (.var 2))))
  steps := [
    .lem 72 [(.var 0), (.imp (.var 1) (.var 2)), (.imp (.var 2) (.var 1))] [],  -- 0
    .lem 48 [(.and (.imp (.var 0) (.imp (.var 1) (.var 2))) (.imp (.var 0) (.imp (.var 2) (.var 1)))), (.imp (.var 0) (.iff (.var 1) (.var 2)))] [0],  -- 1
    .lem 40 [(.var 0), (.var 1), (.var 2)] [],  -- 2
    .lem 39 [(.var 0), (.var 1), (.var 2)] [],  -- 3
    .lem 20 [(.imp (.var 0) (.imp (.var 1) (.var 2))), (.imp (.and (.var 0) (.var 1)) (.var 2))] [2, 3],  -- 4
    .lem 73 [(.var 0), (.var 1), (.var 2)] [],  -- 5
    .lem 63 [(.imp (.var 0) (.imp (.var 1) (.var 2))), (.imp (.and (.var 0) (.var 1)) (.var 2)), (.imp (.and (.var 0) (.var 1)) (.and (.var 0) (.var 2)))] [4, 5],  -- 6
    .lem 40 [(.var 0), (.var 2), (.var 1)] [],  -- 7
    .lem 39 [(.var 0), (.var 2), (.var 1)] [],  -- 8
    .lem 20 [(.imp (.var 0) (.imp (.var 2) (.var 1))), (.imp (.and (.var 0) (.var 2)) (.var 1))] [7, 8],  -- 9
    .lem 73 [(.var 0), (.var 2), (.var 1)] [],  -- 10
    .lem 63 [(.imp (.var 0) (.imp (.var 2) (.var 1))), (.imp (.and (.var 0) (.var 2)) (.var 1)), (.imp (.and (.var 0) (.var 2)) (.and (.var 0) (.var 1)))] [9, 10],  -- 11
    .lem 19 [(.iff (.imp (.var 0) (.imp (.var 1) (.var 2))) (.imp (.and (.var 0) (.var 1)) (.and (.var 0) (.var 2)))), (.iff (.imp (.var 0) (.imp (.var 2) (.var 1))) (.imp (.and (.var 0) (.var 2)) (.and (.var 0) (.var 1))))] [6, 11],  -- 12
    .lem 74 [(.imp (.var 0) (.imp (.var 1) (.var 2))), (.imp (.var 0) (.imp (.var 2) (.var 1))), (.imp (.and (.var 0) (.var 1)) (.and (.var 0) (.var 2))), (.imp (.and (.var 0) (.var 2)) (.and (.var 0) (.var 1)))] [],  -- 13
    .mp 12 13,  -- 14
    .lem 63 [(.imp (.var 0) (.iff (.var 1) (.var 2))), (.and (.imp (.var 0) (.imp (.var 1) (.var 2))) (.imp (.var 0) (.imp (.var 2) (.var 1)))), (.iff (.and (.var 0) (.var 1)) (.and (.var 0) (.var 2)))] [1, 14]  -- 15
  ]

/-- 76: PM.t4_22 (schema, 3 letters, 0 premises, 19 lines) -/
def e_PM_t4_22 : Entry where
  name := "PM.t4_22"
  hyps := []
  goal := (.imp (.and (.iff (.var 0) (.var 1)) (.iff (.var 1) (.var 2))) (.iff (.var 0) (.var 2)))
  steps := [
    .lem 16 [(.iff (.var 0) (.var 1)), (.iff (.var 1) (.var 2))] [],  -- 0
    .lem 16 [(.imp (.var 0) (.var 1)), (.imp (.var 1) (.var 0))] [],  -- 1
    .lem 38 [(.and (.iff (.var 0) (.var 1)) (.iff (.var 1) (.var 2))), (.iff (.var 0) (.var 1)), (.imp (.var 0) (.var 1))] [0, 1],  -- 2
    .lem 34 [(.iff (.var 0) (.var 1)), (.iff (.var 1) (.var 2))] [],  -- 3
    .lem 16 [(.imp (.var 1) (.var 2)), (.imp (.var 2) (.var 1))] [],  -- 4
    .lem 38 [(.and (.iff (.var 0) (.var 1)) (.iff (.var 1) (.var 2))), (.iff (.var 1) (.var 2)), (.imp (.var 1) (.var 2))] [3, 4],  -- 5
    .lem 60 [(.and (.iff (.var 0) (.var 1)) (.iff (.var 1) (.var 2))), (.var 0), (.var 1), (.var 2)] [],  -- 6
    .mp 2 6,  -- 7
    .mp 5 7,  -- 8
    .lem 34 [(.imp (.var 1) (.var 2)), (.imp (.var 2) (.var 1))] [],  -- 9
    .lem 38 [(.and (.iff (.var 0) (.var 1)) (.iff (.var 1) (.var 2))), (.iff (.var 1) (.var 2)), (.imp (.var 2) (.var 1))] [3, 9],  -- 10
    .lem 34 [(.imp (.var 0) (.var 1)), (.imp (.var 1) (.var 0))] [],  -- 11
    .lem 38 [(.and (.iff (.var 0) (.var 1)) (.iff (.var 1) (.var 2))), (.iff (.var 0) (.var 1)), (.imp (.var 1) (.var 0))] [0, 11],  -- 12
    .lem 60 [(.and (.iff (.var 0) (.var 1)) (.iff (.var 1) (.var 2))), (.var 2), (.var 1), (.var 0)] [],  -- 13
    .mp 10 13,  -- 14
    .mp 12 14,  -- 15
    .lem 19 [(.imp (.and (.iff (.var 0) (.var 1)) (.iff (.var 1) (.var 2))) (.imp (.var 0) (.var 2))), (.imp (.and (.iff (.var 0) (.var 1)) (.iff (.var 1) (.var 2))) (.imp (.var 2) (.var 0)))] [8, 15],  -- 16
    .lem 69 [(.and (.iff (.var 0) (.var 1)) (.iff (.var 1) (.var 2))), (.imp (.var 0) (.var 2)), (.imp (.var 2) (.var 0))] [],  -- 17
    .mp 16 17  -- 18
  ]

/-- 77: PM.t2_25 (schema, 2 letters, 0 premises, 6 lines) -/
def e_PM_t2_25 : Entry where
  name := "PM.t2_25"
  hyps := []
  goal := (.or (.var 0) (.imp (.or (.var 0) (.var 1)) (.var 1)))
  steps := [
    .lem 2 [(.or (.var 0) (.var 1))] [],  -- 0
    .assoc (.neg (.or (.var 0) (.var 1))) (.var 0) (.var 1),  -- 1
    .mp 0 1,  -- 2
    .assoc (.var 0) (.neg (.or (.var 0) (.var 1))) (.var 1),  -- 3
    .mp 2 3,  -- 4
    .mp 4 1  -- 5
  ]

/-- 78: PM.t2_26 (schema, 2 letters, 0 premises, 1 line) -/
def e_PM_t2_26 : Entry where
  name := "PM.t2_26"
  hyps := []
  goal := (.or (.neg (.var 0)) (.imp (.imp (.var 0) (.var 1)) (.var 1)))
  steps := [
    .lem 77 [(.neg (.var 0)), (.var 1)] []  -- 0
  ]

/-- 79: PM.t2_27 (schema, 2 letters, 0 premises, 1 line) -/
def e_PM_t2_27 : Entry where
  name := "PM.t2_27"
  hyps := []
  goal := (.imp (.var 0) (.imp (.imp (.var 0) (.var 1)) (.var 1)))
  steps := [
    .lem 78 [(.var 0), (.var 1)] []  -- 0
  ]

/-- 80: PM.t3_35 (schema, 2 letters, 0 premises, 3 lines) -/
def e_PM_t3_35 : Entry where
  name := "PM.t3_35"
  hyps := []
  goal := (.imp (.and (.var 0) (.imp (.var 0) (.var 1))) (.var 1))
  steps := [
    .lem 79 [(.var 0), (.var 1)] [],  -- 0
    .lem 40 [(.var 0), (.or (.neg (.var 0)) (.var 1)), (.var 1)] [],  -- 1
    .mp 0 1  -- 2
  ]

/-- 81: PM.t4_3 (schema, 2 letters, 0 premises, 9 lines) -/
def e_PM_t4_3 : Entry where
  name := "PM.t4_3"
  hyps := []
  goal := (.iff (.and (.var 0) (.var 1)) (.and (.var 1) (.var 0)))
  steps := [
    .lem 32 [(.var 1), (.var 0)] [],  -- 0
    .lem 32 [(.var 0), (.var 1)] [],  -- 1
    .lem 9 [(.or (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))) (.neg (.or (.neg (.var 1)) (.neg (.var 0))))), (.or (.neg (.neg (.or (.neg (.var 1)) (.neg (.var 0))))) (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))] [],  -- 2
    .mp 1 2,  -- 3
    .mp 0 3,  -- 4
    .add (.neg (.or (.neg (.or (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))) (.neg (.or (.neg (.var 1)) (.neg (.var 0)))))) (.neg (.or (.neg (.neg (.or (.neg (.var 1)) (.neg (.var 0))))) (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))))) (.neg (.or (.neg (.or (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))) (.neg (.or (.neg (.var 1)) (.neg (.var 0)))))) (.neg (.or (.neg (.neg (.or (.neg (.var 1)) (.neg (.var 0))))) (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))))),  -- 5
    .mp 4 5,  -- 6
    .taut (.neg (.or (.neg (.or (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))) (.neg (.or (.neg (.var 1)) (.neg (.var 0)))))) (.neg (.or (.neg (.neg (.or (.neg (.var 1)) (.neg (.var 0))))) (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))))),  -- 7
    .mp 6 7  -- 8
  ]

/-- 82: PM.t4_12 (schema, 2 letters, 0 premises, 11 lines) -/
def e_PM_t4_12 : Entry where
  name := "PM.t4_12"
  hyps := []
  goal := (.iff (.iff (.var 0) (.neg (.var 1))) (.iff (.var 1) (.neg (.var 0))))
  steps := [
    .lem 22 [(.var 0), (.var 1)] [],  -- 0
    .lem 27 [(.var 1), (.var 0)] [],  -- 1
    .lem 19 [(.imp (.imp (.var 0) (.neg (.var 1))) (.imp (.var 1) (.neg (.var 0)))), (.imp (.imp (.neg (.var 1)) (.var 0)) (.imp (.neg (.var 0)) (.var 1)))] [0, 1],  -- 2
    .lem 61 [(.imp (.var 0) (.neg (.var 1))), (.imp (.neg (.var 1)) (.var 0)), (.imp (.var 1) (.neg (.var 0))), (.imp (.neg (.var 0)) (.var 1))] [],  -- 3
    .mp 2 3,  -- 4
    .lem 22 [(.var 1), (.var 0)] [],  -- 5
    .lem 27 [(.var 0), (.var 1)] [],  -- 6
    .lem 19 [(.imp (.imp (.var 1) (.neg (.var 0))) (.imp (.var 0) (.neg (.var 1)))), (.imp (.imp (.neg (.var 0)) (.var 1)) (.imp (.neg (.var 1)) (.var 0)))] [5, 6],  -- 7
    .lem 61 [(.imp (.var 1) (.neg (.var 0))), (.imp (.neg (.var 0)) (.var 1)), (.imp (.var 0) (.neg (.var 1))), (.imp (.neg (.var 1)) (.var 0))] [],  -- 8
    .mp 7 8,  -- 9
    .lem 20 [(.iff (.var 0) (.neg (.var 1))), (.iff (.var 1) (.neg (.var 0)))] [4, 9]  -- 10
  ]

/-- 83: PM.t2_2 (schema, 2 letters, 0 premises, 13 lines) -/
def e_PM_t2_2 : Entry where
  name := "PM.t2_2"
  hyps := []
  goal := (.imp (.var 0) (.or (.var 0) (.var 1)))
  steps := [
    .perm (.var 1) (.var 0),  -- 0
    .add (.var 1) (.var 0),  -- 1
    .perm (.neg (.var 0)) (.or (.var 1) (.var 0)),  -- 2
    .mp 1 2,  -- 3
    .perm (.or (.var 1) (.var 0)) (.neg (.var 0)),  -- 4
    .mp 3 4,  -- 5
    .lem 7 [(.var 0), (.or (.var 1) (.var 0)), (.or (.var 0) (.var 1))] [],  -- 6
    .mp 5 6,  -- 7
    .mp 0 7,  -- 8
    .perm (.neg (.var 0)) (.or (.var 0) (.var 1)),  -- 9
    .mp 8 9,  -- 10
    .perm (.or (.var 0) (.var 1)) (.neg (.var 0)),  -- 11
    .mp 10 11  -- 12
  ]

/-- 84: PM.t2_21 (schema, 2 letters, 0 premises, 1 line) -/
def e_PM_t2_21 : Entry where
  name := "PM.t2_21"
  hyps := []
  goal := (.imp (.neg (.var 0)) (.imp (.var 0) (.var 1)))
  steps := [
    .lem 83 [(.neg (.var 0)), (.var 1)] []  -- 0
  ]

/-- 85: PM.t4_2 (schema, 1 letter, 0 premises, 4 lines) -/
def e_PM_t4_2 : Entry where
  name := "PM.t4_2"
  hyps := []
  goal := (.iff (.var 0) (.var 0))
  steps := [
    .lem 1 [(.var 0)] [],  -- 0
    .lem 9 [(.or (.neg (.var 0)) (.var 0)), (.or (.neg (.var 0)) (.var 0))] [],  -- 1
    .mp 0 1,  -- 2
    .mp 0 2  -- 3
  ]

/-- 86: PM.t4_21 (schema, 2 letters, 0 premises, 9 lines) -/
def e_PM_t4_21 : Entry where
  name := "PM.t4_21"
  hyps := []
  goal := (.iff (.iff (.var 0) (.var 1)) (.iff (.var 1) (.var 0)))
  steps := [
    .lem 32 [(.or (.neg (.var 1)) (.var 0)), (.or (.neg (.var 0)) (.var 1))] [],  -- 0
    .lem 32 [(.or (.neg (.var 0)) (.var 1)), (.or (.neg (.var 1)) (.var 0))] [],  -- 1
    .lem 9 [(.or (.neg (.neg (.or (.neg (.or (.neg (.var 0)) (.var 1))) (.neg (.or (.neg (.var 1)) (.var 0)))))) (.neg (.or (.neg (.or (.neg (.var 1)) (.var 0))) (.neg (.or (.neg (.var 0)) (.var 1)))))), (.or (.neg (.neg (.or (.neg (.or (.neg (.var 1)) (.var 0))) (.neg (.or (.neg (.var 0)) (.var 1)))))) (.neg (.or (.neg (.or (.neg (.var 0)) (.var 1))) (.neg (.or (.neg (.var 1)) (.var 0))))))] [],  -- 2
    .mp 1 2,  -- 3
    .mp 0 3,  -- 4
    .add (.neg (.or (.neg (.or (.neg (.neg (.or (.neg (.or (.neg (.var 0)) (.var 1))) (.neg (.or (.neg (.var 1)) (.var 0)))))) (.neg (.or (.neg (.or (.neg (.var 1)) (.var 0))) (.neg (.or (.neg (.var 0)) (.var 1))))))) (.neg (.or (.neg (.neg (.or (.neg (.or (.neg (.var 1)) (.var 0))) (.neg (.or (.neg (.var 0)) (.var 1)))))) (.neg (.or (.neg (.or (.neg (.var 0)) (.var 1))) (.neg (.or (.neg (.var 1)) (.var 0))))))))) (.neg (.or (.neg (.or (.neg (.neg (.or (.neg (.or (.neg (.var 0)) (.var 1))) (.neg (.or (.neg (.var 1)) (.var 0)))))) (.neg (.or (.neg (.or (.neg (.var 1)) (.var 0))) (.neg (.or (.neg (.var 0)) (.var 1))))))) (.neg (.or (.neg (.neg (.or (.neg (.or (.neg (.var 1)) (.var 0))) (.neg (.or (.neg (.var 0)) (.var 1)))))) (.neg (.or (.neg (.or (.neg (.var 0)) (.var 1))) (.neg (.or (.neg (.var 1)) (.var 0))))))))),  -- 5
    .mp 4 5,  -- 6
    .taut (.neg (.or (.neg (.or (.neg (.neg (.or (.neg (.or (.neg (.var 0)) (.var 1))) (.neg (.or (.neg (.var 1)) (.var 0)))))) (.neg (.or (.neg (.or (.neg (.var 1)) (.var 0))) (.neg (.or (.neg (.var 0)) (.var 1))))))) (.neg (.or (.neg (.neg (.or (.neg (.or (.neg (.var 1)) (.var 0))) (.neg (.or (.neg (.var 0)) (.var 1)))))) (.neg (.or (.neg (.or (.neg (.var 0)) (.var 1))) (.neg (.or (.neg (.var 1)) (.var 0))))))))),  -- 7
    .mp 6 7  -- 8
  ]

/-- 87: PM.t4_86 (schema, 3 letters, 0 premises, 12 lines) -/
def e_PM_t4_86 : Entry where
  name := "PM.t4_86"
  hyps := []
  goal := (.imp (.iff (.var 0) (.var 1)) (.iff (.iff (.var 0) (.var 2)) (.iff (.var 1) (.var 2))))
  steps := [
    .lem 86 [(.var 0), (.var 1)] [],  -- 0
    .lem 18 [(.iff (.var 0) (.var 1)), (.iff (.var 1) (.var 0))] [0],  -- 1
    .lem 76 [(.var 1), (.var 0), (.var 2)] [],  -- 2
    .lem 39 [(.iff (.var 1) (.var 0)), (.iff (.var 0) (.var 2)), (.iff (.var 1) (.var 2))] [],  -- 3
    .mp 2 3,  -- 4
    .lem 38 [(.iff (.var 0) (.var 1)), (.iff (.var 1) (.var 0)), (.imp (.iff (.var 0) (.var 2)) (.iff (.var 1) (.var 2)))] [1, 4],  -- 5
    .lem 76 [(.var 0), (.var 1), (.var 2)] [],  -- 6
    .lem 39 [(.iff (.var 0) (.var 1)), (.iff (.var 1) (.var 2)), (.iff (.var 0) (.var 2))] [],  -- 7
    .mp 6 7,  -- 8
    .lem 19 [(.imp (.iff (.var 0) (.var 1)) (.imp (.iff (.var 0) (.var 2)) (.iff (.var 1) (.var 2)))), (.imp (.iff (.var 0) (.var 1)) (.imp (.iff (.var 1) (.var 2)) (.iff (.var 0) (.var 2))))] [5, 8],  -- 9
    .lem 69 [(.iff (.var 0) (.var 1)), (.imp (.iff (.var 0) (.var 2)) (.iff (.var 1) (.var 2))), (.imp (.iff (.var 1) (.var 2)) (.iff (.var 0) (.var 2)))] [],  -- 10
    .mp 9 10  -- 11
  ]

/-- 88: PM.t4_36 (schema, 3 letters, 0 premises, 5 lines) -/
def e_PM_t4_36 : Entry where
  name := "PM.t4_36"
  hyps := []
  goal := (.imp (.iff (.var 0) (.var 1)) (.iff (.and (.var 0) (.var 2)) (.and (.var 1) (.var 2))))
  steps := [
    .lem 49 [(.var 0), (.var 1), (.var 2)] [],  -- 0
    .lem 49 [(.var 1), (.var 0), (.var 2)] [],  -- 1
    .lem 19 [(.imp (.imp (.var 0) (.var 1)) (.imp (.and (.var 0) (.var 2)) (.and (.var 1) (.var 2)))), (.imp (.imp (.var 1) (.var 0)) (.imp (.and (.var 1) (.var 2)) (.and (.var 0) (.var 2))))] [0, 1],  -- 2
    .lem 61 [(.imp (.var 0) (.var 1)), (.imp (.var 1) (.var 0)), (.imp (.and (.var 0) (.var 2)) (.and (.var 1) (.var 2))), (.imp (.and (.var 1) (.var 2)) (.and (.var 0) (.var 2)))] [],  -- 3
    .mp 2 3  -- 4
  ]

/-- 89: PM.ofPf (rule, 1 letter, 1 premise, 1 line) -/
def e_PM_ofPf : Entry where
  name := "PM.ofPf"
  hyps := [(.var 0)]
  goal := (.var 0)
  steps := [
    .hyp 0  -- 0
  ]

/-- 90: PM.comm (rule, 3 letters, 1 premise, 3 lines) -/
def e_PM_comm : Entry where
  name := "PM.comm"
  hyps := [(.imp (.var 0) (.imp (.var 1) (.var 2)))]
  goal := (.imp (.var 1) (.imp (.var 0) (.var 2)))
  steps := [
    .hyp 0,  -- 0
    .lem 6 [(.var 0), (.var 1), (.var 2)] [],  -- 1
    .mp 0 1  -- 2
  ]

/-- 91: PM.pm2_73 (schema, 3 letters, 0 premises, 3 lines) -/
def e_PM_pm2_73 : Entry where
  name := "PM.pm2_73"
  hyps := []
  goal := (.imp (.imp (.var 0) (.var 1)) (.imp (.or (.or (.var 0) (.var 1)) (.var 2)) (.or (.var 1) (.var 2))))
  steps := [
    .lem 53 [(.var 0), (.var 1)] [],  -- 0
    .lem 14 [(.var 2), (.or (.var 0) (.var 1)), (.var 1)] [],  -- 1
    .lem 38 [(.imp (.var 0) (.var 1)), (.imp (.or (.var 0) (.var 1)) (.var 1)), (.imp (.or (.or (.var 0) (.var 1)) (.var 2)) (.or (.var 1) (.var 2)))] [0, 1]  -- 2
  ]

/-- 92: PM.pm2_74 (schema, 3 letters, 0 premises, 5 lines) -/
def e_PM_pm2_74 : Entry where
  name := "PM.pm2_74"
  hyps := []
  goal := (.imp (.imp (.var 1) (.var 0)) (.imp (.or (.or (.var 0) (.var 1)) (.var 2)) (.or (.var 0) (.var 2))))
  steps := [
    .lem 91 [(.var 1), (.var 0), (.var 2)] [],  -- 0
    .perm (.var 0) (.var 1),  -- 1
    .lem 14 [(.var 2), (.or (.var 0) (.var 1)), (.or (.var 1) (.var 0))] [],  -- 2
    .mp 1 2,  -- 3
    .lem 45 [(.imp (.var 1) (.var 0)), (.or (.or (.var 1) (.var 0)) (.var 2)), (.or (.var 0) (.var 2)), (.or (.or (.var 0) (.var 1)) (.var 2))] [0, 3]  -- 4
  ]

/-- 93: PM.pm2_75 (schema, 3 letters, 0 premises, 7 lines) -/
def e_PM_pm2_75 : Entry where
  name := "PM.pm2_75"
  hyps := []
  goal := (.imp (.or (.var 0) (.var 1)) (.imp (.or (.var 0) (.imp (.var 1) (.var 2))) (.or (.var 0) (.var 2))))
  steps := [
    .perm (.var 0) (.var 1),  -- 0
    .lem 15 [(.var 1), (.var 0)] [],  -- 1
    .lem 38 [(.or (.var 0) (.var 1)), (.or (.var 1) (.var 0)), (.imp (.neg (.var 1)) (.var 0))] [0, 1],  -- 2
    .lem 92 [(.var 0), (.neg (.var 1)), (.var 2)] [],  -- 3
    .lem 38 [(.or (.var 0) (.var 1)), (.imp (.neg (.var 1)) (.var 0)), (.imp (.or (.or (.var 0) (.neg (.var 1))) (.var 2)) (.or (.var 0) (.var 2)))] [2, 3],  -- 4
    .lem 11 [(.var 0), (.neg (.var 1)), (.var 2)] [],  -- 5
    .lem 45 [(.or (.var 0) (.var 1)), (.or (.or (.var 0) (.neg (.var 1))) (.var 2)), (.or (.var 0) (.var 2)), (.or (.var 0) (.imp (.var 1) (.var 2)))] [4, 5]  -- 6
  ]

/-- 94: PM.pm2_76 (schema, 3 letters, 0 premises, 2 lines) -/
def e_PM_pm2_76 : Entry where
  name := "PM.pm2_76"
  hyps := []
  goal := (.imp (.or (.var 0) (.imp (.var 1) (.var 2))) (.imp (.or (.var 0) (.var 1)) (.or (.var 0) (.var 2))))
  steps := [
    .lem 93 [(.var 0), (.var 1), (.var 2)] [],  -- 0
    .lem 90 [(.or (.var 0) (.var 1)), (.or (.var 0) (.imp (.var 1) (.var 2))), (.or (.var 0) (.var 2))] [0]  -- 1
  ]

/-- 95: PM.pm2_77 (schema, 3 letters, 0 premises, 1 line) -/
def e_PM_pm2_77 : Entry where
  name := "PM.pm2_77"
  hyps := []
  goal := (.imp (.imp (.var 0) (.imp (.var 1) (.var 2))) (.imp (.imp (.var 0) (.var 1)) (.imp (.var 0) (.var 2))))
  steps := [
    .lem 94 [(.neg (.var 0)), (.var 1), (.var 2)] []  -- 0
  ]

/-- 96: PM.kI (rule, 2 letters, 1 premise, 3 lines) -/
def e_PM_kI : Entry where
  name := "PM.kI"
  hyps := [(.var 1)]
  goal := (.imp (.var 0) (.var 1))
  steps := [
    .hyp 0,  -- 0
    .lem 10 [(.var 0), (.var 1)] [],  -- 1
    .mp 0 1  -- 2
  ]

/-- 97: PM.t4_84 (schema, 3 letters, 0 premises, 7 lines) -/
def e_PM_t4_84 : Entry where
  name := "PM.t4_84"
  hyps := []
  goal := (.imp (.iff (.var 0) (.var 1)) (.iff (.imp (.var 0) (.var 2)) (.imp (.var 1) (.var 2))))
  steps := [
    .lem 7 [(.var 0), (.var 1), (.var 2)] [],  -- 0
    .lem 7 [(.var 1), (.var 0), (.var 2)] [],  -- 1
    .lem 19 [(.imp (.imp (.var 0) (.var 1)) (.imp (.imp (.var 1) (.var 2)) (.imp (.var 0) (.var 2)))), (.imp (.imp (.var 1) (.var 0)) (.imp (.imp (.var 0) (.var 2)) (.imp (.var 1) (.var 2))))] [0, 1],  -- 2
    .lem 61 [(.imp (.var 0) (.var 1)), (.imp (.var 1) (.var 0)), (.imp (.imp (.var 1) (.var 2)) (.imp (.var 0) (.var 2))), (.imp (.imp (.var 0) (.var 2)) (.imp (.var 1) (.var 2)))] [],  -- 3
    .mp 2 3,  -- 4
    .lem 32 [(.imp (.imp (.var 1) (.var 2)) (.imp (.var 0) (.var 2))), (.imp (.imp (.var 0) (.var 2)) (.imp (.var 1) (.var 2)))] [],  -- 5
    .lem 38 [(.iff (.var 0) (.var 1)), (.and (.imp (.imp (.var 1) (.var 2)) (.imp (.var 0) (.var 2))) (.imp (.imp (.var 0) (.var 2)) (.imp (.var 1) (.var 2)))), (.iff (.imp (.var 0) (.var 2)) (.imp (.var 1) (.var 2)))] [4, 5]  -- 6
  ]

/-- 98: PM.t4_85 (schema, 3 letters, 0 premises, 5 lines) -/
def e_PM_t4_85 : Entry where
  name := "PM.t4_85"
  hyps := []
  goal := (.imp (.iff (.var 0) (.var 1)) (.iff (.imp (.var 2) (.var 0)) (.imp (.var 2) (.var 1))))
  steps := [
    .lem 0 [(.var 2), (.var 0), (.var 1)] [],  -- 0
    .lem 0 [(.var 2), (.var 1), (.var 0)] [],  -- 1
    .lem 19 [(.imp (.imp (.var 0) (.var 1)) (.imp (.imp (.var 2) (.var 0)) (.imp (.var 2) (.var 1)))), (.imp (.imp (.var 1) (.var 0)) (.imp (.imp (.var 2) (.var 1)) (.imp (.var 2) (.var 0))))] [0, 1],  -- 2
    .lem 61 [(.imp (.var 0) (.var 1)), (.imp (.var 1) (.var 0)), (.imp (.imp (.var 2) (.var 0)) (.imp (.var 2) (.var 1))), (.imp (.imp (.var 2) (.var 1)) (.imp (.var 2) (.var 0)))] [],  -- 3
    .mp 2 3  -- 4
  ]

/-- 99: PM.t3_33 (schema, 3 letters, 0 premises, 3 lines) -/
def e_PM_t3_33 : Entry where
  name := "PM.t3_33"
  hyps := []
  goal := (.imp (.and (.imp (.var 0) (.var 1)) (.imp (.var 1) (.var 2))) (.imp (.var 0) (.var 2)))
  steps := [
    .lem 7 [(.var 0), (.var 1), (.var 2)] [],  -- 0
    .lem 40 [(.or (.neg (.var 0)) (.var 1)), (.or (.neg (.var 1)) (.var 2)), (.or (.neg (.var 0)) (.var 2))] [],  -- 1
    .mp 0 1  -- 2
  ]

/-- 100: PM.t3_44 (schema, 3 letters, 0 premises, 13 lines) -/
def e_PM_t3_44 : Entry where
  name := "PM.t3_44"
  hyps := []
  goal := (.imp (.and (.imp (.var 1) (.var 0)) (.imp (.var 2) (.var 0))) (.imp (.or (.var 1) (.var 2)) (.var 0)))
  steps := [
    .lem 99 [(.neg (.var 1)), (.var 2), (.var 0)] [],  -- 0
    .lem 51 [(.var 1), (.var 0)] [],  -- 1
    .lem 38 [(.and (.imp (.neg (.var 1)) (.var 2)) (.imp (.var 2) (.var 0))), (.imp (.neg (.var 1)) (.var 0)), (.imp (.imp (.var 1) (.var 0)) (.var 0))] [0, 1],  -- 2
    .lem 39 [(.imp (.neg (.var 1)) (.var 2)), (.imp (.var 2) (.var 0)), (.imp (.imp (.var 1) (.var 0)) (.var 0))] [],  -- 3
    .mp 2 3,  -- 4
    .lem 6 [(.imp (.var 2) (.var 0)), (.imp (.var 1) (.var 0)), (.var 0)] [],  -- 5
    .lem 38 [(.imp (.neg (.var 1)) (.var 2)), (.imp (.imp (.var 2) (.var 0)) (.imp (.imp (.var 1) (.var 0)) (.var 0))), (.imp (.imp (.var 1) (.var 0)) (.imp (.imp (.var 2) (.var 0)) (.var 0)))] [4, 5],  -- 6
    .lem 40 [(.imp (.var 1) (.var 0)), (.imp (.var 2) (.var 0)), (.var 0)] [],  -- 7
    .lem 38 [(.imp (.neg (.var 1)) (.var 2)), (.imp (.imp (.var 1) (.var 0)) (.imp (.imp (.var 2) (.var 0)) (.var 0))), (.imp (.and (.imp (.var 1) (.var 0)) (.imp (.var 2) (.var 0))) (.var 0))] [6, 7],  -- 8
    .lem 6 [(.imp (.neg (.var 1)) (.var 2)), (.and (.imp (.var 1) (.var 0)) (.imp (.var 2) (.var 0))), (.var 0)] [],  -- 9
    .mp 8 9,  -- 10
    .lem 15 [(.var 1), (.var 2)] [],  -- 11
    .lem 45 [(.and (.imp (.var 1) (.var 0)) (.imp (.var 2) (.var 0))), (.imp (.neg (.var 1)) (.var 2)), (.var 0), (.or (.var 1) (.var 2))] [10, 11]  -- 12
  ]

/-- 101: PM.t4_77 (schema, 3 letters, 0 premises, 9 lines) -/
def e_PM_t4_77 : Entry where
  name := "PM.t4_77"
  hyps := []
  goal := (.iff (.and (.imp (.var 1) (.var 0)) (.imp (.var 2) (.var 0))) (.imp (.or (.var 1) (.var 2)) (.var 0)))
  steps := [
    .lem 100 [(.var 0), (.var 1), (.var 2)] [],  -- 0
    .lem 83 [(.var 1), (.var 2)] [],  -- 1
    .lem 21 [(.var 1), (.or (.var 1) (.var 2)), (.var 0)] [1],  -- 2
    .add (.var 1) (.var 2),  -- 3
    .lem 21 [(.var 2), (.or (.var 1) (.var 2)), (.var 0)] [3],  -- 4
    .lem 19 [(.imp (.imp (.or (.var 1) (.var 2)) (.var 0)) (.imp (.var 1) (.var 0))), (.imp (.imp (.or (.var 1) (.var 2)) (.var 0)) (.imp (.var 2) (.var 0)))] [2, 4],  -- 5
    .lem 69 [(.imp (.or (.var 1) (.var 2)) (.var 0)), (.imp (.var 1) (.var 0)), (.imp (.var 2) (.var 0))] [],  -- 6
    .mp 5 6,  -- 7
    .lem 20 [(.and (.imp (.var 1) (.var 0)) (.imp (.var 2) (.var 0))), (.imp (.or (.var 1) (.var 2)) (.var 0))] [0, 7]  -- 8
  ]

/-- 102: PM.t4_31 (schema, 2 letters, 0 premises, 9 lines) -/
def e_PM_t4_31 : Entry where
  name := "PM.t4_31"
  hyps := []
  goal := (.iff (.or (.var 0) (.var 1)) (.or (.var 1) (.var 0)))
  steps := [
    .perm (.var 1) (.var 0),  -- 0
    .perm (.var 0) (.var 1),  -- 1
    .lem 9 [(.or (.neg (.or (.var 0) (.var 1))) (.or (.var 1) (.var 0))), (.or (.neg (.or (.var 1) (.var 0))) (.or (.var 0) (.var 1)))] [],  -- 2
    .mp 1 2,  -- 3
    .mp 0 3,  -- 4
    .add (.neg (.or (.neg (.or (.neg (.or (.var 0) (.var 1))) (.or (.var 1) (.var 0)))) (.neg (.or (.neg (.or (.var 1) (.var 0))) (.or (.var 0) (.var 1)))))) (.neg (.or (.neg (.or (.neg (.or (.var 0) (.var 1))) (.or (.var 1) (.var 0)))) (.neg (.or (.neg (.or (.var 1) (.var 0))) (.or (.var 0) (.var 1)))))),  -- 5
    .mp 4 5,  -- 6
    .taut (.neg (.or (.neg (.or (.neg (.or (.var 0) (.var 1))) (.or (.var 1) (.var 0)))) (.neg (.or (.neg (.or (.var 1) (.var 0))) (.or (.var 0) (.var 1)))))),  -- 7
    .mp 6 7  -- 8
  ]

/-- 103: PM.t4_6 (schema, 2 letters, 0 premises, 1 line) -/
def e_PM_t4_6 : Entry where
  name := "PM.t4_6"
  hyps := []
  goal := (.iff (.imp (.var 0) (.var 1)) (.or (.neg (.var 0)) (.var 1)))
  steps := [
    .lem 85 [(.or (.neg (.var 0)) (.var 1))] []  -- 0
  ]

/-- 104: PM.t4_62 (schema, 2 letters, 0 premises, 1 line) -/
def e_PM_t4_62 : Entry where
  name := "PM.t4_62"
  hyps := []
  goal := (.iff (.imp (.var 0) (.neg (.var 1))) (.or (.neg (.var 0)) (.neg (.var 1))))
  steps := [
    .lem 103 [(.var 0), (.neg (.var 1))] []  -- 0
  ]

/-- 105: PM.t4_51 (schema, 2 letters, 0 premises, 9 lines) -/
def e_PM_t4_51 : Entry where
  name := "PM.t4_51"
  hyps := []
  goal := (.iff (.neg (.and (.var 0) (.var 1))) (.or (.neg (.var 0)) (.neg (.var 1))))
  steps := [
    .lem 3 [(.neg (.or (.neg (.var 0)) (.neg (.var 1))))] [],  -- 0
    .lem 26 [(.or (.neg (.var 0)) (.neg (.var 1)))] [],  -- 1
    .lem 9 [(.or (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))) (.or (.neg (.var 0)) (.neg (.var 1)))), (.or (.neg (.or (.neg (.var 0)) (.neg (.var 1)))) (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))] [],  -- 2
    .mp 1 2,  -- 3
    .mp 0 3,  -- 4
    .add (.neg (.or (.neg (.or (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))) (.or (.neg (.var 0)) (.neg (.var 1))))) (.neg (.or (.neg (.or (.neg (.var 0)) (.neg (.var 1)))) (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))))) (.neg (.or (.neg (.or (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))) (.or (.neg (.var 0)) (.neg (.var 1))))) (.neg (.or (.neg (.or (.neg (.var 0)) (.neg (.var 1)))) (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))))),  -- 5
    .mp 4 5,  -- 6
    .taut (.neg (.or (.neg (.or (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))) (.or (.neg (.var 0)) (.neg (.var 1))))) (.neg (.or (.neg (.or (.neg (.var 0)) (.neg (.var 1)))) (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))))),  -- 7
    .mp 6 7  -- 8
  ]

/-- 106: PM.t2_46 (schema, 2 letters, 0 premises, 23 lines) -/
def e_PM_t2_46 : Entry where
  name := "PM.t2_46"
  hyps := []
  goal := (.imp (.neg (.or (.var 0) (.var 1))) (.neg (.var 1)))
  steps := [
    .add (.var 0) (.var 1),  -- 0
    .lem 23 [(.var 1), (.or (.var 0) (.var 1))] [],  -- 1
    .mp 0 1,  -- 2
    .lem 23 [(.neg (.or (.var 0) (.var 1))), (.neg (.var 1))] [],  -- 3
    .lem 23 [(.or (.neg (.neg (.or (.var 0) (.var 1)))) (.neg (.var 1))), (.or (.neg (.neg (.neg (.var 1)))) (.neg (.neg (.or (.var 0) (.var 1)))))] [],  -- 4
    .mp 3 4,  -- 5
    .lem 28 [(.or (.neg (.neg (.or (.var 0) (.var 1)))) (.neg (.var 1))), (.or (.neg (.neg (.neg (.var 1)))) (.neg (.neg (.or (.var 0) (.var 1)))))] [],  -- 6
    .mp 5 6,  -- 7
    .mp 2 7,  -- 8
    .lem 27 [(.neg (.var 1)), (.neg (.neg (.or (.var 0) (.var 1))))] [],  -- 9
    .lem 23 [(.or (.neg (.neg (.neg (.var 1)))) (.neg (.neg (.or (.var 0) (.var 1))))), (.or (.neg (.neg (.neg (.neg (.or (.var 0) (.var 1)))))) (.neg (.var 1)))] [],  -- 10
    .lem 23 [(.or (.neg (.or (.neg (.neg (.neg (.var 1)))) (.neg (.neg (.or (.var 0) (.var 1)))))) (.or (.neg (.neg (.neg (.neg (.or (.var 0) (.var 1)))))) (.neg (.var 1)))), (.or (.neg (.neg (.or (.neg (.neg (.neg (.neg (.or (.var 0) (.var 1)))))) (.neg (.var 1))))) (.neg (.or (.neg (.neg (.neg (.var 1)))) (.neg (.neg (.or (.var 0) (.var 1)))))))] [],  -- 11
    .mp 10 11,  -- 12
    .lem 28 [(.or (.neg (.or (.neg (.neg (.neg (.var 1)))) (.neg (.neg (.or (.var 0) (.var 1)))))) (.or (.neg (.neg (.neg (.neg (.or (.var 0) (.var 1)))))) (.neg (.var 1)))), (.or (.neg (.neg (.or (.neg (.neg (.neg (.neg (.or (.var 0) (.var 1)))))) (.neg (.var 1))))) (.neg (.or (.neg (.neg (.neg (.var 1)))) (.neg (.neg (.or (.var 0) (.var 1)))))))] [],  -- 13
    .mp 12 13,  -- 14
    .mp 9 14,  -- 15
    .lem 28 [(.or (.neg (.neg (.neg (.var 1)))) (.neg (.neg (.or (.var 0) (.var 1))))), (.or (.neg (.neg (.neg (.neg (.or (.var 0) (.var 1)))))) (.neg (.var 1)))] [],  -- 16
    .mp 15 16,  -- 17
    .mp 8 17,  -- 18
    .lem 27 [(.neg (.neg (.or (.var 0) (.var 1)))), (.neg (.var 1))] [],  -- 19
    .mp 18 19,  -- 20
    .lem 28 [(.neg (.or (.var 0) (.var 1))), (.neg (.var 1))] [],  -- 21
    .mp 20 21  -- 22
  ]

/-- 107: PM.t2_48 (schema, 2 letters, 0 premises, 5 lines) -/
def e_PM_t2_48 : Entry where
  name := "PM.t2_48"
  hyps := []
  goal := (.imp (.neg (.or (.var 0) (.var 1))) (.or (.var 0) (.neg (.var 1))))
  steps := [
    .add (.var 0) (.neg (.var 1)),  -- 0
    .lem 106 [(.var 0), (.var 1)] [],  -- 1
    .lem 7 [(.neg (.or (.var 0) (.var 1))), (.neg (.var 1)), (.or (.var 0) (.neg (.var 1)))] [],  -- 2
    .mp 1 2,  -- 3
    .mp 0 3  -- 4
  ]

/-- 108: PM.t2_51 (schema, 2 letters, 0 premises, 1 line) -/
def e_PM_t2_51 : Entry where
  name := "PM.t2_51"
  hyps := []
  goal := (.imp (.neg (.imp (.var 0) (.var 1))) (.imp (.var 0) (.neg (.var 1))))
  steps := [
    .lem 107 [(.neg (.var 0)), (.var 1)] []  -- 0
  ]

/-- 109: PM.t3_4 (schema, 2 letters, 0 premises, 23 lines) -/
def e_PM_t3_4 : Entry where
  name := "PM.t3_4"
  hyps := []
  goal := (.imp (.and (.var 0) (.var 1)) (.imp (.var 0) (.var 1)))
  steps := [
    .lem 108 [(.var 0), (.var 1)] [],  -- 0
    .lem 23 [(.neg (.or (.neg (.var 0)) (.var 1))), (.or (.neg (.var 0)) (.neg (.var 1)))] [],  -- 1
    .mp 0 1,  -- 2
    .lem 23 [(.neg (.or (.neg (.var 0)) (.neg (.var 1)))), (.neg (.neg (.or (.neg (.var 0)) (.var 1))))] [],  -- 3
    .lem 23 [(.or (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))) (.neg (.neg (.or (.neg (.var 0)) (.var 1))))), (.or (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.var 1)))))) (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))] [],  -- 4
    .mp 3 4,  -- 5
    .lem 28 [(.or (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))) (.neg (.neg (.or (.neg (.var 0)) (.var 1))))), (.or (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.var 1)))))) (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))] [],  -- 6
    .mp 5 6,  -- 7
    .mp 2 7,  -- 8
    .lem 27 [(.neg (.neg (.or (.neg (.var 0)) (.var 1)))), (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))] [],  -- 9
    .lem 23 [(.or (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.var 1)))))) (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))), (.or (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))) (.neg (.neg (.or (.neg (.var 0)) (.var 1)))))] [],  -- 10
    .lem 23 [(.or (.neg (.or (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.var 1)))))) (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))) (.or (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))) (.neg (.neg (.or (.neg (.var 0)) (.var 1)))))), (.or (.neg (.neg (.or (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))) (.neg (.neg (.or (.neg (.var 0)) (.var 1))))))) (.neg (.or (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.var 1)))))) (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))))] [],  -- 11
    .mp 10 11,  -- 12
    .lem 28 [(.or (.neg (.or (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.var 1)))))) (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))) (.or (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))) (.neg (.neg (.or (.neg (.var 0)) (.var 1)))))), (.or (.neg (.neg (.or (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))) (.neg (.neg (.or (.neg (.var 0)) (.var 1))))))) (.neg (.or (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.var 1)))))) (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))))] [],  -- 13
    .mp 12 13,  -- 14
    .mp 9 14,  -- 15
    .lem 28 [(.or (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.var 1)))))) (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))), (.or (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1))))))) (.neg (.neg (.or (.neg (.var 0)) (.var 1)))))] [],  -- 16
    .mp 15 16,  -- 17
    .mp 8 17,  -- 18
    .lem 28 [(.neg (.or (.neg (.var 0)) (.var 1))), (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))] [],  -- 19
    .mp 18 19,  -- 20
    .lem 28 [(.neg (.or (.neg (.var 0)) (.neg (.var 1)))), (.or (.neg (.var 0)) (.var 1))] [],  -- 21
    .mp 20 21  -- 22
  ]

/-- 110: PM.t5_1 (schema, 2 letters, 0 premises, 7 lines) -/
def e_PM_t5_1 : Entry where
  name := "PM.t5_1"
  hyps := []
  goal := (.imp (.and (.var 0) (.var 1)) (.iff (.var 0) (.var 1)))
  steps := [
    .lem 109 [(.var 0), (.var 1)] [],  -- 0
    .lem 32 [(.var 0), (.var 1)] [],  -- 1
    .lem 109 [(.var 1), (.var 0)] [],  -- 2
    .lem 38 [(.and (.var 0) (.var 1)), (.and (.var 1) (.var 0)), (.imp (.var 1) (.var 0))] [1, 2],  -- 3
    .lem 19 [(.imp (.and (.var 0) (.var 1)) (.imp (.var 0) (.var 1))), (.imp (.and (.var 0) (.var 1)) (.imp (.var 1) (.var 0)))] [0, 3],  -- 4
    .lem 69 [(.and (.var 0) (.var 1)), (.imp (.var 0) (.var 1)), (.imp (.var 1) (.var 0))] [],  -- 5
    .mp 4 5  -- 6
  ]

/-- 111: PM.t5_501 (schema, 2 letters, 0 premises, 11 lines) -/
def e_PM_t5_501 : Entry where
  name := "PM.t5_501"
  hyps := []
  goal := (.imp (.var 0) (.iff (.var 1) (.iff (.var 0) (.var 1))))
  steps := [
    .lem 110 [(.var 0), (.var 1)] [],  -- 0
    .lem 39 [(.var 0), (.var 1), (.iff (.var 0) (.var 1))] [],  -- 1
    .mp 0 1,  -- 2
    .lem 80 [(.var 0), (.var 1)] [],  -- 3
    .lem 39 [(.var 0), (.imp (.var 0) (.var 1)), (.var 1)] [],  -- 4
    .mp 3 4,  -- 5
    .lem 16 [(.imp (.var 0) (.var 1)), (.imp (.var 1) (.var 0))] [],  -- 6
    .lem 45 [(.var 0), (.imp (.var 0) (.var 1)), (.var 1), (.iff (.var 0) (.var 1))] [5, 6],  -- 7
    .lem 19 [(.imp (.var 0) (.imp (.var 1) (.iff (.var 0) (.var 1)))), (.imp (.var 0) (.imp (.iff (.var 0) (.var 1)) (.var 1)))] [2, 7],  -- 8
    .lem 69 [(.var 0), (.imp (.var 1) (.iff (.var 0) (.var 1))), (.imp (.iff (.var 0) (.var 1)) (.var 1))] [],  -- 9
    .mp 8 9  -- 10
  ]

/-- 112: PM.t4_4 (schema, 3 letters, 0 premises, 23 lines) -/
def e_PM_t4_4 : Entry where
  name := "PM.t4_4"
  hyps := []
  goal := (.iff (.and (.var 0) (.or (.var 1) (.var 2))) (.or (.and (.var 0) (.var 1)) (.and (.var 0) (.var 2))))
  steps := [
    .lem 9 [(.var 0), (.var 1)] [],  -- 0
    .lem 9 [(.var 0), (.var 2)] [],  -- 1
    .lem 19 [(.imp (.var 0) (.imp (.var 1) (.and (.var 0) (.var 1)))), (.imp (.var 0) (.imp (.var 2) (.and (.var 0) (.var 2))))] [0, 1],  -- 2
    .lem 69 [(.var 0), (.imp (.var 1) (.and (.var 0) (.var 1))), (.imp (.var 2) (.and (.var 0) (.var 2)))] [],  -- 3
    .mp 2 3,  -- 4
    .lem 66 [(.var 1), (.var 2), (.and (.var 0) (.var 1)), (.and (.var 0) (.var 2))] [],  -- 5
    .lem 38 [(.var 0), (.and (.imp (.var 1) (.and (.var 0) (.var 1))) (.imp (.var 2) (.and (.var 0) (.var 2)))), (.imp (.or (.var 1) (.var 2)) (.or (.and (.var 0) (.var 1)) (.and (.var 0) (.var 2))))] [4, 5],  -- 6
    .lem 40 [(.var 0), (.or (.var 1) (.var 2)), (.or (.and (.var 0) (.var 1)) (.and (.var 0) (.var 2)))] [],  -- 7
    .mp 6 7,  -- 8
    .lem 16 [(.var 0), (.var 1)] [],  -- 9
    .lem 16 [(.var 0), (.var 2)] [],  -- 10
    .lem 19 [(.imp (.and (.var 0) (.var 1)) (.var 0)), (.imp (.and (.var 0) (.var 2)) (.var 0))] [9, 10],  -- 11
    .lem 100 [(.var 0), (.and (.var 0) (.var 1)), (.and (.var 0) (.var 2))] [],  -- 12
    .mp 11 12,  -- 13
    .lem 34 [(.var 0), (.var 1)] [],  -- 14
    .lem 34 [(.var 0), (.var 2)] [],  -- 15
    .lem 19 [(.imp (.and (.var 0) (.var 1)) (.var 1)), (.imp (.and (.var 0) (.var 2)) (.var 2))] [14, 15],  -- 16
    .lem 66 [(.and (.var 0) (.var 1)), (.and (.var 0) (.var 2)), (.var 1), (.var 2)] [],  -- 17
    .mp 16 17,  -- 18
    .lem 19 [(.imp (.or (.and (.var 0) (.var 1)) (.and (.var 0) (.var 2))) (.var 0)), (.imp (.or (.and (.var 0) (.var 1)) (.and (.var 0) (.var 2))) (.or (.var 1) (.var 2)))] [13, 18],  -- 19
    .lem 69 [(.or (.and (.var 0) (.var 1)) (.and (.var 0) (.var 2))), (.var 0), (.or (.var 1) (.var 2))] [],  -- 20
    .mp 19 20,  -- 21
    .lem 20 [(.and (.var 0) (.or (.var 1) (.var 2))), (.or (.and (.var 0) (.var 1)) (.and (.var 0) (.var 2)))] [8, 21]  -- 22
  ]

/-- 113: PM.t4_5 (schema, 2 letters, 0 premises, 1 line) -/
def e_PM_t4_5 : Entry where
  name := "PM.t4_5"
  hyps := []
  goal := (.iff (.and (.var 0) (.var 1)) (.neg (.or (.neg (.var 0)) (.neg (.var 1)))))
  steps := [
    .lem 85 [(.neg (.or (.neg (.var 0)) (.neg (.var 1))))] []  -- 0
  ]

/-- 114: PM.t4_52 (schema, 2 letters, 0 premises, 8 lines) -/
def e_PM_t4_52 : Entry where
  name := "PM.t4_52"
  hyps := []
  goal := (.iff (.and (.var 0) (.neg (.var 1))) (.neg (.or (.neg (.var 0)) (.var 1))))
  steps := [
    .lem 113 [(.var 0), (.neg (.var 1))] [],  -- 0
    .lem 43 [(.var 1)] [],  -- 1
    .lem 48 [(.var 1), (.neg (.neg (.var 1)))] [1],  -- 2
    .lem 47 [(.neg (.neg (.var 1))), (.var 1), (.var 0)] [2],  -- 3
    .lem 62 [(.imp (.var 0) (.neg (.neg (.var 1)))), (.imp (.var 0) (.var 1))] [],  -- 4
    .lem 18 [(.iff (.imp (.var 0) (.neg (.neg (.var 1)))) (.imp (.var 0) (.var 1))), (.iff (.neg (.or (.neg (.var 0)) (.neg (.neg (.var 1))))) (.neg (.or (.neg (.var 0)) (.var 1))))] [4],  -- 5
    .mp 3 5,  -- 6
    .lem 63 [(.and (.var 0) (.neg (.var 1))), (.neg (.or (.neg (.var 0)) (.neg (.neg (.var 1))))), (.neg (.or (.neg (.var 0)) (.var 1)))] [0, 6]  -- 7
  ]

/-- 115: PM.t4_53 (schema, 2 letters, 0 premises, 5 lines) -/
def e_PM_t4_53 : Entry where
  name := "PM.t4_53"
  hyps := []
  goal := (.iff (.neg (.and (.var 0) (.neg (.var 1)))) (.or (.neg (.var 0)) (.var 1)))
  steps := [
    .lem 114 [(.var 0), (.var 1)] [],  -- 0
    .lem 82 [(.and (.var 0) (.neg (.var 1))), (.or (.neg (.var 0)) (.var 1))] [],  -- 1
    .lem 18 [(.iff (.and (.var 0) (.neg (.var 1))) (.neg (.or (.neg (.var 0)) (.var 1)))), (.iff (.or (.neg (.var 0)) (.var 1)) (.neg (.and (.var 0) (.neg (.var 1)))))] [1],  -- 2
    .mp 0 2,  -- 3
    .lem 48 [(.or (.neg (.var 0)) (.var 1)), (.neg (.and (.var 0) (.neg (.var 1))))] [3]  -- 4
  ]

/-- 116: PM.t4_37 (schema, 3 letters, 0 premises, 13 lines) -/
def e_PM_t4_37 : Entry where
  name := "PM.t4_37"
  hyps := []
  goal := (.imp (.iff (.var 0) (.var 1)) (.iff (.or (.var 0) (.var 2)) (.or (.var 1) (.var 2))))
  steps := [
    .sum (.var 2) (.var 0) (.var 1),  -- 0
    .perm (.var 0) (.var 2),  -- 1
    .lem 45 [(.imp (.var 0) (.var 1)), (.or (.var 2) (.var 0)), (.or (.var 2) (.var 1)), (.or (.var 0) (.var 2))] [0, 1],  -- 2
    .perm (.var 2) (.var 1),  -- 3
    .lem 42 [(.imp (.var 0) (.var 1)), (.or (.var 0) (.var 2)), (.or (.var 2) (.var 1)), (.or (.var 1) (.var 2))] [2, 3],  -- 4
    .sum (.var 2) (.var 1) (.var 0),  -- 5
    .perm (.var 1) (.var 2),  -- 6
    .lem 45 [(.imp (.var 1) (.var 0)), (.or (.var 2) (.var 1)), (.or (.var 2) (.var 0)), (.or (.var 1) (.var 2))] [5, 6],  -- 7
    .perm (.var 2) (.var 0),  -- 8
    .lem 42 [(.imp (.var 1) (.var 0)), (.or (.var 1) (.var 2)), (.or (.var 2) (.var 0)), (.or (.var 0) (.var 2))] [7, 8],  -- 9
    .lem 19 [(.imp (.imp (.var 0) (.var 1)) (.imp (.or (.var 0) (.var 2)) (.or (.var 1) (.var 2)))), (.imp (.imp (.var 1) (.var 0)) (.imp (.or (.var 1) (.var 2)) (.or (.var 0) (.var 2))))] [4, 9],  -- 10
    .lem 61 [(.imp (.var 0) (.var 1)), (.imp (.var 1) (.var 0)), (.imp (.or (.var 0) (.var 2)) (.or (.var 1) (.var 2))), (.imp (.or (.var 1) (.var 2)) (.or (.var 0) (.var 2)))] [],  -- 11
    .mp 10 11  -- 12
  ]

/-- 117: PM.t4_25 (schema, 1 letter, 0 premises, 9 lines) -/
def e_PM_t4_25 : Entry where
  name := "PM.t4_25"
  hyps := []
  goal := (.iff (.var 0) (.or (.var 0) (.var 0)))
  steps := [
    .taut (.var 0),  -- 0
    .add (.var 0) (.var 0),  -- 1
    .lem 9 [(.or (.neg (.var 0)) (.or (.var 0) (.var 0))), (.or (.neg (.or (.var 0) (.var 0))) (.var 0))] [],  -- 2
    .mp 1 2,  -- 3
    .mp 0 3,  -- 4
    .add (.neg (.or (.neg (.or (.neg (.var 0)) (.or (.var 0) (.var 0)))) (.neg (.or (.neg (.or (.var 0) (.var 0))) (.var 0))))) (.neg (.or (.neg (.or (.neg (.var 0)) (.or (.var 0) (.var 0)))) (.neg (.or (.neg (.or (.var 0) (.var 0))) (.var 0))))),  -- 5
    .mp 4 5,  -- 6
    .taut (.neg (.or (.neg (.or (.neg (.var 0)) (.or (.var 0) (.var 0)))) (.neg (.or (.neg (.or (.var 0) (.var 0))) (.var 0))))),  -- 7
    .mp 6 7  -- 8
  ]

/-- 118: PM.t2_4 (schema, 2 letters, 0 premises, 7 lines) -/
def e_PM_t2_4 : Entry where
  name := "PM.t2_4"
  hyps := []
  goal := (.imp (.or (.var 0) (.or (.var 0) (.var 1))) (.or (.var 0) (.var 1)))
  steps := [
    .lem 11 [(.var 0), (.var 0), (.var 1)] [],  -- 0
    .taut (.var 0),  -- 1
    .lem 14 [(.var 1), (.or (.var 0) (.var 0)), (.var 0)] [],  -- 2
    .mp 1 2,  -- 3
    .lem 0 [(.or (.var 0) (.or (.var 0) (.var 1))), (.or (.or (.var 0) (.var 0)) (.var 1)), (.or (.var 0) (.var 1))] [],  -- 4
    .mp 3 4,  -- 5
    .mp 0 5  -- 6
  ]

/-- 119: PM.t2_42 (schema, 2 letters, 0 premises, 1 line) -/
def e_PM_t2_42 : Entry where
  name := "PM.t2_42"
  hyps := []
  goal := (.imp (.or (.neg (.var 0)) (.imp (.var 0) (.var 1))) (.imp (.var 0) (.var 1)))
  steps := [
    .lem 118 [(.neg (.var 0)), (.var 1)] []  -- 0
  ]

/-- 120: PM.t2_43 (schema, 2 letters, 0 premises, 1 line) -/
def e_PM_t2_43 : Entry where
  name := "PM.t2_43"
  hyps := []
  goal := (.imp (.imp (.var 0) (.imp (.var 0) (.var 1))) (.imp (.var 0) (.var 1)))
  steps := [
    .lem 119 [(.var 0), (.var 1)] []  -- 0
  ]

/-- 121: PM.t4_24 (schema, 1 letter, 0 premises, 7 lines) -/
def e_PM_t4_24 : Entry where
  name := "PM.t4_24"
  hyps := []
  goal := (.iff (.var 0) (.and (.var 0) (.var 0)))
  steps := [
    .lem 16 [(.var 0), (.var 0)] [],  -- 0
    .lem 9 [(.var 0), (.var 0)] [],  -- 1
    .lem 120 [(.var 0), (.neg (.or (.neg (.var 0)) (.neg (.var 0))))] [],  -- 2
    .mp 1 2,  -- 3
    .lem 9 [(.or (.neg (.var 0)) (.neg (.or (.neg (.var 0)) (.neg (.var 0))))), (.or (.neg (.neg (.or (.neg (.var 0)) (.neg (.var 0))))) (.var 0))] [],  -- 4
    .mp 3 4,  -- 5
    .mp 0 5  -- 6
  ]

/-- 122: PM.t4_61 (schema, 2 letters, 0 premises, 7 lines) -/
def e_PM_t4_61 : Entry where
  name := "PM.t4_61"
  hyps := []
  goal := (.iff (.neg (.imp (.var 0) (.var 1))) (.and (.var 0) (.neg (.var 1))))
  steps := [
    .lem 103 [(.var 0), (.var 1)] [],  -- 0
    .lem 62 [(.imp (.var 0) (.var 1)), (.or (.neg (.var 0)) (.var 1))] [],  -- 1
    .lem 18 [(.iff (.imp (.var 0) (.var 1)) (.or (.neg (.var 0)) (.var 1))), (.iff (.neg (.imp (.var 0) (.var 1))) (.neg (.or (.neg (.var 0)) (.var 1))))] [1],  -- 2
    .mp 0 2,  -- 3
    .lem 114 [(.var 0), (.var 1)] [],  -- 4
    .lem 48 [(.and (.var 0) (.neg (.var 1))), (.neg (.or (.neg (.var 0)) (.var 1)))] [4],  -- 5
    .lem 63 [(.neg (.imp (.var 0) (.var 1))), (.neg (.or (.neg (.var 0)) (.var 1))), (.and (.var 0) (.neg (.var 1)))] [3, 5]  -- 6
  ]

/-- 123: PM.t5_22 (schema, 2 letters, 0 premises, 7 lines) -/
def e_PM_t5_22 : Entry where
  name := "PM.t5_22"
  hyps := []
  goal := (.iff (.neg (.iff (.var 0) (.var 1))) (.or (.and (.var 0) (.neg (.var 1))) (.and (.var 1) (.neg (.var 0)))))
  steps := [
    .lem 105 [(.imp (.var 0) (.var 1)), (.imp (.var 1) (.var 0))] [],  -- 0
    .lem 122 [(.var 0), (.var 1)] [],  -- 1
    .lem 122 [(.var 1), (.var 0)] [],  -- 2
    .lem 19 [(.iff (.neg (.imp (.var 0) (.var 1))) (.and (.var 0) (.neg (.var 1)))), (.iff (.neg (.imp (.var 1) (.var 0))) (.and (.var 1) (.neg (.var 0))))] [1, 2],  -- 3
    .lem 67 [(.neg (.imp (.var 0) (.var 1))), (.neg (.imp (.var 1) (.var 0))), (.and (.var 0) (.neg (.var 1))), (.and (.var 1) (.neg (.var 0)))] [],  -- 4
    .mp 3 4,  -- 5
    .lem 63 [(.neg (.iff (.var 0) (.var 1))), (.or (.neg (.imp (.var 0) (.var 1))) (.neg (.imp (.var 1) (.var 0)))), (.or (.and (.var 0) (.neg (.var 1))) (.and (.var 1) (.neg (.var 0))))] [0, 5]  -- 6
  ]

/-- 124: PM.t4_8 (schema, 1 letter, 0 premises, 9 lines) -/
def e_PM_t4_8 : Entry where
  name := "PM.t4_8"
  hyps := []
  goal := (.iff (.imp (.var 0) (.neg (.var 0))) (.neg (.var 0)))
  steps := [
    .add (.neg (.var 0)) (.neg (.var 0)),  -- 0
    .taut (.neg (.var 0)),  -- 1
    .lem 9 [(.or (.neg (.or (.neg (.var 0)) (.neg (.var 0)))) (.neg (.var 0))), (.or (.neg (.neg (.var 0))) (.or (.neg (.var 0)) (.neg (.var 0))))] [],  -- 2
    .mp 1 2,  -- 3
    .mp 0 3,  -- 4
    .add (.neg (.or (.neg (.or (.neg (.or (.neg (.var 0)) (.neg (.var 0)))) (.neg (.var 0)))) (.neg (.or (.neg (.neg (.var 0))) (.or (.neg (.var 0)) (.neg (.var 0))))))) (.neg (.or (.neg (.or (.neg (.or (.neg (.var 0)) (.neg (.var 0)))) (.neg (.var 0)))) (.neg (.or (.neg (.neg (.var 0))) (.or (.neg (.var 0)) (.neg (.var 0))))))),  -- 5
    .mp 4 5,  -- 6
    .taut (.neg (.or (.neg (.or (.neg (.or (.neg (.var 0)) (.neg (.var 0)))) (.neg (.var 0)))) (.neg (.or (.neg (.neg (.var 0))) (.or (.neg (.var 0)) (.neg (.var 0))))))),  -- 7
    .mp 6 7  -- 8
  ]

/-- 125: PM.t4_64 (schema, 2 letters, 0 premises, 9 lines) -/
def e_PM_t4_64 : Entry where
  name := "PM.t4_64"
  hyps := []
  goal := (.iff (.imp (.neg (.var 0)) (.var 1)) (.or (.var 0) (.var 1)))
  steps := [
    .lem 15 [(.var 0), (.var 1)] [],  -- 0
    .lem 70 [(.var 0), (.var 1)] [],  -- 1
    .lem 9 [(.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.var 0) (.var 1))), (.or (.neg (.or (.var 0) (.var 1))) (.or (.neg (.neg (.var 0))) (.var 1)))] [],  -- 2
    .mp 1 2,  -- 3
    .mp 0 3,  -- 4
    .add (.neg (.or (.neg (.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.var 0) (.var 1)))) (.neg (.or (.neg (.or (.var 0) (.var 1))) (.or (.neg (.neg (.var 0))) (.var 1)))))) (.neg (.or (.neg (.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.var 0) (.var 1)))) (.neg (.or (.neg (.or (.var 0) (.var 1))) (.or (.neg (.neg (.var 0))) (.var 1)))))),  -- 5
    .mp 4 5,  -- 6
    .taut (.neg (.or (.neg (.or (.neg (.or (.neg (.neg (.var 0))) (.var 1))) (.or (.var 0) (.var 1)))) (.neg (.or (.neg (.or (.var 0) (.var 1))) (.or (.neg (.neg (.var 0))) (.var 1)))))),  -- 7
    .mp 6 7  -- 8
  ]

/-- 126: PM.t5_44 (schema, 3 letters, 0 premises, 16 lines) -/
def e_PM_t5_44 : Entry where
  name := "PM.t5_44"
  hyps := []
  goal := (.imp (.imp (.var 0) (.var 1)) (.iff (.imp (.var 0) (.var 2)) (.imp (.var 0) (.and (.var 1) (.var 2)))))
  steps := [
    .lem 72 [(.var 0), (.var 1), (.var 2)] [],  -- 0
    .lem 18 [(.and (.imp (.var 0) (.var 1)) (.imp (.var 0) (.var 2))), (.imp (.var 0) (.and (.var 1) (.var 2)))] [0],  -- 1
    .lem 73 [(.imp (.var 0) (.var 1)), (.imp (.var 0) (.var 2)), (.imp (.var 0) (.and (.var 1) (.var 2)))] [],  -- 2
    .lem 18 [(.imp (.and (.imp (.var 0) (.var 1)) (.imp (.var 0) (.var 2))) (.imp (.var 0) (.and (.var 1) (.var 2)))), (.imp (.and (.imp (.var 0) (.var 1)) (.imp (.var 0) (.var 2))) (.and (.imp (.var 0) (.var 1)) (.imp (.var 0) (.and (.var 1) (.var 2)))))] [2],  -- 3
    .mp 1 3,  -- 4
    .lem 34 [(.imp (.var 0) (.var 1)), (.imp (.var 0) (.and (.var 1) (.var 2)))] [],  -- 5
    .lem 34 [(.var 1), (.var 2)] [],  -- 6
    .lem 44 [(.var 0), (.and (.var 1) (.var 2)), (.var 2)] [6],  -- 7
    .lem 38 [(.and (.imp (.var 0) (.var 1)) (.imp (.var 0) (.and (.var 1) (.var 2)))), (.imp (.var 0) (.and (.var 1) (.var 2))), (.imp (.var 0) (.var 2))] [5, 7],  -- 8
    .lem 73 [(.imp (.var 0) (.var 1)), (.imp (.var 0) (.and (.var 1) (.var 2))), (.imp (.var 0) (.var 2))] [],  -- 9
    .lem 18 [(.imp (.and (.imp (.var 0) (.var 1)) (.imp (.var 0) (.and (.var 1) (.var 2)))) (.imp (.var 0) (.var 2))), (.imp (.and (.imp (.var 0) (.var 1)) (.imp (.var 0) (.and (.var 1) (.var 2)))) (.and (.imp (.var 0) (.var 1)) (.imp (.var 0) (.var 2))))] [9],  -- 10
    .mp 8 10,  -- 11
    .lem 20 [(.and (.imp (.var 0) (.var 1)) (.imp (.var 0) (.var 2))), (.and (.imp (.var 0) (.var 1)) (.imp (.var 0) (.and (.var 1) (.var 2))))] [4, 11],  -- 12
    .lem 75 [(.imp (.var 0) (.var 1)), (.imp (.var 0) (.var 2)), (.imp (.var 0) (.and (.var 1) (.var 2)))] [],  -- 13
    .lem 36 [(.imp (.imp (.var 0) (.var 1)) (.iff (.imp (.var 0) (.var 2)) (.imp (.var 0) (.and (.var 1) (.var 2))))), (.iff (.and (.imp (.var 0) (.var 1)) (.imp (.var 0) (.var 2))) (.and (.imp (.var 0) (.var 1)) (.imp (.var 0) (.and (.var 1) (.var 2)))))] [13],  -- 14
    .mp 12 14  -- 15
  ]

/-- 127: PM.t5_35 (schema, 3 letters, 0 premises, 4 lines) -/
def e_PM_t5_35 : Entry where
  name := "PM.t5_35"
  hyps := []
  goal := (.imp (.and (.imp (.var 0) (.var 1)) (.imp (.var 0) (.var 2))) (.imp (.var 0) (.iff (.var 1) (.var 2))))
  steps := [
    .lem 69 [(.var 0), (.var 1), (.var 2)] [],  -- 0
    .lem 110 [(.var 1), (.var 2)] [],  -- 1
    .lem 44 [(.var 0), (.and (.var 1) (.var 2)), (.iff (.var 1) (.var 2))] [1],  -- 2
    .lem 38 [(.and (.imp (.var 0) (.var 1)) (.imp (.var 0) (.var 2))), (.imp (.var 0) (.and (.var 1) (.var 2))), (.imp (.var 0) (.iff (.var 1) (.var 2)))] [0, 2]  -- 3
  ]

/-- 128: PM.t5_12 (schema, 2 letters, 0 premises, 3 lines) -/
def e_PM_t5_12 : Entry where
  name := "PM.t5_12"
  hyps := []
  goal := (.or (.imp (.var 0) (.var 1)) (.imp (.var 0) (.neg (.var 1))))
  steps := [
    .lem 108 [(.var 0), (.var 1)] [],  -- 0
    .lem 70 [(.or (.neg (.var 0)) (.var 1)), (.or (.neg (.var 0)) (.neg (.var 1)))] [],  -- 1
    .mp 0 1  -- 2
  ]

/-- 129: PM.t3_24 (schema, 1 letter, 0 premises, 3 lines) -/
def e_PM_t3_24 : Entry where
  name := "PM.t3_24"
  hyps := []
  goal := (.neg (.and (.var 0) (.neg (.var 0))))
  steps := [
    .lem 3 [(.neg (.var 0))] [],  -- 0
    .lem 29 [(.var 0), (.neg (.var 0))] [],  -- 1
    .mp 0 1  -- 2
  ]

/-- 130: PM.t4_54 (schema, 2 letters, 0 premises, 11 lines) -/
def e_PM_t4_54 : Entry where
  name := "PM.t4_54"
  hyps := []
  goal := (.iff (.and (.neg (.var 0)) (.var 1)) (.neg (.or (.var 0) (.neg (.var 1)))))
  steps := [
    .lem 70 [(.var 0), (.neg (.var 1))] [],  -- 0
    .lem 23 [(.or (.neg (.neg (.var 0))) (.neg (.var 1))), (.or (.var 0) (.neg (.var 1)))] [],  -- 1
    .mp 0 1,  -- 2
    .lem 15 [(.var 0), (.neg (.var 1))] [],  -- 3
    .lem 23 [(.or (.var 0) (.neg (.var 1))), (.or (.neg (.neg (.var 0))) (.neg (.var 1)))] [],  -- 4
    .mp 3 4,  -- 5
    .lem 9 [(.or (.neg (.neg (.or (.neg (.neg (.var 0))) (.neg (.var 1))))) (.neg (.or (.var 0) (.neg (.var 1))))), (.or (.neg (.neg (.or (.var 0) (.neg (.var 1))))) (.neg (.or (.neg (.neg (.var 0))) (.neg (.var 1)))))] [],  -- 6
    .mp 5 6,  -- 7
    .mp 2 7,  -- 8
    .lem 1 [(.neg (.or (.neg (.or (.neg (.neg (.or (.neg (.neg (.var 0))) (.neg (.var 1))))) (.neg (.or (.var 0) (.neg (.var 1)))))) (.neg (.or (.neg (.neg (.or (.var 0) (.neg (.var 1))))) (.neg (.or (.neg (.neg (.var 0))) (.neg (.var 1))))))))] [],  -- 9
    .mp 8 9  -- 10
  ]

/-- 131: PM.t4_56 (schema, 2 letters, 0 premises, 13 lines) -/
def e_PM_t4_56 : Entry where
  name := "PM.t4_56"
  hyps := []
  goal := (.iff (.and (.neg (.var 0)) (.neg (.var 1))) (.neg (.or (.var 0) (.var 1))))
  steps := [
    .lem 130 [(.var 0), (.neg (.var 1))] [],  -- 0
    .lem 43 [(.var 1)] [],  -- 1
    .lem 36 [(.var 1), (.neg (.neg (.var 1)))] [1],  -- 2
    .sum (.var 0) (.neg (.neg (.var 1))) (.var 1),  -- 3
    .mp 2 3,  -- 4
    .lem 18 [(.var 1), (.neg (.neg (.var 1)))] [1],  -- 5
    .sum (.var 0) (.var 1) (.neg (.neg (.var 1))),  -- 6
    .mp 5 6,  -- 7
    .lem 20 [(.or (.var 0) (.neg (.neg (.var 1)))), (.or (.var 0) (.var 1))] [4, 7],  -- 8
    .lem 62 [(.or (.var 0) (.neg (.neg (.var 1)))), (.or (.var 0) (.var 1))] [],  -- 9
    .lem 18 [(.iff (.or (.var 0) (.neg (.neg (.var 1)))) (.or (.var 0) (.var 1))), (.iff (.neg (.or (.var 0) (.neg (.neg (.var 1))))) (.neg (.or (.var 0) (.var 1))))] [9],  -- 10
    .mp 8 10,  -- 11
    .lem 63 [(.and (.neg (.var 0)) (.neg (.var 1))), (.neg (.or (.var 0) (.neg (.neg (.var 1))))), (.neg (.or (.var 0) (.var 1)))] [0, 11]  -- 12
  ]

/-- 132: PM.t4_1 (schema, 2 letters, 0 premises, 9 lines) -/
def e_PM_t4_1 : Entry where
  name := "PM.t4_1"
  hyps := []
  goal := (.iff (.imp (.var 0) (.var 1)) (.imp (.neg (.var 1)) (.neg (.var 0))))
  steps := [
    .lem 28 [(.var 0), (.var 1)] [],  -- 0
    .lem 23 [(.var 0), (.var 1)] [],  -- 1
    .lem 9 [(.or (.neg (.or (.neg (.var 0)) (.var 1))) (.or (.neg (.neg (.var 1))) (.neg (.var 0)))), (.or (.neg (.or (.neg (.neg (.var 1))) (.neg (.var 0)))) (.or (.neg (.var 0)) (.var 1)))] [],  -- 2
    .mp 1 2,  -- 3
    .mp 0 3,  -- 4
    .add (.neg (.or (.neg (.or (.neg (.or (.neg (.var 0)) (.var 1))) (.or (.neg (.neg (.var 1))) (.neg (.var 0))))) (.neg (.or (.neg (.or (.neg (.neg (.var 1))) (.neg (.var 0)))) (.or (.neg (.var 0)) (.var 1)))))) (.neg (.or (.neg (.or (.neg (.or (.neg (.var 0)) (.var 1))) (.or (.neg (.neg (.var 1))) (.neg (.var 0))))) (.neg (.or (.neg (.or (.neg (.neg (.var 1))) (.neg (.var 0)))) (.or (.neg (.var 0)) (.var 1)))))),  -- 5
    .mp 4 5,  -- 6
    .taut (.neg (.or (.neg (.or (.neg (.or (.neg (.var 0)) (.var 1))) (.or (.neg (.neg (.var 1))) (.neg (.var 0))))) (.neg (.or (.neg (.or (.neg (.neg (.var 1))) (.neg (.var 0)))) (.or (.neg (.var 0)) (.var 1)))))),  -- 7
    .mp 6 7  -- 8
  ]

/-- 133: PM.t4_87 (schema, 3 letters, 0 premises, 11 lines) -/
def e_PM_t4_87 : Entry where
  name := "PM.t4_87"
  hyps := []
  goal := (.and (.and (.iff (.imp (.and (.var 0) (.var 1)) (.var 2)) (.imp (.var 0) (.imp (.var 1) (.var 2)))) (.iff (.imp (.var 0) (.imp (.var 1) (.var 2))) (.imp (.var 1) (.imp (.var 0) (.var 2))))) (.iff (.imp (.var 1) (.imp (.var 0) (.var 2))) (.imp (.and (.var 1) (.var 0)) (.var 2))))
  steps := [
    .lem 39 [(.var 0), (.var 1), (.var 2)] [],  -- 0
    .lem 40 [(.var 0), (.var 1), (.var 2)] [],  -- 1
    .lem 20 [(.imp (.and (.var 0) (.var 1)) (.var 2)), (.imp (.var 0) (.imp (.var 1) (.var 2)))] [0, 1],  -- 2
    .lem 6 [(.var 0), (.var 1), (.var 2)] [],  -- 3
    .lem 6 [(.var 1), (.var 0), (.var 2)] [],  -- 4
    .lem 20 [(.imp (.var 0) (.imp (.var 1) (.var 2))), (.imp (.var 1) (.imp (.var 0) (.var 2)))] [3, 4],  -- 5
    .lem 19 [(.iff (.imp (.and (.var 0) (.var 1)) (.var 2)) (.imp (.var 0) (.imp (.var 1) (.var 2)))), (.iff (.imp (.var 0) (.imp (.var 1) (.var 2))) (.imp (.var 1) (.imp (.var 0) (.var 2))))] [2, 5],  -- 6
    .lem 40 [(.var 1), (.var 0), (.var 2)] [],  -- 7
    .lem 39 [(.var 1), (.var 0), (.var 2)] [],  -- 8
    .lem 20 [(.imp (.var 1) (.imp (.var 0) (.var 2))), (.imp (.and (.var 1) (.var 0)) (.var 2))] [7, 8],  -- 9
    .lem 19 [(.and (.iff (.imp (.and (.var 0) (.var 1)) (.var 2)) (.imp (.var 0) (.imp (.var 1) (.var 2)))) (.iff (.imp (.var 0) (.imp (.var 1) (.var 2))) (.imp (.var 1) (.imp (.var 0) (.var 2))))), (.iff (.imp (.var 1) (.imp (.var 0) (.var 2))) (.imp (.and (.var 1) (.var 0)) (.var 2)))] [6, 9]  -- 10
  ]

/-- 134: PM.t2_24 (schema, 2 letters, 0 premises, 6 lines) -/
def e_PM_t2_24 : Entry where
  name := "PM.t2_24"
  hyps := []
  goal := (.imp (.var 0) (.imp (.neg (.var 0)) (.var 1)))
  steps := [
    .lem 84 [(.var 0), (.var 1)] [],  -- 0
    .lem 6 [(.neg (.var 0)), (.var 0), (.var 1)] [],  -- 1
    .mp 0 1,  -- 2
    .lem 6 [(.var 0), (.neg (.var 0)), (.var 1)] [],  -- 3
    .mp 2 3,  -- 4
    .mp 4 1  -- 5
  ]

/-- 135: PM.t2_01 (schema, 1 letter, 0 premises, 1 line) -/
def e_PM_t2_01 : Entry where
  name := "PM.t2_01"
  hyps := []
  goal := (.imp (.imp (.var 0) (.neg (.var 0))) (.neg (.var 0)))
  steps := [
    .taut (.neg (.var 0))  -- 0
  ]

/-- 136: PM.t2_18 (schema, 1 letter, 0 premises, 61 lines) -/
def e_PM_t2_18 : Entry where
  name := "PM.t2_18"
  hyps := []
  goal := (.imp (.imp (.neg (.var 0)) (.var 0)) (.var 0))
  steps := [
    .lem 12 [(.var 0)] [],  -- 0
    .lem 12 [(.or (.neg (.var 0)) (.neg (.neg (.var 0))))] [],  -- 1
    .lem 12 [(.neg (.neg (.or (.neg (.var 0)) (.neg (.neg (.var 0))))))] [],  -- 2
    .lem 0 [(.or (.neg (.var 0)) (.neg (.neg (.var 0)))), (.neg (.neg (.or (.neg (.var 0)) (.neg (.neg (.var 0)))))), (.neg (.neg (.neg (.neg (.or (.neg (.var 0)) (.neg (.neg (.var 0))))))))] [],  -- 3
    .mp 2 3,  -- 4
    .mp 1 4,  -- 5
    .mp 0 5,  -- 6
    .lem 26 [(.neg (.neg (.or (.neg (.var 0)) (.neg (.neg (.var 0))))))] [],  -- 7
    .mp 6 7,  -- 8
    .lem 26 [(.or (.neg (.var 0)) (.neg (.neg (.var 0))))] [],  -- 9
    .mp 8 9,  -- 10
    .lem 0 [(.neg (.var 0)), (.var 0), (.neg (.neg (.var 0)))] [],  -- 11
    .mp 10 11,  -- 12
    .lem 12 [(.or (.neg (.or (.neg (.neg (.var 0))) (.var 0))) (.or (.neg (.neg (.var 0))) (.neg (.neg (.var 0)))))] [],  -- 13
    .lem 12 [(.neg (.neg (.or (.neg (.or (.neg (.neg (.var 0))) (.var 0))) (.or (.neg (.neg (.var 0))) (.neg (.neg (.var 0)))))))] [],  -- 14
    .lem 0 [(.or (.neg (.or (.neg (.neg (.var 0))) (.var 0))) (.or (.neg (.neg (.var 0))) (.neg (.neg (.var 0))))), (.neg (.neg (.or (.neg (.or (.neg (.neg (.var 0))) (.var 0))) (.or (.neg (.neg (.var 0))) (.neg (.neg (.var 0))))))), (.neg (.neg (.neg (.neg (.or (.neg (.or (.neg (.neg (.var 0))) (.var 0))) (.or (.neg (.neg (.var 0))) (.neg (.neg (.var 0)))))))))] [],  -- 15
    .mp 14 15,  -- 16
    .mp 13 16,  -- 17
    .mp 12 17,  -- 18
    .lem 26 [(.neg (.neg (.or (.neg (.or (.neg (.neg (.var 0))) (.var 0))) (.or (.neg (.neg (.var 0))) (.neg (.neg (.var 0)))))))] [],  -- 19
    .mp 18 19,  -- 20
    .lem 26 [(.or (.neg (.or (.neg (.neg (.var 0))) (.var 0))) (.or (.neg (.neg (.var 0))) (.neg (.neg (.var 0)))))] [],  -- 21
    .mp 20 21,  -- 22
    .lem 135 [(.neg (.var 0))] [],  -- 23
    .lem 12 [(.or (.neg (.or (.neg (.neg (.var 0))) (.neg (.neg (.var 0))))) (.neg (.neg (.var 0))))] [],  -- 24
    .lem 12 [(.neg (.neg (.or (.neg (.or (.neg (.neg (.var 0))) (.neg (.neg (.var 0))))) (.neg (.neg (.var 0))))))] [],  -- 25
    .lem 0 [(.or (.neg (.or (.neg (.neg (.var 0))) (.neg (.neg (.var 0))))) (.neg (.neg (.var 0)))), (.neg (.neg (.or (.neg (.or (.neg (.neg (.var 0))) (.neg (.neg (.var 0))))) (.neg (.neg (.var 0)))))), (.neg (.neg (.neg (.neg (.or (.neg (.or (.neg (.neg (.var 0))) (.neg (.neg (.var 0))))) (.neg (.neg (.var 0))))))))] [],  -- 26
    .mp 25 26,  -- 27
    .mp 24 27,  -- 28
    .mp 23 28,  -- 29
    .lem 26 [(.neg (.neg (.or (.neg (.or (.neg (.neg (.var 0))) (.neg (.neg (.var 0))))) (.neg (.neg (.var 0))))))] [],  -- 30
    .mp 29 30,  -- 31
    .lem 26 [(.or (.neg (.or (.neg (.neg (.var 0))) (.neg (.neg (.var 0))))) (.neg (.neg (.var 0))))] [],  -- 32
    .mp 31 32,  -- 33
    .lem 0 [(.or (.neg (.neg (.var 0))) (.var 0)), (.or (.neg (.neg (.var 0))) (.neg (.neg (.var 0)))), (.neg (.neg (.var 0)))] [],  -- 34
    .mp 33 34,  -- 35
    .mp 22 35,  -- 36
    .lem 12 [(.or (.neg (.or (.neg (.neg (.var 0))) (.var 0))) (.neg (.neg (.var 0))))] [],  -- 37
    .lem 12 [(.neg (.neg (.or (.neg (.or (.neg (.neg (.var 0))) (.var 0))) (.neg (.neg (.var 0))))))] [],  -- 38
    .lem 0 [(.or (.neg (.or (.neg (.neg (.var 0))) (.var 0))) (.neg (.neg (.var 0)))), (.neg (.neg (.or (.neg (.or (.neg (.neg (.var 0))) (.var 0))) (.neg (.neg (.var 0)))))), (.neg (.neg (.neg (.neg (.or (.neg (.or (.neg (.neg (.var 0))) (.var 0))) (.neg (.neg (.var 0))))))))] [],  -- 39
    .mp 38 39,  -- 40
    .mp 37 40,  -- 41
    .mp 36 41,  -- 42
    .lem 26 [(.neg (.neg (.or (.neg (.or (.neg (.neg (.var 0))) (.var 0))) (.neg (.neg (.var 0))))))] [],  -- 43
    .mp 42 43,  -- 44
    .lem 26 [(.or (.neg (.or (.neg (.neg (.var 0))) (.var 0))) (.neg (.neg (.var 0))))] [],  -- 45
    .mp 44 45,  -- 46
    .lem 26 [(.var 0)] [],  -- 47
    .lem 0 [(.or (.neg (.neg (.var 0))) (.var 0)), (.neg (.neg (.var 0))), (.var 0)] [],  -- 48
    .mp 47 48,  -- 49
    .mp 46 49,  -- 50
    .lem 12 [(.or (.neg (.or (.neg (.neg (.var 0))) (.var 0))) (.var 0))] [],  -- 51
    .lem 12 [(.neg (.neg (.or (.neg (.or (.neg (.neg (.var 0))) (.var 0))) (.var 0))))] [],  -- 52
    .lem 0 [(.or (.neg (.or (.neg (.neg (.var 0))) (.var 0))) (.var 0)), (.neg (.neg (.or (.neg (.or (.neg (.neg (.var 0))) (.var 0))) (.var 0)))), (.neg (.neg (.neg (.neg (.or (.neg (.or (.neg (.neg (.var 0))) (.var 0))) (.var 0))))))] [],  -- 53
    .mp 52 53,  -- 54
    .mp 51 54,  -- 55
    .mp 50 55,  -- 56
    .lem 26 [(.neg (.neg (.or (.neg (.or (.neg (.neg (.var 0))) (.var 0))) (.var 0))))] [],  -- 57
    .mp 56 57,  -- 58
    .lem 26 [(.or (.neg (.or (.neg (.neg (.var 0))) (.var 0))) (.var 0))] [],  -- 59
    .mp 58 59  -- 60
  ]

/-- 137: PM.t3_42 (schema, 3 letters, 0 premises, 3 lines) -/
def e_PM_t3_42 : Entry where
  name := "PM.t3_42"
  hyps := []
  goal := (.imp (.imp (.var 1) (.var 2)) (.imp (.and (.var 0) (.var 1)) (.var 2)))
  steps := [
    .lem 34 [(.var 0), (.var 1)] [],  -- 0
    .lem 7 [(.neg (.or (.neg (.var 0)) (.neg (.var 1)))), (.var 1), (.var 2)] [],  -- 1
    .mp 0 1  -- 2
  ]

/-- 138: PM.t4_81 (schema, 1 letter, 0 premises, 9 lines) -/
def e_PM_t4_81 : Entry where
  name := "PM.t4_81"
  hyps := []
  goal := (.iff (.imp (.neg (.var 0)) (.var 0)) (.var 0))
  steps := [
    .add (.neg (.neg (.var 0))) (.var 0),  -- 0
    .lem 136 [(.var 0)] [],  -- 1
    .lem 9 [(.or (.neg (.or (.neg (.neg (.var 0))) (.var 0))) (.var 0)), (.or (.neg (.var 0)) (.or (.neg (.neg (.var 0))) (.var 0)))] [],  -- 2
    .mp 1 2,  -- 3
    .mp 0 3,  -- 4
    .add (.neg (.or (.neg (.or (.neg (.or (.neg (.neg (.var 0))) (.var 0))) (.var 0))) (.neg (.or (.neg (.var 0)) (.or (.neg (.neg (.var 0))) (.var 0)))))) (.neg (.or (.neg (.or (.neg (.or (.neg (.neg (.var 0))) (.var 0))) (.var 0))) (.neg (.or (.neg (.var 0)) (.or (.neg (.neg (.var 0))) (.var 0)))))),  -- 5
    .mp 4 5,  -- 6
    .taut (.neg (.or (.neg (.or (.neg (.or (.neg (.neg (.var 0))) (.var 0))) (.var 0))) (.neg (.or (.neg (.var 0)) (.or (.neg (.neg (.var 0))) (.var 0)))))),  -- 7
    .mp 6 7  -- 8
  ]

/-- 139: PM.t2_55 (schema, 2 letters, 0 premises, 3 lines) -/
def e_PM_t2_55 : Entry where
  name := "PM.t2_55"
  hyps := []
  goal := (.imp (.neg (.var 0)) (.imp (.or (.var 0) (.var 1)) (.var 1)))
  steps := [
    .lem 15 [(.var 0), (.var 1)] [],  -- 0
    .lem 6 [(.or (.var 0) (.var 1)), (.neg (.var 0)), (.var 1)] [],  -- 1
    .mp 0 1  -- 2
  ]

/-- 140: PM.t2_85 (schema, 3 letters, 0 premises, 41 lines) -/
def e_PM_t2_85 : Entry where
  name := "PM.t2_85"
  hyps := []
  goal := (.imp (.imp (.or (.var 0) (.var 1)) (.or (.var 0) (.var 2))) (.or (.var 0) (.imp (.var 1) (.var 2))))
  steps := [
    .assoc (.neg (.or (.var 0) (.var 1))) (.var 0) (.var 2),  -- 0
    .assoc (.neg (.or (.neg (.or (.var 0) (.var 1))) (.or (.var 0) (.var 2)))) (.var 0) (.or (.neg (.or (.var 0) (.var 1))) (.var 2)),  -- 1
    .mp 0 1,  -- 2
    .add (.var 0) (.var 1),  -- 3
    .lem 0 [(.var 1), (.or (.var 0) (.var 1)), (.var 2)] [],  -- 4
    .lem 6 [(.or (.neg (.or (.var 0) (.var 1))) (.var 2)), (.or (.neg (.var 1)) (.or (.var 0) (.var 1))), (.or (.neg (.var 1)) (.var 2))] [],  -- 5
    .mp 4 5,  -- 6
    .mp 3 6,  -- 7
    .lem 139 [(.neg (.or (.neg (.or (.var 0) (.var 1))) (.var 2))), (.or (.neg (.var 1)) (.var 2))] [],  -- 8
    .lem 139 [(.neg (.neg (.neg (.or (.neg (.or (.var 0) (.var 1))) (.var 2))))), (.or (.neg (.or (.neg (.or (.neg (.or (.var 0) (.var 1))) (.var 2))) (.or (.neg (.var 1)) (.var 2)))) (.or (.neg (.var 1)) (.var 2)))] [],  -- 9
    .lem 6 [(.neg (.neg (.neg (.neg (.or (.neg (.or (.var 0) (.var 1))) (.var 2)))))), (.or (.neg (.neg (.neg (.or (.neg (.or (.var 0) (.var 1))) (.var 2))))) (.or (.neg (.or (.neg (.or (.neg (.or (.var 0) (.var 1))) (.var 2))) (.or (.neg (.var 1)) (.var 2)))) (.or (.neg (.var 1)) (.var 2)))), (.or (.neg (.or (.neg (.or (.neg (.or (.var 0) (.var 1))) (.var 2))) (.or (.neg (.var 1)) (.var 2)))) (.or (.neg (.var 1)) (.var 2)))] [],  -- 10
    .mp 9 10,  -- 11
    .mp 8 11,  -- 12
    .lem 6 [(.neg (.neg (.neg (.neg (.or (.neg (.or (.var 0) (.var 1))) (.var 2)))))), (.or (.neg (.or (.neg (.or (.var 0) (.var 1))) (.var 2))) (.or (.neg (.var 1)) (.var 2))), (.or (.neg (.var 1)) (.var 2))] [],  -- 13
    .mp 12 13,  -- 14
    .mp 7 14,  -- 15
    .lem 70 [(.neg (.neg (.neg (.or (.neg (.or (.var 0) (.var 1))) (.var 2))))), (.or (.neg (.var 1)) (.var 2))] [],  -- 16
    .mp 15 16,  -- 17
    .lem 70 [(.neg (.or (.neg (.or (.var 0) (.var 1))) (.var 2))), (.or (.neg (.var 1)) (.var 2))] [],  -- 18
    .mp 17 18,  -- 19
    .lem 7 [(.or (.neg (.or (.var 0) (.var 1))) (.or (.var 0) (.var 2))), (.or (.neg (.or (.var 0) (.var 1))) (.var 2)), (.or (.neg (.var 1)) (.var 2))] [],  -- 20
    .lem 6 [(.or (.neg (.or (.neg (.or (.var 0) (.var 1))) (.or (.var 0) (.var 2)))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2))), (.or (.neg (.or (.neg (.or (.var 0) (.var 1))) (.var 2))) (.or (.neg (.var 1)) (.var 2))), (.or (.neg (.or (.neg (.or (.var 0) (.var 1))) (.or (.var 0) (.var 2)))) (.or (.neg (.var 1)) (.var 2)))] [],  -- 21
    .mp 20 21,  -- 22
    .mp 19 22,  -- 23
    .lem 139 [(.neg (.or (.neg (.or (.neg (.or (.var 0) (.var 1))) (.or (.var 0) (.var 2)))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2)))), (.or (.neg (.or (.neg (.or (.var 0) (.var 1))) (.or (.var 0) (.var 2)))) (.or (.neg (.var 1)) (.var 2)))] [],  -- 24
    .lem 139 [(.neg (.neg (.neg (.or (.neg (.or (.neg (.or (.var 0) (.var 1))) (.or (.var 0) (.var 2)))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2)))))), (.or (.neg (.or (.neg (.or (.neg (.or (.neg (.or (.var 0) (.var 1))) (.or (.var 0) (.var 2)))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2)))) (.or (.neg (.or (.neg (.or (.var 0) (.var 1))) (.or (.var 0) (.var 2)))) (.or (.neg (.var 1)) (.var 2))))) (.or (.neg (.or (.neg (.or (.var 0) (.var 1))) (.or (.var 0) (.var 2)))) (.or (.neg (.var 1)) (.var 2))))] [],  -- 25
    .lem 6 [(.neg (.neg (.neg (.neg (.or (.neg (.or (.neg (.or (.var 0) (.var 1))) (.or (.var 0) (.var 2)))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2))))))), (.or (.neg (.neg (.neg (.or (.neg (.or (.neg (.or (.var 0) (.var 1))) (.or (.var 0) (.var 2)))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2)))))) (.or (.neg (.or (.neg (.or (.neg (.or (.neg (.or (.var 0) (.var 1))) (.or (.var 0) (.var 2)))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2)))) (.or (.neg (.or (.neg (.or (.var 0) (.var 1))) (.or (.var 0) (.var 2)))) (.or (.neg (.var 1)) (.var 2))))) (.or (.neg (.or (.neg (.or (.var 0) (.var 1))) (.or (.var 0) (.var 2)))) (.or (.neg (.var 1)) (.var 2))))), (.or (.neg (.or (.neg (.or (.neg (.or (.neg (.or (.var 0) (.var 1))) (.or (.var 0) (.var 2)))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2)))) (.or (.neg (.or (.neg (.or (.var 0) (.var 1))) (.or (.var 0) (.var 2)))) (.or (.neg (.var 1)) (.var 2))))) (.or (.neg (.or (.neg (.or (.var 0) (.var 1))) (.or (.var 0) (.var 2)))) (.or (.neg (.var 1)) (.var 2))))] [],  -- 26
    .mp 25 26,  -- 27
    .mp 24 27,  -- 28
    .lem 6 [(.neg (.neg (.neg (.neg (.or (.neg (.or (.neg (.or (.var 0) (.var 1))) (.or (.var 0) (.var 2)))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2))))))), (.or (.neg (.or (.neg (.or (.neg (.or (.var 0) (.var 1))) (.or (.var 0) (.var 2)))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2)))) (.or (.neg (.or (.neg (.or (.var 0) (.var 1))) (.or (.var 0) (.var 2)))) (.or (.neg (.var 1)) (.var 2)))), (.or (.neg (.or (.neg (.or (.var 0) (.var 1))) (.or (.var 0) (.var 2)))) (.or (.neg (.var 1)) (.var 2)))] [],  -- 29
    .mp 28 29,  -- 30
    .mp 23 30,  -- 31
    .lem 70 [(.neg (.neg (.neg (.or (.neg (.or (.neg (.or (.var 0) (.var 1))) (.or (.var 0) (.var 2)))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2)))))), (.or (.neg (.or (.neg (.or (.var 0) (.var 1))) (.or (.var 0) (.var 2)))) (.or (.neg (.var 1)) (.var 2)))] [],  -- 32
    .mp 31 32,  -- 33
    .lem 70 [(.neg (.or (.neg (.or (.neg (.or (.var 0) (.var 1))) (.or (.var 0) (.var 2)))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2)))), (.or (.neg (.or (.neg (.or (.var 0) (.var 1))) (.or (.var 0) (.var 2)))) (.or (.neg (.var 1)) (.var 2)))] [],  -- 34
    .mp 33 34,  -- 35
    .sum (.var 0) (.or (.neg (.or (.neg (.or (.var 0) (.var 1))) (.or (.var 0) (.var 2)))) (.or (.neg (.or (.var 0) (.var 1))) (.var 2))) (.or (.neg (.or (.neg (.or (.var 0) (.var 1))) (.or (.var 0) (.var 2)))) (.or (.neg (.var 1)) (.var 2))),  -- 36
    .mp 35 36,  -- 37
    .mp 2 37,  -- 38
    .assoc (.var 0) (.neg (.or (.neg (.or (.var 0) (.var 1))) (.or (.var 0) (.var 2)))) (.or (.neg (.var 1)) (.var 2)),  -- 39
    .mp 38 39  -- 40
  ]

/-- 141: PM.t2_86 (schema, 3 letters, 0 premises, 1 line) -/
def e_PM_t2_86 : Entry where
  name := "PM.t2_86"
  hyps := []
  goal := (.imp (.imp (.imp (.var 0) (.var 1)) (.imp (.var 0) (.var 2))) (.imp (.var 0) (.imp (.var 1) (.var 2))))
  steps := [
    .lem 140 [(.neg (.var 0)), (.var 1), (.var 2)] []  -- 0
  ]

/-- 142: PM.t2_45 (schema, 2 letters, 0 premises, 23 lines) -/
def e_PM_t2_45 : Entry where
  name := "PM.t2_45"
  hyps := []
  goal := (.imp (.neg (.or (.var 0) (.var 1))) (.neg (.var 0)))
  steps := [
    .lem 83 [(.var 0), (.var 1)] [],  -- 0
    .lem 23 [(.var 0), (.or (.var 0) (.var 1))] [],  -- 1
    .mp 0 1,  -- 2
    .lem 23 [(.neg (.or (.var 0) (.var 1))), (.neg (.var 0))] [],  -- 3
    .lem 23 [(.or (.neg (.neg (.or (.var 0) (.var 1)))) (.neg (.var 0))), (.or (.neg (.neg (.neg (.var 0)))) (.neg (.neg (.or (.var 0) (.var 1)))))] [],  -- 4
    .mp 3 4,  -- 5
    .lem 28 [(.or (.neg (.neg (.or (.var 0) (.var 1)))) (.neg (.var 0))), (.or (.neg (.neg (.neg (.var 0)))) (.neg (.neg (.or (.var 0) (.var 1)))))] [],  -- 6
    .mp 5 6,  -- 7
    .mp 2 7,  -- 8
    .lem 23 [(.neg (.neg (.var 0))), (.neg (.neg (.or (.var 0) (.var 1))))] [],  -- 9
    .lem 23 [(.or (.neg (.neg (.neg (.var 0)))) (.neg (.neg (.or (.var 0) (.var 1))))), (.or (.neg (.neg (.neg (.neg (.or (.var 0) (.var 1)))))) (.neg (.neg (.neg (.var 0)))))] [],  -- 10
    .lem 23 [(.or (.neg (.or (.neg (.neg (.neg (.var 0)))) (.neg (.neg (.or (.var 0) (.var 1)))))) (.or (.neg (.neg (.neg (.neg (.or (.var 0) (.var 1)))))) (.neg (.neg (.neg (.var 0)))))), (.or (.neg (.neg (.or (.neg (.neg (.neg (.neg (.or (.var 0) (.var 1)))))) (.neg (.neg (.neg (.var 0))))))) (.neg (.or (.neg (.neg (.neg (.var 0)))) (.neg (.neg (.or (.var 0) (.var 1)))))))] [],  -- 11
    .mp 10 11,  -- 12
    .lem 28 [(.or (.neg (.or (.neg (.neg (.neg (.var 0)))) (.neg (.neg (.or (.var 0) (.var 1)))))) (.or (.neg (.neg (.neg (.neg (.or (.var 0) (.var 1)))))) (.neg (.neg (.neg (.var 0)))))), (.or (.neg (.neg (.or (.neg (.neg (.neg (.neg (.or (.var 0) (.var 1)))))) (.neg (.neg (.neg (.var 0))))))) (.neg (.or (.neg (.neg (.neg (.var 0)))) (.neg (.neg (.or (.var 0) (.var 1)))))))] [],  -- 13
    .mp 12 13,  -- 14
    .mp 9 14,  -- 15
    .lem 28 [(.or (.neg (.neg (.neg (.var 0)))) (.neg (.neg (.or (.var 0) (.var 1))))), (.or (.neg (.neg (.neg (.neg (.or (.var 0) (.var 1)))))) (.neg (.neg (.neg (.var 0)))))] [],  -- 16
    .mp 15 16,  -- 17
    .mp 8 17,  -- 18
    .lem 28 [(.neg (.neg (.var 0))), (.neg (.neg (.or (.var 0) (.var 1))))] [],  -- 19
    .mp 18 19,  -- 20
    .lem 28 [(.neg (.or (.var 0) (.var 1))), (.neg (.var 0))] [],  -- 21
    .mp 20 21  -- 22
  ]

/-- 143: PM.t2_49 (schema, 2 letters, 0 premises, 5 lines) -/
def e_PM_t2_49 : Entry where
  name := "PM.t2_49"
  hyps := []
  goal := (.imp (.neg (.or (.var 0) (.var 1))) (.or (.neg (.var 0)) (.neg (.var 1))))
  steps := [
    .lem 83 [(.neg (.var 0)), (.neg (.var 1))] [],  -- 0
    .lem 142 [(.var 0), (.var 1)] [],  -- 1
    .lem 7 [(.neg (.or (.var 0) (.var 1))), (.neg (.var 0)), (.or (.neg (.var 0)) (.neg (.var 1)))] [],  -- 2
    .mp 1 2,  -- 3
    .mp 0 3  -- 4
  ]

/-- 144: PM.t2_52 (schema, 2 letters, 0 premises, 1 line) -/
def e_PM_t2_52 : Entry where
  name := "PM.t2_52"
  hyps := []
  goal := (.imp (.neg (.imp (.var 0) (.var 1))) (.imp (.neg (.var 0)) (.neg (.var 1))))
  steps := [
    .lem 143 [(.neg (.var 0)), (.var 1)] []  -- 0
  ]

/-- 145: PM.link3 (rule, 3 letters, 1 premise, 2 lines) -/
def e_PM_link3 : Entry where
  name := "PM.link3"
  hyps := [(.and (.and (.var 0) (.var 1)) (.var 2))]
  goal := (.var 2)
  steps := [
    .hyp 0,  -- 0
    .lem 35 [(.and (.var 0) (.var 1)), (.var 2)] [0]  -- 1
  ]

/-- 146: PM.t2_47 (schema, 2 letters, 0 premises, 5 lines) -/
def e_PM_t2_47 : Entry where
  name := "PM.t2_47"
  hyps := []
  goal := (.imp (.neg (.or (.var 0) (.var 1))) (.or (.neg (.var 0)) (.var 1)))
  steps := [
    .lem 83 [(.neg (.var 0)), (.var 1)] [],  -- 0
    .lem 142 [(.var 0), (.var 1)] [],  -- 1
    .lem 7 [(.neg (.or (.var 0) (.var 1))), (.neg (.var 0)), (.or (.neg (.var 0)) (.var 1))] [],  -- 2
    .mp 1 2,  -- 3
    .mp 0 3  -- 4
  ]

/-- 147: PM.t2_5 (schema, 2 letters, 0 premises, 1 line) -/
def e_PM_t2_5 : Entry where
  name := "PM.t2_5"
  hyps := []
  goal := (.imp (.neg (.imp (.var 0) (.var 1))) (.imp (.neg (.var 0)) (.var 1)))
  steps := [
    .lem 146 [(.neg (.var 0)), (.var 1)] []  -- 0
  ]

/-- 148: PM.t5_11 (schema, 2 letters, 0 premises, 3 lines) -/
def e_PM_t5_11 : Entry where
  name := "PM.t5_11"
  hyps := []
  goal := (.or (.imp (.var 0) (.var 1)) (.imp (.neg (.var 0)) (.var 1)))
  steps := [
    .lem 147 [(.var 0), (.var 1)] [],  -- 0
    .lem 70 [(.or (.neg (.var 0)) (.var 1)), (.or (.neg (.neg (.var 0))) (.var 1))] [],  -- 1
    .mp 0 1  -- 2
  ]

/-- 149: PM.link1 (rule, 3 letters, 1 premise, 3 lines) -/
def e_PM_link1 : Entry where
  name := "PM.link1"
  hyps := [(.and (.and (.var 0) (.var 1)) (.var 2))]
  goal := (.var 0)
  steps := [
    .hyp 0,  -- 0
    .lem 17 [(.and (.var 0) (.var 1)), (.var 2)] [0],  -- 1
    .lem 17 [(.var 0), (.var 1)] [1]  -- 2
  ]

/-- 150: PM.t5_6 (schema, 3 letters, 0 premises, 6 lines) -/
def e_PM_t5_6 : Entry where
  name := "PM.t5_6"
  hyps := []
  goal := (.iff (.imp (.and (.var 0) (.neg (.var 1))) (.var 2)) (.imp (.var 0) (.or (.var 1) (.var 2))))
  steps := [
    .lem 133 [(.var 0), (.neg (.var 1)), (.var 2)] [],  -- 0
    .lem 149 [(.iff (.imp (.and (.var 0) (.neg (.var 1))) (.var 2)) (.imp (.var 0) (.imp (.neg (.var 1)) (.var 2)))), (.iff (.imp (.var 0) (.imp (.neg (.var 1)) (.var 2))) (.imp (.neg (.var 1)) (.imp (.var 0) (.var 2)))), (.iff (.imp (.neg (.var 1)) (.imp (.var 0) (.var 2))) (.imp (.and (.neg (.var 1)) (.var 0)) (.var 2)))] [0],  -- 1
    .lem 125 [(.var 1), (.var 2)] [],  -- 2
    .lem 98 [(.imp (.neg (.var 1)) (.var 2)), (.or (.var 1) (.var 2)), (.var 0)] [],  -- 3
    .mp 2 3,  -- 4
    .lem 63 [(.imp (.and (.var 0) (.neg (.var 1))) (.var 2)), (.imp (.var 0) (.imp (.neg (.var 1)) (.var 2))), (.imp (.var 0) (.or (.var 1) (.var 2)))] [1, 4]  -- 5
  ]

/-- 151: PM.t3_21 (schema, 2 letters, 0 premises, 3 lines) -/
def e_PM_t3_21 : Entry where
  name := "PM.t3_21"
  hyps := []
  goal := (.imp (.var 1) (.imp (.var 0) (.and (.var 0) (.var 1))))
  steps := [
    .lem 9 [(.var 0), (.var 1)] [],  -- 0
    .lem 6 [(.var 0), (.var 1), (.neg (.or (.neg (.var 0)) (.neg (.var 1))))] [],  -- 1
    .mp 0 1  -- 2
  ]

/-- 152: PM.t4_42 (schema, 2 letters, 0 premises, 7 lines) -/
def e_PM_t4_42 : Entry where
  name := "PM.t4_42"
  hyps := []
  goal := (.iff (.var 0) (.or (.and (.var 0) (.var 1)) (.and (.var 0) (.neg (.var 1)))))
  steps := [
    .lem 151 [(.var 0), (.or (.var 1) (.neg (.var 1)))] [],  -- 0
    .lem 3 [(.var 1)] [],  -- 1
    .mp 1 0,  -- 2
    .lem 16 [(.var 0), (.or (.var 1) (.neg (.var 1)))] [],  -- 3
    .lem 20 [(.var 0), (.and (.var 0) (.or (.var 1) (.neg (.var 1))))] [2, 3],  -- 4
    .lem 112 [(.var 0), (.var 1), (.neg (.var 1))] [],  -- 5
    .lem 63 [(.var 0), (.and (.var 0) (.or (.var 1) (.neg (.var 1)))), (.or (.and (.var 0) (.var 1)) (.and (.var 0) (.neg (.var 1))))] [4, 5]  -- 6
  ]

/-- 153: PM.t4_57 (schema, 2 letters, 0 premises, 5 lines) -/
def e_PM_t4_57 : Entry where
  name := "PM.t4_57"
  hyps := []
  goal := (.iff (.neg (.and (.neg (.var 0)) (.neg (.var 1)))) (.or (.var 0) (.var 1)))
  steps := [
    .lem 131 [(.var 0), (.var 1)] [],  -- 0
    .lem 82 [(.and (.neg (.var 0)) (.neg (.var 1))), (.or (.var 0) (.var 1))] [],  -- 1
    .lem 18 [(.iff (.and (.neg (.var 0)) (.neg (.var 1))) (.neg (.or (.var 0) (.var 1)))), (.iff (.or (.var 0) (.var 1)) (.neg (.and (.neg (.var 0)) (.neg (.var 1)))))] [1],  -- 2
    .mp 0 2,  -- 3
    .lem 48 [(.or (.var 0) (.var 1)), (.neg (.and (.neg (.var 0)) (.neg (.var 1))))] [3]  -- 4
  ]

/-- 154: PM.t2_67 (schema, 2 letters, 0 premises, 7 lines) -/
def e_PM_t2_67 : Entry where
  name := "PM.t2_67"
  hyps := []
  goal := (.imp (.imp (.or (.var 0) (.var 1)) (.var 1)) (.imp (.var 0) (.var 1)))
  steps := [
    .lem 70 [(.var 0), (.var 1)] [],  -- 0
    .lem 134 [(.var 0), (.var 1)] [],  -- 1
    .lem 7 [(.var 0), (.or (.neg (.neg (.var 0))) (.var 1)), (.or (.var 0) (.var 1))] [],  -- 2
    .mp 1 2,  -- 3
    .mp 0 3,  -- 4
    .lem 7 [(.var 0), (.or (.var 0) (.var 1)), (.var 1)] [],  -- 5
    .mp 4 5  -- 6
  ]

/-- 155: PM.t2_68 (schema, 2 letters, 0 premises, 9 lines) -/
def e_PM_t2_68 : Entry where
  name := "PM.t2_68"
  hyps := []
  goal := (.imp (.imp (.imp (.var 0) (.var 1)) (.var 1)) (.or (.var 0) (.var 1)))
  steps := [
    .lem 70 [(.var 0), (.var 1)] [],  -- 0
    .lem 154 [(.neg (.var 0)), (.var 1)] [],  -- 1
    .lem 7 [(.or (.neg (.or (.neg (.var 0)) (.var 1))) (.var 1)), (.or (.neg (.neg (.var 0))) (.var 1)), (.or (.var 0) (.var 1))] [],  -- 2
    .mp 1 2,  -- 3
    .mp 0 3,  -- 4
    .add (.or (.neg (.or (.neg (.or (.neg (.var 0)) (.var 1))) (.var 1))) (.or (.var 0) (.var 1))) (.or (.neg (.or (.neg (.or (.neg (.var 0)) (.var 1))) (.var 1))) (.or (.var 0) (.var 1))),  -- 5
    .mp 4 5,  -- 6
    .taut (.or (.neg (.or (.neg (.or (.neg (.var 0)) (.var 1))) (.var 1))) (.or (.var 0) (.var 1))),  -- 7
    .mp 6 7  -- 8
  ]

/-- 156: PM.t4_55 (schema, 2 letters, 0 premises, 13 lines) -/
def e_PM_t4_55 : Entry where
  name := "PM.t4_55"
  hyps := []
  goal := (.iff (.neg (.and (.neg (.var 0)) (.var 1))) (.or (.var 0) (.neg (.var 1))))
  steps := [
    .lem 15 [(.var 0), (.neg (.var 1))] [],  -- 0
    .lem 23 [(.or (.var 0) (.neg (.var 1))), (.or (.neg (.neg (.var 0))) (.neg (.var 1)))] [],  -- 1
    .mp 0 1,  -- 2
    .perm (.neg (.neg (.or (.neg (.neg (.var 0))) (.neg (.var 1))))) (.neg (.or (.var 0) (.neg (.var 1)))),  -- 3
    .mp 2 3,  -- 4
    .lem 70 [(.var 0), (.neg (.var 1))] [],  -- 5
    .lem 15 [(.neg (.or (.neg (.neg (.var 0))) (.neg (.var 1)))), (.or (.var 0) (.neg (.var 1)))] [],  -- 6
    .mp 5 6,  -- 7
    .lem 1 [(.or (.neg (.neg (.neg (.or (.neg (.neg (.var 0))) (.neg (.var 1)))))) (.or (.var 0) (.neg (.var 1))))] [],  -- 8
    .mp 7 8,  -- 9
    .lem 9 [(.or (.neg (.neg (.neg (.or (.neg (.neg (.var 0))) (.neg (.var 1)))))) (.or (.var 0) (.neg (.var 1)))), (.or (.neg (.or (.var 0) (.neg (.var 1)))) (.neg (.neg (.or (.neg (.neg (.var 0))) (.neg (.var 1))))))] [],  -- 10
    .mp 9 10,  -- 11
    .mp 4 11  -- 12
  ]

/-- 157: PM.t2_521 (schema, 2 letters, 0 premises, 7 lines) -/
def e_PM_t2_521 : Entry where
  name := "PM.t2_521"
  hyps := []
  goal := (.imp (.neg (.imp (.var 0) (.var 1))) (.imp (.var 1) (.var 0)))
  steps := [
    .lem 83 [(.neg (.var 0)), (.var 1)] [],  -- 0
    .lem 27 [(.var 0), (.or (.neg (.var 0)) (.var 1))] [],  -- 1
    .mp 0 1,  -- 2
    .add (.neg (.var 1)) (.or (.neg (.neg (.or (.neg (.var 0)) (.var 1)))) (.var 0)),  -- 3
    .mp 2 3,  -- 4
    .assoc (.neg (.var 1)) (.neg (.neg (.or (.neg (.var 0)) (.var 1)))) (.var 0),  -- 5
    .mp 4 5  -- 6
  ]

/-- 158: PM.t5_13 (schema, 2 letters, 0 premises, 7 lines) -/
def e_PM_t5_13 : Entry where
  name := "PM.t5_13"
  hyps := []
  goal := (.or (.imp (.var 0) (.var 1)) (.imp (.var 1) (.var 0)))
  steps := [
    .lem 157 [(.var 0), (.var 1)] [],  -- 0
    .lem 70 [(.or (.neg (.var 0)) (.var 1)), (.or (.neg (.var 1)) (.var 0))] [],  -- 1
    .mp 0 1,  -- 2
    .add (.or (.or (.neg (.var 0)) (.var 1)) (.or (.neg (.var 1)) (.var 0))) (.or (.or (.neg (.var 0)) (.var 1)) (.or (.neg (.var 1)) (.var 0))),  -- 3
    .mp 2 3,  -- 4
    .taut (.or (.or (.neg (.var 0)) (.var 1)) (.or (.neg (.var 1)) (.var 0))),  -- 5
    .mp 4 5  -- 6
  ]

/-- 159: PM.t2_63 (schema, 2 letters, 0 premises, 1 line) -/
def e_PM_t2_63 : Entry where
  name := "PM.t2_63"
  hyps := []
  goal := (.imp (.or (.var 0) (.var 1)) (.imp (.or (.neg (.var 0)) (.var 1)) (.var 1)))
  steps := [
    .lem 52 [(.var 0), (.var 1)] []  -- 0
  ]

/-- 160: PM.t2_64 (schema, 2 letters, 0 premises, 5 lines) -/
def e_PM_t2_64 : Entry where
  name := "PM.t2_64"
  hyps := []
  goal := (.imp (.or (.var 0) (.var 1)) (.imp (.or (.var 0) (.neg (.var 1))) (.var 0)))
  steps := [
    .perm (.var 0) (.var 1),  -- 0
    .lem 159 [(.var 1), (.var 0)] [],  -- 1
    .perm (.var 0) (.neg (.var 1)),  -- 2
    .lem 45 [(.or (.var 1) (.var 0)), (.or (.neg (.var 1)) (.var 0)), (.var 0), (.or (.var 0) (.neg (.var 1)))] [1, 2],  -- 3
    .lem 38 [(.or (.var 0) (.var 1)), (.or (.var 1) (.var 0)), (.imp (.or (.var 0) (.neg (.var 1))) (.var 0))] [0, 3]  -- 4
  ]

/-- 161: PM.t2_65 (schema, 2 letters, 0 premises, 1 line) -/
def e_PM_t2_65 : Entry where
  name := "PM.t2_65"
  hyps := []
  goal := (.imp (.imp (.var 0) (.var 1)) (.imp (.imp (.var 0) (.neg (.var 1))) (.neg (.var 0))))
  steps := [
    .lem 160 [(.neg (.var 0)), (.var 1)] []  -- 0
  ]

/-- 162: PM.t4_43 (schema, 2 letters, 0 premises, 17 lines) -/
def e_PM_t4_43 : Entry where
  name := "PM.t4_43"
  hyps := []
  goal := (.iff (.var 0) (.and (.or (.var 0) (.var 1)) (.or (.var 0) (.neg (.var 1)))))
  steps := [
    .lem 83 [(.var 0), (.var 1)] [],  -- 0
    .lem 83 [(.var 0), (.neg (.var 1))] [],  -- 1
    .lem 19 [(.imp (.var 0) (.or (.var 0) (.var 1))), (.imp (.var 0) (.or (.var 0) (.neg (.var 1))))] [0, 1],  -- 2
    .lem 69 [(.var 0), (.or (.var 0) (.var 1)), (.or (.var 0) (.neg (.var 1)))] [],  -- 3
    .mp 2 3,  -- 4
    .lem 161 [(.neg (.var 0)), (.var 1)] [],  -- 5
    .lem 26 [(.var 0)] [],  -- 6
    .lem 42 [(.imp (.neg (.var 0)) (.var 1)), (.imp (.neg (.var 0)) (.neg (.var 1))), (.neg (.neg (.var 0))), (.var 0)] [5, 6],  -- 7
    .lem 40 [(.imp (.neg (.var 0)) (.var 1)), (.imp (.neg (.var 0)) (.neg (.var 1))), (.var 0)] [],  -- 8
    .mp 7 8,  -- 9
    .lem 15 [(.var 0), (.var 1)] [],  -- 10
    .lem 15 [(.var 0), (.neg (.var 1))] [],  -- 11
    .lem 19 [(.imp (.or (.var 0) (.var 1)) (.imp (.neg (.var 0)) (.var 1))), (.imp (.or (.var 0) (.neg (.var 1))) (.imp (.neg (.var 0)) (.neg (.var 1))))] [10, 11],  -- 12
    .lem 61 [(.or (.var 0) (.var 1)), (.or (.var 0) (.neg (.var 1))), (.imp (.neg (.var 0)) (.var 1)), (.imp (.neg (.var 0)) (.neg (.var 1)))] [],  -- 13
    .mp 12 13,  -- 14
    .lem 38 [(.and (.or (.var 0) (.var 1)) (.or (.var 0) (.neg (.var 1)))), (.and (.imp (.neg (.var 0)) (.var 1)) (.imp (.neg (.var 0)) (.neg (.var 1)))), (.var 0)] [14, 9],  -- 15
    .lem 20 [(.var 0), (.and (.or (.var 0) (.var 1)) (.or (.var 0) (.neg (.var 1))))] [4, 15]  -- 16
  ]

/-- 163: PM.t5_31 (schema, 3 letters, 0 premises, 9 lines) -/
def e_PM_t5_31 : Entry where
  name := "PM.t5_31"
  hyps := []
  goal := (.imp (.and (.var 2) (.imp (.var 0) (.var 1))) (.imp (.var 0) (.and (.var 1) (.var 2))))
  steps := [
    .lem 34 [(.var 2), (.imp (.var 0) (.var 1))] [],  -- 0
    .lem 16 [(.var 2), (.imp (.var 0) (.var 1))] [],  -- 1
    .lem 10 [(.var 0), (.var 2)] [],  -- 2
    .lem 38 [(.and (.var 2) (.imp (.var 0) (.var 1))), (.var 2), (.imp (.var 0) (.var 2))] [1, 2],  -- 3
    .lem 19 [(.imp (.and (.var 2) (.imp (.var 0) (.var 1))) (.imp (.var 0) (.var 1))), (.imp (.and (.var 2) (.imp (.var 0) (.var 1))) (.imp (.var 0) (.var 2)))] [0, 3],  -- 4
    .lem 69 [(.and (.var 2) (.imp (.var 0) (.var 1))), (.imp (.var 0) (.var 1)), (.imp (.var 0) (.var 2))] [],  -- 5
    .mp 4 5,  -- 6
    .lem 69 [(.var 0), (.var 1), (.var 2)] [],  -- 7
    .lem 38 [(.and (.var 2) (.imp (.var 0) (.var 1))), (.and (.imp (.var 0) (.var 1)) (.imp (.var 0) (.var 2))), (.imp (.var 0) (.and (.var 1) (.var 2)))] [6, 7]  -- 8
  ]

/-- 164: PM.t2_56 (schema, 2 letters, 0 premises, 7 lines) -/
def e_PM_t2_56 : Entry where
  name := "PM.t2_56"
  hyps := []
  goal := (.imp (.neg (.var 1)) (.imp (.or (.var 0) (.var 1)) (.var 0)))
  steps := [
    .lem 3 [(.neg (.var 1))] [],  -- 0
    .sum (.var 0) (.var 1) (.neg (.neg (.var 1))),  -- 1
    .mp 0 1,  -- 2
    .lem 11 [(.neg (.or (.var 0) (.var 1))), (.var 0), (.neg (.neg (.var 1)))] [],  -- 3
    .mp 2 3,  -- 4
    .perm (.or (.neg (.or (.var 0) (.var 1))) (.var 0)) (.neg (.neg (.var 1))),  -- 5
    .mp 4 5  -- 6
  ]

/-- 165: PM.t2_61 (schema, 2 letters, 0 premises, 6 lines) -/
def e_PM_t2_61 : Entry where
  name := "PM.t2_61"
  hyps := []
  goal := (.imp (.imp (.var 0) (.var 1)) (.imp (.imp (.neg (.var 0)) (.var 1)) (.var 1)))
  steps := [
    .lem 51 [(.var 0), (.var 1)] [],  -- 0
    .lem 6 [(.or (.neg (.neg (.var 0))) (.var 1)), (.or (.neg (.var 0)) (.var 1)), (.var 1)] [],  -- 1
    .mp 0 1,  -- 2
    .lem 6 [(.or (.neg (.var 0)) (.var 1)), (.or (.neg (.neg (.var 0))) (.var 1)), (.var 1)] [],  -- 3
    .mp 2 3,  -- 4
    .mp 4 1  -- 5
  ]

/-- 166: PM.t4_83 (schema, 2 letters, 0 premises, 9 lines) -/
def e_PM_t4_83 : Entry where
  name := "PM.t4_83"
  hyps := []
  goal := (.iff (.and (.imp (.var 0) (.var 1)) (.imp (.neg (.var 0)) (.var 1))) (.var 1))
  steps := [
    .lem 165 [(.var 0), (.var 1)] [],  -- 0
    .lem 40 [(.imp (.var 0) (.var 1)), (.imp (.neg (.var 0)) (.var 1)), (.var 1)] [],  -- 1
    .mp 0 1,  -- 2
    .lem 10 [(.var 0), (.var 1)] [],  -- 3
    .lem 10 [(.neg (.var 0)), (.var 1)] [],  -- 4
    .lem 19 [(.imp (.var 1) (.imp (.var 0) (.var 1))), (.imp (.var 1) (.imp (.neg (.var 0)) (.var 1)))] [3, 4],  -- 5
    .lem 69 [(.var 1), (.imp (.var 0) (.var 1)), (.imp (.neg (.var 0)) (.var 1))] [],  -- 6
    .mp 5 6,  -- 7
    .lem 20 [(.and (.imp (.var 0) (.var 1)) (.imp (.neg (.var 0)) (.var 1))), (.var 1)] [2, 7]  -- 8
  ]

/-- 167: PM.t4_44 (schema, 2 letters, 0 premises, 7 lines) -/
def e_PM_t4_44 : Entry where
  name := "PM.t4_44"
  hyps := []
  goal := (.iff (.var 0) (.or (.var 0) (.and (.var 0) (.var 1))))
  steps := [
    .lem 83 [(.var 0), (.and (.var 0) (.var 1))] [],  -- 0
    .lem 1 [(.var 0)] [],  -- 1
    .lem 16 [(.var 0), (.var 1)] [],  -- 2
    .lem 19 [(.imp (.var 0) (.var 0)), (.imp (.and (.var 0) (.var 1)) (.var 0))] [1, 2],  -- 3
    .lem 100 [(.var 0), (.var 0), (.and (.var 0) (.var 1))] [],  -- 4
    .mp 3 4,  -- 5
    .lem 20 [(.var 0), (.or (.var 0) (.and (.var 0) (.var 1)))] [0, 5]  -- 6
  ]

/-- 168: PM.sylUnder (rule, 4 letters, 1 premise, 3 lines) -/
def e_PM_sylUnder : Entry where
  name := "PM.sylUnder"
  hyps := [(.imp (.var 0) (.imp (.var 1) (.var 2)))]
  goal := (.imp (.var 0) (.imp (.imp (.var 3) (.var 1)) (.imp (.var 3) (.var 2))))
  steps := [
    .hyp 0,  -- 0
    .lem 0 [(.var 3), (.var 1), (.var 2)] [],  -- 1
    .lem 38 [(.var 0), (.imp (.var 1) (.var 2)), (.imp (.imp (.var 3) (.var 1)) (.imp (.var 3) (.var 2)))] [0, 1]  -- 2
  ]

/-- 169: PM.t5_5 (schema, 2 letters, 0 premises, 9 lines) -/
def e_PM_t5_5 : Entry where
  name := "PM.t5_5"
  hyps := []
  goal := (.imp (.var 0) (.iff (.imp (.var 0) (.var 1)) (.var 1)))
  steps := [
    .lem 80 [(.var 0), (.var 1)] [],  -- 0
    .lem 39 [(.var 0), (.imp (.var 0) (.var 1)), (.var 1)] [],  -- 1
    .mp 0 1,  -- 2
    .lem 10 [(.var 0), (.var 1)] [],  -- 3
    .lem 10 [(.var 0), (.imp (.var 1) (.imp (.var 0) (.var 1)))] [],  -- 4
    .mp 3 4,  -- 5
    .lem 19 [(.imp (.var 0) (.imp (.imp (.var 0) (.var 1)) (.var 1))), (.imp (.var 0) (.imp (.var 1) (.imp (.var 0) (.var 1))))] [2, 5],  -- 6
    .lem 69 [(.var 0), (.imp (.imp (.var 0) (.var 1)) (.var 1)), (.imp (.var 1) (.imp (.var 0) (.var 1)))] [],  -- 7
    .mp 6 7  -- 8
  ]

/-- 170: PM.t4_33 (schema, 3 letters, 0 premises, 9 lines) -/
def e_PM_t4_33 : Entry where
  name := "PM.t4_33"
  hyps := []
  goal := (.iff (.or (.or (.var 0) (.var 1)) (.var 2)) (.or (.var 0) (.or (.var 1) (.var 2))))
  steps := [
    .lem 11 [(.var 0), (.var 1), (.var 2)] [],  -- 0
    .lem 8 [(.var 0), (.var 1), (.var 2)] [],  -- 1
    .lem 9 [(.or (.neg (.or (.or (.var 0) (.var 1)) (.var 2))) (.or (.var 0) (.or (.var 1) (.var 2)))), (.or (.neg (.or (.var 0) (.or (.var 1) (.var 2)))) (.or (.or (.var 0) (.var 1)) (.var 2)))] [],  -- 2
    .mp 1 2,  -- 3
    .mp 0 3,  -- 4
    .add (.neg (.or (.neg (.or (.neg (.or (.or (.var 0) (.var 1)) (.var 2))) (.or (.var 0) (.or (.var 1) (.var 2))))) (.neg (.or (.neg (.or (.var 0) (.or (.var 1) (.var 2)))) (.or (.or (.var 0) (.var 1)) (.var 2)))))) (.neg (.or (.neg (.or (.neg (.or (.or (.var 0) (.var 1)) (.var 2))) (.or (.var 0) (.or (.var 1) (.var 2))))) (.neg (.or (.neg (.or (.var 0) (.or (.var 1) (.var 2)))) (.or (.or (.var 0) (.var 1)) (.var 2)))))),  -- 5
    .mp 4 5,  -- 6
    .taut (.neg (.or (.neg (.or (.neg (.or (.or (.var 0) (.var 1)) (.var 2))) (.or (.var 0) (.or (.var 1) (.var 2))))) (.neg (.or (.neg (.or (.var 0) (.or (.var 1) (.var 2)))) (.or (.or (.var 0) (.var 1)) (.var 2)))))),  -- 7
    .mp 6 7  -- 8
  ]

/-- 171: PM.t5_62 (schema, 2 letters, 0 premises, 9 lines) -/
def e_PM_t5_62 : Entry where
  name := "PM.t5_62"
  hyps := []
  goal := (.iff (.or (.and (.var 0) (.var 1)) (.neg (.var 1))) (.or (.var 0) (.neg (.var 1))))
  steps := [
    .lem 52 [(.var 0), (.neg (.var 1))] [],  -- 0
    .lem 155 [(.var 0), (.neg (.var 1))] [],  -- 1
    .lem 9 [(.or (.neg (.or (.neg (.or (.neg (.var 0)) (.neg (.var 1)))) (.neg (.var 1)))) (.or (.var 0) (.neg (.var 1)))), (.or (.neg (.or (.var 0) (.neg (.var 1)))) (.or (.neg (.or (.neg (.var 0)) (.neg (.var 1)))) (.neg (.var 1))))] [],  -- 2
    .mp 1 2,  -- 3
    .mp 0 3,  -- 4
    .add (.neg (.or (.neg (.or (.neg (.or (.neg (.or (.neg (.var 0)) (.neg (.var 1)))) (.neg (.var 1)))) (.or (.var 0) (.neg (.var 1))))) (.neg (.or (.neg (.or (.var 0) (.neg (.var 1)))) (.or (.neg (.or (.neg (.var 0)) (.neg (.var 1)))) (.neg (.var 1))))))) (.neg (.or (.neg (.or (.neg (.or (.neg (.or (.neg (.var 0)) (.neg (.var 1)))) (.neg (.var 1)))) (.or (.var 0) (.neg (.var 1))))) (.neg (.or (.neg (.or (.var 0) (.neg (.var 1)))) (.or (.neg (.or (.neg (.var 0)) (.neg (.var 1)))) (.neg (.var 1))))))),  -- 5
    .mp 4 5,  -- 6
    .taut (.neg (.or (.neg (.or (.neg (.or (.neg (.or (.neg (.var 0)) (.neg (.var 1)))) (.neg (.var 1)))) (.or (.var 0) (.neg (.var 1))))) (.neg (.or (.neg (.or (.var 0) (.neg (.var 1)))) (.or (.neg (.or (.neg (.var 0)) (.neg (.var 1)))) (.neg (.var 1))))))),  -- 7
    .mp 6 7  -- 8
  ]

/-- 172: PM.t5_36 (schema, 2 letters, 0 premises, 25 lines) -/
def e_PM_t5_36 : Entry where
  name := "PM.t5_36"
  hyps := []
  goal := (.iff (.and (.var 0) (.iff (.var 0) (.var 1))) (.and (.var 1) (.iff (.var 0) (.var 1))))
  steps := [
    .lem 16 [(.var 0), (.iff (.var 0) (.var 1))] [],  -- 0
    .lem 34 [(.var 0), (.iff (.var 0) (.var 1))] [],  -- 1
    .lem 16 [(.imp (.var 0) (.var 1)), (.imp (.var 1) (.var 0))] [],  -- 2
    .lem 38 [(.and (.var 0) (.iff (.var 0) (.var 1))), (.iff (.var 0) (.var 1)), (.imp (.var 0) (.var 1))] [1, 2],  -- 3
    .lem 19 [(.imp (.and (.var 0) (.iff (.var 0) (.var 1))) (.var 0)), (.imp (.and (.var 0) (.iff (.var 0) (.var 1))) (.imp (.var 0) (.var 1)))] [0, 3],  -- 4
    .lem 69 [(.and (.var 0) (.iff (.var 0) (.var 1))), (.var 0), (.imp (.var 0) (.var 1))] [],  -- 5
    .mp 4 5,  -- 6
    .lem 80 [(.var 0), (.var 1)] [],  -- 7
    .lem 38 [(.and (.var 0) (.iff (.var 0) (.var 1))), (.and (.var 0) (.imp (.var 0) (.var 1))), (.var 1)] [6, 7],  -- 8
    .lem 19 [(.imp (.and (.var 0) (.iff (.var 0) (.var 1))) (.var 1)), (.imp (.and (.var 0) (.iff (.var 0) (.var 1))) (.iff (.var 0) (.var 1)))] [8, 1],  -- 9
    .lem 69 [(.and (.var 0) (.iff (.var 0) (.var 1))), (.var 1), (.iff (.var 0) (.var 1))] [],  -- 10
    .mp 9 10,  -- 11
    .lem 16 [(.var 1), (.iff (.var 0) (.var 1))] [],  -- 12
    .lem 34 [(.var 1), (.iff (.var 0) (.var 1))] [],  -- 13
    .lem 34 [(.imp (.var 0) (.var 1)), (.imp (.var 1) (.var 0))] [],  -- 14
    .lem 38 [(.and (.var 1) (.iff (.var 0) (.var 1))), (.iff (.var 0) (.var 1)), (.imp (.var 1) (.var 0))] [13, 14],  -- 15
    .lem 19 [(.imp (.and (.var 1) (.iff (.var 0) (.var 1))) (.var 1)), (.imp (.and (.var 1) (.iff (.var 0) (.var 1))) (.imp (.var 1) (.var 0)))] [12, 15],  -- 16
    .lem 69 [(.and (.var 1) (.iff (.var 0) (.var 1))), (.var 1), (.imp (.var 1) (.var 0))] [],  -- 17
    .mp 16 17,  -- 18
    .lem 80 [(.var 1), (.var 0)] [],  -- 19
    .lem 38 [(.and (.var 1) (.iff (.var 0) (.var 1))), (.and (.var 1) (.imp (.var 1) (.var 0))), (.var 0)] [18, 19],  -- 20
    .lem 19 [(.imp (.and (.var 1) (.iff (.var 0) (.var 1))) (.var 0)), (.imp (.and (.var 1) (.iff (.var 0) (.var 1))) (.iff (.var 0) (.var 1)))] [20, 13],  -- 21
    .lem 69 [(.and (.var 1) (.iff (.var 0) (.var 1))), (.var 0), (.iff (.var 0) (.var 1))] [],  -- 22
    .mp 21 22,  -- 23
    .lem 20 [(.and (.var 0) (.iff (.var 0) (.var 1))), (.and (.var 1) (.iff (.var 0) (.var 1)))] [11, 23]  -- 24
  ]

/-- 173: PM.t5_63 (schema, 2 letters, 0 premises, 29 lines) -/
def e_PM_t5_63 : Entry where
  name := "PM.t5_63"
  hyps := []
  goal := (.iff (.or (.var 0) (.var 1)) (.or (.var 0) (.and (.neg (.var 0)) (.var 1))))
  steps := [
    .lem 102 [(.var 0), (.var 1)] [],  -- 0
    .lem 43 [(.var 0)] [],  -- 1
    .lem 18 [(.var 0), (.neg (.neg (.var 0)))] [1],  -- 2
    .sum (.var 1) (.var 0) (.neg (.neg (.var 0))),  -- 3
    .mp 2 3,  -- 4
    .lem 36 [(.var 0), (.neg (.neg (.var 0)))] [1],  -- 5
    .sum (.var 1) (.neg (.neg (.var 0))) (.var 0),  -- 6
    .mp 5 6,  -- 7
    .lem 20 [(.or (.var 1) (.var 0)), (.or (.var 1) (.neg (.neg (.var 0))))] [4, 7],  -- 8
    .lem 171 [(.var 1), (.neg (.var 0))] [],  -- 9
    .lem 48 [(.or (.and (.var 1) (.neg (.var 0))) (.neg (.neg (.var 0)))), (.or (.var 1) (.neg (.neg (.var 0))))] [9],  -- 10
    .sum (.and (.var 1) (.neg (.var 0))) (.neg (.neg (.var 0))) (.var 0),  -- 11
    .mp 5 11,  -- 12
    .sum (.and (.var 1) (.neg (.var 0))) (.var 0) (.neg (.neg (.var 0))),  -- 13
    .mp 2 13,  -- 14
    .lem 20 [(.or (.and (.var 1) (.neg (.var 0))) (.neg (.neg (.var 0)))), (.or (.and (.var 1) (.neg (.var 0))) (.var 0))] [12, 14],  -- 15
    .lem 102 [(.and (.var 1) (.neg (.var 0))), (.var 0)] [],  -- 16
    .lem 32 [(.var 1), (.neg (.var 0))] [],  -- 17
    .sum (.var 0) (.and (.var 1) (.neg (.var 0))) (.and (.neg (.var 0)) (.var 1)),  -- 18
    .mp 17 18,  -- 19
    .lem 32 [(.neg (.var 0)), (.var 1)] [],  -- 20
    .sum (.var 0) (.and (.neg (.var 0)) (.var 1)) (.and (.var 1) (.neg (.var 0))),  -- 21
    .mp 20 21,  -- 22
    .lem 20 [(.or (.var 0) (.and (.var 1) (.neg (.var 0)))), (.or (.var 0) (.and (.neg (.var 0)) (.var 1)))] [19, 22],  -- 23
    .lem 63 [(.or (.var 0) (.var 1)), (.or (.var 1) (.var 0)), (.or (.var 1) (.neg (.neg (.var 0))))] [0, 8],  -- 24
    .lem 63 [(.or (.var 0) (.var 1)), (.or (.var 1) (.neg (.neg (.var 0)))), (.or (.and (.var 1) (.neg (.var 0))) (.neg (.neg (.var 0))))] [24, 10],  -- 25
    .lem 63 [(.or (.var 0) (.var 1)), (.or (.and (.var 1) (.neg (.var 0))) (.neg (.neg (.var 0)))), (.or (.and (.var 1) (.neg (.var 0))) (.var 0))] [25, 15],  -- 26
    .lem 63 [(.or (.var 0) (.var 1)), (.or (.and (.var 1) (.neg (.var 0))) (.var 0)), (.or (.var 0) (.and (.var 1) (.neg (.var 0))))] [26, 16],  -- 27
    .lem 63 [(.or (.var 0) (.var 1)), (.or (.var 0) (.and (.var 1) (.neg (.var 0)))), (.or (.var 0) (.and (.neg (.var 0)) (.var 1)))] [27, 23]  -- 28
  ]

/-- 174: PM.t4_67 (schema, 2 letters, 0 premises, 7 lines) -/
def e_PM_t4_67 : Entry where
  name := "PM.t4_67"
  hyps := []
  goal := (.iff (.neg (.imp (.neg (.var 0)) (.neg (.var 1)))) (.and (.neg (.var 0)) (.var 1)))
  steps := [
    .lem 85 [(.neg (.or (.neg (.neg (.var 0))) (.neg (.var 1))))] [],  -- 0
    .lem 1 [(.neg (.or (.neg (.or (.neg (.neg (.or (.neg (.neg (.var 0))) (.neg (.var 1))))) (.neg (.or (.neg (.neg (.var 0))) (.neg (.var 1)))))) (.neg (.or (.neg (.neg (.or (.neg (.neg (.var 0))) (.neg (.var 1))))) (.neg (.or (.neg (.neg (.var 0))) (.neg (.var 1))))))))] [],  -- 1
    .mp 0 1,  -- 2
    .add (.neg (.or (.neg (.or (.neg (.neg (.or (.neg (.neg (.var 0))) (.neg (.var 1))))) (.neg (.or (.neg (.neg (.var 0))) (.neg (.var 1)))))) (.neg (.or (.neg (.neg (.or (.neg (.neg (.var 0))) (.neg (.var 1))))) (.neg (.or (.neg (.neg (.var 0))) (.neg (.var 1)))))))) (.neg (.or (.neg (.or (.neg (.neg (.or (.neg (.neg (.var 0))) (.neg (.var 1))))) (.neg (.or (.neg (.neg (.var 0))) (.neg (.var 1)))))) (.neg (.or (.neg (.neg (.or (.neg (.neg (.var 0))) (.neg (.var 1))))) (.neg (.or (.neg (.neg (.var 0))) (.neg (.var 1)))))))),  -- 3
    .mp 2 3,  -- 4
    .taut (.neg (.or (.neg (.or (.neg (.neg (.or (.neg (.neg (.var 0))) (.neg (.var 1))))) (.neg (.or (.neg (.neg (.var 0))) (.neg (.var 1)))))) (.neg (.or (.neg (.neg (.or (.neg (.neg (.var 0))) (.neg (.var 1))))) (.neg (.or (.neg (.neg (.var 0))) (.neg (.var 1)))))))),  -- 5
    .mp 4 5  -- 6
  ]

/-- 175: PM.t4_65 (schema, 2 letters, 0 premises, 7 lines) -/
def e_PM_t4_65 : Entry where
  name := "PM.t4_65"
  hyps := []
  goal := (.iff (.neg (.imp (.neg (.var 0)) (.var 1))) (.and (.neg (.var 0)) (.neg (.var 1))))
  steps := [
    .lem 125 [(.var 0), (.var 1)] [],  -- 0
    .lem 62 [(.imp (.neg (.var 0)) (.var 1)), (.or (.var 0) (.var 1))] [],  -- 1
    .lem 18 [(.iff (.imp (.neg (.var 0)) (.var 1)) (.or (.var 0) (.var 1))), (.iff (.neg (.imp (.neg (.var 0)) (.var 1))) (.neg (.or (.var 0) (.var 1))))] [1],  -- 2
    .mp 0 2,  -- 3
    .lem 131 [(.var 0), (.var 1)] [],  -- 4
    .lem 48 [(.and (.neg (.var 0)) (.neg (.var 1))), (.neg (.or (.var 0) (.var 1)))] [4],  -- 5
    .lem 63 [(.neg (.imp (.neg (.var 0)) (.var 1))), (.neg (.or (.var 0) (.var 1))), (.and (.neg (.var 0)) (.neg (.var 1)))] [3, 5]  -- 6
  ]

/-- 176: PM.t3_41 (schema, 3 letters, 0 premises, 3 lines) -/
def e_PM_t3_41 : Entry where
  name := "PM.t3_41"
  hyps := []
  goal := (.imp (.imp (.var 0) (.var 2)) (.imp (.and (.var 0) (.var 1)) (.var 2)))
  steps := [
    .lem 16 [(.var 0), (.var 1)] [],  -- 0
    .lem 7 [(.neg (.or (.neg (.var 0)) (.neg (.var 1)))), (.var 0), (.var 2)] [],  -- 1
    .mp 0 1  -- 2
  ]

/-- 177: PM.t5_53 (schema, 4 letters, 0 premises, 7 lines) -/
def e_PM_t5_53 : Entry where
  name := "PM.t5_53"
  hyps := []
  goal := (.iff (.imp (.or (.or (.var 0) (.var 1)) (.var 2)) (.var 3)) (.and (.and (.imp (.var 0) (.var 3)) (.imp (.var 1) (.var 3))) (.imp (.var 2) (.var 3))))
  steps := [
    .lem 101 [(.var 3), (.or (.var 0) (.var 1)), (.var 2)] [],  -- 0
    .lem 48 [(.and (.imp (.or (.var 0) (.var 1)) (.var 3)) (.imp (.var 2) (.var 3))), (.imp (.or (.or (.var 0) (.var 1)) (.var 2)) (.var 3))] [0],  -- 1
    .lem 101 [(.var 3), (.var 0), (.var 1)] [],  -- 2
    .lem 48 [(.and (.imp (.var 0) (.var 3)) (.imp (.var 1) (.var 3))), (.imp (.or (.var 0) (.var 1)) (.var 3))] [2],  -- 3
    .lem 88 [(.imp (.or (.var 0) (.var 1)) (.var 3)), (.and (.imp (.var 0) (.var 3)) (.imp (.var 1) (.var 3))), (.imp (.var 2) (.var 3))] [],  -- 4
    .mp 3 4,  -- 5
    .lem 63 [(.imp (.or (.or (.var 0) (.var 1)) (.var 2)) (.var 3)), (.and (.imp (.or (.var 0) (.var 1)) (.var 3)) (.imp (.var 2) (.var 3))), (.and (.and (.imp (.var 0) (.var 3)) (.imp (.var 1) (.var 3))) (.imp (.var 2) (.var 3)))] [1, 5]  -- 6
  ]

/-- 178: PM.t5_41 (schema, 3 letters, 0 premises, 3 lines) -/
def e_PM_t5_41 : Entry where
  name := "PM.t5_41"
  hyps := []
  goal := (.iff (.imp (.imp (.var 0) (.var 1)) (.imp (.var 0) (.var 2))) (.imp (.var 0) (.imp (.var 1) (.var 2))))
  steps := [
    .lem 141 [(.var 0), (.var 1), (.var 2)] [],  -- 0
    .lem 68 [(.var 0), (.var 1), (.var 2)] [],  -- 1
    .lem 20 [(.imp (.imp (.var 0) (.var 1)) (.imp (.var 0) (.var 2))), (.imp (.var 0) (.imp (.var 1) (.var 2)))] [0, 1]  -- 2
  ]

/-- 179: PM.t5_21 (schema, 2 letters, 0 premises, 4 lines) -/
def e_PM_t5_21 : Entry where
  name := "PM.t5_21"
  hyps := []
  goal := (.imp (.and (.neg (.var 0)) (.neg (.var 1))) (.iff (.var 0) (.var 1)))
  steps := [
    .lem 110 [(.neg (.var 0)), (.neg (.var 1))] [],  -- 0
    .lem 62 [(.var 0), (.var 1)] [],  -- 1
    .lem 36 [(.iff (.var 0) (.var 1)), (.iff (.neg (.var 0)) (.neg (.var 1)))] [1],  -- 2
    .lem 38 [(.and (.neg (.var 0)) (.neg (.var 1))), (.iff (.neg (.var 0)) (.neg (.var 1))), (.iff (.var 0) (.var 1))] [0, 2]  -- 3
  ]

/-- 180: PM.t4_63 (schema, 2 letters, 0 premises, 1 line) -/
def e_PM_t4_63 : Entry where
  name := "PM.t4_63"
  hyps := []
  goal := (.iff (.neg (.imp (.var 0) (.neg (.var 1)))) (.and (.var 0) (.var 1)))
  steps := [
    .lem 113 [(.var 0), (.var 1)] []  -- 0
  ]

/-- 181: PM.t5_42 (schema, 3 letters, 0 premises, 8 lines) -/
def e_PM_t5_42 : Entry where
  name := "PM.t5_42"
  hyps := []
  goal := (.iff (.imp (.var 0) (.imp (.var 1) (.var 2))) (.imp (.var 0) (.imp (.var 1) (.and (.var 0) (.var 2)))))
  steps := [
    .lem 133 [(.var 0), (.var 1), (.var 2)] [],  -- 0
    .lem 149 [(.iff (.imp (.and (.var 0) (.var 1)) (.var 2)) (.imp (.var 0) (.imp (.var 1) (.var 2)))), (.iff (.imp (.var 0) (.imp (.var 1) (.var 2))) (.imp (.var 1) (.imp (.var 0) (.var 2)))), (.iff (.imp (.var 1) (.imp (.var 0) (.var 2))) (.imp (.and (.var 1) (.var 0)) (.var 2)))] [0],  -- 1
    .lem 48 [(.imp (.and (.var 0) (.var 1)) (.var 2)), (.imp (.var 0) (.imp (.var 1) (.var 2)))] [1],  -- 2
    .lem 73 [(.var 0), (.var 1), (.var 2)] [],  -- 3
    .lem 63 [(.imp (.var 0) (.imp (.var 1) (.var 2))), (.imp (.and (.var 0) (.var 1)) (.var 2)), (.imp (.and (.var 0) (.var 1)) (.and (.var 0) (.var 2)))] [2, 3],  -- 4
    .lem 133 [(.var 0), (.var 1), (.and (.var 0) (.var 2))] [],  -- 5
    .lem 149 [(.iff (.imp (.and (.var 0) (.var 1)) (.and (.var 0) (.var 2))) (.imp (.var 0) (.imp (.var 1) (.and (.var 0) (.var 2))))), (.iff (.imp (.var 0) (.imp (.var 1) (.and (.var 0) (.var 2)))) (.imp (.var 1) (.imp (.var 0) (.and (.var 0) (.var 2))))), (.iff (.imp (.var 1) (.imp (.var 0) (.and (.var 0) (.var 2)))) (.imp (.and (.var 1) (.var 0)) (.and (.var 0) (.var 2))))] [5],  -- 6
    .lem 63 [(.imp (.var 0) (.imp (.var 1) (.var 2))), (.imp (.and (.var 0) (.var 1)) (.and (.var 0) (.var 2))), (.imp (.var 0) (.imp (.var 1) (.and (.var 0) (.var 2))))] [4, 6]  -- 7
  ]

/-- 182: PM.t3_34 (schema, 3 letters, 0 premises, 3 lines) -/
def e_PM_t3_34 : Entry where
  name := "PM.t3_34"
  hyps := []
  goal := (.imp (.and (.imp (.var 1) (.var 2)) (.imp (.var 0) (.var 1))) (.imp (.var 0) (.var 2)))
  steps := [
    .lem 0 [(.var 0), (.var 1), (.var 2)] [],  -- 0
    .lem 40 [(.or (.neg (.var 1)) (.var 2)), (.or (.neg (.var 0)) (.var 1)), (.or (.neg (.var 0)) (.var 2))] [],  -- 1
    .mp 0 1  -- 2
  ]

/-- 183: PM.link2 (rule, 3 letters, 1 premise, 3 lines) -/
def e_PM_link2 : Entry where
  name := "PM.link2"
  hyps := [(.and (.and (.var 0) (.var 1)) (.var 2))]
  goal := (.var 1)
  steps := [
    .hyp 0,  -- 0
    .lem 17 [(.and (.var 0) (.var 1)), (.var 2)] [0],  -- 1
    .lem 35 [(.var 0), (.var 1)] [1]  -- 2
  ]

/-- 184: PM.t4_45 (schema, 2 letters, 0 premises, 7 lines) -/
def e_PM_t4_45 : Entry where
  name := "PM.t4_45"
  hyps := []
  goal := (.iff (.var 0) (.and (.var 0) (.or (.var 0) (.var 1))))
  steps := [
    .lem 1 [(.var 0)] [],  -- 0
    .lem 83 [(.var 0), (.var 1)] [],  -- 1
    .lem 19 [(.imp (.var 0) (.var 0)), (.imp (.var 0) (.or (.var 0) (.var 1)))] [0, 1],  -- 2
    .lem 69 [(.var 0), (.var 0), (.or (.var 0) (.var 1))] [],  -- 3
    .mp 2 3,  -- 4
    .lem 16 [(.var 0), (.or (.var 0) (.var 1))] [],  -- 5
    .lem 20 [(.var 0), (.and (.var 0) (.or (.var 0) (.var 1)))] [4, 5]  -- 6
  ]

/-- 185: PM.t2_41 (schema, 2 letters, 0 premises, 7 lines) -/
def e_PM_t2_41 : Entry where
  name := "PM.t2_41"
  hyps := []
  goal := (.imp (.or (.var 1) (.or (.var 0) (.var 1))) (.or (.var 0) (.var 1)))
  steps := [
    .assoc (.var 1) (.var 0) (.var 1),  -- 0
    .taut (.var 1),  -- 1
    .sum (.var 0) (.or (.var 1) (.var 1)) (.var 1),  -- 2
    .mp 1 2,  -- 3
    .sum (.neg (.or (.var 1) (.or (.var 0) (.var 1)))) (.or (.var 0) (.or (.var 1) (.var 1))) (.or (.var 0) (.var 1)),  -- 4
    .mp 3 4,  -- 5
    .mp 0 5  -- 6
  ]

/-- 186: PM.t5_14 (schema, 3 letters, 0 premises, 7 lines) -/
def e_PM_t5_14 : Entry where
  name := "PM.t5_14"
  hyps := []
  goal := (.or (.imp (.var 0) (.var 1)) (.imp (.var 1) (.var 2)))
  steps := [
    .add (.neg (.var 0)) (.var 1),  -- 0
    .lem 83 [(.or (.neg (.var 1)) (.or (.neg (.var 0)) (.var 1))), (.var 2)] [],  -- 1
    .mp 0 1,  -- 2
    .lem 8 [(.neg (.var 1)), (.or (.neg (.var 0)) (.var 1)), (.var 2)] [],  -- 3
    .mp 2 3,  -- 4
    .assoc (.neg (.var 1)) (.or (.neg (.var 0)) (.var 1)) (.var 2),  -- 5
    .mp 4 5  -- 6
  ]

/-- 187: PM.t2_07 (schema, 1 letter, 0 premises, 1 line) -/
def e_PM_t2_07 : Entry where
  name := "PM.t2_07"
  hyps := []
  goal := (.imp (.var 0) (.or (.var 0) (.var 0)))
  steps := [
    .add (.var 0) (.var 0)  -- 0
  ]

/-- 188: PM.t5_25 (schema, 2 letters, 0 premises, 9 lines) -/
def e_PM_t5_25 : Entry where
  name := "PM.t5_25"
  hyps := []
  goal := (.iff (.or (.var 0) (.var 1)) (.imp (.imp (.var 0) (.var 1)) (.var 1)))
  steps := [
    .lem 155 [(.var 0), (.var 1)] [],  -- 0
    .lem 52 [(.var 0), (.var 1)] [],  -- 1
    .lem 9 [(.or (.neg (.or (.var 0) (.var 1))) (.or (.neg (.or (.neg (.var 0)) (.var 1))) (.var 1))), (.or (.neg (.or (.neg (.or (.neg (.var 0)) (.var 1))) (.var 1))) (.or (.var 0) (.var 1)))] [],  -- 2
    .mp 1 2,  -- 3
    .mp 0 3,  -- 4
    .add (.neg (.or (.neg (.or (.neg (.or (.var 0) (.var 1))) (.or (.neg (.or (.neg (.var 0)) (.var 1))) (.var 1)))) (.neg (.or (.neg (.or (.neg (.or (.neg (.var 0)) (.var 1))) (.var 1))) (.or (.var 0) (.var 1)))))) (.neg (.or (.neg (.or (.neg (.or (.var 0) (.var 1))) (.or (.neg (.or (.neg (.var 0)) (.var 1))) (.var 1)))) (.neg (.or (.neg (.or (.neg (.or (.neg (.var 0)) (.var 1))) (.var 1))) (.or (.var 0) (.var 1)))))),  -- 5
    .mp 4 5,  -- 6
    .taut (.neg (.or (.neg (.or (.neg (.or (.var 0) (.var 1))) (.or (.neg (.or (.neg (.var 0)) (.var 1))) (.var 1)))) (.neg (.or (.neg (.or (.neg (.or (.neg (.var 0)) (.var 1))) (.var 1))) (.or (.var 0) (.var 1)))))),  -- 7
    .mp 6 7  -- 8
  ]

/-- 189: PM.t5_4 (schema, 2 letters, 0 premises, 9 lines) -/
def e_PM_t5_4 : Entry where
  name := "PM.t5_4"
  hyps := []
  goal := (.iff (.imp (.var 0) (.imp (.var 0) (.var 1))) (.imp (.var 0) (.var 1)))
  steps := [
    .add (.neg (.var 0)) (.or (.neg (.var 0)) (.var 1)),  -- 0
    .lem 118 [(.neg (.var 0)), (.var 1)] [],  -- 1
    .lem 9 [(.or (.neg (.or (.neg (.var 0)) (.or (.neg (.var 0)) (.var 1)))) (.or (.neg (.var 0)) (.var 1))), (.or (.neg (.or (.neg (.var 0)) (.var 1))) (.or (.neg (.var 0)) (.or (.neg (.var 0)) (.var 1))))] [],  -- 2
    .mp 1 2,  -- 3
    .mp 0 3,  -- 4
    .add (.neg (.or (.neg (.or (.neg (.or (.neg (.var 0)) (.or (.neg (.var 0)) (.var 1)))) (.or (.neg (.var 0)) (.var 1)))) (.neg (.or (.neg (.or (.neg (.var 0)) (.var 1))) (.or (.neg (.var 0)) (.or (.neg (.var 0)) (.var 1))))))) (.neg (.or (.neg (.or (.neg (.or (.neg (.var 0)) (.or (.neg (.var 0)) (.var 1)))) (.or (.neg (.var 0)) (.var 1)))) (.neg (.or (.neg (.or (.neg (.var 0)) (.var 1))) (.or (.neg (.var 0)) (.or (.neg (.var 0)) (.var 1))))))),  -- 5
    .mp 4 5,  -- 6
    .taut (.neg (.or (.neg (.or (.neg (.or (.neg (.var 0)) (.or (.neg (.var 0)) (.var 1)))) (.or (.neg (.var 0)) (.var 1)))) (.neg (.or (.neg (.or (.neg (.var 0)) (.var 1))) (.or (.neg (.var 0)) (.or (.neg (.var 0)) (.var 1))))))),  -- 7
    .mp 6 7  -- 8
  ]

/-- 190: PM.t4_66 (schema, 2 letters, 0 premises, 1 line) -/
def e_PM_t4_66 : Entry where
  name := "PM.t4_66"
  hyps := []
  goal := (.iff (.imp (.neg (.var 0)) (.neg (.var 1))) (.or (.var 0) (.neg (.var 1))))
  steps := [
    .lem 125 [(.var 0), (.neg (.var 1))] []  -- 0
  ]

/-- 191: PM.t2_69 (schema, 2 letters, 0 premises, 5 lines) -/
def e_PM_t2_69 : Entry where
  name := "PM.t2_69"
  hyps := []
  goal := (.imp (.imp (.imp (.var 0) (.var 1)) (.var 1)) (.imp (.imp (.var 1) (.var 0)) (.var 0)))
  steps := [
    .lem 155 [(.var 0), (.var 1)] [],  -- 0
    .perm (.var 0) (.var 1),  -- 1
    .lem 38 [(.imp (.imp (.var 0) (.var 1)) (.var 1)), (.or (.var 0) (.var 1)), (.or (.var 1) (.var 0))] [0, 1],  -- 2
    .lem 52 [(.var 1), (.var 0)] [],  -- 3
    .lem 38 [(.imp (.imp (.var 0) (.var 1)) (.var 1)), (.or (.var 1) (.var 0)), (.imp (.imp (.var 1) (.var 0)) (.var 0))] [2, 3]  -- 4
  ]

/-- 192: PM.t4_82 (schema, 2 letters, 0 premises, 9 lines) -/
def e_PM_t4_82 : Entry where
  name := "PM.t4_82"
  hyps := []
  goal := (.iff (.and (.imp (.var 0) (.var 1)) (.imp (.var 0) (.neg (.var 1)))) (.neg (.var 0)))
  steps := [
    .lem 161 [(.var 0), (.var 1)] [],  -- 0
    .lem 40 [(.imp (.var 0) (.var 1)), (.imp (.var 0) (.neg (.var 1))), (.neg (.var 0))] [],  -- 1
    .mp 0 1,  -- 2
    .lem 84 [(.var 0), (.var 1)] [],  -- 3
    .lem 84 [(.var 0), (.neg (.var 1))] [],  -- 4
    .lem 19 [(.imp (.neg (.var 0)) (.imp (.var 0) (.var 1))), (.imp (.neg (.var 0)) (.imp (.var 0) (.neg (.var 1))))] [3, 4],  -- 5
    .lem 69 [(.neg (.var 0)), (.imp (.var 0) (.var 1)), (.imp (.var 0) (.neg (.var 1)))] [],  -- 6
    .mp 5 6,  -- 7
    .lem 20 [(.and (.imp (.var 0) (.var 1)) (.imp (.var 0) (.neg (.var 1)))), (.neg (.var 0))] [2, 7]  -- 8
  ]

/-- The library, in order: entry k may refer only to entries before it. -/
def lib : List Entry := [
  e_PM_t2_05,
  e_PM_t2_08,
  e_PM_t2_1,
  e_PM_t2_11,
  e_PM_t3_12,
  e_PM_t2_3,
  e_PM_t2_04,
  e_PM_t2_06,
  e_PM_t2_32,
  e_PM_t3_2,
  e_PM_t2_02,
  e_PM_t2_31,
  e_PM_t2_12,
  e_PM_t2_37,
  e_PM_t2_38,
  e_PM_t2_53,
  e_PM_t3_26,
  e_PM_andE1h,
  e_PM_iffMph,
  e_PM_andIh,
  e_PM_iffIh,
  e_PM_sylAnt,
  e_PM_t2_03,
  e_PM_t2_16,
  e_PM_t3_1,
  e_PM_t2_13,
  e_PM_t2_14,
  e_PM_t2_15,
  e_PM_t2_17,
  e_PM_t3_14,
  e_PM_t3_11,
  e_PM_t3_13,
  e_PM_t3_22,
  e_PM_t2_36,
  e_PM_t3_27,
  e_PM_andE2h,
  e_PM_iffMprh,
  e_PM_iffSylAnt,
  e_PM_syl,
  e_PM_t3_3,
  e_PM_t3_31,
  e_PM_t3_37,
  e_PM_sylEnd,
  e_PM_t4_13,
  e_PM_sylCons,
  e_PM_sylMid,
  e_PM_t4_14,
  e_PM_iffSylCons,
  e_PM_iffSymmh,
  e_PM_t3_45,
  e_PM_t2_8,
  e_PM_t2_6,
  e_PM_t2_62,
  e_PM_t2_621,
  e_PM_t2_73,
  e_PM_t2_74,
  e_PM_t2_75,
  e_PM_t2_76,
  e_PM_t2_81,
  e_PM_t2_82,
  e_PM_t2_83,
  e_PM_t3_47,
  e_PM_t4_11,
  e_PM_iffTransh,
  e_PM_t4_15,
  e_PM_t4_32,
  e_PM_t3_48,
  e_PM_t4_39,
  e_PM_t2_77,
  e_PM_t3_43,
  e_PM_t2_54,
  e_PM_t4_41,
  e_PM_t4_76,
  e_PM_t5_3,
  e_PM_t4_38,
  e_PM_t5_32,
  e_PM_t4_22,
  e_PM_t2_25,
  e_PM_t2_26,
  e_PM_t2_27,
  e_PM_t3_35,
  e_PM_t4_3,
  e_PM_t4_12,
  e_PM_t2_2,
  e_PM_t2_21,
  e_PM_t4_2,
  e_PM_t4_21,
  e_PM_t4_86,
  e_PM_t4_36,
  e_PM_ofPf,
  e_PM_comm,
  e_PM_pm2_73,
  e_PM_pm2_74,
  e_PM_pm2_75,
  e_PM_pm2_76,
  e_PM_pm2_77,
  e_PM_kI,
  e_PM_t4_84,
  e_PM_t4_85,
  e_PM_t3_33,
  e_PM_t3_44,
  e_PM_t4_77,
  e_PM_t4_31,
  e_PM_t4_6,
  e_PM_t4_62,
  e_PM_t4_51,
  e_PM_t2_46,
  e_PM_t2_48,
  e_PM_t2_51,
  e_PM_t3_4,
  e_PM_t5_1,
  e_PM_t5_501,
  e_PM_t4_4,
  e_PM_t4_5,
  e_PM_t4_52,
  e_PM_t4_53,
  e_PM_t4_37,
  e_PM_t4_25,
  e_PM_t2_4,
  e_PM_t2_42,
  e_PM_t2_43,
  e_PM_t4_24,
  e_PM_t4_61,
  e_PM_t5_22,
  e_PM_t4_8,
  e_PM_t4_64,
  e_PM_t5_44,
  e_PM_t5_35,
  e_PM_t5_12,
  e_PM_t3_24,
  e_PM_t4_54,
  e_PM_t4_56,
  e_PM_t4_1,
  e_PM_t4_87,
  e_PM_t2_24,
  e_PM_t2_01,
  e_PM_t2_18,
  e_PM_t3_42,
  e_PM_t4_81,
  e_PM_t2_55,
  e_PM_t2_85,
  e_PM_t2_86,
  e_PM_t2_45,
  e_PM_t2_49,
  e_PM_t2_52,
  e_PM_link3,
  e_PM_t2_47,
  e_PM_t2_5,
  e_PM_t5_11,
  e_PM_link1,
  e_PM_t5_6,
  e_PM_t3_21,
  e_PM_t4_42,
  e_PM_t4_57,
  e_PM_t2_67,
  e_PM_t2_68,
  e_PM_t4_55,
  e_PM_t2_521,
  e_PM_t5_13,
  e_PM_t2_63,
  e_PM_t2_64,
  e_PM_t2_65,
  e_PM_t4_43,
  e_PM_t5_31,
  e_PM_t2_56,
  e_PM_t2_61,
  e_PM_t4_83,
  e_PM_t4_44,
  e_PM_sylUnder,
  e_PM_t5_5,
  e_PM_t4_33,
  e_PM_t5_62,
  e_PM_t5_36,
  e_PM_t5_63,
  e_PM_t4_67,
  e_PM_t4_65,
  e_PM_t3_41,
  e_PM_t5_53,
  e_PM_t5_41,
  e_PM_t5_21,
  e_PM_t4_63,
  e_PM_t5_42,
  e_PM_t3_34,
  e_PM_link2,
  e_PM_t4_45,
  e_PM_t2_41,
  e_PM_t5_14,
  e_PM_t2_07,
  e_PM_t5_25,
  e_PM_t5_4,
  e_PM_t4_66,
  e_PM_t2_69,
  e_PM_t4_82
]

end DerivCert
