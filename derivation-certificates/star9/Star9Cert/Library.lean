/-
GENERATED, do not edit. The ✱9 certificates (the format of Star9Cert/Cert.lean).
Written by this project's unpublished exporter, version 0.1.2, from the
Principia formalization at 757ca2def9eb03ea2870531363f83ca0a1e826c0 (Lean 4.34.1), reading A,
28 entries; libP indices from derivation-certificates/DerivCert/library-manifest.tsv and
derivation-certificates/star9/Star9Cert/taut-manifest.tsv. The exporter is untrusted: the kernel
decides `check9 libP lib9 = true` (LibraryCheck.lean).
-/
import Star9Cert.Cert

namespace Star9Cert

/-- 0: PM.F9.f9_2 (✱9·2), 0 proposition letters, 1 function letters, 1 real variables, 3 lines -/
def e_PM_F9_f9_2 : Entry9 where
  name := "PM.F9.f9_2"
  vars := [0]
  goal := (.ex (.el (.or (.neg (.ap 0 (.bv 0))) (.ap 0 (.fv 0)))))
  steps := [
    .prop 2 [(.ap 0 (.fv 0))],  -- 0
    .ex1 (.el (.or (.neg (.ap 0 (.bv 0))) (.ap 0 (.fv 0)))) 0,  -- 1
    .mp 0 1 (.ex (.el (.or (.neg (.ap 0 (.bv 0))) (.ap 0 (.fv 0)))))  -- 2
  ]

/-- 1: PM.F9.f9_21 (✱9·21), 0 proposition letters, 2 function letters, 0 real variables, 6 lines -/
def e_PM_F9_f9_21 : Entry9 where
  name := "PM.F9.f9_21"
  vars := []
  goal := (.all (.ex (.ex (.el (.or (.neg (.or (.neg (.ap 0 (.bv 1))) (.ap 1 (.bv 1)))) (.or (.neg (.ap 0 (.bv 0))) (.ap 1 (.bv 2))))))))
  steps := [
    .prop 1 [(.or (.neg (.ap 0 (.fv 0))) (.ap 1 (.fv 0)))],  -- 0
    .ex1 (.el (.or (.neg (.or (.neg (.ap 0 (.fv 0))) (.ap 1 (.fv 0)))) (.or (.neg (.ap 0 (.bv 0))) (.ap 1 (.fv 0))))) 0,  -- 1
    .mp 0 1 (.ex (.el (.or (.neg (.or (.neg (.ap 0 (.fv 0))) (.ap 1 (.fv 0)))) (.or (.neg (.ap 0 (.bv 0))) (.ap 1 (.fv 0)))))),  -- 2
    .ex1 (.ex (.el (.or (.neg (.or (.neg (.ap 0 (.bv 1))) (.ap 1 (.bv 1)))) (.or (.neg (.ap 0 (.bv 0))) (.ap 1 (.fv 0)))))) 0,  -- 3
    .mp 2 3 (.ex (.ex (.el (.or (.neg (.or (.neg (.ap 0 (.bv 1))) (.ap 1 (.bv 1)))) (.or (.neg (.ap 0 (.bv 0))) (.ap 1 (.fv 0))))))),  -- 4
    .gen 4 (.ex (.ex (.el (.or (.neg (.or (.neg (.ap 0 (.bv 1))) (.ap 1 (.bv 1)))) (.or (.neg (.ap 0 (.bv 0))) (.ap 1 (.bv 2))))))) 0  -- 5
  ]

/-- 2: PM.F9.f9_22 (✱9·22), 0 proposition letters, 2 function letters, 0 real variables, 6 lines -/
def e_PM_F9_f9_22 : Entry9 where
  name := "PM.F9.f9_22"
  vars := []
  goal := (.all (.ex (.ex (.el (.or (.neg (.or (.neg (.ap 0 (.bv 1))) (.ap 1 (.bv 1)))) (.or (.neg (.ap 0 (.bv 2))) (.ap 1 (.bv 0))))))))
  steps := [
    .prop 1 [(.or (.neg (.ap 0 (.fv 0))) (.ap 1 (.fv 0)))],  -- 0
    .ex1 (.el (.or (.neg (.or (.neg (.ap 0 (.fv 0))) (.ap 1 (.fv 0)))) (.or (.neg (.ap 0 (.fv 0))) (.ap 1 (.bv 0))))) 0,  -- 1
    .mp 0 1 (.ex (.el (.or (.neg (.or (.neg (.ap 0 (.fv 0))) (.ap 1 (.fv 0)))) (.or (.neg (.ap 0 (.fv 0))) (.ap 1 (.bv 0)))))),  -- 2
    .ex1 (.ex (.el (.or (.neg (.or (.neg (.ap 0 (.bv 1))) (.ap 1 (.bv 1)))) (.or (.neg (.ap 0 (.fv 0))) (.ap 1 (.bv 0)))))) 0,  -- 3
    .mp 2 3 (.ex (.ex (.el (.or (.neg (.or (.neg (.ap 0 (.bv 1))) (.ap 1 (.bv 1)))) (.or (.neg (.ap 0 (.fv 0))) (.ap 1 (.bv 0))))))),  -- 4
    .gen 4 (.ex (.ex (.el (.or (.neg (.or (.neg (.ap 0 (.bv 1))) (.ap 1 (.bv 1)))) (.or (.neg (.ap 0 (.bv 2))) (.ap 1 (.bv 0))))))) 0  -- 5
  ]

/-- 3: PM.F9.f9_23 (✱9·23), 0 proposition letters, 1 function letters, 0 real variables, 4 lines -/
def e_PM_F9_f9_23 : Entry9 where
  name := "PM.F9.f9_23"
  vars := []
  goal := (.all (.ex (.el (.or (.neg (.ap 0 (.bv 0))) (.ap 0 (.bv 1))))))
  steps := [
    .prop 1 [(.ap 0 (.fv 0))],  -- 0
    .gen 0 (.el (.or (.neg (.ap 0 (.bv 0))) (.ap 0 (.bv 0)))) 0,  -- 1
    .lem 1 ⟨[], [(.ap 0 (.bv 0)), (.ap 0 (.bv 0))], []⟩,  -- 2
    .mp 1 2 (.all (.ex (.el (.or (.neg (.ap 0 (.bv 0))) (.ap 0 (.bv 1))))))  -- 3
  ]

/-- 4: PM.F9.f9_24 (✱9·24), 0 proposition letters, 1 function letters, 0 real variables, 4 lines -/
def e_PM_F9_f9_24 : Entry9 where
  name := "PM.F9.f9_24"
  vars := []
  goal := (.all (.ex (.el (.or (.neg (.ap 0 (.bv 1))) (.ap 0 (.bv 0))))))
  steps := [
    .prop 1 [(.ap 0 (.fv 0))],  -- 0
    .gen 0 (.el (.or (.neg (.ap 0 (.bv 0))) (.ap 0 (.bv 0)))) 0,  -- 1
    .lem 2 ⟨[], [(.ap 0 (.bv 0)), (.ap 0 (.bv 0))], []⟩,  -- 2
    .mp 1 2 (.all (.ex (.el (.or (.neg (.ap 0 (.bv 1))) (.ap 0 (.bv 0))))))  -- 3
  ]

/-- 5: PM.F9.f9_25 (✱9·25), 1 proposition letters, 1 function letters, 0 real variables, 1 lines -/
def e_PM_F9_f9_25 : Entry9 where
  name := "PM.F9.f9_25"
  vars := []
  goal := (.all (.ex (.el (.or (.neg (.or (.lt 0) (.ap 0 (.bv 0)))) (.or (.lt 0) (.ap 0 (.bv 1)))))))
  steps := [
    .lem 3 ⟨[], [(.or (.lt 0) (.ap 0 (.bv 0)))], []⟩  -- 0
  ]

/-- 6: PM.F9.f9_3 (✱9·3), 0 proposition letters, 1 function letters, 0 real variables, 6 lines -/
def e_PM_F9_f9_3 : Entry9 where
  name := "PM.F9.f9_3"
  vars := []
  goal := (.all (.ex (.ex (.el (.or (.neg (.or (.ap 0 (.bv 1)) (.ap 0 (.bv 0)))) (.ap 0 (.bv 2)))))))
  steps := [
    .taut (.ap 0 (.fv 0)),  -- 0
    .ex1 (.el (.or (.neg (.or (.ap 0 (.fv 0)) (.ap 0 (.bv 0)))) (.ap 0 (.fv 0)))) 0,  -- 1
    .mp 0 1 (.ex (.el (.or (.neg (.or (.ap 0 (.fv 0)) (.ap 0 (.bv 0)))) (.ap 0 (.fv 0))))),  -- 2
    .ex1 (.ex (.el (.or (.neg (.or (.ap 0 (.bv 1)) (.ap 0 (.bv 0)))) (.ap 0 (.fv 0))))) 0,  -- 3
    .mp 2 3 (.ex (.ex (.el (.or (.neg (.or (.ap 0 (.bv 1)) (.ap 0 (.bv 0)))) (.ap 0 (.fv 0)))))),  -- 4
    .gen 4 (.ex (.ex (.el (.or (.neg (.or (.ap 0 (.bv 1)) (.ap 0 (.bv 0)))) (.ap 0 (.bv 2)))))) 0  -- 5
  ]

/-- 7: PM.F9.f9_32 (✱9·32), 1 proposition letters, 1 function letters, 0 real variables, 4 lines -/
def e_PM_F9_f9_32 : Entry9 where
  name := "PM.F9.f9_32"
  vars := []
  goal := (.all (.el (.or (.neg (.lt 0)) (.or (.ap 0 (.bv 0)) (.lt 0)))))
  steps := [
    .add (.ap 0 (.fv 0)) (.lt 0),  -- 0
    .gen 0 (.el (.or (.neg (.lt 0)) (.or (.ap 0 (.bv 0)) (.lt 0)))) 0,  -- 1
    .lem 5 ⟨[(.neg (.lt 0))], [(.or (.ap 0 (.bv 0)) (.lt 0))], []⟩,  -- 2
    .mp 1 2 (.all (.el (.or (.neg (.lt 0)) (.or (.ap 0 (.bv 0)) (.lt 0)))))  -- 3
  ]

/-- 8: PM.F9.f9_33 (✱9·33), 1 proposition letters, 1 function letters, 1 real variables, 3 lines -/
def e_PM_F9_f9_33 : Entry9 where
  name := "PM.F9.f9_33"
  vars := [0]
  goal := (.ex (.el (.or (.neg (.lt 0)) (.or (.ap 0 (.bv 0)) (.lt 0)))))
  steps := [
    .add (.ap 0 (.fv 0)) (.lt 0),  -- 0
    .ex1 (.el (.or (.neg (.lt 0)) (.or (.ap 0 (.bv 0)) (.lt 0)))) 0,  -- 1
    .mp 0 1 (.ex (.el (.or (.neg (.lt 0)) (.or (.ap 0 (.bv 0)) (.lt 0)))))  -- 2
  ]

/-- 9: PM.F9.f9_34 (✱9·34), 1 proposition letters, 1 function letters, 0 real variables, 4 lines -/
def e_PM_F9_f9_34 : Entry9 where
  name := "PM.F9.f9_34"
  vars := []
  goal := (.all (.ex (.el (.or (.neg (.ap 0 (.bv 0))) (.or (.lt 0) (.ap 0 (.bv 1)))))))
  steps := [
    .add (.lt 0) (.ap 0 (.fv 0)),  -- 0
    .gen 0 (.el (.or (.neg (.ap 0 (.bv 0))) (.or (.lt 0) (.ap 0 (.bv 0))))) 0,  -- 1
    .lem 1 ⟨[], [(.ap 0 (.bv 0)), (.or (.lt 0) (.ap 0 (.bv 0)))], []⟩,  -- 2
    .mp 1 2 (.all (.ex (.el (.or (.neg (.ap 0 (.bv 0))) (.or (.lt 0) (.ap 0 (.bv 1)))))))  -- 3
  ]

/-- 10: PM.F9.f9_35 (✱9·35), 1 proposition letters, 1 function letters, 0 real variables, 4 lines -/
def e_PM_F9_f9_35 : Entry9 where
  name := "PM.F9.f9_35"
  vars := []
  goal := (.all (.ex (.el (.or (.neg (.ap 0 (.bv 1))) (.or (.lt 0) (.ap 0 (.bv 0)))))))
  steps := [
    .add (.lt 0) (.ap 0 (.fv 0)),  -- 0
    .gen 0 (.el (.or (.neg (.ap 0 (.bv 0))) (.or (.lt 0) (.ap 0 (.bv 0))))) 0,  -- 1
    .lem 2 ⟨[], [(.ap 0 (.bv 0)), (.or (.lt 0) (.ap 0 (.bv 0)))], []⟩,  -- 2
    .mp 1 2 (.all (.ex (.el (.or (.neg (.ap 0 (.bv 1))) (.or (.lt 0) (.ap 0 (.bv 0)))))))  -- 3
  ]

/-- 11: PM.F9.f9_36 (✱9·36), 1 proposition letters, 1 function letters, 0 real variables, 4 lines -/
def e_PM_F9_f9_36 : Entry9 where
  name := "PM.F9.f9_36"
  vars := []
  goal := (.all (.ex (.el (.or (.neg (.or (.lt 0) (.ap 0 (.bv 0)))) (.or (.ap 0 (.bv 1)) (.lt 0))))))
  steps := [
    .perm (.lt 0) (.ap 0 (.fv 0)),  -- 0
    .gen 0 (.el (.or (.neg (.or (.lt 0) (.ap 0 (.bv 0)))) (.or (.ap 0 (.bv 0)) (.lt 0)))) 0,  -- 1
    .lem 1 ⟨[], [(.or (.lt 0) (.ap 0 (.bv 0))), (.or (.ap 0 (.bv 0)) (.lt 0))], []⟩,  -- 2
    .mp 1 2 (.all (.ex (.el (.or (.neg (.or (.lt 0) (.ap 0 (.bv 0)))) (.or (.ap 0 (.bv 1)) (.lt 0))))))  -- 3
  ]

/-- 12: PM.F9.f9_361 (✱9·361), 1 proposition letters, 1 function letters, 0 real variables, 4 lines -/
def e_PM_F9_f9_361 : Entry9 where
  name := "PM.F9.f9_361"
  vars := []
  goal := (.all (.ex (.el (.or (.neg (.or (.ap 0 (.bv 0)) (.lt 0))) (.or (.lt 0) (.ap 0 (.bv 1)))))))
  steps := [
    .perm (.ap 0 (.fv 0)) (.lt 0),  -- 0
    .gen 0 (.el (.or (.neg (.or (.ap 0 (.bv 0)) (.lt 0))) (.or (.lt 0) (.ap 0 (.bv 0))))) 0,  -- 1
    .lem 1 ⟨[], [(.or (.ap 0 (.bv 0)) (.lt 0)), (.or (.lt 0) (.ap 0 (.bv 0)))], []⟩,  -- 2
    .mp 1 2 (.all (.ex (.el (.or (.neg (.or (.ap 0 (.bv 0)) (.lt 0))) (.or (.lt 0) (.ap 0 (.bv 1)))))))  -- 3
  ]

/-- 13: PM.F9.f9_37 (✱9·37), 1 proposition letters, 1 function letters, 0 real variables, 4 lines -/
def e_PM_F9_f9_37 : Entry9 where
  name := "PM.F9.f9_37"
  vars := []
  goal := (.all (.ex (.el (.or (.neg (.or (.lt 0) (.ap 0 (.bv 1)))) (.or (.ap 0 (.bv 0)) (.lt 0))))))
  steps := [
    .perm (.lt 0) (.ap 0 (.fv 0)),  -- 0
    .gen 0 (.el (.or (.neg (.or (.lt 0) (.ap 0 (.bv 0)))) (.or (.ap 0 (.bv 0)) (.lt 0)))) 0,  -- 1
    .lem 2 ⟨[], [(.or (.lt 0) (.ap 0 (.bv 0))), (.or (.ap 0 (.bv 0)) (.lt 0))], []⟩,  -- 2
    .mp 1 2 (.all (.ex (.el (.or (.neg (.or (.lt 0) (.ap 0 (.bv 1)))) (.or (.ap 0 (.bv 0)) (.lt 0))))))  -- 3
  ]

/-- 14: PM.F9.f9_371 (✱9·371), 1 proposition letters, 1 function letters, 0 real variables, 4 lines -/
def e_PM_F9_f9_371 : Entry9 where
  name := "PM.F9.f9_371"
  vars := []
  goal := (.all (.ex (.el (.or (.neg (.or (.ap 0 (.bv 1)) (.lt 0))) (.or (.lt 0) (.ap 0 (.bv 0)))))))
  steps := [
    .perm (.ap 0 (.fv 0)) (.lt 0),  -- 0
    .gen 0 (.el (.or (.neg (.or (.ap 0 (.bv 0)) (.lt 0))) (.or (.lt 0) (.ap 0 (.bv 0))))) 0,  -- 1
    .lem 2 ⟨[], [(.or (.ap 0 (.bv 0)) (.lt 0)), (.or (.lt 0) (.ap 0 (.bv 0)))], []⟩,  -- 2
    .mp 1 2 (.all (.ex (.el (.or (.neg (.or (.ap 0 (.bv 1)) (.lt 0))) (.or (.lt 0) (.ap 0 (.bv 0)))))))  -- 3
  ]

/-- 15: PM.F9.f9_4 (✱9·4), 2 proposition letters, 1 function letters, 0 real variables, 4 lines -/
def e_PM_F9_f9_4 : Entry9 where
  name := "PM.F9.f9_4"
  vars := []
  goal := (.all (.ex (.el (.or (.neg (.or (.lt 0) (.or (.lt 1) (.ap 0 (.bv 0))))) (.or (.lt 1) (.or (.lt 0) (.ap 0 (.bv 1))))))))
  steps := [
    .assoc (.lt 0) (.lt 1) (.ap 0 (.fv 0)),  -- 0
    .gen 0 (.el (.or (.neg (.or (.lt 0) (.or (.lt 1) (.ap 0 (.bv 0))))) (.or (.lt 1) (.or (.lt 0) (.ap 0 (.bv 0)))))) 0,  -- 1
    .lem 1 ⟨[], [(.or (.lt 0) (.or (.lt 1) (.ap 0 (.bv 0)))), (.or (.lt 1) (.or (.lt 0) (.ap 0 (.bv 0))))], []⟩,  -- 2
    .mp 1 2 (.all (.ex (.el (.or (.neg (.or (.lt 0) (.or (.lt 1) (.ap 0 (.bv 0))))) (.or (.lt 1) (.or (.lt 0) (.ap 0 (.bv 1))))))))  -- 3
  ]

/-- 16: PM.F9.f9_401 (✱9·401), 2 proposition letters, 1 function letters, 0 real variables, 4 lines -/
def e_PM_F9_f9_401 : Entry9 where
  name := "PM.F9.f9_401"
  vars := []
  goal := (.all (.ex (.el (.or (.neg (.or (.lt 0) (.or (.lt 1) (.ap 0 (.bv 1))))) (.or (.lt 1) (.or (.lt 0) (.ap 0 (.bv 0))))))))
  steps := [
    .assoc (.lt 0) (.lt 1) (.ap 0 (.fv 0)),  -- 0
    .gen 0 (.el (.or (.neg (.or (.lt 0) (.or (.lt 1) (.ap 0 (.bv 0))))) (.or (.lt 1) (.or (.lt 0) (.ap 0 (.bv 0)))))) 0,  -- 1
    .lem 2 ⟨[], [(.or (.lt 0) (.or (.lt 1) (.ap 0 (.bv 0)))), (.or (.lt 1) (.or (.lt 0) (.ap 0 (.bv 0))))], []⟩,  -- 2
    .mp 1 2 (.all (.ex (.el (.or (.neg (.or (.lt 0) (.or (.lt 1) (.ap 0 (.bv 1))))) (.or (.lt 1) (.or (.lt 0) (.ap 0 (.bv 0))))))))  -- 3
  ]

/-- 17: PM.F9.f9_41 (✱9·41), 2 proposition letters, 1 function letters, 0 real variables, 4 lines -/
def e_PM_F9_f9_41 : Entry9 where
  name := "PM.F9.f9_41"
  vars := []
  goal := (.all (.ex (.el (.or (.neg (.or (.lt 0) (.or (.ap 0 (.bv 0)) (.lt 1)))) (.or (.ap 0 (.bv 1)) (.or (.lt 0) (.lt 1)))))))
  steps := [
    .assoc (.lt 0) (.ap 0 (.fv 0)) (.lt 1),  -- 0
    .gen 0 (.el (.or (.neg (.or (.lt 0) (.or (.ap 0 (.bv 0)) (.lt 1)))) (.or (.ap 0 (.bv 0)) (.or (.lt 0) (.lt 1))))) 0,  -- 1
    .lem 1 ⟨[], [(.or (.lt 0) (.or (.ap 0 (.bv 0)) (.lt 1))), (.or (.ap 0 (.bv 0)) (.or (.lt 0) (.lt 1)))], []⟩,  -- 2
    .mp 1 2 (.all (.ex (.el (.or (.neg (.or (.lt 0) (.or (.ap 0 (.bv 0)) (.lt 1)))) (.or (.ap 0 (.bv 1)) (.or (.lt 0) (.lt 1)))))))  -- 3
  ]

/-- 18: PM.F9.f9_411 (✱9·411), 2 proposition letters, 1 function letters, 0 real variables, 4 lines -/
def e_PM_F9_f9_411 : Entry9 where
  name := "PM.F9.f9_411"
  vars := []
  goal := (.all (.ex (.el (.or (.neg (.or (.lt 0) (.or (.ap 0 (.bv 1)) (.lt 1)))) (.or (.ap 0 (.bv 0)) (.or (.lt 0) (.lt 1)))))))
  steps := [
    .assoc (.lt 0) (.ap 0 (.fv 0)) (.lt 1),  -- 0
    .gen 0 (.el (.or (.neg (.or (.lt 0) (.or (.ap 0 (.bv 0)) (.lt 1)))) (.or (.ap 0 (.bv 0)) (.or (.lt 0) (.lt 1))))) 0,  -- 1
    .lem 2 ⟨[], [(.or (.lt 0) (.or (.ap 0 (.bv 0)) (.lt 1))), (.or (.ap 0 (.bv 0)) (.or (.lt 0) (.lt 1)))], []⟩,  -- 2
    .mp 1 2 (.all (.ex (.el (.or (.neg (.or (.lt 0) (.or (.ap 0 (.bv 1)) (.lt 1)))) (.or (.ap 0 (.bv 0)) (.or (.lt 0) (.lt 1)))))))  -- 3
  ]

/-- 19: PM.F9.f9_42 (✱9·42), 2 proposition letters, 1 function letters, 0 real variables, 4 lines -/
def e_PM_F9_f9_42 : Entry9 where
  name := "PM.F9.f9_42"
  vars := []
  goal := (.all (.ex (.el (.or (.neg (.or (.ap 0 (.bv 0)) (.or (.lt 0) (.lt 1)))) (.or (.lt 0) (.or (.ap 0 (.bv 1)) (.lt 1)))))))
  steps := [
    .assoc (.ap 0 (.fv 0)) (.lt 0) (.lt 1),  -- 0
    .gen 0 (.el (.or (.neg (.or (.ap 0 (.bv 0)) (.or (.lt 0) (.lt 1)))) (.or (.lt 0) (.or (.ap 0 (.bv 0)) (.lt 1))))) 0,  -- 1
    .lem 1 ⟨[], [(.or (.ap 0 (.bv 0)) (.or (.lt 0) (.lt 1))), (.or (.lt 0) (.or (.ap 0 (.bv 0)) (.lt 1)))], []⟩,  -- 2
    .mp 1 2 (.all (.ex (.el (.or (.neg (.or (.ap 0 (.bv 0)) (.or (.lt 0) (.lt 1)))) (.or (.lt 0) (.or (.ap 0 (.bv 1)) (.lt 1)))))))  -- 3
  ]

/-- 20: PM.F9.f9_421 (✱9·421), 2 proposition letters, 1 function letters, 0 real variables, 4 lines -/
def e_PM_F9_f9_421 : Entry9 where
  name := "PM.F9.f9_421"
  vars := []
  goal := (.all (.ex (.el (.or (.neg (.or (.ap 0 (.bv 1)) (.or (.lt 0) (.lt 1)))) (.or (.lt 0) (.or (.ap 0 (.bv 0)) (.lt 1)))))))
  steps := [
    .assoc (.ap 0 (.fv 0)) (.lt 0) (.lt 1),  -- 0
    .gen 0 (.el (.or (.neg (.or (.ap 0 (.bv 0)) (.or (.lt 0) (.lt 1)))) (.or (.lt 0) (.or (.ap 0 (.bv 0)) (.lt 1))))) 0,  -- 1
    .lem 2 ⟨[], [(.or (.ap 0 (.bv 0)) (.or (.lt 0) (.lt 1))), (.or (.lt 0) (.or (.ap 0 (.bv 0)) (.lt 1)))], []⟩,  -- 2
    .mp 1 2 (.all (.ex (.el (.or (.neg (.or (.ap 0 (.bv 1)) (.or (.lt 0) (.lt 1)))) (.or (.lt 0) (.or (.ap 0 (.bv 0)) (.lt 1)))))))  -- 3
  ]

/-- 21: PM.F9.f9_5 (✱9·5), 2 proposition letters, 1 function letters, 0 real variables, 4 lines -/
def e_PM_F9_f9_5 : Entry9 where
  name := "PM.F9.f9_5"
  vars := []
  goal := (.all (.ex (.el (.or (.neg (.or (.neg (.lt 0)) (.lt 1))) (.or (.neg (.or (.lt 0) (.ap 0 (.bv 0)))) (.or (.lt 1) (.ap 0 (.bv 1))))))))
  steps := [
    .prop 14 [(.ap 0 (.fv 0)), (.lt 0), (.lt 1)],  -- 0
    .ex1 (.el (.or (.neg (.or (.neg (.lt 0)) (.lt 1))) (.or (.neg (.or (.lt 0) (.ap 0 (.bv 0)))) (.or (.lt 1) (.ap 0 (.fv 0)))))) 0,  -- 1
    .mp 0 1 (.ex (.el (.or (.neg (.or (.neg (.lt 0)) (.lt 1))) (.or (.neg (.or (.lt 0) (.ap 0 (.bv 0)))) (.or (.lt 1) (.ap 0 (.fv 0))))))),  -- 2
    .gen 2 (.ex (.el (.or (.neg (.or (.neg (.lt 0)) (.lt 1))) (.or (.neg (.or (.lt 0) (.ap 0 (.bv 0)))) (.or (.lt 1) (.ap 0 (.bv 1))))))) 0  -- 3
  ]

/-- 22: PM.F9.f9_501 (✱9·501), 2 proposition letters, 1 function letters, 0 real variables, 4 lines -/
def e_PM_F9_f9_501 : Entry9 where
  name := "PM.F9.f9_501"
  vars := []
  goal := (.all (.ex (.el (.or (.neg (.or (.neg (.lt 0)) (.lt 1))) (.or (.neg (.or (.lt 0) (.ap 0 (.bv 1)))) (.or (.lt 1) (.ap 0 (.bv 0))))))))
  steps := [
    .prop 14 [(.ap 0 (.fv 0)), (.lt 0), (.lt 1)],  -- 0
    .ex1 (.el (.or (.neg (.or (.neg (.lt 0)) (.lt 1))) (.or (.neg (.or (.lt 0) (.ap 0 (.fv 0)))) (.or (.lt 1) (.ap 0 (.bv 0)))))) 0,  -- 1
    .mp 0 1 (.ex (.el (.or (.neg (.or (.neg (.lt 0)) (.lt 1))) (.or (.neg (.or (.lt 0) (.ap 0 (.fv 0)))) (.or (.lt 1) (.ap 0 (.bv 0))))))),  -- 2
    .gen 2 (.ex (.el (.or (.neg (.or (.neg (.lt 0)) (.lt 1))) (.or (.neg (.or (.lt 0) (.ap 0 (.bv 1)))) (.or (.lt 1) (.ap 0 (.bv 0))))))) 0  -- 3
  ]

/-- 23: PM.F9.f9_51 (✱9·51), 2 proposition letters, 1 function letters, 0 real variables, 4 lines -/
def e_PM_F9_f9_51 : Entry9 where
  name := "PM.F9.f9_51"
  vars := []
  goal := (.all (.ex (.el (.or (.neg (.or (.neg (.lt 0)) (.ap 0 (.bv 0)))) (.or (.neg (.or (.lt 0) (.lt 1))) (.or (.ap 0 (.bv 1)) (.lt 1)))))))
  steps := [
    .prop 14 [(.lt 1), (.lt 0), (.ap 0 (.fv 0))],  -- 0
    .gen 0 (.el (.or (.neg (.or (.neg (.lt 0)) (.ap 0 (.bv 0)))) (.or (.neg (.or (.lt 0) (.lt 1))) (.or (.ap 0 (.bv 0)) (.lt 1))))) 0,  -- 1
    .lem 1 ⟨[], [(.or (.neg (.lt 0)) (.ap 0 (.bv 0))), (.or (.neg (.or (.lt 0) (.lt 1))) (.or (.ap 0 (.bv 0)) (.lt 1)))], []⟩,  -- 2
    .mp 1 2 (.all (.ex (.el (.or (.neg (.or (.neg (.lt 0)) (.ap 0 (.bv 0)))) (.or (.neg (.or (.lt 0) (.lt 1))) (.or (.ap 0 (.bv 1)) (.lt 1)))))))  -- 3
  ]

/-- 24: PM.F9.f9_511 (✱9·511), 2 proposition letters, 1 function letters, 0 real variables, 4 lines -/
def e_PM_F9_f9_511 : Entry9 where
  name := "PM.F9.f9_511"
  vars := []
  goal := (.all (.ex (.el (.or (.neg (.or (.neg (.lt 0)) (.ap 0 (.bv 1)))) (.or (.neg (.or (.lt 0) (.lt 1))) (.or (.ap 0 (.bv 0)) (.lt 1)))))))
  steps := [
    .prop 14 [(.lt 1), (.lt 0), (.ap 0 (.fv 0))],  -- 0
    .gen 0 (.el (.or (.neg (.or (.neg (.lt 0)) (.ap 0 (.bv 0)))) (.or (.neg (.or (.lt 0) (.lt 1))) (.or (.ap 0 (.bv 0)) (.lt 1))))) 0,  -- 1
    .lem 2 ⟨[], [(.or (.neg (.lt 0)) (.ap 0 (.bv 0))), (.or (.neg (.or (.lt 0) (.lt 1))) (.or (.ap 0 (.bv 0)) (.lt 1)))], []⟩,  -- 2
    .mp 1 2 (.all (.ex (.el (.or (.neg (.or (.neg (.lt 0)) (.ap 0 (.bv 1)))) (.or (.neg (.or (.lt 0) (.lt 1))) (.or (.ap 0 (.bv 0)) (.lt 1)))))))  -- 3
  ]

/-- 25: PM.F9.f9_52 (✱9·52), 2 proposition letters, 1 function letters, 0 real variables, 4 lines -/
def e_PM_F9_f9_52 : Entry9 where
  name := "PM.F9.f9_52"
  vars := []
  goal := (.all (.ex (.el (.or (.neg (.or (.neg (.ap 0 (.bv 1))) (.lt 0))) (.or (.neg (.or (.ap 0 (.bv 0)) (.lt 1))) (.or (.lt 0) (.lt 1)))))))
  steps := [
    .prop 14 [(.lt 1), (.ap 0 (.fv 0)), (.lt 0)],  -- 0
    .gen 0 (.el (.or (.neg (.or (.neg (.ap 0 (.bv 0))) (.lt 0))) (.or (.neg (.or (.ap 0 (.bv 0)) (.lt 1))) (.or (.lt 0) (.lt 1))))) 0,  -- 1
    .lem 2 ⟨[], [(.or (.neg (.ap 0 (.bv 0))) (.lt 0)), (.or (.neg (.or (.ap 0 (.bv 0)) (.lt 1))) (.or (.lt 0) (.lt 1)))], []⟩,  -- 2
    .mp 1 2 (.all (.ex (.el (.or (.neg (.or (.neg (.ap 0 (.bv 1))) (.lt 0))) (.or (.neg (.or (.ap 0 (.bv 0)) (.lt 1))) (.or (.lt 0) (.lt 1)))))))  -- 3
  ]

/-- 26: PM.F9.f9_521 (✱9·521), 2 proposition letters, 1 function letters, 0 real variables, 4 lines -/
def e_PM_F9_f9_521 : Entry9 where
  name := "PM.F9.f9_521"
  vars := []
  goal := (.all (.ex (.el (.or (.neg (.or (.neg (.ap 0 (.bv 0))) (.lt 0))) (.or (.neg (.or (.ap 0 (.bv 1)) (.lt 1))) (.or (.lt 0) (.lt 1)))))))
  steps := [
    .prop 14 [(.lt 1), (.ap 0 (.fv 0)), (.lt 0)],  -- 0
    .gen 0 (.el (.or (.neg (.or (.neg (.ap 0 (.bv 0))) (.lt 0))) (.or (.neg (.or (.ap 0 (.bv 0)) (.lt 1))) (.or (.lt 0) (.lt 1))))) 0,  -- 1
    .lem 1 ⟨[], [(.or (.neg (.ap 0 (.bv 0))) (.lt 0)), (.or (.neg (.or (.ap 0 (.bv 0)) (.lt 1))) (.or (.lt 0) (.lt 1)))], []⟩,  -- 2
    .mp 1 2 (.all (.ex (.el (.or (.neg (.or (.neg (.ap 0 (.bv 0))) (.lt 0))) (.or (.neg (.or (.ap 0 (.bv 1)) (.lt 1))) (.or (.lt 0) (.lt 1)))))))  -- 3
  ]

/-- 27: PM.F9.f9_31_printed (✱9·31), 0 proposition letters, 1 function letters, 0 real variables, 11 lines -/
def e_PM_F9_f9_31_printed : Entry9 where
  name := "PM.F9.f9_31_printed"
  vars := []
  goal := (.all (.ex (.all (.el (.or (.neg (.or (.ap 0 (.bv 2)) (.ap 0 (.bv 0)))) (.ap 0 (.bv 1)))))))
  steps := [
    .ex1 (.all (.el (.or (.neg (.or (.ap 0 (.bv 1)) (.ap 0 (.bv 0)))) (.neg (.ap 0 (.bv 0)))))) 0,  -- 0
    .prop 203 [(.ap 0 (.fv 0)), (.ap 0 (.fv 3)), (.ap 0 (.fv 1)), (.ap 0 (.fv 2))],  -- 1
    .ex2 (.el (.or (.neg (.or (.neg (.or (.neg (.or (.ap 0 (.fv 0)) (.ap 0 (.fv 1)))) (.neg (.ap 0 (.fv 1))))) (.or (.neg (.or (.ap 0 (.fv 2)) (.ap 0 (.bv 0)))) (.neg (.ap 0 (.bv 0)))))) (.or (.neg (.or (.ap 0 (.fv 0)) (.ap 0 (.fv 3)))) (.ap 0 (.fv 1))))) 0 3,  -- 2
    .mp 1 2 (.ex (.el (.or (.neg (.or (.neg (.or (.neg (.or (.ap 0 (.fv 0)) (.ap 0 (.fv 1)))) (.neg (.ap 0 (.fv 1))))) (.or (.neg (.or (.ap 0 (.fv 2)) (.ap 0 (.bv 0)))) (.neg (.ap 0 (.bv 0)))))) (.or (.neg (.or (.ap 0 (.fv 0)) (.ap 0 (.fv 3)))) (.ap 0 (.fv 1)))))),  -- 3
    .gen 3 (.ex (.el (.or (.neg (.or (.neg (.or (.neg (.or (.ap 0 (.fv 0)) (.ap 0 (.fv 1)))) (.neg (.ap 0 (.fv 1))))) (.or (.neg (.or (.ap 0 (.fv 2)) (.ap 0 (.bv 0)))) (.neg (.ap 0 (.bv 0)))))) (.or (.neg (.or (.ap 0 (.fv 0)) (.ap 0 (.bv 1)))) (.ap 0 (.fv 1)))))) 3,  -- 4
    .gen 4 (.all (.ex (.el (.or (.neg (.or (.neg (.or (.neg (.or (.ap 0 (.fv 0)) (.ap 0 (.fv 1)))) (.neg (.ap 0 (.fv 1))))) (.or (.neg (.or (.ap 0 (.bv 2)) (.ap 0 (.bv 0)))) (.neg (.ap 0 (.bv 0)))))) (.or (.neg (.or (.ap 0 (.fv 0)) (.ap 0 (.bv 1)))) (.ap 0 (.fv 1))))))) 2,  -- 5
    .ex1 (.all (.all (.ex (.el (.or (.neg (.or (.neg (.or (.neg (.or (.ap 0 (.fv 0)) (.ap 0 (.fv 1)))) (.neg (.ap 0 (.fv 1))))) (.or (.neg (.or (.ap 0 (.bv 2)) (.ap 0 (.bv 0)))) (.neg (.ap 0 (.bv 0)))))) (.or (.neg (.or (.ap 0 (.fv 0)) (.ap 0 (.bv 1)))) (.ap 0 (.bv 3)))))))) 1,  -- 6
    .mp 5 6 (.ex (.all (.all (.ex (.el (.or (.neg (.or (.neg (.or (.neg (.or (.ap 0 (.fv 0)) (.ap 0 (.fv 1)))) (.neg (.ap 0 (.fv 1))))) (.or (.neg (.or (.ap 0 (.bv 2)) (.ap 0 (.bv 0)))) (.neg (.ap 0 (.bv 0)))))) (.or (.neg (.or (.ap 0 (.fv 0)) (.ap 0 (.bv 1)))) (.ap 0 (.bv 3))))))))),  -- 7
    .gen 7 (.ex (.all (.all (.ex (.el (.or (.neg (.or (.neg (.or (.neg (.or (.ap 0 (.fv 0)) (.ap 0 (.bv 4)))) (.neg (.ap 0 (.bv 4))))) (.or (.neg (.or (.ap 0 (.bv 2)) (.ap 0 (.bv 0)))) (.neg (.ap 0 (.bv 0)))))) (.or (.neg (.or (.ap 0 (.fv 0)) (.ap 0 (.bv 1)))) (.ap 0 (.bv 3))))))))) 1,  -- 8
    .mp 0 8 (.ex (.all (.el (.or (.neg (.or (.ap 0 (.fv 0)) (.ap 0 (.bv 0)))) (.ap 0 (.bv 1)))))),  -- 9
    .gen 9 (.ex (.all (.el (.or (.neg (.or (.ap 0 (.bv 2)) (.ap 0 (.bv 0)))) (.ap 0 (.bv 1)))))) 0  -- 10
  ]

/-- The ✱9 entries, a cited entry before its citer. -/
def lib9 : List Entry9 := [
  e_PM_F9_f9_2,
  e_PM_F9_f9_21,
  e_PM_F9_f9_22,
  e_PM_F9_f9_23,
  e_PM_F9_f9_24,
  e_PM_F9_f9_25,
  e_PM_F9_f9_3,
  e_PM_F9_f9_32,
  e_PM_F9_f9_33,
  e_PM_F9_f9_34,
  e_PM_F9_f9_35,
  e_PM_F9_f9_36,
  e_PM_F9_f9_361,
  e_PM_F9_f9_37,
  e_PM_F9_f9_371,
  e_PM_F9_f9_4,
  e_PM_F9_f9_401,
  e_PM_F9_f9_41,
  e_PM_F9_f9_411,
  e_PM_F9_f9_42,
  e_PM_F9_f9_421,
  e_PM_F9_f9_5,
  e_PM_F9_f9_501,
  e_PM_F9_f9_51,
  e_PM_F9_f9_511,
  e_PM_F9_f9_52,
  e_PM_F9_f9_521,
  e_PM_F9_f9_31_printed
]

end Star9Cert
