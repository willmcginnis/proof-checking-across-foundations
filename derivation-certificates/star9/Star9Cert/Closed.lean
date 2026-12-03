/-
GENERATED, do not edit. One closed theorem per ✱9 entry, its goal written out.
Written by this project's unpublished exporter, version 0.1.2, from the
Principia formalization at 757ca2def9eb03ea2870531363f83ca0a1e826c0 (Lean 4.34.1), reading A,
28 entries; libP indices from derivation-certificates/DerivCert/library-manifest.tsv and
derivation-certificates/star9/Star9Cert/taut-manifest.tsv. The exporter is untrusted: the kernel
decides `check9 libP lib9 = true` (LibraryCheck.lean).
-/
import Star9Cert.Sound
import Star9Cert.LibraryCheck

namespace Star9Cert

/-- ✱9·2 (PM.F9.f9_2), reading A: entry 0. -/
theorem Closed.PM.F9.f9_2 : Deriv9 [0] (.ex (.el (.or (.neg (.ap 0 (.bv 0))) (.ap 0 (.fv 0))))) :=
  Entry9.closed (check9_sound_get libP_check lib9_check 0 (by decide))

/-- ✱9·21 (PM.F9.f9_21), reading A: entry 1. -/
theorem Closed.PM.F9.f9_21 : Deriv9 [] (.all (.ex (.ex (.el (.or (.neg (.or (.neg (.ap 0 (.bv 1))) (.ap 1 (.bv 1)))) (.or (.neg (.ap 0 (.bv 0))) (.ap 1 (.bv 2)))))))) :=
  Entry9.closed (check9_sound_get libP_check lib9_check 1 (by decide))

/-- ✱9·22 (PM.F9.f9_22), reading A: entry 2. -/
theorem Closed.PM.F9.f9_22 : Deriv9 [] (.all (.ex (.ex (.el (.or (.neg (.or (.neg (.ap 0 (.bv 1))) (.ap 1 (.bv 1)))) (.or (.neg (.ap 0 (.bv 2))) (.ap 1 (.bv 0)))))))) :=
  Entry9.closed (check9_sound_get libP_check lib9_check 2 (by decide))

/-- ✱9·23 (PM.F9.f9_23), reading A: entry 3. -/
theorem Closed.PM.F9.f9_23 : Deriv9 [] (.all (.ex (.el (.or (.neg (.ap 0 (.bv 0))) (.ap 0 (.bv 1)))))) :=
  Entry9.closed (check9_sound_get libP_check lib9_check 3 (by decide))

/-- ✱9·24 (PM.F9.f9_24), reading A: entry 4. -/
theorem Closed.PM.F9.f9_24 : Deriv9 [] (.all (.ex (.el (.or (.neg (.ap 0 (.bv 1))) (.ap 0 (.bv 0)))))) :=
  Entry9.closed (check9_sound_get libP_check lib9_check 4 (by decide))

/-- ✱9·25 (PM.F9.f9_25), reading A: entry 5. -/
theorem Closed.PM.F9.f9_25 : Deriv9 [] (.all (.ex (.el (.or (.neg (.or (.lt 0) (.ap 0 (.bv 0)))) (.or (.lt 0) (.ap 0 (.bv 1))))))) :=
  Entry9.closed (check9_sound_get libP_check lib9_check 5 (by decide))

/-- ✱9·3 (PM.F9.f9_3), reading A: entry 6. -/
theorem Closed.PM.F9.f9_3 : Deriv9 [] (.all (.ex (.ex (.el (.or (.neg (.or (.ap 0 (.bv 1)) (.ap 0 (.bv 0)))) (.ap 0 (.bv 2))))))) :=
  Entry9.closed (check9_sound_get libP_check lib9_check 6 (by decide))

/-- ✱9·32 (PM.F9.f9_32), reading A: entry 7. -/
theorem Closed.PM.F9.f9_32 : Deriv9 [] (.all (.el (.or (.neg (.lt 0)) (.or (.ap 0 (.bv 0)) (.lt 0))))) :=
  Entry9.closed (check9_sound_get libP_check lib9_check 7 (by decide))

/-- ✱9·33 (PM.F9.f9_33), reading A: entry 8. -/
theorem Closed.PM.F9.f9_33 : Deriv9 [0] (.ex (.el (.or (.neg (.lt 0)) (.or (.ap 0 (.bv 0)) (.lt 0))))) :=
  Entry9.closed (check9_sound_get libP_check lib9_check 8 (by decide))

/-- ✱9·34 (PM.F9.f9_34), reading A: entry 9. -/
theorem Closed.PM.F9.f9_34 : Deriv9 [] (.all (.ex (.el (.or (.neg (.ap 0 (.bv 0))) (.or (.lt 0) (.ap 0 (.bv 1))))))) :=
  Entry9.closed (check9_sound_get libP_check lib9_check 9 (by decide))

/-- ✱9·35 (PM.F9.f9_35), reading A: entry 10. -/
theorem Closed.PM.F9.f9_35 : Deriv9 [] (.all (.ex (.el (.or (.neg (.ap 0 (.bv 1))) (.or (.lt 0) (.ap 0 (.bv 0))))))) :=
  Entry9.closed (check9_sound_get libP_check lib9_check 10 (by decide))

/-- ✱9·36 (PM.F9.f9_36), reading A: entry 11. -/
theorem Closed.PM.F9.f9_36 : Deriv9 [] (.all (.ex (.el (.or (.neg (.or (.lt 0) (.ap 0 (.bv 0)))) (.or (.ap 0 (.bv 1)) (.lt 0)))))) :=
  Entry9.closed (check9_sound_get libP_check lib9_check 11 (by decide))

/-- ✱9·361 (PM.F9.f9_361), reading A: entry 12. -/
theorem Closed.PM.F9.f9_361 : Deriv9 [] (.all (.ex (.el (.or (.neg (.or (.ap 0 (.bv 0)) (.lt 0))) (.or (.lt 0) (.ap 0 (.bv 1))))))) :=
  Entry9.closed (check9_sound_get libP_check lib9_check 12 (by decide))

/-- ✱9·37 (PM.F9.f9_37), reading A: entry 13. -/
theorem Closed.PM.F9.f9_37 : Deriv9 [] (.all (.ex (.el (.or (.neg (.or (.lt 0) (.ap 0 (.bv 1)))) (.or (.ap 0 (.bv 0)) (.lt 0)))))) :=
  Entry9.closed (check9_sound_get libP_check lib9_check 13 (by decide))

/-- ✱9·371 (PM.F9.f9_371), reading A: entry 14. -/
theorem Closed.PM.F9.f9_371 : Deriv9 [] (.all (.ex (.el (.or (.neg (.or (.ap 0 (.bv 1)) (.lt 0))) (.or (.lt 0) (.ap 0 (.bv 0))))))) :=
  Entry9.closed (check9_sound_get libP_check lib9_check 14 (by decide))

/-- ✱9·4 (PM.F9.f9_4), reading A: entry 15. -/
theorem Closed.PM.F9.f9_4 : Deriv9 [] (.all (.ex (.el (.or (.neg (.or (.lt 0) (.or (.lt 1) (.ap 0 (.bv 0))))) (.or (.lt 1) (.or (.lt 0) (.ap 0 (.bv 1)))))))) :=
  Entry9.closed (check9_sound_get libP_check lib9_check 15 (by decide))

/-- ✱9·401 (PM.F9.f9_401), reading A: entry 16. -/
theorem Closed.PM.F9.f9_401 : Deriv9 [] (.all (.ex (.el (.or (.neg (.or (.lt 0) (.or (.lt 1) (.ap 0 (.bv 1))))) (.or (.lt 1) (.or (.lt 0) (.ap 0 (.bv 0)))))))) :=
  Entry9.closed (check9_sound_get libP_check lib9_check 16 (by decide))

/-- ✱9·41 (PM.F9.f9_41), reading A: entry 17. -/
theorem Closed.PM.F9.f9_41 : Deriv9 [] (.all (.ex (.el (.or (.neg (.or (.lt 0) (.or (.ap 0 (.bv 0)) (.lt 1)))) (.or (.ap 0 (.bv 1)) (.or (.lt 0) (.lt 1))))))) :=
  Entry9.closed (check9_sound_get libP_check lib9_check 17 (by decide))

/-- ✱9·411 (PM.F9.f9_411), reading A: entry 18. -/
theorem Closed.PM.F9.f9_411 : Deriv9 [] (.all (.ex (.el (.or (.neg (.or (.lt 0) (.or (.ap 0 (.bv 1)) (.lt 1)))) (.or (.ap 0 (.bv 0)) (.or (.lt 0) (.lt 1))))))) :=
  Entry9.closed (check9_sound_get libP_check lib9_check 18 (by decide))

/-- ✱9·42 (PM.F9.f9_42), reading A: entry 19. -/
theorem Closed.PM.F9.f9_42 : Deriv9 [] (.all (.ex (.el (.or (.neg (.or (.ap 0 (.bv 0)) (.or (.lt 0) (.lt 1)))) (.or (.lt 0) (.or (.ap 0 (.bv 1)) (.lt 1))))))) :=
  Entry9.closed (check9_sound_get libP_check lib9_check 19 (by decide))

/-- ✱9·421 (PM.F9.f9_421), reading A: entry 20. -/
theorem Closed.PM.F9.f9_421 : Deriv9 [] (.all (.ex (.el (.or (.neg (.or (.ap 0 (.bv 1)) (.or (.lt 0) (.lt 1)))) (.or (.lt 0) (.or (.ap 0 (.bv 0)) (.lt 1))))))) :=
  Entry9.closed (check9_sound_get libP_check lib9_check 20 (by decide))

/-- ✱9·5 (PM.F9.f9_5), reading A: entry 21. -/
theorem Closed.PM.F9.f9_5 : Deriv9 [] (.all (.ex (.el (.or (.neg (.or (.neg (.lt 0)) (.lt 1))) (.or (.neg (.or (.lt 0) (.ap 0 (.bv 0)))) (.or (.lt 1) (.ap 0 (.bv 1)))))))) :=
  Entry9.closed (check9_sound_get libP_check lib9_check 21 (by decide))

/-- ✱9·501 (PM.F9.f9_501), reading A: entry 22. -/
theorem Closed.PM.F9.f9_501 : Deriv9 [] (.all (.ex (.el (.or (.neg (.or (.neg (.lt 0)) (.lt 1))) (.or (.neg (.or (.lt 0) (.ap 0 (.bv 1)))) (.or (.lt 1) (.ap 0 (.bv 0)))))))) :=
  Entry9.closed (check9_sound_get libP_check lib9_check 22 (by decide))

/-- ✱9·51 (PM.F9.f9_51), reading A: entry 23. -/
theorem Closed.PM.F9.f9_51 : Deriv9 [] (.all (.ex (.el (.or (.neg (.or (.neg (.lt 0)) (.ap 0 (.bv 0)))) (.or (.neg (.or (.lt 0) (.lt 1))) (.or (.ap 0 (.bv 1)) (.lt 1))))))) :=
  Entry9.closed (check9_sound_get libP_check lib9_check 23 (by decide))

/-- ✱9·511 (PM.F9.f9_511), reading A: entry 24. -/
theorem Closed.PM.F9.f9_511 : Deriv9 [] (.all (.ex (.el (.or (.neg (.or (.neg (.lt 0)) (.ap 0 (.bv 1)))) (.or (.neg (.or (.lt 0) (.lt 1))) (.or (.ap 0 (.bv 0)) (.lt 1))))))) :=
  Entry9.closed (check9_sound_get libP_check lib9_check 24 (by decide))

/-- ✱9·52 (PM.F9.f9_52), reading A: entry 25. -/
theorem Closed.PM.F9.f9_52 : Deriv9 [] (.all (.ex (.el (.or (.neg (.or (.neg (.ap 0 (.bv 1))) (.lt 0))) (.or (.neg (.or (.ap 0 (.bv 0)) (.lt 1))) (.or (.lt 0) (.lt 1))))))) :=
  Entry9.closed (check9_sound_get libP_check lib9_check 25 (by decide))

/-- ✱9·521 (PM.F9.f9_521), reading A: entry 26. -/
theorem Closed.PM.F9.f9_521 : Deriv9 [] (.all (.ex (.el (.or (.neg (.or (.neg (.ap 0 (.bv 0))) (.lt 0))) (.or (.neg (.or (.ap 0 (.bv 1)) (.lt 1))) (.or (.lt 0) (.lt 1))))))) :=
  Entry9.closed (check9_sound_get libP_check lib9_check 26 (by decide))

/-- ✱9·31 (PM.F9.f9_31_printed), reading A: entry 27. -/
theorem Closed.PM.F9.f9_31_printed : Deriv9 [] (.all (.ex (.all (.el (.or (.neg (.or (.ap 0 (.bv 2)) (.ap 0 (.bv 0)))) (.ap 0 (.bv 1))))))) :=
  Entry9.closed (check9_sound_get libP_check lib9_check 27 (by decide))

end Star9Cert
