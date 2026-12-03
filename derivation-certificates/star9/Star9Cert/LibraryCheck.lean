/-
GENERATED, do not edit. The kernel's check of the ✱9 library (libP_check is TautCheck.lean's).
Written by this project's unpublished exporter, version 0.1.2, from the
Principia formalization at 757ca2def9eb03ea2870531363f83ca0a1e826c0 (Lean 4.34.1), reading A,
28 entries; libP indices from derivation-certificates/DerivCert/library-manifest.tsv and
derivation-certificates/star9/Star9Cert/taut-manifest.tsv. The exporter is untrusted: the kernel
decides `check9 libP lib9 = true` (LibraryCheck.lean).
-/
import Star9Cert.Library
import Star9Cert.TautCheck

namespace Star9Cert

theorem lib9_length : lib9.length = 28 := by decide +kernel

theorem lib9_check : check9 libP lib9 = true := by decide +kernel

end Star9Cert
