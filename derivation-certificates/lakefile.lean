import Lake
open Lake DSL

-- derivation-certificates 0.1.2
-- A mirror `Deriv` of the subject's `PM.Thm`, a lemma-node
-- certificate format with a boolean `check`, and `check_sound`. Lean core only: no
-- dependencies. See README.md.
package «derivation-certificates» where

@[default_target]
lean_lib DerivCert

-- tests and negative controls (built on demand: `lake build DerivCertTests`); the files in
-- DerivCertTests/MustFail/ and DerivCertTests/Axioms.lean are in no library: the build script
-- runs them with `lake env lean`
lean_lib DerivCertTests
