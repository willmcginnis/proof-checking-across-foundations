import Lake
open Lake DSL

-- star9-certificates: the ✱9 core (reading A).
-- Lean core and the core
-- `DerivCert` (the package one directory up) only: no Std, no Mathlib, no subject source.
package «star9-certificates» where

require «derivation-certificates» from ".."

@[default_target]
lean_lib Star9Cert

-- tests and negative controls (built on demand: `lake build Star9CertTests`)
lean_lib Star9CertTests
