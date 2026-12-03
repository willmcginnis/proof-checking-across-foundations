import Lake
open Lake DSL

-- derivation-certificates-fidelity 0.2.4
-- The fidelity package:
-- the mirror `Deriv` of the core is
-- proved equivalent to the subject's `PM.Thm` (`Fidelity.thm_iff_deriv`), and each of the
-- subject's 195 theorems is re-derived (193 from the certificates, 2 by induction from those) with the subject's own declared
-- type as its statement (`type_of% @PM.X`). Toolchain: the subject's (Lean 4.34.1).
--
-- Build it from a copy of this repository in which the core has not been built (../README.md, Building),
-- so that this 4.34.1 build never shares a build
-- directory with the core's 4.36.0 build.
package «derivation-certificates-fidelity» where

-- the subject, at the pin this project checks
require PM from git "https://github.com/willmcginnis/principia-mathematica-lean" @ "6b95af939c05816f51389f9bc3f41a275af0804f"

-- the core, by path (in the scratch copy, the core's sources sit one level up)
require «derivation-certificates» from ".."

-- Fidelity.lean imports Translate, Rederive, the walk's functions and (0.2.1) the gate's entry point,
-- Fidelity.NoSubjectGate. Not in any library, run by
-- the script with `lake env lean`: Fidelity/NoSubjectProof.lean, FidelityTests/*.lean and
-- FidelityTests/MustFail/*.lean.
@[default_target]
lean_lib Fidelity
