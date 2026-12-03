import Lake
open Lake DSL

-- star9-certificates-fidelity
-- The fidelity package of the ✱9 derivation certificates:
-- the link `Star9Fidelity.link` from the
-- core's `Deriv9` to the subject's `Thm9` under reading A, and each of the subject's 28 ✱9
-- statements restated with the subject's own declared type at `Reading.printed` as its
-- statement (`type_of% (@PM.F9.X V S Reading.printed τ)`). Toolchain: the subject's (Lean 4.34.1).
--
-- This project builds it with its unpublished fidelity build script, which copies the core's
-- sources (not their .lake) into a scratch layout first, so this 4.34.1 build never shares a build
-- directory with the core's 4.36.0 build (as the core's fidelity package).
package «star9-certificates-fidelity» where

-- the subject, at the pin this project checks (release 2.0.0)
require PM from git "https://github.com/willmcginnis/principia-mathematica-lean" @ "757ca2def9eb03ea2870531363f83ca0a1e826c0"

-- the ✱9 core, by path (it requires the core, derivation-certificates, by path in turn)
require «star9-certificates» from ".."

-- Star9Fidelity.lean imports Den, Link, Rederive and Gate. Not in any library, run by the script
-- with `lake env lean`: Star9Fidelity/GateRun.lean and Star9FidelityTests/*.lean.
@[default_target]
lean_lib Star9Fidelity
