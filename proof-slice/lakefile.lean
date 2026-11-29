import Lake
open Lake DSL

-- proof-slice 0.1.0 (2026-11-29): a side study beside the small checker. A tiny type inference over the
-- con-leche proof fragment's own terms, proved to produce the fragment's `Infer` judgement, in
-- two styles (prove afterwards, and proof-carrying), plus head reduction, declaration checks
-- and an end-to-end theorem through the fragment's `model_exists`. Separate from `checker/`.
package «proof-slice» where

require «con-leche» from git
  "https://github.com/leanprover/con-leche" @ "4d3983423b57b7aa127118e1677517e5b40b959e"

@[default_target]
lean_lib ProofSlice where

-- stage 1: needs only the fragment's rules (`Fragment.Rules`, 6 modules)
@[default_target]
lean_exe «slice-tests» where
  root := `Tests.SliceTests

-- stage 2: needs the fragment's declarations (`Fragment.Modular`)
@[default_target]
lean_exe «decl-tests» where
  root := `Tests.DeclTests
