import Lake
open Lake DSL

-- bounded-fragment 0.1.0: an edited copy of the class-dependent part of
-- con-leche's proof fragment (whitepaper/Fragment at 4d39834), in namespace `BoundedFragment`, whose
-- universe-chain laws hold only up to the bound its classes carry, with the fragment's soundness and
-- `model_exists` restated over bounded level valuations. Every judgment (syntax, levels, environments,
-- Red/DefEq/Infer, DefOk/ThmOk/IndOk, Decl, Checks) is imported from the unchanged vendored copy, never
-- copied. This project builds it inside throwaway
-- containers, with its unpublished build script. The link to proved-core and bounded-chain (which needs
-- Mathlib) is the separate package link/.
-- 0.2.0 (not published): BoundedFragment/Axioms/, a layer over the unchanged judgments: a list of declarations in which Lean's own `propext` is given
-- without a proof has a model too. The other modules are as they were (their headers still say 0.1.0).
-- 0.3.0 (not published): Quot/ and Choice/: Lean's quotient constants, `Quot.sound` and `Classical.choice` have a model too, all in one list (Axioms/Given.lean, Choice/All.lean).
-- 0.3.1 (not published): comments alone (Quot/Decls.lean: where `auxFree` is).
-- 0.3.2: comments alone: the notice in Axioms/Given.lean, which is Apache-2.0 only (a step of con-leche's), and words in Choice/All.lean and Quot/Values.lean.
-- 0.4.0: ProjField.lean: the value, in the model, of the term that stands for a projection.
-- 0.5.0: Eta/: con-leche's rules with one more, structure eta: they contain con-leche's, they are sound within the bound,
-- and a list of declarations that they accept has a model, under the conditions of `model_exists_all`.
package «bounded-fragment» where

-- con-leche's proof fragment, the unchanged vendored copy, by path (read only; verified by the build script
-- against a pinned digest before anything reads it).
require «con-leche» from "../proved-core/vendor/con-leche-fragment-4d39834"

@[default_target]
lean_lib BoundedFragment where
  globs := #[.submodules `BoundedFragment]
  -- classic files (no `module` header), as in bounded-chain/
  allowNonModules := true

-- Tests that compile (the patch gate, controls' twins, the audit). Must-fail files live in MustFail/ (no
-- library) and are elaborated one by one by the build script, never built here.
lean_lib BoundedFragmentTests where
  globs := #[.submodules `BoundedFragmentTests]
  allowNonModules := true
