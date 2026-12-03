import Lake
open Lake DSL

-- bounded-chain 0.1.1: con-leche's fragment classes with the
-- universe chain bounded at N (`BoundedChain/Classes.lean`), the link to the unchanged upstream
-- classes (`BoundedChain/Link.lean`), the inductive-type library from the bounded universes
-- (`BoundedChain/IndB.lean`), and the instance in Mathlib's `ZFSet` with every field proved
-- (`BoundedChain/ZF/`).
-- This project builds it inside throwaway containers, with its unpublished build script.
-- 0.1.1: the class-shape gate checks the bound premise's binder kind,
-- the audit states what it measures, and the build script verifies the vendored fragment below
-- against its pinned manifest; definitions and proofs unchanged.
--
package «bounded-chain» where

-- Mathlib first (Lake resolves a shared transitive dependency to the first pin it meets), at the
-- rev proved-core/bridge-mathlib pins: tag v4.36.0 = fc4f59e, built from source in the guest
-- (the build script sets MATHLIB_NO_CACHE_ON_UPDATE=1).
require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

-- con-leche's proof fragment, the unchanged vendored copy, by path (read only; used by
-- `BoundedChain/Link.lean` and by the class-shape test `BoundedChainTests/ShapeGate.lean`;
-- checked against a pinned digest by this project's unpublished build script before use).
require «con-leche» from "../proved-core/vendor/con-leche-fragment-4d39834"

@[default_target]
lean_lib BoundedChain where
  globs := #[.submodules `BoundedChain]
  -- classic files (no `module` header), as in proved-core/bridge-mathlib
  allowNonModules := true

-- Tests that compile (the controls' twins and falsity theorems, the audit). The must-fail files live in
-- MustFail/ (no library) and are elaborated one by one by the build script, never built here.
lean_lib BoundedChainTests where
  globs := #[.submodules `BoundedChainTests]
  allowNonModules := true
