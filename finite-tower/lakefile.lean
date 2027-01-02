import Lake
open Lake DSL

-- finite-tower 0.4.0: what is accepted within N levels of types has a model in a
-- finite tower of types over the natural numbers. A tower is 0: the naturals, k+1: all sets of members of k. Nothing here is a claim about
-- Principia. con-leche's judgments, proved-core, bounded-fragment and zf-stages are imported or copied, never changed in place.
package «finite-tower» where
  leanOptions := #[⟨`autoImplicit, false⟩]

require «con-leche» from "../proved-core/vendor/con-leche-fragment-4d39834"

@[default_target]
lean_lib FiniteTower where
  globs := #[.submodules `FiniteTower]
  allowNonModules := true
