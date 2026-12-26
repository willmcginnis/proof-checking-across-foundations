import Lake
open Lake DSL

-- kernel-acceptance-link 0.7.0: the
-- headline theorems of bounded-fragment/link/ for the first subject, the first subject with String kept and ✱9 without
-- ✱9·31, without the hypothesis that the proved core's run accepted it. `KernelAcceptanceLink/<Subject>Accepted.lean`
-- proves, by terms Lean's kernel checks, that the subject's declarations pass con-leche's judgments (no Mathlib);
-- `General.lean` has the general theorems with that fact as a hypothesis; `<Subject>.lean` has the headline theorems
-- (Mathlib, through the existing link package, which is required unchanged). This project builds it inside throwaway containers
-- with its unpublished build script. 0.3.1: a control for the closure check and two docstrings; no statement or
-- proof of a theorem of the package changed.
-- 0.4.0: a fourth subject, ✱9 with ✱9·31 (Star9FullAccepted.lean, Star9Full.lean and their tests). Of the existing files only comments changed: the licence tag of General.lean, and sentences in FirstSubject.lean, Star9.lean, Star9Accepted.lean, StringKept.lean and StringKeptAccepted.lean.
-- 0.5.0: for each subject, the whole statement of the theorem for every file (`Good 3 ZFSet.{3} <Subject>.decls`, bounded-fragment/link/
-- 0.6.0) with no hypothesis: <Subject>Good.lean, their tests and must-fail files. No existing Lean file changed.
-- 0.5.1: comments only, in <Subject>Good.lean and MustFail/Good<Subject>WrongDeclaration.lean; the README.
-- 0.6.0: chapters of the Principia formalization (✱2 and ✱54 of release 11.0.0, each with all it uses), the statement for a file
-- that may have axioms (`GoodWith`), and tools for the controls about an altered file. No existing theorem changed; of the existing Lean files
-- only the test KernelAcceptanceLinkTests/Closure.lean did (`checkModule` takes the least number of constants).
-- 0.7.0: KernelAcceptancePropositions/, a library of its own: one file with all numbered propositions of a release of the Principia formalization. It is not built by `lake build`:
-- it needs the export unpacked beside its .xz, and some time (../README.md, Building). No existing Lean file of the package changed.
package «kernel-acceptance-link» where

-- the order of bounded-fragment/link/lakefile.lean: a dependency shared by several packages resolves to the
-- first requirement of its name (Mathlib at the revision bounded-chain pins; the one vendored fragment)
require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
require «con-leche» from "../../proved-core/vendor/con-leche-fragment-4d39834"
require «bounded-fragment» from "../../bounded-fragment"
require «bounded-chain» from "../../bounded-chain"
require «proved-core» from "../../proved-core"
require «bounded-fragment-link» from "../../bounded-fragment/link"
require «kernel-acceptance» from ".."

@[default_target]
lean_lib KernelAcceptanceLink where
  globs := #[.submodules `KernelAcceptanceLink]
  allowNonModules := true
  -- `-KproducerLib=PATH`, a library that this project's build script makes: the producer as native code. Faster, and nothing else: Lean's kernel checks what it writes either way
  weakLeanArgs := match get_config? producerLib with
    | some p => #[s!"--load-dynlib={p}"]
    | none => #[]

-- Tests that compile. Must-fail files live in MustFail/ (no library); the build script elaborates them one by one.
lean_lib KernelAcceptanceLinkTests where
  globs := #[.submodules `KernelAcceptanceLinkTests]
  allowNonModules := true

-- the producer as native code, as above
lean_lib KernelAcceptancePropositions where
  globs := #[.submodules `KernelAcceptancePropositions]
  allowNonModules := true
  weakLeanArgs := match get_config? producerLib with
    | some p => #[s!"--load-dynlib={p}"]
    | none => #[]

lean_lib KernelAcceptancePropositionsTests where
  globs := #[.submodules `KernelAcceptancePropositionsTests]
  allowNonModules := true
  weakLeanArgs := match get_config? producerLib with
    | some p => #[s!"--load-dynlib={p}"]
    | none => #[]
