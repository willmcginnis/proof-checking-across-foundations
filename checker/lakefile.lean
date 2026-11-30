import Lake
open Lake DSL

-- small-checker 0.3.2 (2026-11-29; `checker --version` prints the version): the small
-- checker, built against con-leche's proof fragment (whitepaper/Fragment, library
-- WhitepaperFragment), imported unchanged. The trusted core is Core, Reduce, Typing,
-- Check and Induct; the tests are under Tests/.
package «small-checker» where

require «con-leche» from git
  "https://github.com/leanprover/con-leche" @ "4d3983423b57b7aa127118e1677517e5b40b959e"

lean_lib Checker where

@[default_target]
lean_exe checker where
  root := `Main

lean_exe «level-tests» where
  root := `Tests.LevelTests

lean_exe «core-tests» where
  root := `Tests.CoreTests

lean_exe mutate where
  root := `Tests.Mutate

lean_exe «reader-tests» where
  root := `Tests.ReaderTests
