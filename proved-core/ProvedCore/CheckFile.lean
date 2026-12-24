/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.6.2 (2026-12-21). `checkTranslated` was `checkFile` of `ProvedCoreMain.lean` (from the
small checker 0.3.2's `checker/Main.lean` at 65a990d, 94-111), moved here so that the unit tests reach it.
Reporting only: no theorem reads it.
-/
import ProvedCore.Proj
import ProvedCore.Report
import ProvedCore.Rewrite

namespace ProvedCore

/-- **What `check` reports for a rewritten file.** When the rewrite stopped at a projection, the declarations
before it are checked first: a reject among them is the report (exit 1; 0.6.2 for every projection, until 0.6.1
only for one the core can judge). Then the core judges the projection itself where it can (`Proj.judgeProj`, when
the failure carries a fault): 1 when it finds it invalid. Otherwise the file is declined (exit 2) with one line. -/
def checkTranslated (tr : Except Checker.Translate.Failure Reader.Rewrite.Result) (list : Bool) (budget : Nat) :
    Summary :=
  match tr with
  | .ok r => summarize (run r.decls.toList budget) list
  | .error fl =>
    let declinedMsg := s!"DECLINED: a projection could not be rewritten: {fl.msg}"
    let st := run fl.done.toList budget
    if st.rejected then summarize st list
    else match fl.fault with
      | none => ⟨2, declinedMsg, []⟩
      | some pf =>
        match runCM (E := st.env.env) budget (Proj.judgeProj st.env pf) st.env.pool with
        | .error (.reject m) =>
          ⟨1, s!"REJECTED: declaration {fl.done.size + 1} in file order: an invalid projection: {m} (the core's projection rule)", []⟩
        | .error e => ⟨2, declinedMsg ++ s!"; the core's projection rule: {e.msg}", []⟩
        | .ok () => ⟨2, declinedMsg, []⟩

end ProvedCore
