/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment, the link package bounded-fragment/link/.
Counts of the generated first subject, by the interpreter (`#eval`), printed beside the kernel
measurements of BoundedFragmentLinkTests/FirstSubject*.lean so a failing `decide` can be read.
Run by this project's unpublished link harness with `lake env lean` (not part of any library).
-/
import BoundedFragmentLink.FirstSubject.Decls
import ProvedCore.EndToEnd
import BoundedFragment.Census

open BoundedFragmentLink

attribute [local instance] ProvedCore.classicalOracle

#eval s!"COUNTS decls={FirstSubject.decls.length}"
#eval s!"COUNTS toDecls={(FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted).length}"
#eval s!"COUNTS storesAll={(Fragment.storesAll (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted)).length}"

/-- The first subject's fragment declarations (each declaration accepted). -/
def fragDecls : List Fragment.Decl := FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted

#eval s!"COUNTS closure(1000000)={(BoundedFragment.censusClosure 1000000 fragDecls).length} closure(2000000)={(BoundedFragment.censusClosure 2000000 fragDecls).length}"
#eval s!"COUNTS levelCensus3={BoundedFragment.levelCensus 3 (BoundedFragment.censusClosure 1000000 fragDecls) fragDecls} levelCensus2={BoundedFragment.levelCensus 2 (BoundedFragment.censusClosure 1000000 fragDecls) fragDecls} covers={BoundedFragment.censusCovers (BoundedFragment.censusClosure 1000000 fragDecls) fragDecls}"
#eval s!"COUNTS maxValuation={((BoundedFragment.censusClosure 1000000 fragDecls).map fun p => p.2.foldl max 0).foldl max 0} pairs-with-nonzero={((BoundedFragment.censusClosure 1000000 fragDecls).filter fun p => p.2.any (· != 0)).length}"

#eval s!"COUNTS entries={(fragDecls.flatMap BoundedFragment.declEntries).length} const-nodes={((fragDecls.flatMap BoundedFragment.declEntries).flatMap fun e => e.2.2.flatMap BoundedFragment.exprConsts).length}"
#eval (([25, 50, 100, 200, 378].map fun k => s!"k={k}: closure={(BoundedFragment.censusClosure 1000000 (fragDecls.take k)).length} census3={BoundedFragment.levelCensus 3 (BoundedFragment.censusClosure 1000000 (fragDecls.take k)) (fragDecls.take k)}")
  |> String.intercalate "; ") |> ("COUNTS prefixes " ++ ·)
