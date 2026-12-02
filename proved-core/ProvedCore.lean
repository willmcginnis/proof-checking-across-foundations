/-
SPDX-License-Identifier: MIT OR Apache-2.0
proved-core 0.4.0: a re-implementation of the small checker 0.3.2's checks,
proved by construction against con-leche's proof fragment (whitepaper/Fragment at commit
4d39834); 0.3.0 added inductive blocks (`Decl.ind` with `IndOk`) and ι.
0.4.0 adds `ProvedCore/IndModel/`, which restates the model theorem under `UnivLib` (`UnivLib`
and `IndLib` each give the other) and under `ConLeche.SetTheory`, which suffices for it. The
separate package `bridge-mathlib/` restates it on Mathlib's `ZFSet` assuming ω inaccessible
cardinals.
-/
import ProvedCore.Basics
import ProvedCore.Lists
import ProvedCore.Env
import ProvedCore.Term
import ProvedCore.InductSpec
import ProvedCore.LevelDefs
import ProvedCore.LevelSound
import ProvedCore.LevelFacts
import ProvedCore.Reduce
import ProvedCore.Typing
import ProvedCore.Iota
import ProvedCore.Induct
import ProvedCore.Check
import ProvedCore.EndToEnd
import ProvedCore.Proj
import ProvedCore.Report
import ProvedCore.IndModel
