/-
SPDX-License-Identifier: MIT OR Apache-2.0
proved-core 0.7.0: a re-implementation of the small checker's checks (0.3.2's and, for what is new since, 0.6.0's),
proved by construction against con-leche's proof fragment (whitepaper/Fragment at commit 4d39834, vendored unchanged
since 0.4.1). 0.3.0 added inductive blocks (`Decl.ind` with `IndOk`) and ι. 0.4.0 added `ProvedCore/IndModel/`, which
restates the model theorem under `UnivLib` (`UnivLib` and `IndLib` each give the other) and under
`ConLeche.SetTheory`, which suffices for it; the separate package `bridge-mathlib/` restates it on Mathlib's `ZFSet`
assuming ω inaccessible cardinals. 0.5.0 compares a recursor up to Lean's consumed binder annotations, each required to
be the identity (`InductSpec`), reads Nat literals as terms (`NatLit`, `Reader`; the number each term denotes is proved, what the file's constants mean is not), and reduces by K (`Typing`). 0.6.0: blocks with reflexive fields are checked, no longer
declined (`InductSpec`, `Reader`).
0.6.1: docstrings corrected (what a block's
records agree with, where Lean consumes annotations, which Nat operations its kernel computes); a literal
pin's decline line says when the file declares a name more than once (`Reader`). No statement changed.
0.6.2: every control character, line separator and most direction characters of a
printed name is escaped (`Report`), a literal pin's line names a name declared twice only inside the failing closure
(`Reader`), and the declarations before a projection that cannot be rewritten are checked
(`CheckFile`). No statement changed.
0.6.3: the escape also covers U+061C, U+200B to U+200F, U+2060 to
U+206F and U+FEFF; texts that said more than it does narrowed. No statement changed.
0.7.0: a declaration of one of the names Lean's kernel
removes from binder types (`outParam`, `semiOutParam`, `optParam`, `autoParam`) that is not the identity on its type
argument is declined (`InductSpec`, `Check`); two new theorems say that no accepted declaration is one
(`accepted_annotation_names`, `run_annotation_names`). No existing statement changed.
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
import ProvedCore.CheckFile
import ProvedCore.IndModel
import ProvedCore.NatLit
import ProvedCore.Reader
