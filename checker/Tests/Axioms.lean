/-
SPDX-License-Identifier: MIT OR Apache-2.0
Prints the axioms each main definition depends on. Run with
`lake env lean Tests/Axioms.lean`; the expected answer for every one is
that it depends on no axioms, or only on Lean's standard ones.
-/
import Checker

#print axioms Checker.Level.le
#print axioms Checker.Level.eq
#print axioms Checker.Level.normalForms
#print axioms Checker.Json.parseLine
#print axioms Checker.Export.parseBytes
#print axioms Checker.Filter.reasons
#print axioms Checker.Read.nameStrings
#print axioms Checker.Translate.run
#print axioms Checker.Emit.lines
#print axioms Checker.Core.inst
#print axioms Checker.Core.instL
#print axioms Checker.Core.synEq
#print axioms Checker.Reduce.unfold?
#print axioms Checker.Typing.infer
#print axioms Checker.Typing.defEq
#print axioms Checker.Check.checkDefOk
#print axioms Checker.Check.runDecls
#print axioms Checker.Check.judgeProj
#print axioms Checker.Typing.whnf
#print axioms Checker.Typing.iota
#print axioms Checker.Induct.checkBlock
#print axioms Checker.Induct.install
