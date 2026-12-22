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
#print axioms Checker.Check.checkTranslated
#print axioms Checker.Check.renderLines
#print axioms Checker.Typing.whnf
#print axioms Checker.Typing.iota
#print axioms Checker.Induct.checkBlock
#print axioms Checker.Induct.install
#print axioms Checker.NatLit.natLitTerm
#print axioms Checker.Read.exprTerms
#print axioms Checker.Read.largeLitGuard
#print axioms Checker.Induct.consumeRecAnnW
#print axioms Checker.Induct.annIdentB
#print axioms Checker.Induct.annNameWhy
#print axioms Checker.Typing.iotaCtor
-- checker 0.4.1: the literal pins (Checker/NatArith.lean, the text shared with proved-core's Reader.lean;
-- Checker/NatPin.lean, the generated tables)
#print axioms Checker.NatArith.PinM
#print axioms Checker.NatArith.pinTick
#print axioms Checker.NatArith.pinQuote
#print axioms Checker.NatArith.pinNames
#print axioms Checker.NatArith.pinOptNat
#print axioms Checker.NatArith.pinOptName
#print axioms Checker.NatArith.pinLevel
#print axioms Checker.NatArith.pinLevels
#print axioms Checker.NatArith.pinExpr
#print axioms Checker.NatArith.pinFConst
#print axioms Checker.NatArith.pinDecl
#print axioms Checker.NatArith.pinDeclNames
#print axioms Checker.NatArith.natClosureLines
#print axioms Checker.NatArith.natClosureTextUpTo
#print axioms Checker.NatArith.natBasisRoots
#print axioms Checker.NatArith.natOpNames
#print axioms Checker.NatArith.natBasisLine
#print axioms Checker.NatArith.natOpLine
#print axioms Checker.NatArith.natClosureIsPinned
#print axioms Checker.NatArith.declaresName
#print axioms Checker.NatArith.redeclaredName?
#print axioms Checker.NatArith.redeclaredNote
#print axioms Checker.NatArith.natPinsDecline
#print axioms Checker.NatArith.hasNatLiteral
#print axioms Checker.NatArith.pinDeclineWith
#print axioms Checker.NatArith.pinDecline?
#print axioms Checker.NatPin.natBasisPins
#print axioms Checker.NatPin.natOpPins
