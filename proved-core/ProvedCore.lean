/-
SPDX-License-Identifier: MIT OR Apache-2.0
proved-core 0.14.0 (2026-12-24). What each version brought, the oldest first. 0.5.0 (2026-12-03): the core, proved by construction against con-leche's proof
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
proved-core 0.8.0 (2026-12-22): the core remembers. It computes on terms of
its own that carry a hash and how far their variables reach, and map to con-leche's (`Tm`); it keeps what it has worked
out, each entry with its derivation (`Memo`); it replaces several variables in one walk (`Subst`); what it finds for a term it finds in the part of the context that the term reaches, and may use
in a longer one (`Weaken`, proved for every rule of the fragment); and it uses η (`Typing`). More files are accepted. No statement in `Check.lean`, `EndToEnd.lean`, `InductSpec.lean` or
`IndModel/`
changed; the inner functions now return their derivations about con-leche's terms of the core's own.
proved-core 0.8.1 (2026-12-22): walks that spend no budget and followed a large term or level as a tree remember its larger stored parts (`Tm`,
`LevelShare`, `Env`), the arguments of a spine are typed at one depth, and an η that is only tried has a budget of its own (`Typing`). No statement
changed.
proved-core 0.8.2 (2026-12-23): levels of the core's own, with a hash and a size kept (`LevelShare`), so that many
large levels, or constants with many level parameters, cost less; lists gone through are charged (`Basics`);
an η is capped only in lazy δ's try, and a budget that ran out is never taken for an answer (`trying`). The level check of `verify` remembers the larger stored parts (`LevelSearch`, `EveryFile`). No
statement in `Check.lean`, `EndToEnd.lean`, `InductSpec.lean` or `IndModel/` changed.
proved-core 0.9.0 (2026-12-23): arithmetic. For numbers of any
size, `Nat.ble`, `Nat.beq`, `Nat.add`, `Nat.mul`, `Nat.sub`, `Nat.pred` and `Nat.pow` give what ordinary arithmetic gives by
con-leche's own rules, proved by induction (`Numbers/`), given facts about the stored constants that the core checks when a constant is stored (`PEnv.num`). It compares and decides numbers with it
(`NumStep`), and goes the ordinary way where a fact fails. The
reader takes string literals (`StrLit`, `StrPin`) and projections whose type depends on an earlier field. No statement in
`Check.lean`, `EndToEnd.lean`, `InductSpec.lean` or `IndModel/` changed.
proved-core 0.9.1 (2026-12-23): the reader. A projection out of a recursive structure is written rightly, and the
rewrite has a budget (`Rewrite`, in place of `DepProj` and of the vendored pass); surrogate escapes without a partner are malformed, and long numbers
and names are declined before they cost anything (`ReaderScan`, `Reader.nameTable`); the pins of the numbers are compared whatever the
order of the lines, and their closure is found in one walk (`Reader`). The core and every statement are unchanged.
proved-core 0.9.2 (2026-12-23). Two valid files are no longer rejected or declined: one that declares something of its own under the names
`Nat.zero` and `Nat.succ` (`NumStep.numCmp`: two numbers differ only where these are known to be Lean's constructors), and one with a projection out of a proof whose field
types name earlier fields (`Typing.orProofs`: where congruence shows nothing, are both sides proofs?). Four blocks that Lean accepts and this core cannot derive are declined, not
rejected (`Induct.binderBoundP`, `InductSpec.eqOrAnn`). And more walks along lists are charged. No statement changed.
proved-core 0.9.3 (2026-12-23). Two kinds of valid files that 0.9.2 no longer accepted at the usual budget are accepted again: to ask whether two stuck
terms are proofs has a quarter of what is left (`Typing.orProofs`), and the comparison of two levels is charged only for the branches it goes into (`Basics.chargeLevels`). The conversion
of a term remembers a constant or a sort with a long level (`Tm.exprRoom`), and the caps of a block come before its heads are looked for (`Check.chargeParamLevels`). No statement
changed.
proved-core 0.10.0 (2026-12-23, not published): a file with Lean's own `propext`: its check (`AxiomFile`), a function over the core's own `judge`, and its reader and
report (`AxiomReader`). The core, `check`, and every statement are unchanged.
proved-core 0.11.0 (2026-12-23, not published): Lean's quotient constants, `Quot.sound` and `Classical.choice` too (`AxiomFile`, `AxiomReader`), and the two names the core keeps
for itself beside them (`AuxFree`). The run's state may start from another environment than the empty one (`St.start`); every statement about `run` is unchanged.
proved-core 0.11.1 (2026-12-23, not published): the quotient records are taken in the two orders nanoda takes alone (`AxiomReader.quotRuns`), and the yes of a file with
them says that the core stores two constants of its own beside them. No statement changed.
proved-core 0.11.2 (2026-12-23): the report alone (`AxiomReader`, the command line). A file that ends with the quotient records has its last declaration named as
it stands there, and a rejected axiom goes before a declined one. No yes, no bound and no statement changed.
proved-core 0.12.0 (2026-12-23): `verify` answers for the bytes of the file. `ExportFile` says what a file of the export format is and says; `verifyBytes` (`VerifyBytes`) writes the records it
found back, compares every byte, and makes the declarations from them with proofs (`SayNames`, `SayTerms`, `SayDecls`). The core and every earlier statement are unchanged.
proved-core 0.12.1 (2026-12-23): the clause for projections fixes how many binders the function has, for every structure (`Tables.Structure`); that structure is the checked block (`SayStructure`,
`BlockCounts`); and above 256 a yes asks, with a proof, that the file's arithmetic is Lean's (`numbersOk`). No answer changes for a file that `verify` read rightly.
proved-core 0.13.0 (2026-12-24): of a file with a number or a string, whatever its size, a yes asks with a proof that the file declares Lean's own `Nat`, and for a string `String.ofList`, `Char.ofNat`,
`List` and `Char` with all they are made of (`LiteralsOk`, `LiteralBasis`; the two bases are export files as texts, `LeansNat` and `LeansString`), in the place of `numbersOk`. No answer changes for a file that `verify` read rightly.
proved-core 0.14.0 (2026-12-24): each constant that Lean's kernel computes with by its name alone, `Nat.succ`, `Nat.zero` and fourteen operations, has to be Lean's own if the file declares it, with a number in the file or without
(`KernelNamesOk`, `KernelNames`, in the place of `LiteralBasis`), by the library of Lean 4.34.1 or of 4.36.0 (`LeansLibrary_4_34_1`, `LeansLibrary_4_36_0`); `verify` does not ask the literal pins. A file with another `Nat.add` and no number gets no yes any more.
proved-core 0.14.1 (2026-12-24): `Bool.true` is one of these constants, since Lean's kernel compares it by its name alone, without its universe levels (`kernelNames`). No other test changed. 0.14.2 (the same day): words alone.
proved-core 0.14.3 (2026-12-24): what the reader may spend on the projections of a file is half of the work budget (`Reader.Rewrite.rewriteBudgetFor`): as before at the usual one, more at a higher one. No statement changed.
proved-core 0.14.4 (2026-12-24): time alone. `verifyBytes` asks `kernelNamesOk?` last, only of a file for which all else says yes; the run keeps its lists last first (`St.itemsR`, `St.declsR`), and the compiled loop for a file of declarations alone holds no old state (`go_eq`); that for a file with axioms, `goA`, still does. No answer and no statement of a theorem about a file changed.
-/
import ProvedCore.LevelShare
import ProvedCore.Tm
import ProvedCore.Subst
import ProvedCore.Memo
import ProvedCore.Switch.Rules
import ProvedCore.Switch.Contains
import ProvedCore.Switch.Decl
import ProvedCore.Weaken
import ProvedCore.Basics
import ProvedCore.Lists
import ProvedCore.Env
import ProvedCore.Term
import ProvedCore.StructTerms
import ProvedCore.StructEta
import ProvedCore.InductSpec
import ProvedCore.LevelDefs
import ProvedCore.LevelSound
import ProvedCore.LevelFacts
import ProvedCore.Reduce
import ProvedCore.Numbers.Eval
import ProvedCore.Numbers.Chars
import ProvedCore.Numbers.Strings
import ProvedCore.NumStep
import ProvedCore.Typing
import ProvedCore.Off
import ProvedCore.Iota
import ProvedCore.Induct
import ProvedCore.Check
import ProvedCore.EndToEnd
import ProvedCore.Proj
import ProvedCore.Report
import ProvedCore.CheckFile
import ProvedCore.IndModel
import ProvedCore.NatLit
import ProvedCore.StrLit
import ProvedCore.StrPin
import ProvedCore.ReaderScan
import ProvedCore.Rewrite
import ProvedCore.Reader
import ProvedCore.EveryFile
import ProvedCore.AxiomFile
import ProvedCore.EtaFile
import ProvedCore.SparingDefs
import ProvedCore.SparingTest
import ProvedCore.WidestCover
import ProvedCore.AxiomReader
import ProvedCore.Hidden
import ProvedCore.HiddenFile
import ProvedCore.OpaqueNames
