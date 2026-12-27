/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core (2026-11-30). Adapted from the small checker
0.3.2's `checker/Main.lean` at 65a990d (`readFile`, `render`,
`checkFile`, `checkArgs`, `main`); first written (0.2.0, 2026-11-29)
from the same file at a87db5ac1. 0.5.0 (2026-12-03):
`readFile` is proved-core's reader layer,
`ProvedCore.Reader.readFile`. 0.7.1 (2026-12-22): the command `verify`.
0.7.2 (2026-12-22): `verify` reads the header, counts the theorems, lists them on request, and says more fully what its yes means.
0.7.3 (2026-12-22): the yes names the file's equality types, and says at which level values the model is.
0.7.4 (2026-12-22): the header is read as JSON; the yes says of which types' constructors it speaks.
0.7.5 (2026-12-23): the yes says of which terms the model tells different constructors apart: those within the bound.
0.7.6 (2026-12-23): the yes says closed terms there, and its example of an equation is between constructor terms.
0.10.0 (2026-12-23): `verify` takes a file with Lean's own `propext`, and names it.
0.11.0 (2026-12-23): and one with Lean's quotient constants, `Quot.sound` and `Classical.choice`.
0.14.4 (2026-12-24): time alone: `verify` looks at the names that Lean's kernel knows last, and the run puts nothing at the end of a list; the loop for a file of declarations alone holds no old state; no answer changed.
0.14.3 (2026-12-24): what the reader may spend on the projections of a file grows with `--budget`, for `check` and `verify`; the decline says so.
0.14.2 (2026-12-24): words alone; the lines of a yes are proved as equal lists.
0.14.1 (2026-12-24): `Bool.true` is one of these constants; Lean may refuse a statement too; what is trusted is said whole.
0.14.0 (2026-12-24): each constant that Lean's kernel knows by name has to be Lean's own; exit codes of a no are 1, 2 or 3, proved.
0.13.0 (2026-12-24): the words of `verify`: numbers and strings of every size, declaration records, and what a yes does not say of Lean's kernel.
0.12.1 (2026-12-23): what `verify` says is proved and trusted. 0.12.0 (2026-12-23): `verify` answers for the bytes of the file (`ProvedCore.verifyBytes`).
-/
import Checker.Export
import Checker.Json
import Checker.Filter
import Checker.Read
import Checker.Translate
import ProvedCore
import ProvedCore.EveryFile
import ProvedCore.AxiomFile
import ProvedCore.AxiomReader
import ProvedCore.VerifyBytes
import ProvedCore.KernelOps
import ProvedCore.WidestCover

/-!
# The command line

`proved-core check [--list] [--budget N] FILE` reads a lean4export 3.1
stream with the small checker 0.3.2's reader (vendored from commit
65a990d, its code unchanged: `Export`, `Filter`, `Read`; since 0.9.1 `Rewrite.lean` rewrites
the projections), then checks the translated declarations in order with
the proved core (`ProvedCore.run`), stopping at the first rejection. The reader is not covered
by the theorems: they are about the declarations it produces. Output and
exit codes are 0.3.2's: 0 accepted, 1 rejected, 2 declined (a
declaration declined, or an inductive block whose check was declined,
stored as holes), 3 malformed input, 4 usage. Every message line is
printed through `ProvedCore.escapeLine` (since 0.3.2): a line feed or
carriage return inside a name or a message is written `\n` or `\r`, so
one report line is one physical line, and (since 0.3.3) a backslash is
written `\\`, so the escape is one-to-one: two different names never print
the same bytes (they can still look alike); (since 0.6.2, more of them since
0.6.3) every other control character, the line and paragraph separators, the
code points that change the direction of the text and some with no width of
their own are written `\u{hex}` (the list is `ProvedCore.escapedAsHex`'s), so
no control character of a name reaches the terminal. A long name can still
scroll the verdict off the screen: read the exit code or the first line.

When the projection rewrite stops at a projection, the declarations before
it are checked first, and a reject among them is reported (exit 1; since
0.6.2 for every projection, before only for one Lean's projection rule may
reject). Then a projection Lean's projection rule may reject is
judged as 0.3.2 judges it (`ProvedCore.Proj.judgeProj`, plain code over
the proved core's functions, which only rejects or declines): exit 1
with 0.3.2's line when it rejects, 2 otherwise.

(0.5.0) The file is read by proved-core's reader layer
(`ProvedCore.Reader.readFile`, outside every theorem, like the
vendored reader it wraps, and trusted by `check` alone since 0.12.0), which reads Nat literals: a literal `n ≤ 256` as
`Nat.succ` applied `n` times to `Nat.zero`, a larger one as
`Nat.add (Nat.mul 257 q) r` (`ProvedCore.natLitTerm`, proved to denote `n`
when the four constants mean zero, successor, addition and multiplication;
that the file's constants mean them is a stated reading obligation). The
front door no longer declines `natLit` (nor, since 0.6.0, `reflexive`, and since 0.9.0, `strLit`). A large-literal guard declines the file (exit 2) when, in file
order, a declaration whose types or values reach a literal above 256
comes before `Nat.add` or `Nat.mul` is declared: one line, `DECLINED: a Nat
literal above 256 is read with Nat.add and Nat.mul, and Nat.add (or
Nat.mul) is not declared before <declaration>`. (What this
layer has changed since then is said in
`ProvedCore/Reader.lean`.)

(0.5.0, with the literal pins)
When the projection rewrite succeeds, a file with any Nat literal is read only
when its `Nat` (the closure of `Nat.zero` and `Nat.succ`, with every
declaration it uses) is the pinned basis, and each Nat operation of the
pinned list that the file declares (`Nat.pred`, `Nat.add`,
`Nat.sub`, `Nat.mul`, `Nat.div`, `Nat.mod`, `Nat.gcd`, `Nat.beq`,
`Nat.ble`, `Nat.land`, `Nat.lor`, `Nat.xor`, `Nat.shiftLeft`,
`Nat.shiftRight`, `Nat.pow`, `Nat.log2`: those Lean's kernel computes
natively, plus `Nat.pred`, on con-leche's list, and `Nat.log2`, which it
does not compute and which are pinned out of caution), with the declarations it uses,
is one of that operation's pinned variants (`ProvedCore.Reader.pinDecline?`
over the tables of `ProvedCore.NatPin`, which a program
of this project, not published, makes from Lean 4.34.1 exports and
its build script makes again and compares byte for byte); otherwise the file is declined (exit 2) with one
line, `DECLINED: Nat literals are read as Nat.zero and Nat.succ, and the
file's Nat is not the pinned basis` or `DECLINED: Nat literals are read
only beside Lean's own Nat operations, and the file's <operation> (with
the declarations it uses) is not a pinned one`; (0.6.1) either line ends
with `; the file also declares <name> more than once` when some name is
declared by more than one declaration (since 0.6.2: of the declarations
the failing rule compares, not of the whole file; the first in file
order). So the reading obligation
above becomes that Lean 4.34.1's own `Nat` and Nat operations mean what
their names say, a fact of Lean's library, not proved here. A file with
no literal is not checked by the pins, nor is one whose projection rewrite
stopped: that path never accepts (exit 1 or 2), and its rejects are by the
file's own definitions.

(0.6.0) A block with a reflexive field (a function into the family) is
checked, not declined: the front door no longer declines `reflexive` (it
still declines `nested` and `mutual`).

(0.7.0) A declaration of one of the four names Lean's kernel removes from
binder types (`outParam`, `semiOutParam`, `optParam`, `autoParam`) that is
not the identity on its type argument is declined, after its own check
(`ProvedCore.annNameWhy`).

(0.7.1) `proved-core verify [--budget N] FILE` reads the file the same way
and answered then with `ProvedCore.checkFile` (`ProvedCore/EveryFile.lean`; since 0.10.0 with `checkFileA` for a file with axioms, and since 0.12.0 with `ProvedCore.verifyBytes`, which asks one of these or, since 0.18.0, `checkFileH`), the
function the theorem for every file is about
(`BoundedFragmentLink.verify_yes`, package `bounded-fragment/link/`): the
proved core accepts every declaration, and the file's universe levels stay
below a bound for which a model is proved to exist. `check` is unchanged,
and its yes says nothing about levels. `verify` prints ACCEPTED with the
bound and what that means, REJECTED or DECLINED with the reason; exit
codes as for `check`.

(0.7.2) `verify` refuses a file without a header line, an empty one
included (exit 3), and declines one whose header does not state the format
version this reader was written for, `3.1.0` (exit 2). (`check` still takes
both, as the vendored reader does.) Its yes gives the number of theorems and
the last declaration, and `verify --list` the theorems' names: the format has
no end mark, so a file cut off at the end of a line reads as a complete
shorter file, and only these numbers show it. A file with an axiom or an
opaque constant was declined by both commands (for axioms and `verify` see 0.10.0).

(0.7.3) The yes of `verify` names the file's types of the shape of Lean's
`Eq` (`ProvedCore.equalityTypes`), or says that there are none: they are found
by shape, never by name, and the sentence about false equations is about
them alone. No verdict and no bound changed.

(0.7.4) `verify` reads the header line with the vendored reader's own JSON
code (`Checker.Json`), which `check` only balances, and takes the format
version at `meta.format.version` alone, as the string it is. Before, it
looked for the text `"format":{"version":"` with white space left out, so
that a version `3. 1.0`, or one stated inside another object, was taken
for `3.1.0`; such a header is declined now, and so is one that states a
version twice or that has a format version in a second place. The yes says
that the terms it calls different are well-typed, fully applied terms of
different constructors of an inductive type that is never a proposition:
in a proposition any two terms are equal, and a file may prove it. No other
verdict and no bound changed.

(0.7.5) The yes says that such terms have different values in the model when
they use constants only at the level values it speaks of and sorts only below
the bound, which is what `Good.model` asks; before, the sentence left that out.
Only that sentence changed: no verdict and no bound.

(0.7.6) The yes says that these are closed terms, which is what `Good.model`
asks, and its example of a false equation is `Nat.zero = Nat.succ Nat.zero`
in place of `0 = 1`, which Lean writes with `OfNat.ofNat` and not with
constructors. Only these words changed: no verdict and no bound.

(0.8.0) The core remembers what it has worked out in a declaration, each
entry with its derivation, and uses η for functions (`DefEq.eta`). So a work
budget goes further, and some files that were declined are accepted, or
rejected where they are wrong. The output's form is unchanged.

(0.8.1) Walks of the core that spend no budget and followed a large term or level
as a tree remember its larger stored parts, a term nested in the last of many
arguments is no deeper than in the only one, and an η that is only tried does not
end a check.

(0.8.2) Every level is kept with a hash and a size, so that
files of many large levels, or of constants with many level parameters, take
less time; an η is capped only where
another attempt follows, and a budget that ran out is never taken for an
answer; and the level check of `verify` remembers the larger stored parts, has a budget of 20,000,000
steps, and says so when that runs out (`not decided`) instead of leaving open which of the two it
was.

(0.9.0) Arithmetic: where the stored `Nat` and operations have what the theorems about them
ask (`NumEnv.checkAll`), two numbers are compared, and `Nat.ble` and `Nat.beq` decided, with
con-leche's derivation (`ProvedCore/Numbers/`), instead of one by one; numbers found to be
different are rejected where they were declined.
A string literal is read
(`ProvedCore/StrLit.lean`): the front door declines it no longer, and a file with one is
read only when its `String.ofList`, `Char.ofNat` and `List`, with all they use, have the
recorded text (`ProvedCore/StrPin.lean`; of a theorem its name, level parameters and
statement, not its proof), and only when the names in `strLitNames` are declared before the
first declaration that uses one: else one `DECLINED:` line that says so. A projection whose type depends on an earlier field is rewritten. The output's form is
unchanged.

(0.9.1) All of it is the reader's. A projection out of a recursive
structure is read rightly: such a valid file was rejected (`ProvedCore/Rewrite.lean`). A
string with a surrogate escape that has no partner is malformed input (exit 3): two
such strings were read as one. Lean 4.34.1's own exports with a literal are
read in whatever order they list the library. And before the core
starts there are caps: the rewrite has a budget, and a number of more than 10,000 digits, a string literal of more than 10,000 characters that a declaration reaches, a
name in use of more than 4,000 bytes, and names together of more than four times the file's bytes and a million, are declined with one line. The output's form is
unchanged.

(0.9.2) A file that declares its own `Nat.zero` and `Nat.succ` is judged by what they are: a valid
one could be rejected. A proof projected out of a structure whose field types name earlier fields is accepted. Four
kinds of valid inductive blocks for which there is no derivation here are declined (exit 2), not rejected. The
output's form is unchanged.

(0.9.3) Two kinds of valid files that ran out of the usual budget in 0.9.2 are accepted again, and
two kinds of files take less time. The output's form is unchanged.

(0.10.0) `verify` takes a file with the axiom `propext`, if it is Lean's own: its statement, over Lean's
own `Iff` and `Eq`, stored before it (`ProvedCore.checkFileA`, `ProvedCore/AxiomFile.lean`). Its yes names the axioms of the file, in
the first line and in a line `axioms:`, and is about proofs that use them
(`BoundedFragmentLink.verifyWith_yes`). Any other axiom, and a `propext` that is not Lean's, is
declined or rejected with a line that names it. `check` declines every file with an axiom, as before. For a file
without axioms no verdict, no bound and no word of `verify` changed, but the last sentence of its yes, which said that a file with axioms is declined.

(0.11.0) `verify` also takes Lean's quotient constants (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`) and the axioms `Quot.sound` and `Classical.choice`,
each if it is Lean's own, and computes with `Quot.lift`. Its yes names the axioms the file has, and says when it has the quotient constants. The core keeps
two names for itself beside them; a file with an axiom or a quotient constant that uses one of the two is declined. For a file with neither nothing changed.

(0.11.1) The four quotient records are taken only in the two orders nanoda takes: `Quot`, `Quot.mk`, then `Quot.lift` and `Quot.ind` either way.
Before, any order was a yes; the meaning of that yes was the same. And the yes of a file with them says that the core stores two constants of its own beside them.

(0.11.2) The last declaration of a file that ends with the quotient records is named as the file has it; before, it was always `Quot.ind`. And a file in which one axiom, or the
quotient constants, are declined and another is rejected is rejected (exit 1), as for declarations; before, the first of them decided. No yes changed.

(0.12.0) `verify` answers for the bytes of the file (`ProvedCore.verifyBytes`, `ProvedCore/VerifyBytes.lean`): what was read is written back in the exporter's format and compared with the file, byte for byte, and the
declarations are made from the records with a proof that they are what these say. So a yes no longer rests on the reader (`BoundedFragmentLink.verifyBytes_yes`). A file that is not written as lean4export writes it gets no yes. When the final
comparison fails, `verify` reports the first differing line or a record out of order (`tools/verify-bytes/as_exporter.py` can rewrite many such files). `check` does not ask for this. The words of a yes say what is trusted now. For a file written by the exporter
no verdict and no bound changed.

(0.13.0) A yes to a file with a number or a string, of any size, asks with a proof that the file declares Lean's own `Nat`, and for a string Lean's own `String.ofList`, `Char.ofNat`, `List` and `Char` too
(`ProvedCore.LiteralsOk`, `ProvedCore/LiteralBasis.lean`); 0.12.1 asked for `Nat.add` and `Nat.mul` alone, above 256, and rested on the literal pins for the rest. The yes counts "declaration records" where it counted "records", and says that it is no
promise about Lean's own kernel: projections, numbers and strings are written out before the proofs are checked, and a proof that Lean refuses may be accepted (never of a statement that is false in the model). No verdict and no bound changed.

(0.14.0) Lean's kernel computes `Nat.succ` and fourteen operations, `Nat.add` to `Nat.shiftRight`, by its own arithmetic wherever a constant has the name, also in a file without a number. A yes now asks, with a proof, that each of these, `Nat.zero` too, that the file declares is
Lean's own, with all it is made of (`ProvedCore.KernelNamesOk`, `ProvedCore/KernelNames.lean`), by the library of Lean 4.34.1 or of 4.36.0; before, a file with another `Nat.add` and no number got a yes about that one. The literal pins are not asked by `verify` any more: so a file with
strings or numbers over the library of 4.36.0, or with `Nat.gcd` and the bit operations beside a number, can get a yes. No string of more than 10,000 characters, no number of more than 10,000 digits, no constant with the prefix `_nested`. The exit code of a no is 1, 2 or 3, proved of
whatever the reader answers. `check` is as before, with its pins.

(0.14.1) Lean's kernel takes two constants called `Bool.true` for equal without a look at their universe levels, so with a structure of the file's own called `Bool.true.{u}` it proves every proposition; a file that declares `Bool.true` gets a yes only when that is Lean's own. And
the words of a yes say that Lean may refuse a statement of the file, not only a proof, and name what more is trusted: that the list of these constants is whole, and how a line is written out and the arguments are read.

(0.14.3) The reader's budget for the projections of a file, 10,000,000 units, is that only at the usual `--budget` of 20,000,000: it is half of `--budget` now, for both commands
(`ProvedCore.Reader.Rewrite.rewriteBudgetFor`), and the line that declines a file for it names the option. At the usual budget no answer changed but by those words. Of `verify` nothing had to be proved
anew: only a no can come of this budget.

(0.14.4) `verify` no longer works out a file's environment when the check has refused the file: that has no budget, and took minutes or came to no end on files made to be large as trees (`ProvedCore.verifyBytes`). And the run no longer
copies its lists for each declaration (`ProvedCore.St`); the loop for a file of declarations alone does not hold the state before either, for which its table of constants was copied (`ProvedCore.goFast`). A file with axioms or quotient constants goes through
`ProvedCore.goA`, which still holds it. No answer changed.

(0.15.0) Structure eta: a value of a structure is its constructor at its fields. When con-leche's rules do not settle a file, and what was declined may pass with one rule more, `verify` looks at it once more with this rule
beside con-leche's (`ProvedCore.checkEta`). A yes of that look is told apart: its first line begins `ACCEPTED: yes, with structure eta:`, a line that begins `with structure eta: declined without the rule within this budget` names, in quotes, the definitions and theorems that were accepted only with the rule, and its theorem is
`BoundedFragmentLink.verifyBytes_means_eta`. The exit code is 0 for both. A no after that look has one line more, which says where the look stopped, and either answer a line on its work when that is more than the budget of one declaration, or when records were checked again after a declined definition.
There is no second look when a record was rejected, or when a declined one, with no declined definition before it, never came to a place where the rule would have been asked, or is not a definition or a theorem (`ProvedCore.mayPass`): it would be declined again. For a file that con-leche's rules settle nothing changed, and `check` is as before. The loop for a file with axioms or quotient constants (`ProvedCore.goAFast`, proved equal to `goA`) no longer holds the state before a declaration either.

(0.16.0) After a yes two things are asked, on which the yes does not depend, and each has a line. `with the widest cover:` when no other accepted reading of the same bytes covers more level values, at any bound (`ProvedCore.widestCover`,
`BoundedFragmentLink.verifyBytes_bound`), else `could not show`, with the declaration where the test stopped, and the projection where it is known (a limit can end the test before); that the bound is the least possible is said by neither. After the first the words on what is trusted no longer name the levels that the reader writes into projections. And which of the fourteen operations that Lean's kernel computes by name the file declares, and whether each gives by
con-leche's rules the value of Lean's function of that name (`ProvedCore.operationsCompute`, `ProvedCore.verifyBytes_operations`).

(0.18.0) `verify` takes a file with opaque constants. Such a record is a definition of the file's declarations, whose value the check hides from every later declaration: to these the constant is a name with a type.
A yes says so with the line `opaque constants:`, with their number and names (the first twenty), and names `BoundedFragmentLink.verifyBytes_hides` beside `verifyBytes_means`: that the constant has its value in the model, and that no later
declaration was checked with it, belong together. An unsafe opaque constant is declined as before; so is a file in which one of the constants that Lean's kernel computes by name, or one that these are made of in Lean's library, is opaque. `check` declines every opaque
constant, as before. Nothing changed for a file without them.

(0.19.0) The search alone changed: smaller contexts (Thin.lean), proofs compared early (Guess.lean), and arithmetic (NumDrop.lean, Numbers/More.lean). So a file can have another answer than before. What a yes means and the form of the
answer are as they were.
-/

open Checker

def version : String := "proved-core 0.19.0 (built 2026-12-26)"

def usage : String :=
  version ++ "\nusage: proved-core check [--list] [--budget N] FILE\n       proved-core verify [--list] [--budget N] FILE\n       proved-core --version"

/-- the exit code and the lines of the message, unescaped (`main` prints each through
`ProvedCore.escapeLine`); the reader layer's outcome (0.5.0) -/
abbrev Outcome := ProvedCore.Reader.Outcome

/-- Read, run the front door, the large-literal guard and the projection
rewrite: proved-core's reader layer (0.5.0). -/
def readFile (path : String) (budget : Nat) :
    IO (Except Outcome (Export.File × Array String × Except Translate.Failure ProvedCore.Reader.Rewrite.Result)) :=
  ProvedCore.Reader.readFile path (ProvedCore.Reader.Rewrite.rewriteBudgetFor budget)

def render (s : ProvedCore.Summary) : Outcome := ⟨s.code, s.first :: s.detail⟩

/-- `check`: the proved core over the rewritten declarations (`ProvedCore.checkTranslated`, `CheckFile.lean`). -/
def checkFile (path : String) (list : Bool) (budget : Nat) : IO Outcome := do
  match ← readFile path budget with
  | .ok (_, _, tr) => pure (render (ProvedCore.checkTranslated tr list budget))
  | .error o => pure o

/-- The format version `verify` knows. -/
def knownFormat : String := "3.1.0"

/-- Is this the value of a member `format` that states a version: an object with a member `version`? -/
def statesVersion : Json.Value → Bool
  | .obj kvs => kvs.any fun kv => kv.1 == "version"
  | _ => false

mutual
/-- How many members called `format` that state a version a JSON value holds, at any depth. -/
def formatCount : Json.Value → Nat
  | .obj kvs => formatCountObj kvs
  | .arr xs => formatCountArr xs
  | _ => 0
/-- The same for the items of an array. -/
def formatCountArr : List Json.Value → Nat
  | [] => 0
  | x :: xs => formatCount x + formatCountArr xs
/-- The same for the members of an object. -/
def formatCountObj : List (String × Json.Value) → Nat
  | [] => 0
  | (k, v) :: kvs => (if k == "format" && statesVersion v then 1 else 0) + formatCount v + formatCountObj kvs
end

/-- The value of the member `key`, when the value is an object with exactly one member of that name. -/
def onlyMember (key : String) : Json.Value → Option Json.Value
  | .obj kvs => match kvs.filter fun kv => kv.1 == key with
    | [kv] => some kv.2
    | _ => none
  | _ => none

/-- The format version a header line states: the string at `meta.format.version`, as it is written, white space included.
None when the line is no JSON, when a member on that path is missing or there twice, when the version is no string, and when
a second member `format` of the header, at any depth, states a version. (`Json.parseLine`, with which the reader reads its
lines, skips the value of a line's own `meta`; `Json.parseValue` is the same code and reads it.) -/
def headerFormat (header : String) : Option String :=
  let b := header.toUTF8
  match Json.parseValue b (b.size + 2) 0 0 with
  | .ok (v, j) =>
    if Json.skipWs b j < b.size || formatCount v != 1 then none
    else match (onlyMember "meta" v).bind (onlyMember "format") |>.bind (onlyMember "version") with
      | some (.str s) => some s
      | _ => none
  | .error _ => none

/-- Why `verify` does not take a file with this header line, if so: no line at all, or not exactly one format version, the
known one. -/
def headerProblem : Option String → Option Outcome
  | none => some ⟨3, ["ERROR: malformed input: the file is empty: no header line", "bound: none"]⟩
  | some h => match headerFormat h with
    | some v => if v == knownFormat then none else
        some ⟨2, [s!"DECLINED: the header states the export format {v}, and this program was written for {knownFormat}", "bound: none"]⟩
    | none => some ⟨2, [s!"DECLINED: the header does not state one export format; this program was written for {knownFormat}", "bound: none"]⟩

/-- The declaration's name; for an inductive block its first type's. -/
def declName : Translate.FDecl → String
  | .defn c _ => c.name
  | .thm c _ => c.name
  | .induct ts _ _ => (ts.head?.map (·.c.name)).getD ""

/-- The terms the yes speaks of: `BoundedFragmentLink.Apart`, for typed terms. (Where two differ further in, at a field of the
same constructor, the condition on the type holds at every step of the way there.) -/
def apartWords : String := "of different constructors of an inductive type that is never a proposition"

/-- Why no bound was found when every declaration was accepted; `undecided`: the search for the level values ran out. -/
def noBoundLine (undecided : Bool) : String :=
  let top := ProvedCore.verifyBounds.foldl max 0
  let why := if undecided
    then s!"whether the file's universe levels stay below {top} is not decided: the search for the level values it uses ran out of its budget of {ProvedCore.defaultLevelBudget} steps"
    else s!"the file's universe levels do not stay below {top}"
  s!"DECLINED: the proved core accepts every declaration, but {why}"

/-- What a yes says of the declarations' model and of false statements, for these declarations. -/
def yesMeans (decls : List Translate.FDecl) : String :=
  let own := match ProvedCore.emptyTypes decls with
    | [] => " (every inductive type of the file has a constructor)"
    | ns => ", or an inductive type of the file that has no constructor (" ++ ", ".intercalate ns ++ ")"
  let eqs := match ProvedCore.equalityTypes decls with
    | [] => ", or ∀ P : A → Prop, P a → P b for well-typed, fully applied terms a, b " ++ apartWords ++ " (the file has no equality of the shape of Lean's Eq, whatever its types are called: of a theorem stated with one of another shape nothing is said)."
    | ns => ", or an equation, such as Nat.zero = Nat.succ Nat.zero, between well-typed, fully applied terms " ++ apartWords ++ ", by an equality of the shape of Lean's Eq (in this file: " ++ ", ".intercalate ns ++ ")."
  "the declarations have a model in set theory (Mathlib's ZFSet), at those level values at which a declaration, and everything it is built from, uses only sorts below the bound, and in it closed, well-typed, fully applied terms " ++ apartWords ++ " have different values, if they use constants only at such level values and sorts only below the bound; and no theorem among them states ∀ p : Prop, p" ++ own ++ eqs

/-- The line that names the last declaration. -/
def lastLine (last : String) : String :=
  s!"last declaration read: {last} (a file cut off at the end of a line may read as a complete shorter one: compare this and the counts with what was exported)"

/-- (0.12.0 to 0.14.0) What is proved of a yes, what a yes does not say, and what is trusted. -/
def trustedWordsBy (theoremName : String) (least : Bool) : String :=
  "proved in Lean" ++ " (BoundedFragmentLink." ++ theoremName ++ ") about the function this program runs on the file's bytes, from Lean's three standard axioms and Lean's own universes: the bytes are what lean4export writes for one list of records and no other, the declarations checked are what these records say, and what is written otherwise in them means the same, in one model: a projection is the field of the structure's value, or a proof; a number and a string are built from Lean's own constants; and each of seventeen constants that Lean's kernel computes or compares by name (Nat.add and others, Bool.true), if the file declares it, is Lean's own; not said: that Lean's own kernel would accept the file, each statement and each proof in it (projections are written out before the proofs are checked, two universe levels are one when they are equal at all values, and the kernel has limits on sizes: what is accepted is true in the model all the same, but a statement that Lean refuses means nothing to Lean); trusted: that the compiled program computes that function and the two tests after it, ProvedCore.widestCover and ProvedCore.operationsCompute, that it was given the bytes of the file, that lean4export wrote what Lean holds, that ProvedCore/ExportFile.lean describes the export format and what its records say, of a file with numbers or strings, that Lean's kernel takes n for Nat.succ applied n times to Nat.zero and a string for String.ofList of its characters, and of any file, that ProvedCore/LeansLibrary_4_34_1.lean and LeansLibrary_4_36_0.lean hold parts of Lean's own library, and that the seventeen (kernelNames in ProvedCore/KernelNames.lean), with those of numbers and strings, are all the constants whose name alone gives them a meaning to Lean's kernel;" ++ (if least then "" else " that no projection was written out with a needlessly high universe level, on which the bound and the level values of this answer depend;") ++ " and the words and counts of this answer, how its lines are written out, and how the command's arguments are read."

/-- (0.15.0) **Which kind of yes?** What the reports of the two kinds say differently. -/
structure YesKind where
  /-- What stands after `ACCEPTED: ` and before `all`. -/
  pre : String
  /-- By which rules the proofs were checked. -/
  rules : String
  trusted : String
  /-- Lines of its own. -/
  own : List String

/-- (0.16.0) What was found after the yes, on which the yes does not depend: does no other accepted reading of the file cover more (`widestCover`), and do the operations that Lean's kernel computes by name compute (`operationsCompute`)? -/
structure After where
  /-- None: no other accepted reading of the file covers more. Else that is not shown: the first declaration at which the test stopped, and where in it. -/
  least : Option (String × String)
  /-- The operations that the file declares, of the fourteen; and does each compute as Lean's function? -/
  operations : List String
  compute : Bool
  /-- (0.18.0) The constants that the file declares opaque, in its order. -/
  opaques : List String := []

def After.none : After := { least := some ("", ""), operations := [], compute := false }

/-- (0.18.0) The names that the file's records declare opaque (`ReadBytes.hidden`), in the order of the declarations. -/
def opaquesOf (rd : ProvedCore.ReadBytes) (recs : List ProvedCore.Rec) : List String := (recs.flatMap ProvedCore.Rec.declares).filter rd.hidden.1.contains

/-- The names of the fourteen operations that Lean's kernel computes by name (`KernelOps.lean`). -/
def operationNames : List String :=
  [.add, .sub, .mul, .pow, .gcd, .mod, .div, .land, .lor, .xor, .shiftLeft, .shiftRight].map ProvedCore.NumberOp.name ++ [.beq, .ble].map ProvedCore.TruthOp.name

/-- What is asked after a yes, of the declarations read. -/
def After.of (r : ProvedCore.BytesCheck) (budget : Nat) : After where
  least := match ProvedCore.widestCover r budget with
    | .ok _ => Option.none
    | .error e => some e
  operations := match r.read with
    | .ok rd => match rd.recs? with
      | some recs => let names := recs.1.flatMap ProvedCore.Rec.declares; operationNames.filter names.contains
      | Option.none => []
    | .error _ => []
  compute := ProvedCore.operationsCompute r
  opaques := match r.read with
    | .ok rd => match rd.recs? with
      | some recs => opaquesOf rd recs.1
      | Option.none => []
    | .error _ => []

/-- A name in quotes, a quote in it written twice: a name can hold a comma. -/
def quotedName (n : String) : String :=
  "\"" ++ n.foldl (fun o c => if c == '"' then (o.push c).push c else o.push c) "" ++ "\""

/-- (0.16.0) The line on what the yes covers. When the test did not pass, that is all it says: nothing is known, and where the test stopped. -/
def coverLine : Option (String × String) → String
  | Option.none => "with the widest cover: " ++ "no other accepted reading of these bytes covers more level values, at any bound (BoundedFragmentLink.verifyBytes_bound, by the test ProvedCore.widestCover); that the bound above is the least possible is not said"
  | some (n, why) => "could not show that no other accepted reading of these bytes covers more level values: " ++ quotedName n ++ ": " ++ why

/-- (0.16.0) The line on the kernel's operations; the theorem that says so is another for each kind of yes. -/
def operationsLine (theoremName : String) (names : List String) (compute : Bool) : String :=
  match names with
  | [] => "This file " ++ "declares none of the 14 operations that Lean's kernel computes by name."
  | names => "Of the 14 operations that Lean's kernel computes by name, this file declares " ++ toString names.length ++ " (" ++ ", ".intercalate names ++ "). " ++
      (if compute then "By con-leche's rules each gives, at all numbers, the value of Lean's function of that name (ProvedCore." ++ theoremName ++ ", by the test ProvedCore.operationsCompute)."
        else "That each gives, by con-leche's rules, the value of Lean's function of that name is not shown.")

/-- (0.18.0) The line on the file's opaque constants: how many and which, the first twenty of them; what was not used, and what they are in the model, said together. -/
def opaqueLine (theoremName : String) (names : List String) : String :=
  "opaque constants: " ++ toString names.length ++ " (" ++ ", ".intercalate ((names.take 20).map quotedName) ++ (if names.length ≤ 20 then "" else ", and " ++ toString (names.length - 20) ++ " more") ++ "): " ++
    "no declaration was checked with the value of one that stands before it: to it that constant is a name with a type, and with any other value that is accepted in that place every declaration would pass the rules again (the universe bound is counted with the file's own values); in the model each has the value that the file gives it (BoundedFragmentLink." ++ theoremName ++ ")"

def After.lines (a : After) (operations opaques : String) : List String :=
  (if a.opaques = [] then [] else [opaqueLine opaques a.opaques]) ++ [coverLine a.least, operationsLine operations a.operations a.compute]

/-- (0.18.0) Which theorem says what a yes means: for a file with opaque constants two, that belong together. -/
def After.saidBy (a : After) (means hides : String) : String :=
  if a.opaques = [] then means else means ++ ", and BoundedFragmentLink." ++ hides ++ ", which says the same and that the values of the opaque constants were used by nothing after them"

/-- The yes there was: by con-leche's rules. -/
def YesKind.conLeche (a : After) : YesKind := ⟨"", "con-leche's rules for Lean", trustedWordsBy (a.saidBy "verifyBytes_means" "verifyBytes_hides") a.least.isNone, a.lines "verifyBytes_operations" "verifyBytes_hides"⟩

/-- (0.15.0) The line that names the definitions and theorems that were declined without structure eta, within the budget there was, and accepted with it. -/
def etaNeededLine (needed : List String) : String :=
  "with structure eta: declined without the rule within this budget, " ++ toString needed.length ++ (if needed.length = 1 then " definition or theorem: " else " definitions and theorems: ") ++ ", ".intercalate (needed.map quotedName)

/-- (0.15.0) What the second look cost, when that is more than the budget of one declaration, or when records were checked again. -/
def etaCostLines (budget : Nat) (c : ProvedCore.EtaCost) : List String :=
  if c.steps ≤ budget && c.again == 0 then [] else
    ["work of the second look, with structure eta: " ++ toString c.steps ++ " steps on " ++ toString c.tried ++ " definitions and theorems, at most " ++ toString budget ++ " on each" ++
      (if c.again == 0 then "" else "; and " ++ toString c.again ++ " records checked again by con-leche's rules, after a definition that was declined, each with a budget of its own")]

/-- (0.15.0) A yes with structure eta, without which the definitions and theorems `needed` were declined; `more`: further lines. -/
def YesKind.eta (a : After) (needed more : List String) : YesKind :=
  ⟨"yes, with structure eta: ", "con-leche's rules for Lean and structure eta (a value of a structure is its constructor at its fields)", trustedWordsBy (a.saidBy "verifyBytes_means_eta" "verifyBytes_hides_eta") a.least.isNone, etaNeededLine needed :: more ++ a.lines "verifyBytes_operationsEta" "verifyBytes_hides_eta"⟩

/-- What `verify` prints for a file's declarations: `r` is `checkFile`'s answer, and nothing else decides whether the
first word is ACCEPTED. For a no the reasons are those `check` prints. -/
def verifyReport (decls : List Translate.FDecl) (r : ProvedCore.FileCheck) (list : Bool := false) (k : YesKind := .conLeche .none) : Outcome :=
  match r.bound? with
  | some n =>
    let thms := ProvedCore.theoremNames decls
    ⟨0, [s!"ACCEPTED: {k.pre}all {decls.length} declaration records of the file (theorems: {thms.length}), universe levels below {n}",
      s!"bound: {n}"]
      ++ k.own ++
      [lastLine ((decls.getLast?.map declName).getD "none"),
      s!"what this yes means: every proof was checked by {k.rules}; " ++ yesMeans decls,
      k.trusted ++ " The file has no axioms."]
      ++ if list then thms.map fun t => s!"theorem: {t}" else []⟩
  | none =>
    let s := ProvedCore.summarize r.st false
    if s.code == 0 then
      ⟨2, [noBoundLine (ProvedCore.levelsUndecided decls ProvedCore.defaultLevelBudget), "bound: none"]⟩
    else ⟨s.code, s.first :: "bound: none (levels are looked at only when every declaration is accepted)" :: s.detail⟩

/-- (0.11.0) The names of the axioms among the given constants, as `verify` prints them: all but the quotient constants. -/
def axiomsWord (names : List String) : String :=
  match names.filter (!ProvedCore.quotNames.contains ·) with
  | [] => "none"
  | ns => ", ".intercalate ns

/-- (0.11.1) The core's two constants beside the quotient constants, in quotes. -/
def auxNamesQuoted : String := " and ".intercalate (BoundedFragment.auxNames.map fun n => "\"" ++ n ++ "\"")

/-- (0.10.0) What `verify` prints for the records of a file with axioms or quotient constants: `r` is `checkFileA`'s answer, and nothing else decides
whether the first word is ACCEPTED. The axioms are named in the first line and in one of their own. The first line says that the quotient constants are there; a line of their own names the four.
(0.11.0) With `--list` a yes lists the theorems, and a no for records that were not accepted lists the declarations with what became of each, as `check --list` does: all of them when nothing
was rejected, and else those up to the first rejected record, where the run stops, that one included if it is a declaration. The axioms and the quotient constants are not in that list. A no from the reader, or for the universe levels alone, lists nothing.
(0.11.2) `lastQuot`: the name of the file's last record, when that is a quotient constant's. -/
def verifyReportA (fs : List ProvedCore.Rec) (r : ProvedCore.FileCheckA) (list : Bool := false) (lastQuot : Option String := none) (k : YesKind := .conLeche .none) : Outcome :=
  let decls := ProvedCore.declsOf fs
  match r.bound? with
  | some n =>
    let thms := ProvedCore.theoremNames decls
    let quots := r.given.filter ProvedCore.quotNames.contains
    let axs := axiomsWord r.given
    let last := match fs.getLast? with
      | some (.decl d) => declName d
      | some (.ax c) => c.name
      | some (.quot cs) => (lastQuot <|> cs.getLast?.map (·.name)).getD "none"
      | none => "none"
    -- the quotient constants are one record of the core's, and four of the file's
    let records := fs.length + 3 * (fs.filter ProvedCore.Rec.isQuot).length
    let quotFirst := if quots.isEmpty then "" else "; with Lean's quotient constants"
    let quotWords := if quots.isEmpty then "" else s!"; in the model Quot.lift f h (Quot.mk r a) = f a holds, at all level values below {n}; the program stores two constants of its own beside the quotient constants, {auxNamesQuoted}, which the model has too and which no declaration of the file names"
    ⟨0, [s!"ACCEPTED: {k.pre}all {records} declaration records of the file (theorems: {thms.length}; axioms: {axs}{quotFirst}), universe levels below {n}",
      s!"bound: {n}",
      s!"axioms: {axs}"]
      ++ (if quots.isEmpty then [] else [s!"quotient constants: {", ".intercalate quots}"])
      ++ k.own ++ [lastLine last,
      s!"what this yes means: every proof was checked by {k.rules}, and may use the " ++ (if quots.isEmpty then "axioms" else "constants") ++ " named above; each of these is Lean's own: its name, its statement, and the inductive types its statement speaks of, with their constructors and recursors; that " ++ (if quots.isEmpty then "they" else "the axioms") ++ " hold in the model is proved, not assumed" ++ quotWords ++ "; " ++ yesMeans decls,
      k.trusted ++ " The file has no axioms but those named above."]
      ++ if list then thms.map fun t => s!"theorem: {t}" else []⟩
  | none =>
    let s := ProvedCore.summarizeA r.run list
    if s.code == 0 then
      ⟨2, [noBoundLine (ProvedCore.levelsUndecidedA fs ProvedCore.defaultLevelBudget), "bound: none"]⟩
    else ⟨s.code, s.first :: "bound: none (levels are looked at only when every record is accepted)" :: s.detail⟩

/-- (0.18.0) What `verify` prints for the records of a file with opaque constants: as for one without them; the line that names them is among the lines of the kind of yes. -/
def hidingReport (fs : List ProvedCore.Rec) (r : ProvedCore.FileCheckA) (list : Bool) (lastQuot : Option String) (k : YesKind) : Outcome :=
  match r.bound?, ProvedCore.givenNames fs with
  | some n, [] => verifyReport (ProvedCore.declsOf fs) { st := ProvedCore.St.empty, bound? := some n } list k
  | _, _ => verifyReportA fs r list lastQuot k

/-- (0.12.0) What `verify` prints for the declarations that were checked. -/
def checkedReport (rd : ProvedCore.ReadBytes) (list : Bool) (a : After) : ProvedCore.DeclsChecked → Outcome
  | .plain decls r => verifyReport decls r list (.conLeche a)
  | .given r => verifyReportA (match rd.recs? with | some recs => recs.1 | none => []) r list rd.old.lastQuot (.conLeche a)
  | .hidden r => hidingReport (match rd.recs? with | some recs => recs.1 | none => []) r list rd.old.lastQuot (.conLeche a)

/-- (0.12.0) What `verify` prints when every declaration is accepted and the file is not written as the exporter writes. -/
def notWrittenReport (bytes : ByteArray) (rd : ProvedCore.ReadBytes) : Outcome :=
  let written := rd.file.bytes
  let why := if written = bytes then "a record stands before one that it speaks of" else
    let (n, line) := ProvedCore.ExportFile.firstDifference bytes written
    s!"line {n}: {line}"
  ⟨2, [s!"DECLINED: the file is not written as lean4export writes it: {why}", "bound: none",
    "every declaration is accepted; but a yes is about the bytes of the file, which have to be what the exporter writes for its records (tools/verify-bytes/as_exporter.py can rewrite many such files)"]⟩

/-- (0.14.0) What `verify` prints when only this is wrong: a constant that Lean's kernel knows by name is not Lean's own, or a number, a string or a name is one that the kernel would treat otherwise (`kernelNamesOk?`, whose reason `why` is). -/
def notLeansNamesReport (why : String) : Outcome :=
  ⟨2, ["DECLINED: " ++ why, "bound: none",
    "every declaration is accepted; but Lean's own kernel takes some constants by their names alone (numbers, strings, Nat.add and the other operations it computes, Bool.true), and a yes needs these to be Lean's own"]⟩

/-- (0.15.0) The same when con-leche's rules alone had not accepted every declaration: `first` is the report of that, and is not lost. -/
def notLeansNamesEtaReport (why : String) (needed more : List String) (first : Outcome) : Outcome :=
  ⟨2, ["DECLINED: " ++ why, "bound: none",
    "with structure eta every declaration is accepted; but Lean's own kernel takes some constants by their names alone (numbers, strings, Nat.add and the other operations it computes, Bool.true), and a yes needs these to be Lean's own",
    etaNeededLine needed] ++ more ++ first.lines.map ("by con-leche's rules alone: " ++ ·)⟩

/-- (0.14.0) A report of a no, with one of the three exit codes of a no: 1, 2 or 3. -/
def refusal (o : Outcome) : Outcome := if o.code = 1 ∨ o.code = 2 then o else ⟨3, o.lines⟩

/-- When the projection rewrite stopped, the report is `check`'s, which is never a yes there; with an axiom or a quotient constant in the file, a rejected record before the
projection is reported, and otherwise the projection. -/
def stoppedReport (rd : ProvedCore.Reader.ReadA) (budget : Nat) : Outcome :=
  match rd.tr with
  | .ok _ => ⟨2, ["DECLINED: the file's declarations were not read", "bound: none"]⟩
  | .error e =>
    if rd.hasGiven then
      let s := ProvedCore.summarizeA (ProvedCore.runA (ProvedCore.Reader.toRecs rd.marks e.done.toList) budget) false
      if s.code == 1 then ⟨1, s.first :: "bound: none" :: s.detail⟩
      else ⟨2, [s!"DECLINED: a projection could not be rewritten: {e.msg}", "bound: none"]⟩
    else
      let s := ProvedCore.checkTranslated (.error e) false budget
      ⟨if s.code == 0 then 2 else s.code, s.first :: "bound: none" :: s.detail⟩

/-- (0.15.0) What `verify` prints for a yes with structure eta at the bound `n`, to the records `fs`: the report of the other kind of yes, with this kind's words. -/
def etaReport (a : After) (fs : List ProvedCore.Rec) (needed more : List String) (n : Nat) (list : Bool) (lastQuot : Option String) : Outcome :=
  match ProvedCore.givenNames fs with
  | [] => verifyReport (ProvedCore.declsOf fs) { st := ProvedCore.St.empty, bound? := some n } list (.eta a needed more)
  | given => verifyReportA fs { run := { items := [] }, bound? := some n, given } list lastQuot (.eta a needed more)

/-- (0.15.0) A line for a no after the second look: where it stopped. -/
def etaStoppedLine : Option ProvedCore.EtaCheck → List String
  | some { stopped := some e, .. } => [s!"with structure eta too: not accepted: {e.who}: {e.why}"]
  | some { bound? := none, .. } => [s!"with structure eta every declaration is accepted, but no bound was found for the file's universe levels"]
  | _ => []

/-- (0.12.0) What `verify` prints for the bytes of a file, from the answer `r` of `ProvedCore.verifyBytes`: a yes only when that is one. -/
def bytesReport (bytes : ByteArray) (r : ProvedCore.BytesCheck) (budget : Nat) (list : Bool) : Outcome :=
  match r.read with
  | .error o => refusal o
  | .ok rd =>
    match headerProblem rd.old.file.header, r.checked with
    | some o, _ => refusal o
    | none, none => refusal (stoppedReport rd.old budget)
    | none, some c =>
      match r.boundEta?, r.eta, rd.recs? with
      | some n, some e, some recs => etaReport (.of r budget) recs.1 e.needed (etaCostLines budget e.cost) n list rd.old.lastQuot
      | _, _, _ =>
      match r.bound?, c.bound? with
      | some _, some _ => checkedReport rd list (.of r budget) c
      | none, some _ => refusal (if r.written then notLeansNamesReport (r.names.getD "the constants that Lean's kernel knows by name are not Lean's own") else notWrittenReport bytes rd)
      | _, none =>
        let o := checkedReport rd list .none c
        if let some why := r.names then refusal (notLeansNamesEtaReport why ((r.eta.map (·.needed)).getD []) ((r.eta.map fun e => etaCostLines budget e.cost).getD []) o) else
        refusal ⟨o.code, o.lines ++ etaStoppedLine r.eta ++ (r.eta.map fun e => etaCostLines budget e.cost).getD []⟩

/-- `verify`: the file's bytes, then `ProvedCore.verifyBytes`. -/
def verifyFile (path : String) (budget : Nat) (list : Bool := false) : IO Outcome := do
  match ← EIO.toBaseIO (IO.FS.readBinFile path) with
  | .ok bytes => pure (bytesReport bytes (ProvedCore.verifyBytes bytes budget) budget list)
  | .error e => pure ⟨3, [s!"ERROR: cannot read {path}: {e}"]⟩

def parseNat? (s : String) : Option Nat :=
  if !s.isEmpty && s.toList.all Char.isDigit then some s.toNat! else none

def defaultBudget : Nat := 20000000

def checkArgs (list : Bool) (budget : Nat) : List String → Option (Bool × Nat × String)
  | ["--list", p] => some (true, budget, p)
  | "--list" :: rest => checkArgs true budget rest
  | "--budget" :: n :: rest => do checkArgs list (← parseNat? n) rest
  | [p] => if p.startsWith "--" then none else some (list, budget, p)
  | _ => none

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--version"] =>
    IO.println version
    pure 0
  | "check" :: rest =>
    match checkArgs false defaultBudget rest with
    | some (list, budget, path) =>
      let o ← checkFile path list budget
      -- one report line per physical line, no control character raw
      for l in o.lines do IO.println (ProvedCore.escapeText l)
      pure o.code
    | none =>
      IO.eprintln usage
      pure 4
  | "verify" :: rest =>
    match checkArgs false defaultBudget rest with
    | some (list, budget, path) =>
      let o ← verifyFile path budget list
      for l in o.lines do IO.println (ProvedCore.escapeText l)
      pure o.code
    | none =>
      IO.eprintln usage
      pure 4
  | _ =>
    IO.eprintln usage
    pure 4
