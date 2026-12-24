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
-/
import Checker.Export
import Checker.Json
import Checker.Filter
import Checker.Read
import Checker.Translate
import ProvedCore
import ProvedCore.EveryFile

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
(`ProvedCore.Reader.readFile`, trusted and outside every theorem, like the
vendored reader it wraps), which reads Nat literals: a literal `n ≤ 256` as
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
and answers with `ProvedCore.checkFile` (`ProvedCore/EveryFile.lean`), the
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
opaque constant is declined by both commands.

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
ask (`NumEnv.check`), two numbers are compared, and `Nat.ble` and `Nat.beq` decided, with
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
-/

open Checker

def version : String := "proved-core 0.9.3 (released 2026-12-23)"

def usage : String :=
  version ++ "\nusage: proved-core check [--list] [--budget N] FILE\n       proved-core verify [--list] [--budget N] FILE\n       proved-core --version"

/-- the exit code and the lines of the message, unescaped (`main` prints each through
`ProvedCore.escapeLine`); the reader layer's outcome (0.5.0) -/
abbrev Outcome := ProvedCore.Reader.Outcome

/-- Read, run the front door, the large-literal guard and the projection
rewrite: proved-core's reader layer (0.5.0). -/
def readFile (path : String) :
    IO (Except Outcome (Export.File × Array String × Except Translate.Failure ProvedCore.Reader.Rewrite.Result)) :=
  ProvedCore.Reader.readFile path

def render (s : ProvedCore.Summary) : Outcome := ⟨s.code, s.first :: s.detail⟩

/-- `check`: the proved core over the rewritten declarations (`ProvedCore.checkTranslated`, `CheckFile.lean`). -/
def checkFile (path : String) (list : Bool) (budget : Nat) : IO Outcome := do
  match ← readFile path with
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

/-- What `verify` prints for a file's declarations: `r` is `checkFile`'s answer, and nothing else decides whether the
first word is ACCEPTED. For a no the reasons are those `check` prints. -/
def verifyReport (decls : List Translate.FDecl) (r : ProvedCore.FileCheck) (list : Bool := false) : Outcome :=
  match r.bound? with
  | some n =>
    let thms := ProvedCore.theoremNames decls
    let own := match ProvedCore.emptyTypes decls with
      | [] => " (every inductive type of the file has a constructor)"
      | ns => ", or an inductive type of the file that has no constructor (" ++ ", ".intercalate ns ++ ")"
    let eqs := match ProvedCore.equalityTypes decls with
      | [] => ", or ∀ P : A → Prop, P a → P b for well-typed, fully applied terms a, b " ++ apartWords ++ " (the file has no equality of the shape of Lean's Eq, whatever its types are called: of a theorem stated with one of another shape nothing is said)."
      | ns => ", or an equation, such as Nat.zero = Nat.succ Nat.zero, between well-typed, fully applied terms " ++ apartWords ++ ", by an equality of the shape of Lean's Eq (in this file: " ++ ", ".intercalate ns ++ ")."
    ⟨0, [s!"ACCEPTED: all {decls.length} records of the file (theorems: {thms.length}), universe levels below {n}",
      s!"bound: {n}",
      s!"last declaration read: {(decls.getLast?.map declName).getD "none"} (a file cut off at the end of a line reads as a complete shorter one: compare this and the counts with what was exported)",
      "what this yes means: every proof was checked by con-leche's rules for Lean; the declarations have a model in set theory (Mathlib's ZFSet), at those level values at which a declaration, and everything it is built from, uses only sorts below the bound, and in it closed, well-typed, fully applied terms " ++ apartWords ++ " have different values, if they use constants only at such level values and sorts only below the bound; and no theorem among them states ∀ p : Prop, p" ++ own ++ eqs,
      "proved in Lean (BoundedFragmentLink.verify_yes) about the function this program runs, from Lean's three standard axioms and Lean's own universes; trusted: that the compiled program computes that function, and that the declarations read are what the file says. A file with axioms is declined before the check."]
      ++ if list then thms.map fun t => s!"theorem: {t}" else []⟩
  | none =>
    let s := ProvedCore.summarize r.st false
    if s.code == 0 then
      let top := ProvedCore.verifyBounds.foldl max 0
      let why := if ProvedCore.levelsUndecided decls ProvedCore.defaultLevelBudget
        then s!"whether the file's universe levels stay below {top} is not decided: the search for the level values it uses ran out of its budget of {ProvedCore.defaultLevelBudget} steps"
        else s!"the file's universe levels do not stay below {top}"
      ⟨2, [s!"DECLINED: the proved core accepts every declaration, but {why}", "bound: none"]⟩
    else ⟨s.code, s.first :: "bound: none (levels are looked at only when every declaration is accepted)" :: s.detail⟩

/-- `verify`: read, look at the header, then `ProvedCore.checkFile`. When the projection rewrite stopped, the report is
`check`'s, which is never a yes there. -/
def verifyFile (path : String) (budget : Nat) (list : Bool := false) : IO Outcome := do
  match ← readFile path with
  | .ok (f, _, tr) =>
    match headerProblem f.header, tr with
    | some o, _ => pure o
    | none, .ok r =>
      let decls := r.decls.toList
      pure (verifyReport decls (ProvedCore.checkFile ProvedCore.verifyBounds decls budget) list)
    | none, .error e =>
      let s := ProvedCore.checkTranslated (.error e) false budget
      pure ⟨if s.code == 0 then 2 else s.code, s.first :: "bound: none" :: s.detail⟩
  | .error o => pure o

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
