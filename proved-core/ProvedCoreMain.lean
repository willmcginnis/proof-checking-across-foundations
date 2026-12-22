/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core (2026-11-30). Adapted from the small checker
0.3.2's `checker/Main.lean` at 65a990d (`readFile`, `render`,
`checkFile`, `checkArgs`, `main`); first written (0.2.0, 2026-11-29)
from the same file at a87db5ac1. 0.5.0 (2026-12-03):
`readFile` is proved-core's reader layer,
`ProvedCore.Reader.readFile`.
-/
import Checker.Export
import Checker.Filter
import Checker.Read
import Checker.Translate
import ProvedCore

/-!
# The command line

`proved-core check [--list] [--budget N] FILE` reads a lean4export 3.1
stream with the small checker 0.3.2's reader (vendored from commit
65a990d, its code unchanged: `Export`, `Filter`, `Read`, `Translate`, which rewrites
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
(`ProvedCore.Reader.readFile`, outside the trusted path like the vendored
reader it wraps), which reads Nat literals: a literal `n ≤ 256` as
`Nat.succ` applied `n` times to `Nat.zero`, a larger one as
`Nat.add (Nat.mul 257 q) r` (`ProvedCore.natLitTerm`, proved to denote `n`
when the four constants mean zero, successor, addition and multiplication;
that the file's constants mean them is a stated reading obligation). The
front door no longer declines `natLit` (it still declines `strLit` and the
rest). A large-literal guard declines the file (exit 2) when, in file
order, a declaration whose types or values reach a literal above 256
comes before `Nat.add` or `Nat.mul` is declared: one line, `DECLINED: a Nat
literal above 256 is read with Nat.add and Nat.mul, and Nat.add (or
Nat.mul) is not declared before <declaration>`. For a file with no literal
and (since 0.6.0) no reflexive block this layer reads exactly what 0.4.1
read; the core's own changes since 0.4.1 still apply.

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
-/

open Checker

def version : String := "proved-core 0.7.0 (released 2026-12-21)"

def usage : String :=
  version ++ "\nusage: proved-core check [--list] [--budget N] FILE\n       proved-core --version"

/-- the exit code and the lines of the message, unescaped (`main` prints each through
`ProvedCore.escapeLine`); the reader layer's outcome (0.5.0) -/
abbrev Outcome := ProvedCore.Reader.Outcome

/-- Read, run the front door, the large-literal guard and the projection
rewrite: proved-core's reader layer (0.5.0). -/
def readFile (path : String) :
    IO (Except Outcome (Export.File × Array String × Except Translate.Failure Translate.Result)) :=
  ProvedCore.Reader.readFile path

def render (s : ProvedCore.Summary) : Outcome := ⟨s.code, s.first :: s.detail⟩

/-- `check`: the proved core over the rewritten declarations (`ProvedCore.checkTranslated`, `CheckFile.lean`). -/
def checkFile (path : String) (list : Bool) (budget : Nat) : IO Outcome := do
  match ← readFile path with
  | .ok (_, _, tr) => pure (render (ProvedCore.checkTranslated tr list budget))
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
      IO.println ("\n".intercalate (o.lines.map ProvedCore.escapeLine))
      pure o.code
    | none =>
      IO.eprintln usage
      pure 4
  | _ =>
    IO.eprintln usage
    pure 4
