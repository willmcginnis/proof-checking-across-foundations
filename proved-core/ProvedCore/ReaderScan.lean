/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.9.1 (2026-12-23): one look at a file's bytes before the vendored reader parses
them.
-/
import Checker.Json

/-!
# What a file may not hold: found before it is parsed

**Outside every theorem**, like the reader it stands in front of, and trusted where that is: by `check`, not by `verifyBytes`. The vendored reader (`Checker.Json`, `Checker.Export`) is
kept unchanged, and it has two habits that a file can turn against it. It reads every surrogate escape without its partner
(`\ud800`, `\udc01`) as U+FFFD, so that two different strings of a file become one string. And it works out a number digit by
digit, and compares an object's keys pair by pair, in the square of their length. `scan` goes over the bytes once, keeps nothing but one
counter for each open bracket, and stops the file at the first of these:

* a surrogate escape without its partner, in any string of the file: a literal, a name, the header (malformed, exit 3, as nanoda has it);
* an object with more than `scanMembers` members (malformed: no record has as many, so one is unknown or there twice; the header's
  own value is left out, which no record rule speaks of);
* a number of more than `scanDigits` digits, or a string (as a literal is written) that starts with as many: a plain
  decline, exit 2. Strings inside the header's value are left out (0.9.2): nothing reads one as a number. A shorter literal that a declaration uses can still be declined for the depth of its
  term.

These two are the habits that were found. What whole runs of `check` take on files made to be hard is in README.md; the time of the parser alone is not published.
-/

namespace ProvedCore.Reader

open Checker

def scanDigits : Nat := 10000
def scanMembers : Nat := 64

/-- Why the scan stops: the input is malformed, or it is declined. -/
inductive ScanStop where
  | malformed (msg : String)
  | declined (msg : String)

def isHigh (cp : Nat) : Bool := 0xD800 ≤ cp && cp < 0xDC00
def isLow (cp : Nat) : Bool := 0xDC00 ≤ cp && cp < 0xE000

def tooManyDigits : ScanStop := .declined s!"a number of more than {scanDigits} digits"

def loneSurrogate : ScanStop := .malformed "a surrogate escape without its partner, which stands for no character"

/-- From inside a string: the position of the closing quote (of the line's or the file's end, when there is none: that is
the parser's to say). `n` counts the string's characters as long as all of them are digits, written out or as escapes; `none` once
one is not. The first `Nat` bounds the steps. -/
def scanStr (b : ByteArray) : Nat → (i : Nat) → (n : Option Nat) → Except ScanStop Nat
  | 0, i, _ => .ok i
  | f + 1, i, n =>
    if i ≥ b.size then .ok i
    else if n.any (scanDigits < ·) then .error tooManyDigits
    else
      let c := b.get! i
      if c == 34 || c == 10 then .ok i
      else if c == 92 then
        if i + 1 < b.size && b.get! (i + 1) == 117 then
          match Json.hex4 b (i + 2) with
          | none => scanStr b f (i + 2) none
          | some cp =>
            if isLow cp then .error loneSurrogate
            else if isHigh cp then
              if i + 7 < b.size && b.get! (i + 6) == 92 && b.get! (i + 7) == 117 && ((Json.hex4 b (i + 8)).map isLow).getD false then
                scanStr b f (i + 12) none
              else .error loneSurrogate
            else scanStr b f (i + 6) (if 48 ≤ cp && cp ≤ 57 then n.map (· + 1) else none)
        -- a backslash before the line's end: the parser refuses it
        else if i + 1 < b.size && b.get! (i + 1) == 10 then .ok (i + 1)
        else scanStr b f (i + 2) none
      else scanStr b f (i + 1) (if Json.isDigit c then n.map (· + 1) else none)

/-- Outside a string: `line` counts from 1, `open_` has a counter of members for each open bracket, innermost first, `k` is the
number of digits just before `i`. -/
def scanGo (b : ByteArray) : Nat → (i line : Nat) → (open_ : List Nat) → (k : Nat) → Except (Nat × ScanStop) Unit
  | 0, _, _, _, _ => .ok ()
  | f + 1, i, line, open_, k =>
    if i ≥ b.size then .ok ()
    else
      let c := b.get! i
      if c == 10 then scanGo b f (i + 1) (line + 1) [] 0
      else if c == 34 then
        match scanStr b (b.size + 1) (i + 1) (if line == 1 && open_ matches _ :: _ :: _ then none else some 0) with
        | .error e => .error (line, e)
        | .ok j => scanGo b f (if j < b.size && b.get! j == 34 then j + 1 else j) line open_ 0
      else if Json.isDigit c then
        if k ≥ scanDigits then .error (line, tooManyDigits)
        else scanGo b f (i + 1) line open_ (k + 1)
      else if c == 123 || c == 91 then scanGo b f (i + 1) line (0 :: open_) 0
      else if c == 125 || c == 93 then scanGo b f (i + 1) line open_.tail 0
      else if c == 58 then
        match open_ with
        | [] => scanGo b f (i + 1) line [] 0
        | n :: rest =>
          if n ≥ scanMembers && !(line == 1 && !rest.isEmpty) then
            .error (line, .malformed s!"an object of more than {scanMembers} members, which no record has")
          else scanGo b f (i + 1) line ((n + 1) :: rest) 0
      else scanGo b f (i + 1) line open_ 0

/-- The first thing in a file that stops it before it is parsed, with its line. -/
def scan (b : ByteArray) : Except (Nat × ScanStop) Unit := scanGo b (b.size + 1) 0 1 [] 0

end ProvedCore.Reader
