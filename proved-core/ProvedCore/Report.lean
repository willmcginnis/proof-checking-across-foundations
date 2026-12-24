/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core (2026-11-30). The report is the small
checker 0.3.2's (`checker/Checker/Check.lean` at 65a990d: the per-line
`Verdict` and `Line`, the member lines of `runDecls`, and `summarize`,
348-411), copied so that the two cores' outputs compare line for line:
every declaration and every member of a block is a line ("definition",
"theorem", "inductive type", "constructor", "recursor"; a block's reject
is one line of kind "inductive block"), and the first line, the detail
lines and the exit code are 0.3.2's. Reporting only: no theorem reads
it. (First written, 0.2.0, 2026-11-29, from the same file at a87db5ac1.)

0.3.2 counts accepted and declined blocks as it runs (`Report.blocks`,
`Report.declinedBlocks`); here they are counted from the run's items:
an accepted block item, and a block item whose check was declined
(`.assumed`, its members stored as holes), with or without members.

**Where ACCEPTED comes from.** `Item.lines` gives a line the verdict
`.accepted` only for an item whose outcome is `.accepted`, and
`summarize` prints "ACCEPTED" only for such a line. Exit 0 (0.3.2's
rule: no rejected line, no declined line, no assumed member, no declined
block) also asks here that every item's outcome is `.accepted`
(`Item.isAccepted`); on the items `judge` produces that is implied by
the other four, so the exit code is 0.3.2's.
-/
import Std.Data.HashMap
import ProvedCore.Check

namespace ProvedCore

open Fragment

/-- 0.3.2's `Verdict` (`Check.lean` 59-64). -/
inductive Verdict where
  | accepted
  | declined (why : String)
  | rejected (why : String)
  /-- A member of an inductive block whose check was declined, stored as
  an assumption (a hole), with the block's reason. -/
  | assumed (why : String)

structure Line where
  name : String
  kind : String
  verdict : Verdict

/-- The block's members, each with its kind, in the order of its records
(0.3.2's `blockMembers`, `Check.lean` 88-92). -/
def blockKinds (types : List Checker.Translate.FIndType) (ctors : List Checker.Translate.FCtor)
    (recs : List Checker.Translate.FRec) : List (Name × String) :=
  types.map (·.c.name, "inductive type") ++ ctors.map (·.c.name, "constructor") ++
    recs.map (·.c.name, "recursor")

/-- The report lines of one item, as 0.3.2's `runDecls` pushes them. A
line is `.accepted` only when the item's outcome is `.accepted`. -/
def Item.lines (it : Item) : List Line :=
  match it.src, it.outcome with
  | .defn c _, .accepted => [⟨c.name, "definition", .accepted⟩]
  | .defn c _, .declined w => [⟨c.name, "definition", .declined w⟩]
  | .defn _ _, .rejected n w => [⟨n, "definition", .rejected w⟩]
  | .thm c _, .accepted => [⟨c.name, "theorem", .accepted⟩]
  | .thm c _, .declined w => [⟨c.name, "theorem", .declined w⟩]
  | .thm _ _, .rejected n w => [⟨n, "theorem", .rejected w⟩]
  | .induct types ctors recs, .accepted =>
    (blockKinds types ctors recs).map fun (n, k) => ⟨n, k, .accepted⟩
  | .induct types ctors recs, .assumed w =>
    (blockKinds types ctors recs).map fun (n, k) => ⟨n, k, .assumed w⟩
  | .induct _ _ _, .rejected n w => [⟨n, "inductive block", .rejected w⟩]
  | _, _ => []

/-- Its outcome is `.accepted`. -/
def Item.isAccepted (it : Item) : Bool :=
  match it.outcome with
  | .accepted => true
  | _ => false

/-- An accepted inductive block (0.3.2 counts it in `Report.blocks`). -/
def Item.isAcceptedBlock (it : Item) : Bool :=
  match it.src, it.outcome with
  | .induct _ _ _, .accepted => true
  | _, _ => false

/-- A block whose check was declined, its members stored as holes (0.3.2
counts it in `Report.declinedBlocks`). -/
def Item.isDeclinedBlock (it : Item) : Bool :=
  match it.src, it.outcome with
  | .induct _ _ _, .assumed _ => true
  | _, _ => false

def reasonClass (why : String) : String :=
  match why.splitOn ":" with
  | c :: _ => c
  | [] => why

/-- How often each string is in the list, in the order of the first time. (0.9.1: counted in a table; until 0.9.0 each string was
compared with all the different ones before it, and a reason can hold a name of the file.) -/
def countEach (ks : List String) : List (String × Nat) :=
  let (order, counts) := ks.foldl (fun (acc : Array String × Std.HashMap String Nat) k =>
    match acc.2[k]? with
    | some n => (acc.1, acc.2.insert k (n + 1))
    | none => (acc.1.push k, acc.2.insert k 1)) (#[], {})
  order.toList.map fun k => (k, counts.getD k 0)

structure Summary where
  code : UInt32
  first : String
  detail : List String

def isDefOrThm (l : Line) : Bool := l.kind == "definition" || l.kind == "theorem"

/-- 0.3.2's `summarize` (`Check.lean` 363-411), line for line, over items of a run (0.10.0: `summarize`'s text until then, over any
list of items). -/
def summarizeItems (items : List Item) (list : Bool) : Summary := Id.run do
  let ls := items.flatMap Item.lines
  let blocks := (items.filter Item.isAcceptedBlock).length
  let declinedBlocks := (items.filter Item.isDeclinedBlock).length
  let accepted := ls.filter fun l => match l.verdict with | .accepted => true | _ => false
  let declined := ls.filter fun l => match l.verdict with | .declined _ => true | _ => false
  let assumed := ls.filter fun l => match l.verdict with | .assumed _ => true | _ => false
  let thms := ls.filter (·.kind == "theorem")
  let thmsOk := accepted.filter (·.kind == "theorem")
  let nDT := (ls.filter isDefOrThm).length
  let nMembers := (ls.filter (!isDefOrThm ·)).length
  let thmLine := s!"theorems accepted: {thmsOk.length} of {thms.length}"
  let mut detail : List String := []
  detail := detail ++ [s!"accepted: {accepted.length} of {ls.length} declarations: {(accepted.filter isDefOrThm).length} of {nDT} definitions and theorems, {(accepted.filter (!isDefOrThm ·)).length} of {nMembers} members of inductive blocks ({blocks} blocks); {thmLine}"]
  unless assumed.isEmpty do
    detail := detail ++ [s!"assumed, not checked: {assumed.length} members of {declinedBlocks} inductive blocks whose check was declined, stored as assumptions (holes) of the types the file gives them; the blocks' reasons:"]
    let counts := countEach (assumed.filterMap fun l => match l.verdict with
      | .assumed w => some (reasonClass w)
      | _ => none)
    detail := detail ++ counts.map fun (k, n) => s!"  {n} {k}"
  unless declined.isEmpty do
    detail := detail ++ [s!"declined: {declined.length}, by reason:"]
    let counts := countEach (declined.filterMap fun l => match l.verdict with
      | .declined w => some (reasonClass w)
      | _ => none)
    detail := detail ++ counts.map fun (k, n) => s!"  {n} {k}"
    detail := detail ++ declined.map fun l => match l.verdict with
      | .declined w => s!"  declined {l.kind} {l.name}: {w}"
      | _ => ""
  let notOk := thms.filter fun l => match l.verdict with | .accepted => false | _ => true
  unless notOk.isEmpty do
    detail := detail ++ [s!"theorems not accepted: {" ".intercalate (notOk.map (·.name))}"]
  if list then
    detail := detail ++ ls.map fun l => match l.verdict with
      | .accepted => s!"ACCEPTED {l.kind} {l.name}"
      | .declined w => s!"DECLINED {l.kind} {l.name}: {w}"
      | .rejected w => s!"REJECTED {l.kind} {l.name}: {w}"
      | .assumed w => s!"ASSUMED {l.kind} {l.name} (a member of a declined block: {w})"
  let rejectedLine := ls.find? fun l => match l.verdict with | .rejected _ => true | _ => false
  match rejectedLine with
  | some l =>
    let why := match l.verdict with | .rejected w => w | _ => ""
    return ⟨1, s!"REJECTED: {l.kind} {l.name}: {why} ({accepted.length} declarations accepted before it)", detail⟩
  | none =>
    -- the lines count members, so a declined block with none (no type
    -- former, constructor or recursor) shows only in the block count;
    -- every item accepted is implied by the rest (module doc)
    if declined.isEmpty && assumed.isEmpty && declinedBlocks == 0 && items.all Item.isAccepted then
      return ⟨0, s!"ACCEPTED: all {ls.length} declarations ({nDT} definitions and theorems, {nMembers} members of {blocks} inductive blocks; {thmLine})", detail⟩
    return ⟨2, s!"DECLINED: {accepted.length} of {ls.length} declarations accepted ({thmLine}); {declined.length} declined; {assumed.length} members of {declinedBlocks} declined inductive blocks assumed", detail⟩

/-- `summarizeItems` over the items of the run. -/
def summarize (st : St) (list : Bool) : Summary := summarizeItems st.items list

/-! ## Rendering (since proved-core 0.3.2)

0.3.2 escaped a line feed and a carriage return, 0.3.3 also a backslash (so the escape is one-to-one), 0.6.2
also the other control characters, the separators and most direction characters, 0.6.3 the rest of the direction
and the zero-width code points (`escapedAsHex` lists them all). Applied at the
rendering boundary only (`renderLines`, the command line's lines): the items, verdicts and exit codes are
unchanged. The vendored checker 0.3.2 prints a name as it is, so a name with one of these characters prints
differently there (intended); `checker/` prints as this file does since its 0.5.2. The block between the BEGIN
and END lines below is the same text, character for character, in checker's `Checker/Check.lean`
(this project's unpublished comparison script compares the two). -/

-- BEGIN the report lines' escape (shared text)

/-- A character a report line never holds raw, printed as `\u{hex}`: these code points and no others. The control
characters U+0000 to U+001F, U+007F and U+0080 to U+009F (a terminal acts on them: it can move the cursor, erase
the line, hide what follows); the line and paragraph separators U+2028 and U+2029; the code points that change
the direction of the text, U+061C, U+200E, U+200F, U+202A to U+202E and U+2066 to U+2069; and code points with no
width of their own, U+200B to U+200D, U+2060 to U+2065, U+206A to U+206F and U+FEFF. The tag characters from
U+E0001 on, and characters that only look alike, are printed as they are. A backslash, a line feed and a carriage
return have their own forms (`escapeLine`). -/
def escapedAsHex (c : Char) : Bool :=
  let n := c.toNat
  n < 0x20 || (0x7F ≤ n && n ≤ 0x9F) || n == 0x61C || (0x200B ≤ n && n ≤ 0x200F) || (0x2028 ≤ n && n ≤ 0x202E) ||
    (0x2060 ≤ n && n ≤ 0x206F) || n == 0xFEFF

/-- **One report line as printed.** A name or a message can hold any character the file puts in a name, so
each line is escaped where it is printed: a backslash is written `\\`, a line feed `\n`, a carriage return
`\r`, and every other character of `escapedAsHex` `\u{hex}`, its code point in lower-case hexadecimal with
no leading zero (`\u{1b}` for ESC). Every other character is printed as it is. So one report line is one
physical line and no control character of a name reaches the terminal. A long name can still scroll the verdict
off a terminal's screen: read the exit code or the first line. The escape is one-to-one on the text: every
backslash of the name is doubled, so a name that holds a backslash, `u{1b}` and a name that holds an ESC print
differently, and reading the printed line left to right gives back the line (`unescapeLine`). A line with no
backslash and none of those characters prints unchanged. -/
def escapeLine (s : String) : String :=
  String.join (s.toList.map fun c =>
    if c == '\\' then "\\\\" else if c == '\n' then "\\n" else if c == '\r' then "\\r"
    else if escapedAsHex c then "\\u{" ++ String.ofList (Nat.toDigits 16 c.toNat) ++ "}"
    else c.toString)

/-- The inverse of `escapeLine` on the lines it prints, read left to right (the tests check it on every
character below U+3000 and around U+FEFF); nothing is claimed for a line `escapeLine` does not print. The first
argument of `go` is the number read so far between `\u{` and `}`, if inside one. Used by the tests only. -/
def unescapeLine (s : String) : String :=
  let digit (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87
  let rec go : Option Nat → List Char → List Char
    | some n, '}' :: rest => Char.ofNat n :: go none rest
    | some n, c :: rest => go (some (16 * n + digit c)) rest
    | some _, [] => []
    | none, '\\' :: '\\' :: rest => '\\' :: go none rest
    | none, '\\' :: 'n' :: rest => '\n' :: go none rest
    | none, '\\' :: 'r' :: rest => '\r' :: go none rest
    | none, '\\' :: 'u' :: '{' :: rest => go (some 0) rest
    | none, c :: rest => c :: go none rest
    | none, [] => []
  String.join ((go none s.toList).map Char.toString)

/-- The summary as the physical lines the command line prints: the first line, then the detail lines, each
through `escapeLine`. -/
def renderLines (s : Summary) : List String := (s.first :: s.detail).map escapeLine

-- END the report lines' escape (shared text)

/-- `escapeLine`, written into one string (0.9.1: the command line's; `escapeLine` makes a string for each character). The tests compare the two.
-/
def escapeText (s : String) : String :=
  s.foldl (fun o c =>
    if c == '\\' then o ++ "\\\\" else if c == '\n' then o ++ "\\n" else if c == '\r' then o ++ "\\r"
    else if escapedAsHex c then o ++ "\\u{" ++ String.ofList (Nat.toDigits 16 c.toNat) ++ "}"
    else o.push c) ""

end ProvedCore
