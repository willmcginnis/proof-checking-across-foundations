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

def addCount (acc : List (String × Nat)) (k : String) : List (String × Nat) :=
  match acc.find? (·.1 == k) with
  | some _ => acc.map fun (k', n) => if k' == k then (k', n + 1) else (k', n)
  | none => acc ++ [(k, 1)]

structure Summary where
  code : UInt32
  first : String
  detail : List String

def isDefOrThm (l : Line) : Bool := l.kind == "definition" || l.kind == "theorem"

/-- 0.3.2's `summarize` (`Check.lean` 363-411), line for line, over the
run's items. -/
def summarize (st : St) (list : Bool) : Summary := Id.run do
  let ls := st.items.flatMap Item.lines
  let blocks := (st.items.filter Item.isAcceptedBlock).length
  let declinedBlocks := (st.items.filter Item.isDeclinedBlock).length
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
    let counts := assumed.foldl (fun acc l => match l.verdict with
      | .assumed w => addCount acc (reasonClass w)
      | _ => acc) []
    detail := detail ++ counts.map fun (k, n) => s!"  {n} {k}"
  unless declined.isEmpty do
    detail := detail ++ [s!"declined: {declined.length}, by reason:"]
    let counts := declined.foldl (fun acc l => match l.verdict with
      | .declined w => addCount acc (reasonClass w)
      | _ => acc) []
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
    if declined.isEmpty && assumed.isEmpty && declinedBlocks == 0 && st.items.all Item.isAccepted then
      return ⟨0, s!"ACCEPTED: all {ls.length} declarations ({nDT} definitions and theorems, {nMembers} members of {blocks} inductive blocks; {thmLine})", detail⟩
    return ⟨2, s!"DECLINED: {accepted.length} of {ls.length} declarations accepted ({thmLine}); {declined.length} declined; {assumed.length} members of {declinedBlocks} declined inductive blocks assumed", detail⟩

/-! ## Rendering (since proved-core 0.3.2) -/

/-- **One report line as printed**: a line feed or a carriage return
inside it (from a declaration's name, or a message quoting one) is
written as the two characters `\n` or `\r`, so that one report line is
one physical line and a line-oriented reader cannot take the rest of a
name for a line of its own (an `ACCEPTED` it never was). Since 0.3.3 a
backslash is written as the two characters `\\`, on every line (with a
break or not), so the escape is one-to-one: a name holding a line feed
and a name holding the two characters backslash and `n` print
differently (0.3.2's escape printed both as `\n`), and reading the
printed line left to right (`\\` a backslash, `\n` a line feed, `\r` a
carriage return, any other character itself) gives back the line
(`unescapeLine`). Every other character is printed as it is, so a line
with no backslash, line feed or carriage return prints exactly as
before. Applied at the rendering boundary only (`renderLines`, the
command line's single-line messages): the items, verdicts and exit codes
are unchanged. Checker 0.3.2 (`checker/Main.lean`, `render`) prints a
name as it is: a line break across two lines, a backslash as one
backslash, so a name with a backslash now prints differently from 0.3.2
(intended). -/
def escapeLine (s : String) : String :=
  String.join (s.toList.map fun c =>
    if c == '\\' then "\\\\" else if c == '\n' then "\\n" else if c == '\r' then "\\r"
    else c.toString)

/-- The inverse of `escapeLine`, left to right: `\\` is a backslash, `\n`
a line feed, `\r` a carriage return; any other character, and a
backslash before any other character or at the end, is kept as it is
(`escapeLine` never prints those). Used by the unit tests only. -/
def unescapeLine (s : String) : String :=
  let rec go : List Char → List Char
    | '\\' :: '\\' :: rest => '\\' :: go rest
    | '\\' :: 'n' :: rest => '\n' :: go rest
    | '\\' :: 'r' :: rest => '\r' :: go rest
    | c :: rest => c :: go rest
    | [] => []
  String.join ((go s.toList).map Char.toString)

/-- The summary as the physical lines the command line prints: the first
line, then the detail lines, each through `escapeLine`. -/
def renderLines (s : Summary) : List String := (s.first :: s.detail).map escapeLine

end ProvedCore
