/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.2.0 (2026-11-29). The summary is the small
checker's (`checker/Checker/Check.lean` at commit a87db5ac1, `summarize`),
copied so that the two cores' outputs compare line for line. Reporting
only: no theorem reads it. One change from the copy (0.2.0): exit 0 needs
no assumed block item, counted by items rather than by member lines, so a
block with no members (which the reader allows, and which gives no line)
still exits 2.
-/
import ProvedCore.Check

namespace ProvedCore

open Fragment

inductive Verdict where
  | accepted
  | declined (why : String)
  | rejected (why : String)
  | assumed

structure Line where
  name : String
  kind : String
  verdict : Verdict

/-- The report lines of one item, as the small checker writes them. -/
def Item.lines (it : Item) : List Line :=
  match it.src, it.outcome with
  | .defn c _, .accepted => [⟨c.name, "definition", .accepted⟩]
  | .defn c _, .declined w => [⟨c.name, "definition", .declined w⟩]
  | .defn _ _, .rejected n w => [⟨n, "definition", .rejected w⟩]
  | .thm c _, .accepted => [⟨c.name, "theorem", .accepted⟩]
  | .thm c _, .declined w => [⟨c.name, "theorem", .declined w⟩]
  | .thm _ _, .rejected n w => [⟨n, "theorem", .rejected w⟩]
  | .induct types ctors recs, .assumed =>
    (blockNames types ctors recs).map fun n => ⟨n, "block member", .assumed⟩
  | .induct _ _ _, .rejected n w => [⟨n, "block member", .rejected w⟩]
  | _, _ => []

def Item.isBlock (it : Item) : Bool :=
  match it.src, it.outcome with
  | .induct _ _ _, .assumed => true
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

def summarize (st : St) (list : Bool) : Summary := Id.run do
  let ls := st.items.flatMap Item.lines
  let blocks := (st.items.filter Item.isBlock).length
  let isDT (l : Line) := l.kind == "definition" || l.kind == "theorem"
  let accepted := ls.filter fun l => match l.verdict with | .accepted => true | _ => false
  let declined := ls.filter fun l => match l.verdict with | .declined _ => true | _ => false
  let assumed := ls.filter fun l => match l.verdict with | .assumed => true | _ => false
  let thms := ls.filter (·.kind == "theorem")
  let thmsOk := accepted.filter (·.kind == "theorem")
  let nDT := (ls.filter isDT).length
  let thmLine := s!"theorems accepted: {thmsOk.length} of {thms.length}"
  let mut detail : List String := []
  detail := detail ++ [s!"accepted: {accepted.length} of {nDT} definitions and theorems; {thmLine}"]
  unless assumed.isEmpty do
    detail := detail ++ [s!"assumed, not checked (step 6): {assumed.length} members of {blocks} inductive blocks, stored as assumptions (holes) of the types the file gives them"]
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
      | .assumed => s!"ASSUMED {l.kind} {l.name} (not checked, step 6)"
  let rejectedLine := ls.find? fun l => match l.verdict with | .rejected _ => true | _ => false
  match rejectedLine with
  | some l =>
    let why := match l.verdict with | .rejected w => w | _ => ""
    return ⟨1, s!"REJECTED: {l.kind} {l.name}: {why} ({accepted.length} declarations accepted before it)", detail⟩
  | none =>
    if declined.isEmpty && blocks == 0 then
      return ⟨0, s!"ACCEPTED: all {nDT} definitions and theorems ({thmLine})", detail⟩
    return ⟨2, s!"DECLINED: {accepted.length} of {nDT} definitions and theorems accepted ({thmLine}); {declined.length} declined; {assumed.length} inductive-block members assumed, not checked (step 6)", detail⟩

end ProvedCore
