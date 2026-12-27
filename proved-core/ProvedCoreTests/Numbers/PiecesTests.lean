/-
SPDX-License-Identifier: MIT OR Apache-2.0
Test tooling, not part of the core.
-/
import ProvedCore
import ProvedCore.KernelOps

/-!
# `numbers-pieces-tests`: are the statements in Numbers/Pieces/ about something, and what a file has to hold for them

Three ways to call it: `FILE.ndjson 4.34.1|4.36.0`, `minimal`, and `files [--budget N] FILE...`.

## `FILE.ndjson 4.34.1|4.36.0`

FILE is an export of that version of Lean's library with the eight operations and all they are made of, proofs included
(tools/verify-bytes/library-4.34.1.ndjson.xz, library-4.36.0.ndjson.xz). The core reads it and checks every declaration. Then:

* `asked`: the environment stores what each statement asks (`divOk?` and so on: a yes is a proof of `DivOk w env`), so no
  statement speaks about environments that do not exist; asked for the other version, the answer is no wherever the two differ;
* `computed`: for small `m` and `n` the core's own reduction, without its knowledge of numbers, takes the operation at the
  numerals of `m` and `n` to a number. What it returns is a proof of `IsNum env [] (op m n) k` by con-leche's rules (the type of
  `readNum`), and `k` is compared with the value of Lean's function. This is what the statement claims, for these numbers.

## `minimal`

For each version and each operation: of the library's text only the records that the operation is made of (`partFor`), which is what `LeansOwn` takes. Their environment has what the statement asks; and without `Nat.sub` and `Nat.mul` among
them it does not (the control). The same for the fourteen operations and `operations?` (KernelOps.lean), with a control for each: the operation itself declared as `fun _ _ => Nat.zero`.

In the first way of calling, the last tests are of a list of declarations that the same records say (`TermSays.proj` leaves the motive open): the motive in `Nat.brecOn`'s projection is written `(fun _ => …) Nat.zero` inside. The core
accepts them all, and still takes 7 / 2 to 3; `operations?` says no, since the term is another one. (By hand, because our reader writes one fixed term: no file is known with a yes of which `operationsCompute` is false.)

## `files [--budget N] FILE...`

`verifyBytes` on each file, at the work budget N (20,000,000 without it), and of each with a yes, by con-leche's rules or with structure eta (which of the two is said), the tests `operationsCompute` and (0.18.0) `operationsComputeHidden`, with the time of the tests and their report together. A yes without them is a FAIL. So is a file `library-…` without a yes, and a run in which no
file with a yes declares an operation. A file without a yes is named.

One line `TEST name pass|FAIL` each; exit 1 on any FAIL.
-/

open Fragment ProvedCore ProvedCore.Numbers

def lookOf (E : PEnv) : Look E.env := fun c => ⟨(E.lookup c).1.map Entry.info, (E.lookup c).2⟩

/-- The core without what it knows of numbers: con-leche's ordinary rules, one after the other. -/
def plain (E : PEnv) : PEnv := { E with num := .none }

/-- The number that `t` reduces to, layer by layer, with the proof by con-leche's rules. -/
def readNum (E : PEnv) : Nat → (t : Tm) → CM E.env (Option {n : Nat // IsNum E.env Ctx.nil.toExprs t.toExpr n})
  | 0, _ => pure none
  | k + 1, t => do
    let ⟨t', h⟩ ← whnf E fuel .nil t
    match Numbers.shape t' with
    | .zero hz => pure (some ⟨0, .zero (hz ▸ h : ERed E.env _ t.toExpr cZ)⟩)
    | .succ a hs =>
      match ← readNum E k a with
      | some ⟨n, hn⟩ => pure (some ⟨n + 1, .succ (hs ▸ h : ERed E.env _ t.toExpr (cS a.toExpr)) hn⟩)
      | none => pure none
    | _ => pure none

def op2 (c : Name) (a b : Expr) : Expr := .app (.app (.const c []) a) b

def computed (E : PEnv) (c : Name) (m n : Nat) (budget : Nat := 20000000) : String ⊕ Nat :=
  match runCMLeft budget (readNum E 2000 (toTm E.pool (op2 c (numLit m) (numLit n))).1) with
  | (.ok (some k), _) => .inr k.1
  | (.ok none, _) => .inl "stops before a number"
  | (.error e, _) => .inl e.msg

def grid (a b : Nat) : List (Nat × Nat) := (List.range a).flatMap fun i => (List.range b).map fun j => (i, j)

/-- `Nat.brecOn` with another motive in its projection: the same type, one β step away. -/
def otherMotive : Expr → Expr
  | .app (.app (.app f (.lam T B)) m) s => .app (.app (.app f (.lam T (.app (.lam cNat (B.liftN 1)) cZ))) m) s
  | .lam A b => .lam A (otherMotive b)
  | e => e

def withOtherMotive : Rec → Rec
  | .decl (.defn C v) => .decl (.defn C (if C.name = "Nat.brecOn" then otherMotive v else v))
  | r => r

/-- The environment of declarations that the core all accepts. -/
def accepted? (recs : List Rec) : Except String PEnv := do
  let mut s : StA := ⟨.empty, false⟩
  for f in recs do
    let (s', o) := stepA 20000000 s f
    match o with
      | .accepted => pure ()
      | .declined why => throw s!"{f.declares}: {why}"
      | _ => throw s!"{f.declares}"
    s := s'
  return s.st.env

/-- The records among `own` that the constants `ns` are made of (`partFor`). -/
def madeOf (own : List Rec) : List Name → List Rec :=
  let table := own.toArray.map fun r => (r, r.mentions.eraseDups)
  let at_ := Id.run do
    let mut m : Std.HashMap Name Nat := {}
    let mut i := 0
    for (r, _) in table do
      for n in r.declares do m := m.insert n i
      i := i + 1
    return m
  partFor table at_

def report (name : String) (ok : Bool) : IO Nat := do
  IO.println s!"TEST {name} {if ok then "pass" else "FAIL"}"
  (← IO.getStdout).flush
  pure (if ok then 0 else 1)

def finish (bad : Nat) : IO UInt32 := do
  IO.println s!"numbers-pieces tests: {if bad == 0 then "PASS" else "FAIL"} ({bad} failures)"
  return if bad == 0 then 0 else 1

/-- What each statement asks, by the name of its operation. -/
def pieceTests (w : LeansVersion) : List (Name × (Env → Bool)) := [
  ("Nat.div", fun e => (divOk? (lookIn e) w).isSome), ("Nat.mod", fun e => (modOk? (lookIn e) w).isSome), ("Nat.gcd", fun e => (gcdOk? (lookIn e) w).isSome),
  ("Nat.shiftLeft", fun e => (shiftLeftOk? (lookIn e)).isSome), ("Nat.shiftRight", fun e => (shiftRightOk? (lookIn e) w).isSome),
  ("Nat.bitwise", fun e => (bitwiseOk? (lookIn e) w).isSome), ("Nat.land", fun e => (landOk? (lookIn e) w).isSome),
  ("Nat.lor", fun e => (lorOk? (lookIn e) w).isSome), ("Nat.xor", fun e => (xorOk? (lookIn e) w).isSome)]

/-- The declaration of `c` with another value. -/
def otherValue (c : Name) : Rec → Rec
  | .decl (.defn C v) => .decl (.defn C (if C.name = c then .lam cNat (.lam cNat cZ) else v))
  | r => r

def minimal : IO UInt32 := do
  let fileOf := fun b p => ExportFile.fileOf b p
  let mut bad := 0
  for (v, t, w) in [("4.34.1", leansLibrary_4_34_1, LeansVersion.v4_34_1), ("4.36.0", leansLibrary_4_36_0, .v4_36_0)] do
    let some ⟨own, _⟩ := readLibrary fileOf t | IO.println "FAIL: a library text could not be read"; return 1
    let part_ := madeOf own
    for (c, test) in pieceTests w do
      let part := part_ [c]
      let without := part.filter fun r => !r.declares.contains "Nat.sub" && !r.declares.contains "Nat.mul"
      bad := bad + (← report s!"minimal: {v} {c}, {part.length} records of {own.length}: Lean's own, and what the statement asks" ((leansOwn? fileOf part [c]).isSome && test (envOf part)))
      bad := bad + (← report s!"minimal: {v} {c}, control: not without Nat.sub and Nat.mul" (without.length < part.length && !test (envOf without)))
    for c in NumberOp.all.map NumberOp.name ++ TruthOp.all.map TruthOp.name do
      let part := part_ [c]
      let names := part.flatMap Rec.declares
      bad := bad + (← report s!"minimal: {v} operations? on what {c} is made of" (names.contains c && (operations? (envOf part) names).isSome))
      bad := bad + (← report s!"minimal: {v} operations?, control: not with another {c}" (operations? (envOf (part.map (otherValue c))) names).isNone)
  finish bad

def files (budget : Nat) (paths : List String) : IO UInt32 := do
  let mut bad := 0
  let mut yes := 0
  let mut withEta := 0
  let mut held := 0
  for path in paths do
    let bytes ← IO.FS.readBinFile path
    let c := verifyBytes bytes budget
    let eta := c.bound?.isNone && c.boundEta?.isSome
    if c.bound?.isNone && !eta then
      IO.println s!"  no yes: {path}"
      if ((path.splitOn "/").getLast!).startsWith "library-" then bad := bad + (← report s!"files: {path}: a library has a yes" false)
    if c.bound?.isSome || eta then
      yes := yes + 1
      if eta then withEta := withEta + 1
      let t0 ← IO.monoNanosNow
      let ok := operationsCompute c && operationsComputeHidden c
      let some recs := (match c.read with | .ok r => r.recs?.map (·.1) | .error _ => none : Option (List Rec)) | IO.println s!"FAIL {path}: no declarations"; return 1
      let ops := (NumberOp.all.map NumberOp.name ++ TruthOp.all.map TruthOp.name).filter (recs.flatMap Rec.declares).contains
      if !ops.isEmpty then held := held + 1
      bad := bad + (← report s!"files: {path}: yes{if eta then ", with structure eta" else ""}: {recs.length} records, {ops.length} of the 14 operations" ok)
      IO.println s!"  {(← IO.monoNanosNow) / 1000000 - t0 / 1000000} ms"
  IO.println s!"files: {paths.length}, with a yes {yes} ({withEta} of them with structure eta), of these with one of the operations {held}"
  bad := bad + (← report "files: some file with a yes declares one of the operations" (held != 0))
  finish bad

def main (args : List String) : IO UInt32 := do
  if args == ["minimal"] then return ← minimal
  if let "files" :: "--budget" :: n :: paths := args then
    let some budget := n.toNat? | IO.eprintln "the budget is a number"; return 64
    return ← files budget paths
  if let "files" :: paths := args then return ← files 20000000 paths
  let [path, v] := args | IO.eprintln "usage: numbers-pieces-tests FILE.ndjson 4.34.1|4.36.0 | minimal | files [--budget N] FILE..."; return 64
  let some (w, w') := [("4.34.1", LeansVersion.v4_34_1, LeansVersion.v4_36_0), ("4.36.0", .v4_36_0, .v4_34_1)].lookup v
    | IO.eprintln "which version?"; return 64
  let bytes ← IO.FS.readBinFile path
  let .ok r := readRecords bytes 20000000 | IO.println "FAIL: the file could not be read"; return 1
  let some recs := r.recs? | IO.println "FAIL: the file could not be read"; return 1
  let E ← match accepted? recs.1 with
    | .ok E => pure E
    | .error ns => IO.println s!"FAIL: not accepted: {ns}"; return 1
  IO.println s!"FILE {(path.splitOn "/").getLast!}: {recs.1.length} records, all accepted"
  let mut bad := 0
  let check := report
  let look := lookOf E
  let asked (w : LeansVersion) : List (String × Bool) := [("Div", (divOk? look w).isSome), ("Mod", (modOk? look w).isSome),
    ("Gcd", (gcdOk? look w).isSome), ("ShiftRight", (shiftRightOk? look w).isSome), ("Bitwise", (bitwiseOk? look w).isSome),
    ("Land", (landOk? look w).isSome), ("Lor", (lorOk? look w).isSome), ("Xor", (xorOk? look w).isSome)]
  for (n, ok) in asked w do bad := bad + (← check s!"asked: {v}'s library stores what {n}Statement asks" ok)
  bad := bad + (← check s!"asked: {v}'s library stores what ShiftLeftStatement asks" (shiftLeftOk? look).isSome)
  for (n, ok) in asked w' do bad := bad + (← check s!"asked: and not what {n}Statement asks of the other version" (!ok))
  let ops : List (Name × (Nat → Nat → Nat) × List (Nat × Nat)) := [
    ("Nat.div", Nat.div, (7, 2) :: grid 10 6), ("Nat.mod", Nat.mod, (7, 2) :: grid 10 6), ("Nat.gcd", Nat.gcd, (12, 18) :: grid 10 10),
    ("Nat.shiftLeft", Nat.shiftLeft, (5, 3) :: grid 5 4), ("Nat.shiftRight", Nat.shiftRight, (45, 3) :: grid 10 4),
    ("Nat.land", Nat.land, (13, 11) :: grid 9 9), ("Nat.lor", Nat.lor, (13, 11) :: grid 9 9), ("Nat.xor", Nat.xor, (13, 11) :: grid 9 9)]
  for (c, f, ps) in ops do
    let mut wrong := []
    for (m, n) in ps do
      match computed (plain E) c m n with
      | .inr k => if k != f m n then wrong := s!"{m} {n}: {k}, not {f m n}" :: wrong
      | .inl e => wrong := s!"{m} {n}: {e}" :: wrong
    for x in wrong.reverse.take 5 do IO.println s!"  {c} {x}"
    let (m, n) := ps.head!
    bad := bad + (← check s!"computed: {c} at {ps.length} pairs, by con-leche's rules, with the proof (first {m} and {n}: {f m n})" wrong.isEmpty)
  bad := bad + (← check "control: Nat.mod at 7 and 2 is not found to be what Nat.div is"
    (match computed (plain E) "Nat.mod" 7 2 with | .inr k => k != Nat.div 7 2 | .inl _ => false))
  -- larger ones, with the core's arithmetic (the printed text below is older than its table of all fourteen)
  for (c, f, m, n) in [("Nat.div", Nat.div, 100, 7), ("Nat.mod", Nat.mod, 100, 7), ("Nat.gcd", Nat.gcd, 36, 48), ("Nat.land", Nat.land, 100, 77)] do
    let r := computed E c m n
    let ok := match r with | .inr k => k == f m n | .inl _ => false
    match r with | .inl e => IO.println s!"  {c} {m} {n}: {e}" | _ => pure ()
    bad := bad + (← check s!"computed: {c} {m} {n} = {f m n}, the core using the six lemmas it has" ok)
  -- (0.19.0) the eight operations in the core's own table: known in this library, right at small and large numbers in both kinds of rules, and a wrong answer refused
  bad := bad + (← check s!"core: the eight operations are in the core's table" (ops.all fun (c, _, _) => E.num.more.any (·.name = c)))
  let large : List (Nat × Nat) := [(55296, 4096), (65535, 256), (2 ^ 64 - 1, 2 ^ 32), (10 ^ 40, 12345678901), (12345678901, 10 ^ 40), (2 ^ 100, 0), (0, 2 ^ 100)]
  for (c, f, ps) in ops do
    let shift := c = "Nat.shiftLeft" || c = "Nat.shiftRight"
    let ps := ps ++ if shift then [(2 ^ 64 - 1, 32), (1, 512), (10 ^ 40, 64)] else large
    let t := fun (e : Expr) => (toTm E.pool e).1
    let eq := fun (sw : Switch) (a b : Expr) => match runCMLeft 100000 (@defEq sw E fuel .nil (t a) (t b) .all) with
      | (.ok (.yes _), _) => some true
      | (.ok .no, _) => some false
      | _ => none
    let ok := [(⟨false⟩ : Switch), ⟨true⟩].all fun sw => ps.all fun (m, n) =>
      eq sw (op2 c (numLit m) (numLit n)) (numLit (f m n)) == some true && eq sw (op2 c (numLit m) (numLit n)) (numLit (f m n + 1)) == some false
    bad := bad + (← check s!"core: {c} at {ps.length} pairs, by the core's defEq with 100,000 ticks, with structure eta and without: the right answer equal, one more not" ok)
    let behind := fun (n : Nat) => Expr.app (.lam cNat (.bvar 0)) (numLit n)
    let (m, n) := ps.getLast!
    bad := bad + (← check s!"core: {c}, both sides numbers only after head reduction, on both sides of the comparison"
      (eq ⟨false⟩ (op2 c (behind m) (behind n)) (op2 "Nat.add" (behind (f m n)) (behind 0)) == some true && eq ⟨false⟩ (op2 c (behind m) (behind n)) (op2 "Nat.add" (behind (f m n)) (behind 1)) == some false))
  -- other declarations that the same records say: of what the fourteen operations are made of, proofs included
  let part := madeOf recs.1 (NumberOp.all.map NumberOp.name ++ TruthOp.all.map TruthOp.name)
  let names := part.flatMap Rec.declares
  let other := part.map withOtherMotive
  bad := bad + (← report s!"motive: the {part.length} records that the fourteen operations are made of: accepted, and operations? says yes"
    (match accepted? part with | .ok E => (operations? E.env names).isSome | .error _ => false))
  match accepted? other with
  | .error why => bad := bad + (← report s!"motive: with another motive in Nat.brecOn, all accepted (not {why})" false)
  | .ok E' =>
    bad := bad + (← report "motive: with another motive in Nat.brecOn, all accepted, and it is another list of declarations" (decide (other ≠ part)))
    bad := bad + (← report "motive: of these operations? says no" (operations? E'.env names).isNone)
    bad := bad + (← report "motive: and Nat.div 7 2 is still 3 there, by the core" (match computed (plain E') "Nat.div" 7 2 with | .inr k => k == 3 | .inl _ => false))
  match accepted? (recs.1.map withOtherMotive) with
  | .error why => IO.println s!"  of the whole library with that motive: {why.take 300}"
  | .ok _ => IO.println "  the whole library with that motive: all accepted"
  finish bad
