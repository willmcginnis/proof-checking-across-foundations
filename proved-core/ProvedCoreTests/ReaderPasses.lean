/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.9.1 (2026-12-23); 0.14.3 (2026-12-24): `--budget N`. Measurement, not part of the program: what each pass of the reader costs on a file.
-/
import ProvedCore
import ProvedCore.CheckFile

/-!
`proved-core-reader-passes [--core] [--budget N] FILE...` (N as for `proved-core`): for each file, the time of each pass from bytes to declarations and the most memory the
process held during it (Linux: `VmHWM`, set back before each pass), on one line. The passes are those of `Reader.readBytes`, in its order; a pass
that stops the file ends the line with what it said. With `--core` first also the core's run and the report. A table of the reader's cost, not
published, is made from this, by a script that is not published either.
-/

open ProvedCore Checker

/-- The process's highest memory since it was last reset, in MB. -/
def peakMB : IO Nat := do
  let s ← IO.FS.readFile "/proc/self/status"
  let some l := (s.splitOn "\n").find? (·.startsWith "VmHWM:") | return 0
  return (String.ofList (l.toList.filter Char.isDigit)).toNat! / 1024

def resetPeak : IO Unit := do
  try IO.FS.writeFile "/proc/self/clear_refs" "5" catch _ => pure ()

/-- Run a pass, print its time and highest memory, and give its value. -/
def pass {α : Type} (name : String) (f : Unit → α) : IO α := do
  resetPeak
  let t0 ← IO.monoMsNow
  let r ← IO.lazyPure f
  let t1 ← IO.monoMsNow
  IO.print s!" {name}={t1 - t0}ms/{← peakMB}MB"
  return r

def passes (path : String) (core : Bool) (budget : Nat) : IO Unit := do
  let b ← IO.FS.readBinFile path
  IO.print s!"{(System.FilePath.mk path).fileStem.getD path} bytes={b.size}"
  match ← pass "scan" fun _ => Reader.scan b with
  | .error (l, .malformed m) => IO.println s!" | malformed, line {l}: {m}"
  | .error (l, .declined m) => IO.println s!" | declined, line {l}: {m}"
  | .ok () =>
  match ← pass "parse" fun _ => Export.parseBytes b with
  | .error m => IO.println s!" | malformed: {m.take 100}"
  | .ok f =>
  match ← pass "door" fun _ => Reader.frontDoorReasons f with
  | r :: _ => IO.println s!" | front door: {r}"
  | [] =>
  match ← pass "names" fun _ => Reader.nameTable f.names b.size with
  | .error m => IO.println s!" | {m.take 100}"
  | .ok names =>
  match ← pass "guards" fun _ => Reader.longNameGuard f names <|> Reader.largeLiteralGuard f names <|> Reader.strLiteralGuard f names with
  | some m => IO.println s!" | {m.take 100}"
  | none =>
  let (lv, proj) ← pass "levels" fun _ => (Read.levelTerms names f.levels, Read.hasProj f.exprs)
  let ex ← pass "terms" fun _ => Reader.exprTermsLit names lv f.exprs proj
  match ← pass "rewrite" fun _ => Reader.Rewrite.go ⟨names, f.exprs, proj, ex, Reader.Rewrite.depthBound⟩ f.decls.toList {}
      (.new (Reader.Rewrite.rewriteBudgetFor budget) f.exprs.size) #[] with
  | .error e => IO.println s!" | rewrite: {e.msg.take 100}"
  | .ok r =>
  match ← pass "pins" fun _ => Reader.pinDecline? f (.ok r) with
  | some m => IO.println s!" | {m.take 140}"
  | none =>
  if core then
    let st ← pass "core" fun _ => run r.decls.toList budget
    let s ← pass "report" fun _ => "\n".intercalate ((let s := summarize st true; s.first :: s.detail).map escapeText)
    IO.println s!" | read; report of {s.utf8ByteSize} bytes"
  else IO.println " | read"

def main (args : List String) : IO UInt32 := do
  let (core, files) := match args with
    | "--core" :: fs => (true, fs)
    | fs => (false, fs)
  let (budget, files) := match files with
    | "--budget" :: n :: fs => (n.toNat!, fs)
    | fs => (20000000, fs)
  for f in files do
    passes f core budget
    (← IO.getStdout).flush
  return 0
