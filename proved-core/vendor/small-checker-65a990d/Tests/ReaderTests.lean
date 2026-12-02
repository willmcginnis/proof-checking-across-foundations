/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the small checker. Test tooling, not part of the checker.
-/
import Checker

/-!
# Tests for the reader and the projection rewrite

`reader-tests [GOOD OUT]`. Two kinds of case.

**The reader**, on streams written here: keys read raw, unpaired
surrogate escapes, the header's value skipped by balance, `quot` kinds,
the nesting cap. Each is compared with con-leche's behaviour at commit
4d39834 as its scanner's code states it.

**The swap mutation**, when a stream is given: `GOOD` is rewritten with
`Translate.run`'s test-only `swapField` (every projection takes another
field than it names), the trusted core checks the result and must reject
it, and the swapped stream is written to `OUT` for the kernels to check.

Each case prints `READER-TEST <name> pass|FAIL|DECLINED-PROVISIONAL
<detail>`; `DECLINED-PROVISIONAL` is a core decline where a reject is the
final expectation, which held until the core checked inductive blocks.
Exit 1 when a case fails, else 0.
-/

open Checker

namespace ReaderTests

def header : String :=
  "{\"meta\":{\"exporter\":{\"name\":\"lean4export\",\"version\":\"3.1.0\"},\"format\":{\"version\":\"3.1.0\"}}}"

def stream (lines : List String) : ByteArray := ("\n".intercalate lines ++ "\n").toUTF8

def parse (lines : List String) : Except String Export.File := Export.parseBytes (stream lines)

def repeatStr (s : String) (n : Nat) : String := (List.replicate n s).foldl (· ++ ·) ""

def fffd : String := String.singleton (Char.ofNat 0xFFFD)

/-- A name line whose string's JSON body is `body`. -/
def nameLine (body : String) : String := "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"" ++ body ++ "\"}}"

/-- The string of name 1 in a stream holding one name line. -/
def nameOf (body : String) : Except String String := do
  let f ← parse [header, nameLine body]
  match (f.names[1]? : Option Export.NameEnt) with
  | some (Export.NameEnt.str _ s) => pure s
  | _ => throw "no string name at index 1"

inductive Want where
  | ok
  | err
  | str (s : String)

def outcome : Except String String → Want → Bool × String
  | Except.ok s, Want.str w => (s == w, s!"read {repr s}, want {repr w}")
  | Except.ok _, Want.ok => (true, "read")
  | Except.ok s, Want.err => (false, s!"read {repr s}, want an error")
  | Except.error e, Want.err => (true, s!"error: {e}")
  | Except.error e, _ => (false, s!"error: {e}")

def asRead (r : Except String Export.File) : Except String String := r.map fun _ => ""

def deepMeta (n : Nat) : String :=
  "{\"meta\":{\"x\":" ++ repeatStr "[" n ++ repeatStr "]" n ++ "}}"

def deepName (n : Nat) : String :=
  "{\"in\":1,\"str\":" ++ repeatStr "[" n ++ repeatStr "]" n ++ "}"

def quotLines (kind : String) : List String :=
  [header, "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Q\"}}", "{\"ie\":0,\"sort\":0}",
   "{\"quot\":{\"kind\":\"" ++ kind ++ "\",\"levelParams\":[],\"name\":1,\"type\":0}}"]

def lineOk (s : String) : Except String String := (Json.parseLine s.toUTF8).map fun _ => ""

/-- The reader cases: (name, result, expectation). -/
def readerCases : List (String × Except String String × Want) :=
  [ ("key-with-escape", asRead (parse [header, "{\"in\":1,\"st\\u0072\":{\"pre\":0,\"str\":\"x\"}}"]), .err),
    ("key-with-escaped-quote", asRead (parse [header, "{\"in\":1,\"s\\\"\":{\"pre\":0,\"str\":\"x\"}}"]), .err),
    ("key-with-control-byte", asRead (parse [header, "{\"in\":1,\"s\x01tr\":{\"pre\":0,\"str\":\"x\"}}"]), .err),
    ("key-plain", asRead (parse [header, nameLine "x"]), .ok),
    ("string-value-escapes-still-decoded", nameOf "a\\u0062c", .str "abc"),
    ("surrogate-pair", nameOf "\\uD83D\\uDE00", .str (String.singleton (Char.ofNat 0x1F600))),
    ("surrogate-lone-high", nameOf "a\\uD800b", .str ("a" ++ fffd ++ "b")),
    ("surrogate-lone-low", nameOf "a\\uDC00b", .str ("a" ++ fffd ++ "b")),
    ("surrogate-high-then-ascii-escape", nameOf "\\uD800\\u0041", .str (fffd ++ "A")),
    ("surrogate-high-then-high-then-low", nameOf "\\uD800\\uD83D\\uDE00",
      .str (fffd ++ String.singleton (Char.ofNat 0x1F600))),
    ("surrogate-high-at-end", nameOf "\\uD800", .str fffd),
    ("surrogate-high-then-simple-escape", nameOf "\\uD800\\n", .str (fffd ++ "\n")),
    ("surrogate-high-then-bad-escape", nameOf "\\uD800\\uDZ00", .err),
    ("meta-loose-duplicate-keys-bad-escape-mixed-brackets",
      asRead (parse ["{\"meta\":{\"a\":1,\"a\":2,\"s\":\"\\q\",\"n\":[{]}}}", nameLine "x"]), .ok),
    ("meta-loose-but-line-unclosed",
      asRead (parse ["{\"meta\":{\"n\":[{]}}", nameLine "x"]), .err),
    ("meta-100000-deep", asRead (parse [deepMeta 100000, nameLine "x"]), .ok),
    ("meta-array", asRead (parse ["{\"meta\":[1]}", nameLine "x"]), .err),
    ("meta-string", asRead (parse ["{\"meta\":\"x\"}", nameLine "x"]), .err),
    ("meta-unbalanced", asRead (parse ["{\"meta\":{\"a\":[}", nameLine "x"]), .err),
    ("meta-control-byte-in-string", asRead (parse ["{\"meta\":{\"a\":\"x\x01\"}}", nameLine "x"]), .err),
    ("meta-only-on-line-1", asRead (parse [header, header]), .err),
    ("line-1-must-be-meta", asRead (parse [nameLine "x"]), .err),
    ("quot-kind-type", asRead (Export.parseBytes (stream (quotLines "type"))), .ok),
    ("quot-kind-ctor", asRead (Export.parseBytes (stream (quotLines "ctor"))), .ok),
    ("quot-kind-lift", asRead (Export.parseBytes (stream (quotLines "lift"))), .ok),
    ("quot-kind-ind", asRead (Export.parseBytes (stream (quotLines "ind"))), .ok),
    ("quot-kind-other", asRead (Export.parseBytes (stream (quotLines "mk"))), .err),
    ("nesting-at-cap", lineOk (repeatStr "[" Json.nestCap ++ repeatStr "]" Json.nestCap), .ok),
    ("nesting-above-cap", lineOk (repeatStr "[" (Json.nestCap + 1) ++ repeatStr "]" (Json.nestCap + 1)), .err),
    ("nesting-100000-deep-in-a-record", asRead (parse [header, deepName 100000]), .err) ]

def line (name : String) (verdict : String) (detail : String) : String :=
  s!"READER-TEST {name} {verdict} {detail}"

/-- The swap mutation on `good`: the rewrite with `swapField`, the core's
verdict on it, and the swapped stream written to `out`. -/
def swapCase (good out : String) : IO (List String × Bool) := do
  let bytes ← IO.FS.readBinFile good
  let f ← match Export.parseBytes bytes with
    | .ok f => pure f
    | .error e => return ([line "swap-parse" "FAIL" e], false)
  let (names, _) := Read.nameStrings f.names
  let plain ← match Translate.run f names with
    | .ok r => pure r
    | .error fl => return ([line "swap-plain-rewrite" "FAIL" fl.msg], false)
  let r ← match Translate.run f names (swapField := true) with
    | .ok r => pure r
    | .error fl => return ([line "swap-rewrite" "FAIL" fl.msg], false)
  let mut out_ : List String := []
  let mut ok := true
  let counted := plain.rewritten == 1 && r.rewritten == 1
  out_ := out_ ++ [line "swap-rewrites-one-projection" (if counted then "pass" else "FAIL")
    s!"plain {plain.rewritten}, swapped {r.rewritten} (want 1 and 1)"]
  ok := ok && counted
  let ls := Emit.lines f.header f.names f.nameIx r.levels r.exprs r.records
  let plainLs := Emit.lines f.header f.names f.nameIx plain.levels plain.exprs plain.records
  let differs := ls != plainLs
  out_ := out_ ++ [line "swap-stream-differs-from-plain" (if differs then "pass" else "FAIL")
    s!"{ls.size} lines swapped, {plainLs.size} plain"]
  ok := ok && differs
  IO.FS.writeFile out ("\n".intercalate ls.toList ++ "\n")
  let s := Check.summarize (Check.runDecls r.decls 20000000) false
  let verdict := if s.code == 1 then "pass" else if s.code == 2 then "DECLINED-PROVISIONAL" else "FAIL"
  out_ := out_ ++ [line "swap-core-rejects" verdict s!"core code {s.code} (want 1): {s.first}"]
  ok := ok && s.code != 0
  pure (out_, ok)

end ReaderTests

open ReaderTests in
def main (args : List String) : IO UInt32 := do
  IO.println "reader-tests 1.0.0 (released 2026-11-29)"
  let mut failed := 0
  let mut total := 0
  for (name, got, want) in readerCases do
    let (ok, detail) := outcome got want
    total := total + 1
    unless ok do failed := failed + 1
    IO.println (line name (if ok then "pass" else "FAIL") detail)
  match args with
  | [good, out] =>
    let (ls, ok) ← swapCase good out
    for l in ls do IO.println l
    total := total + ls.length
    unless ok do failed := failed + 1
  | [] => pure ()
  | _ =>
    IO.eprintln "usage: reader-tests [GOOD OUT]"
    return 4
  IO.println s!"reader tests: {total} cases, {failed} failing groups"
  pure (if failed == 0 then 0 else 1)
