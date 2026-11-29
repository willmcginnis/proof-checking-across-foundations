/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the small checker. Written for this project; no code copied.
-/

/-!
# A strict reader for one JSON value per line

The export format puts one JSON object on each line. This module reads
one such value from a byte range, keeping an object's members in order
and keeping duplicate keys, so that the record layer (`Export.lean`) can
refuse them. Every loop runs on explicit fuel, so every function here is
total.
-/

namespace Checker.Json

inductive Value where
  | null
  | bool (b : Bool)
  /-- A number, kept as its source text; the record layer decides what
  it may be. -/
  | num (raw : String)
  | str (s : String)
  | arr (xs : List Value)
  | obj (kvs : List (String × Value))
  deriving Inhabited

abbrev Res (α : Type) := Except String (α × Nat)

def isWs (c : UInt8) : Bool := c == 32 || c == 9 || c == 13 || c == 10

def isDigit (c : UInt8) : Bool := 48 ≤ c && c ≤ 57

def skipWsF (b : ByteArray) : Nat → Nat → Nat
  | 0, i => i
  | f + 1, i => if i < b.size && isWs (b.get! i) then skipWsF b f (i + 1) else i

def skipWs (b : ByteArray) (i : Nat) : Nat := skipWsF b (b.size + 1) i

def hexVal (c : UInt8) : Option Nat :=
  if 48 ≤ c && c ≤ 57 then some (c.toNat - 48)
  else if 97 ≤ c && c ≤ 102 then some (c.toNat - 87)
  else if 65 ≤ c && c ≤ 70 then some (c.toNat - 55)
  else none

/-- Four hex digits at `i`. -/
def hex4 (b : ByteArray) (i : Nat) : Option Nat :=
  if i + 4 ≤ b.size then
    match hexVal (b.get! i), hexVal (b.get! (i + 1)), hexVal (b.get! (i + 2)),
        hexVal (b.get! (i + 3)) with
    | some a, some c, some d, some e => some (((a * 16 + c) * 16 + d) * 16 + e)
    | _, _, _, _ => none
  else none

/-- The UTF-8 bytes of a code point (the caller excludes surrogates). -/
def utf8 (cp : Nat) : List UInt8 :=
  if cp < 0x80 then [cp.toUInt8]
  else if cp < 0x800 then [(0xC0 + cp / 64).toUInt8, (0x80 + cp % 64).toUInt8]
  else if cp < 0x10000 then
    [(0xE0 + cp / 4096).toUInt8, (0x80 + (cp / 64) % 64).toUInt8, (0x80 + cp % 64).toUInt8]
  else
    [(0xF0 + cp / 262144).toUInt8, (0x80 + (cp / 4096) % 64).toUInt8,
     (0x80 + (cp / 64) % 64).toUInt8, (0x80 + cp % 64).toUInt8]

def pushAll (out : ByteArray) : List UInt8 → ByteArray
  | [] => out
  | c :: cs => pushAll (out.push c) cs

/-- The simple escapes: the byte after the backslash and what it stands for. -/
def simpleEscape (d : UInt8) : Option UInt8 :=
  if d == 34 then some 34 else if d == 92 then some 92 else if d == 47 then some 47
  else if d == 98 then some 8 else if d == 102 then some 12 else if d == 110 then some 10
  else if d == 114 then some 13 else if d == 116 then some 9 else none

/-- The body of a string whose opening quote is just before `i`. -/
def strLoop (b : ByteArray) : Nat → Nat → ByteArray → Except String (ByteArray × Nat)
  | 0, _, _ => .error "string does not end"
  | f + 1, i, out =>
    if i ≥ b.size then .error "string does not end"
    else
      let c := b.get! i
      if c == 34 then .ok (out, i + 1)
      else if c < 32 then .error "control byte inside a string"
      else if c == 92 then
        if i + 1 ≥ b.size then .error "string does not end"
        else
          let d := b.get! (i + 1)
          match simpleEscape d with
          | some e => strLoop b f (i + 2) (out.push e)
          | none =>
            if d != 117 then .error "unknown string escape"
            else
              match hex4 b (i + 2) with
              | none => .error "bad \\u escape"
              | some cp =>
                if 0xD800 ≤ cp && cp < 0xDC00 then
                  if i + 7 < b.size && b.get! (i + 6) == 92 && b.get! (i + 7) == 117 then
                    match hex4 b (i + 8) with
                    | some lo =>
                      if 0xDC00 ≤ lo && lo < 0xE000 then
                        let full := 0x10000 + (cp - 0xD800) * 1024 + (lo - 0xDC00)
                        strLoop b f (i + 12) (pushAll out (utf8 full))
                      else .error "unpaired surrogate escape"
                    | none => .error "bad \\u escape"
                  else .error "unpaired surrogate escape"
                else if 0xDC00 ≤ cp && cp < 0xE000 then .error "unpaired surrogate escape"
                else strLoop b f (i + 6) (pushAll out (utf8 cp))
      else strLoop b f (i + 1) (out.push c)

/-- A string whose opening quote is at `i - 1`. -/
def parseString (b : ByteArray) (i : Nat) : Except String (String × Nat) := do
  let (bytes, j) ← strLoop b (b.size + 1) i ByteArray.empty
  match String.fromUTF8? bytes with
  | some s => pure (s, j)
  | none => throw "string is not valid UTF-8"

def digitsF (b : ByteArray) : Nat → Nat → Nat
  | 0, i => i
  | f + 1, i => if i < b.size && isDigit (b.get! i) then digitsF b f (i + 1) else i

/-- The end of a run of digits starting at `i`. -/
def digitsEnd (b : ByteArray) (i : Nat) : Nat := digitsF b (b.size + 1) i

def sliceString (b : ByteArray) (i j : Nat) : String :=
  match String.fromUTF8? (b.extract i j) with
  | some s => s
  | none => ""

/-- A JSON number at `i`, kept as text. -/
def parseNumber (b : ByteArray) (i : Nat) : Except String (Value × Nat) := do
  let i1 := if i < b.size && b.get! i == 45 then i + 1 else i
  let i2 := digitsEnd b i1
  if i2 == i1 then throw "expected a number"
  if b.get! i1 == 48 && i2 > i1 + 1 then throw "number with a leading zero"
  let i3 ←
    if i2 < b.size && b.get! i2 == 46 then
      let k := digitsEnd b (i2 + 1)
      if k == i2 + 1 then throw "expected digits after '.'" else pure k
    else pure i2
  let i4 ←
    if i3 < b.size && (b.get! i3 == 101 || b.get! i3 == 69) then
      let s := if i3 + 1 < b.size && (b.get! (i3 + 1) == 43 || b.get! (i3 + 1) == 45)
        then i3 + 2 else i3 + 1
      let k := digitsEnd b s
      if k == s then throw "expected exponent digits" else pure k
    else pure i3
  pure (Value.num (sliceString b i i4), i4)

def matchLit (b : ByteArray) (i : Nat) (lit : List UInt8) : Bool :=
  match lit with
  | [] => true
  | c :: cs => i < b.size && b.get! i == c && matchLit b (i + 1) cs

mutual
def parseValue (b : ByteArray) : Nat → Nat → Res Value
  | 0, _ => .error "nesting too deep"
  | f + 1, i0 =>
    let i := skipWs b i0
    if i ≥ b.size then .error "expected a value"
    else
      let c := b.get! i
      if c == 123 then parseMembers b f (i + 1) [] true
      else if c == 91 then parseElems b f (i + 1) [] true
      else if c == 34 then
        match parseString b (i + 1) with
        | .ok (s, j) => .ok (.str s, j)
        | .error e => .error e
      else if c == 116 then
        if matchLit b i [116, 114, 117, 101] then .ok (.bool true, i + 4)
        else .error "expected a value"
      else if c == 102 then
        if matchLit b i [102, 97, 108, 115, 101] then .ok (.bool false, i + 5)
        else .error "expected a value"
      else if c == 110 then
        if matchLit b i [110, 117, 108, 108] then .ok (.null, i + 4)
        else .error "expected a value"
      else parseNumber b i

def parseElems (b : ByteArray) : Nat → Nat → List Value → Bool → Res Value
  | 0, _, _, _ => .error "nesting too deep"
  | f + 1, i0, acc, first =>
    let i := skipWs b i0
    if first && i < b.size && b.get! i == 93 then .ok (.arr [], i + 1)
    else
      match parseValue b f i with
      | .error e => .error e
      | .ok (v, j) =>
        let k := skipWs b j
        if k < b.size && b.get! k == 44 then parseElems b f (k + 1) (v :: acc) false
        else if k < b.size && b.get! k == 93 then .ok (.arr (v :: acc).reverse, k + 1)
        else .error "expected ',' or ']'"

def parseMembers (b : ByteArray) : Nat → Nat → List (String × Value) → Bool → Res Value
  | 0, _, _, _ => .error "nesting too deep"
  | f + 1, i0, acc, first =>
    let i := skipWs b i0
    if first && i < b.size && b.get! i == 125 then .ok (.obj [], i + 1)
    else if i < b.size && b.get! i == 34 then
      match parseString b (i + 1) with
      | .error e => .error e
      | .ok (key, j) =>
        let k := skipWs b j
        if !(k < b.size && b.get! k == 58) then .error "expected ':' after a key"
        else
          match parseValue b f (k + 1) with
          | .error e => .error e
          | .ok (v, m) =>
            let n := skipWs b m
            if n < b.size && b.get! n == 44 then parseMembers b f (n + 1) ((key, v) :: acc) false
            else if n < b.size && b.get! n == 125 then .ok (.obj ((key, v) :: acc).reverse, n + 1)
            else .error "expected ',' or '}'"
    else .error "expected a key"
end

/-- One whole line: a single JSON value with only whitespace around it. -/
def parseLine (b : ByteArray) : Except String Value := do
  let (v, j) ← parseValue b (b.size + 2) 0
  if skipWs b j < b.size then throw "trailing bytes after the record"
  pure v

end Checker.Json
