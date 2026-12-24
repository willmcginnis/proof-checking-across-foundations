#!/usr/bin/env python3
# SPDX-License-Identifier: MIT OR Apache-2.0
"""gen_stored.py 0.1.1 (2026-12-22): write ProvedCore/Numbers/Stored.lean from the canonical texts in ProvedCore/NatPin.lean.

  python3 -I gen_stored.py NATPIN-LEAN EXTRA-TEXT-FILE... > Stored.lean

Every definition's level parameters and value, and every family's sort, constructor types, recursor type and rules, that
the number lemmas read. The output is data only; what it is compared with is the environment the core built.
EXTRA-TEXT-FILE: lines of further declarations in the same format, one per line, a literal written `(natlit N)`
(chars.stored.txt: the six definitions behind `Char.ofNat`, from the Principia release 3.0.0 export, Lean 4.34.1).
"""
import json
import re
import sys

DEFS = {
    "OfNat.ofNat": "ofNat", "instOfNatNat": "instOfNatNat", "Nat.casesOn": "casesOn",
    "Nat.pow.match_1": "powMatch", "Nat.pred": "pred", "Nat.below": "below", "Nat.brecOn.go": "brecOnGo",
    "Nat.brecOn": "brecOn", "Nat.add.match_1": "addMatch", "Nat.add._f": "addF", "Nat.add": "add",
    "Nat.mul.match_1": "mulMatch", "Nat.sub._f": "subF", "Nat.sub": "sub", "Nat.mul._f": "mulF", "Nat.mul": "mul",
    "Nat.beq.match_1": "beqMatch", "Nat.beq._f": "beqF", "Nat.beq": "beq",
    "Nat.ble.match_1": "bleMatch", "Nat.ble._f": "bleF", "Nat.ble": "ble",
    "Nat.pow._f": "powF", "Nat.pow": "pow",
    "LT.lt": "ltLt", "instLTNat": "instLTNat", "Nat.lt": "natLt", "LE.le": "leLe", "instLENat": "instLENat",
    "Decidable.casesOn": "decCases", "dite": "dite", "Bool.casesOn": "boolCases", "Bool.decEq.match_1": "boolDecEqMatch",
    "Bool.decEq": "boolDecEq", "instDecidableEqBool": "instDecEqBool", "Nat.decLe": "decLe", "Nat.decLt": "decLt",
    "instDecidableAnd.match_1": "decAndMatch", "instDecidableAnd": "decAnd", "instDecidableOr": "decOr",
    "Nat.isValidChar": "isValidChar", "Char.ofNatAux": "charOfNatAux", "Char.ofNat": "charOfNat",
}
INDS = {"Nat": "nat", "PProd": "pprod", "OfNat": "ofNatC", "LT": "lt", "LE": "le", "Bool": "bool", "Decidable": "dec"}


def parse(s):
    toks = re.findall(r'"(?:[^"\\]|\\.)*"|[()]|[^\s()]+', s)
    pos = 0

    def p():
        nonlocal pos
        k = toks[pos]
        pos += 1
        if k == "(":
            r = []
            while toks[pos] != ")":
                r.append(p())
            pos += 1
            return r
        return k
    return p()


def lv(l):
    if isinstance(l, str):
        return ".zero"
    if l[0] == "s":
        return f"(.succ {lv(l[1])})"
    if l[0] == "p":
        return f"(.param {l[1]})"
    return f"(.{l[0]} {lv(l[1])} {lv(l[2])})"


def ex(e):
    k = e[0]
    if k == "bvar":
        return f"(.bvar {e[1]})"
    if k == "sort":
        return f"(.sort {lv(e[1])})"
    if k == "const":
        return f"(.const {e[1]} [{', '.join(map(lv, e[2][1:]))}])"
    if k in ("app", "lam", "pi"):
        return f"(.{k} {ex(e[1])} {ex(e[2])})"
    if k == "natlit":
        return f"(numLit {e[1]})"
    if k == "let":
        return f"(.letE {ex(e[1])} {ex(e[2])} {ex(e[3])})"
    raise SystemExit(f"unknown term {k}")


def names(ns):
    return "[" + ", ".join(ns[1:]) + "]"


def main():
    text = open(sys.argv[1], encoding="utf-8").read()
    lines = []
    for m in re.findall(r'^\s+("(?:[^"\\]|\\.)*")', text, re.M):
        lines += json.loads(m).split("\n")
    for f in sys.argv[2:]:
        lines += open(f, encoding="utf-8").read().split("\n")
    seen = {}
    for l in lines:
        if not l.startswith("(defn") and not l.startswith("(induct"):
            continue
        d = parse(l)
        key = d[1].strip('"') if d[0] == "defn" else d[1][1][1].strip('"')
        if key in seen and seen[key] != d:
            raise SystemExit(f"two texts for {key}")
        seen[key] = d
    out = []
    for k, n in DEFS.items():
        if k not in seen:
            print("missing", k, file=sys.stderr)
            continue
        d = seen[k]
        out.append(f'/-- `{k}`: its level parameters and its value. -/\n'
                   f'def {n}Ps : List Name := {names(d[2])}\ndef {n}V : Expr :=\n  {ex(d[4])}\n')
    for k, n in INDS.items():
        d = seen[k]
        t = d[1][1]
        out.append(f"/-- The family `{k}`. -/\ndef {n}IPs : List Name := {names(t[2])}")
        s = t[3]
        while s[0] == "pi":
            s = s[2]
        out.append(f"def {n}Sort : Level := {lv(s[1])}")
        for i, c in enumerate(d[2][1:]):
            out.append(f"/-- The type of `{c[1].strip(chr(34))}`. -/\ndef {n}C{i}T : Expr := {ex(c[3])}")
        r = d[3][1]
        out.append(f"/-- The recursor of `{k}`: level parameters, type, right-hand sides. -/\n"
                   f"def {n}RPs : List Name := {names(r[2])}\ndef {n}RT : Expr := {ex(r[3])}")
        for i, ru in enumerate(r[9][1:]):
            out.append(f"def {n}R{i} : Expr := {ex(ru[3])}")
        out.append("")
    print("""/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: definitions of Lean 4.34.1's own library, Apache-2.0, as ProvedCore/NatPin.lean pins them.)
GENERATED by ProvedCoreTests/Numbers/gen_stored.py; do not edit by hand.
-/
import Fragment.Rules

/-! # The stored constants the number lemmas read, written out as terms -/

namespace ProvedCore.Numbers

open Fragment

/-- `Nat.succ` applied `n` times to `Nat.zero`. -/
def succChain : Nat \u2192 Expr
  | 0 => .const "Nat.zero" []
  | n + 1 => .app (.const "Nat.succ" []) (succChain n)

/-- The term proved-core's reader writes for the literal `n` (the same function as `ProvedCore.natLitTerm`, repeated
here so that these files do not import the core; NumbersTests compares the two). -/
def numLit (n : Nat) : Expr :=
  if _h : 256 < n then
    .app (.app (.const "Nat.add" []) (.app (.app (.const "Nat.mul" []) (succChain 257)) (numLit (n / 257)))) (succChain (n % 257))
  else succChain n
termination_by n
decreasing_by omega
""")
    print("\n".join(out))
    print("end ProvedCore.Numbers")


main()
