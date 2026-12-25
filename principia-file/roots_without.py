#!/usr/bin/env python3
# SPDX-License-Identifier: MIT OR Apache-2.0
"""roots_without.py 1.2.0 (2026-12-24): EXPORT ROOTS NAME...: the roots (one name a line) whose closure in the export holds none of the names given,
to standard output; how many were left out, and why, to standard error. lean_export_slice.py then cuts the slice of those that are left.
(1.1.0) An inductive type among the names is found too: a constructor's type names it before its record is read, and an export stores such a term once for all who use it, so 1.0.0 missed those who
use no other part of the block. (A theorem or a definition is not named before its record: for these 1.0.0 was right.) And a projection uses its structure.
(1.2.0) A string rests on String.ofList and what else the slicer adds for it, a number on Nat: with those declared later than the string, the reading is repeated as for a block."""
import json
import sys


STRING = ("String", "String.ofList", "List", "Char", "Char.ofNat", "Nat")


def kids(n):
    for k in ("app", "lam", "forallE", "letE", "proj"):
        if k in n:
            return [n[k][x] for x in ("fn", "arg", "type", "value", "body", "struct") if x in n[k]]
    return []


def read(path, out, known, known_literal):
    """The names below each declaration that are in `out`, for the declarations that have one; `known`: the answer of the reading before."""
    names, uses, tainted, literal = {0: ""}, [], {}, {}
    for line in open(path):
        o = json.loads(line)
        if "in" in o:
            p = o.get("str") or o["num"]
            s = str(p.get("str", p.get("i")))
            names[o["in"]] = names[p["pre"]] + "." + s if p["pre"] else s
        elif "ie" in o:
            u = set()
            for k in kids(o):
                u |= uses[k]
            if "const" in o:
                c = o["const"]["name"]
                u |= tainted.get(c, set()) | known.get(c, set())
            elif "proj" in o:
                c = o["proj"]["typeName"]
                u |= tainted.get(c, set()) | known.get(c, set())
            elif "strVal" in o or "natVal" in o:
                for c in STRING if "strVal" in o else ("Nat",):
                    u |= literal.get(c, set()) | known_literal.get(c, set())
            uses.append(frozenset(u))
        elif "il" not in o and "meta" not in o:
            k = next(iter(o))
            d = o[k]
            rs = [d] if k != "inductive" else d["types"] + d["ctors"] + d["recs"]
            u = set()
            for r in rs:
                u |= uses[r["type"]] | (uses[r["value"]] if "value" in r else set())
                for x in r.get("rules", []):
                    u |= uses[x["rhs"]]
                if names[r["name"]] in out:
                    u.add(names[r["name"]])
            if u:
                for r in rs:
                    tainted[r["name"]] = u
                    if names[r["name"]] in STRING:
                        literal[names[r["name"]]] = u
    return names, tainted, literal


def main():
    path, roots, out = sys.argv[1], open(sys.argv[2]).read().split("\n"), set(sys.argv[3:])
    known, known_literal = {}, {}
    while True:  # until a reading finds nothing that the one before did not
        names, tainted, literal = read(path, out, known, known_literal)
        if (tainted, literal) == (known, known_literal):
            break
        known, known_literal = tainted, literal
    bad = {names[n]: u for n, u in tainted.items()}
    roots = [r for r in roots if r]
    print("\n".join(r for r in roots if r not in bad))
    gone = [r for r in roots if r in bad]
    print(f"{len(roots)} roots, {len(gone)} left out", file=sys.stderr)
    for r in gone:
        print(f"  {r}: {', '.join(sorted(bad[r]))}", file=sys.stderr)


if __name__ == "__main__":
    main()
