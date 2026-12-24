#!/usr/bin/env python3
# SPDX-License-Identifier: MIT OR Apache-2.0
"""roots_without.py 1.0.0 (2026-12-23): EXPORT ROOTS NAME...: the roots (one name a line) whose closure in the export holds none of the names given,
to standard output; how many were left out, and why, to standard error. lean_export_slice.py then cuts the slice of those that are left."""
import json
import sys


def kids(n):
    for k in ("app", "lam", "forallE", "letE", "proj"):
        if k in n:
            return [n[k][x] for x in ("fn", "arg", "type", "value", "body", "struct") if x in n[k]]
    return []


def main():
    path, roots, out = sys.argv[1], open(sys.argv[2]).read().split("\n"), set(sys.argv[3:])
    names, uses, tainted = {0: ""}, [], {}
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
                u |= tainted.get(o["const"]["name"], set())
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
    bad = {names[n]: u for n, u in tainted.items()}
    roots = [r for r in roots if r]
    print("\n".join(r for r in roots if r not in bad))
    gone = [r for r in roots if r in bad]
    print(f"{len(roots)} roots, {len(gone)} left out", file=sys.stderr)
    for r in gone:
        print(f"  {r}: {', '.join(sorted(bad[r]))}", file=sys.stderr)


if __name__ == "__main__":
    main()
