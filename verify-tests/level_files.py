#!/usr/bin/env python3
# SPDX-License-Identifier: MIT OR Apache-2.0
"""level_files.py 0.2.1 (2026-12-22): small lean4export 3.1 files for the command `proved-core verify`.

    python3 -I level_files.py OUTDIR

Writes, with the exit code and the bound `verify` must give each (OUTDIR/expected.tsv: name, code, bound):
  sort-N      def s : Sort (N+1) := Sort N, for N = 0 to 6: the levels reach N+1, so yes at 3 for N <= 1, at 4 for N = 2,
              and no for the rest, though every one is a correct file
  generic-N   def g.{u} : Sort (u+1) := Sort u and def h : Sort (N+1) := g.{N}: the height comes from the level value
              the second declaration uses the first at
  big         def big.{u} : Sort (u+2) := Sort (u+1): yes at 3, where it is covered at u = 0 alone
              (EveryFileControls.lean proves that it has no model in ZFSet.{3} at every level value)
  lie         theorem lie : forall p : Prop, p := Prop (rejected)
Standard library only.
"""
import json
import sys
from pathlib import Path

META = {"meta": {"exporter": {"name": "handcrafted", "version": "0.1.0"}, "format": {"version": "3.1.0"},
                 "lean": {"githash": "0" * 40, "version": "4.34.1"}}}


class File:
    def __init__(self):
        self.lines, self.names, self.levels, self.exprs = [META], {}, {(): 0}, {}

    def name(self, s):
        if s not in self.names:
            self.names[s] = len(self.names) + 1
            self.lines.append({"in": self.names[s], "str": {"pre": 0, "str": s}})
        return self.names[s]

    def node(self, table, key, kind, payload):
        k = json.dumps(payload, sort_keys=True)
        if k not in table:
            table[k] = len(table)
            self.lines.append({key: table[k], **payload})
        return table[k]

    def level(self, n):
        i = 0
        for _ in range(n):
            i = self.node(self.levels, "il", None, {"succ": i})
        return i

    def expr(self, payload):
        return self.node(self.exprs, "ie", None, payload)

    def define(self, name, typ, value, lps=()):
        n = self.name(name)
        self.lines.append({"def": {"all": [n], "hints": "opaque", "levelParams": [self.name(p) for p in lps], "name": n,
                                   "safety": "safe", "type": typ, "value": value}})

    def write(self, path):
        path.write_text("".join(json.dumps(x, sort_keys=True, separators=(",", ":")) + "\n" for x in self.lines))


def main():
    out = Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    rows = []

    def add(name, f, code, bound):
        f.write(out / f"{name}.ndjson")
        rows.append(f"{name}\t{code}\t{bound}\n")

    def verdict(top):
        return (0, 3) if top < 3 else (0, 4) if top < 4 else (2, "none")

    for n in range(7):
        f = File()
        f.define("s", f.expr({"sort": f.level(n + 1)}), f.expr({"sort": f.level(n)}))
        add(f"sort-{n}", f, *verdict(n + 1))
    for n in range(5):
        f = File()
        u = f.node(f.levels, "il", None, {"param": f.name("u")})
        f.define("g", f.expr({"sort": f.node(f.levels, "il", None, {"succ": u})}), f.expr({"sort": u}), ["u"])
        g = f.expr({"const": {"name": f.name("g"), "us": [f.level(n)]}})
        f.define("h", f.expr({"sort": f.level(n + 1)}), g)
        add(f"generic-{n}", f, *verdict(n + 1))
    f = File()
    u1 = f.node(f.levels, "il", None, {"succ": f.node(f.levels, "il", None, {"param": f.name("u")})})
    f.define("big", f.expr({"sort": f.node(f.levels, "il", None, {"succ": u1})}), f.expr({"sort": u1}), ["u"])
    add("big", f, 0, 3)
    f = File()
    prop = f.expr({"sort": 0})
    var = f.expr({"bvar": 0})
    false = f.expr({"forallE": {"binderInfo": "default", "body": var, "name": f.name("p"), "type": prop}})
    n = f.name("lie")
    f.lines.append({"thm": {"all": [n], "levelParams": [], "name": n, "type": false, "value": prop}})
    add("lie", f, 1, "none")
    (out / "expected.tsv").write_text("".join(rows))


main()
