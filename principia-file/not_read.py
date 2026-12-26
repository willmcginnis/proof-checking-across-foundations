#!/usr/bin/env python3
# SPDX-License-Identifier: MIT OR Apache-2.0
"""not_read.py 0.2.0 (2026-12-25; 0.2.0: opaque constants are read by proved-core 0.18.0, and no longer listed): the declarations of an export that proved-core's reader takes in no file, by kind.

    python3 -I not_read.py EXPORT.ndjson          one a line: the declaration's name (a block's first type), a tab, the kind

The kinds: nested inductive type; mutual inductive types; unsafe or partial; another axiom than propext, Quot.sound and Classical.choice. A file with one of them is declined as
a whole, so a theorem that rests on one is in no file with a yes (roots_without.py finds these). It is a reading of the record's own fields, and only a guide: `verify` decides.
"""
import json
import sys

names = {0: ""}
for line in open(sys.argv[1], encoding="utf-8"):
    if line.startswith(('{"ie"', '{"app"', '{"lam"', '{"forallE"', '{"const"', '{"bvar"')):
        continue
    o = json.loads(line)
    if "in" in o:
        p = o.get("str") or o["num"]
        s = str(p.get("str", p.get("i")))
        names[o["in"]] = names[p["pre"]] + "." + s if p["pre"] else s
        continue
    k = next((x for x in ("def", "thm", "opaque", "axiom", "inductive") if x in o), None)
    if k is None:
        continue
    d = o[k]
    if k == "inductive":
        t = d["types"]
        why = "mutual inductive types" if len(t) > 1 else "nested inductive type" if t[0]["numNested"] else "unsafe or partial" if t[0]["isUnsafe"] else None
        n = names[t[0]["name"]]
    else:
        n = names[d["name"]]
        why = ("unsafe or partial" if d.get("isUnsafe") or d.get("safety", "safe") != "safe"
               else "another axiom" if k == "axiom" and n not in ("propext", "Quot.sound", "Classical.choice") else None)
    if why:
        print(f"{n}\t{why}")
