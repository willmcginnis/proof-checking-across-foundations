#!/usr/bin/env python3
# SPDX-License-Identifier: MIT OR Apache-2.0
"""count_kinds.py 0.2.0 (2026-12-23; 0.2.0: by-module, and how many names begin with PM.): of the theorems counted, how many were written down in a source file, how many are lemmas Lean made, and how many
are self-checks of the Principia formalization.

    python3 -I count_kinds.py names EXPORT.ndjson PREFIX...          the export's theorems whose name begins with PREFIX and a dot, one a line
    python3 -I count_kinds.py by-module KINDS.tsv EXPORT.ndjson      the export's theorems that a module of the formalization (PM..., Checks...) defines, one a line
    python3 -I count_kinds.py count KINDS.tsv LABEL=NAMES...

The formalization's theorems are counted by module: a private lemma is called _private.PM.Trap.0.PM.glue_thm, and Lean's lemmas about a type have the type's name, so a choice by
the first part of the name (`names ... PM`, the rule until 0.1.0) misses some.

KINDS.tsv: theorem_kinds.lean's lines. NAMES: a file with one theorem name a line (what follows a tab is not read). A self-check is a written theorem of the package's `Checks`
modules, or with a part of its name that starts with `check_`. For each set: the counts, and for the lemmas Lean made the last parts of their names, numbers as N.
"""
import json
import re
import sys
from collections import Counter


def theorem_names(path, keep):
    names = {0: ""}
    for line in open(path, encoding="utf-8"):
        if '"thm"' not in line[:12] and '"in":' not in line:
            continue
        o = json.loads(line)
        if "in" in o:
            p = o.get("str") or o["num"]
            s = str(p.get("str", p.get("i")))
            names[o["in"]] = names[p["pre"]] + "." + s if p["pre"] else s
        elif "thm" in o and keep(names[o["thm"]["name"]]):
            yield names[o["thm"]["name"]]


def read_kinds(kinds_file):
    kinds = {}
    for line in open(kinds_file, encoding="utf-8"):
        n, mod, k = line.rstrip("\n").split("\t")
        kinds[n] = (mod, k)
    return kinds


def by_module(kinds_file, path):
    own = {n: k for n, (mod, k) in read_kinds(kinds_file).items() if mod.split(".")[0] in ("PM", "Checks")}
    found = list(theorem_names(path, own.__contains__))
    print("\n".join(found))
    rest = sorted(set(own) - set(found))
    pm = [n for n in found if n.startswith("PM.")]
    other = [n for n in found if not n.startswith("PM.")]
    print(f"BY MODULE: {len(own)} theorems in the environment, {len(found)} in the export; {len(pm)} of these have a name that begins with PM., {len(other)} have not: "
          f"{sum(n.startswith('_private.') for n in other)} private, {sum(not n.startswith('_private.') for n in other)} others", file=sys.stderr)
    for n in other:
        print(f"    not PM.: {n} ({own[n]})", file=sys.stderr)
    print(f"    in the environment and not in the export: {len(rest)}, {dict(Counter(own[n] for n in rest))}, such as {rest[:3]}", file=sys.stderr)


def count(kinds_file, sets):
    kinds = read_kinds(kinds_file)
    for arg in sets:
        label, _, path = arg.partition("=")
        names = [x.split("\t")[0] for x in open(path, encoding="utf-8").read().split("\n") if x]
        missing = [n for n in names if n not in kinds]
        if len(set(names)) != len(names) or missing:
            sys.exit(f"{label}: {len(names)} names, {len(set(names))} different, not in KINDS: {len(missing)} {missing[:5]}")
        made = [n for n in names if kinds[n][1] == "made"]
        written = [n for n in names if kinds[n][1] == "written"]
        checks = [n for n in written if kinds[n][0].split(".")[0] == "Checks" or any(p.startswith("check_") for p in n.split("."))]
        print(f"COUNT {label}: {len(names)} theorems; {len(made)} made by Lean, {len(written)} written, of these {len(checks)} self-checks; written and no self-check: {len(written) - len(checks)}")
        print("    made:", ", ".join(f"{k} {c}" for k, c in Counter(re.sub(r"\d+", "N", n.split(".")[-1]) for n in made).most_common(16)))
        odd = [n for n in written if re.search(r"\.(eq_\d+|eq_def|_simp_\d+|_proof_\d+|sizeOf_spec|inj|injEq|match_\d+.*|_unary.*|congr_simp)$", n)]
        print(f"    written, though the name looks made: {len(odd)} {odd[:12]}")
        print("    modules:", ", ".join(f"{k} {c}" for k, c in Counter(kinds[n][0].split(".")[0] for n in names).most_common(6)), "| names that begin with PM.:", sum(n.startswith("PM.") for n in names))


if sys.argv[1] == "names":
    print("\n".join(theorem_names(sys.argv[2], lambda n: n.split(".")[0] in sys.argv[3:])))
elif sys.argv[1] == "by-module":
    by_module(sys.argv[2], sys.argv[3])
else:
    count(sys.argv[2], sys.argv[3:])
