#!/usr/bin/env python3
# SPDX-License-Identifier: MIT OR Apache-2.0
"""make_basis.py 0.2.0 (2026-12-24): write proved-core/ProvedCore/LeansLibrary_4_34_1.lean and LeansLibrary_4_36_0.lean, the parts of Lean's own library that hold the constants Lean's kernel knows by name, as export files.

    python3 -I make_basis.py proved-core/ProvedCore             write both files
    python3 -I make_basis.py --check proved-core/ProvedCore     exit 1 if one is not what would be written

From library-4.34.1.ndjson.xz and library-4.36.0.ndjson.xz beside this program, which lean4export (cd26dd8), built with that version of Lean, wrote:

    lake env lean4export Init -- Nat Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.mod Nat.div Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List Char

Kept are the declarations of these roots and every declaration that these use, in the export's order; a theorem is written as an axiom record, its statement without its proof (so its proof's own needs are not kept).
Names, levels and terms that nothing kept uses are left out, and the rest numbered anew (as_exporter.py).
"""
import json
import lzma
import sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from as_exporter import dump, rewrite  # noqa: E402  # reason: the path is set the line above

ROOTS = ["Nat", *(f"Nat.{x}" for x in "add sub mul pow gcd mod div beq ble land lor xor shiftLeft shiftRight".split()), "String.ofList", "Char.ofNat", "List", "Char"]
VERSIONS = ["4.34.1", "4.36.0"]
# the modules of Lean's library that the declarations are from, with the copyright and author lines of their sources (the same in both versions)
SOURCES = """Init/Prelude.lean: Copyright (c) 2020 Microsoft Corporation. All rights reserved. Authors: Leonardo de Moura, Mario Carneiro
Init/Core.lean: Copyright (c) 2014 Microsoft Corporation. All rights reserved. Authors: Leonardo de Moura
Init/WF.lean: Copyright (c) 2014 Microsoft Corporation. All rights reserved. Author: Leonardo de Moura
Init/Data/Nat/Gcd.lean: Copyright (c) 2021 Microsoft Corporation. All rights reserved. Authors: Jeremy Avigad, Leonardo de Moura, Mario Carneiro, Markus Himmel
Init/Data/Nat/Bitwise/Basic.lean: Copyright (c) 2019 Microsoft Corporation. All rights reserved. Authors: Leonardo de Moura"""


def basis(text: str, roots: list[str]) -> str:
    lines = [json.loads(x) for x in text.splitlines()]
    names, defs = {0: ""}, {}
    at: dict[tuple[str, int], int] = {}
    for i, x in enumerate(lines):
        for k in ("in", "il", "ie"):
            if k in x:
                at[(k, x[k])] = i
        if "in" in x:
            kind = "str" if "str" in x else "num"
            v = x[kind]
            names[x["in"]] = (names[v["pre"]] + "." if v["pre"] else "") + str(v.get("str", v.get("i")))
        if "thm" in x:
            t = x["thm"]
            lines[i] = x = {"axiom": {"isUnsafe": False, "levelParams": t["levelParams"], "name": t["name"], "type": t["type"]}}
        for kind in ("axiom", "def", "opaque", "quot"):
            if kind in x:
                defs[x[kind]["name"]] = i
        if "inductive" in x:
            for g in ("types", "ctors", "recs"):
                for c in x["inductive"][g]:
                    defs[c["name"]] = i
    keep, todo = {0}, []

    def need(kind: str, n: int) -> None:
        if (kind, n) in at and at[(kind, n)] not in keep:
            keep.add(at[(kind, n)])
            todo.append(at[(kind, n)])

    def constant(n: int) -> None:
        if n not in defs:
            raise SystemExit(f"make_basis: {names[n]} is not in the export")
        if defs[n] not in keep:
            keep.add(defs[n])
            todo.append(defs[n])

    back = {v: k for k, v in names.items()}
    for r in roots:
        constant(back[r])
    while todo:
        x = lines[todo.pop()]
        kind = next(k for k in x if k not in ("in", "il", "ie"))
        v = x[kind]
        if kind in ("str", "num"):
            need("in", v["pre"])
        elif kind in ("succ", "sort"):
            need("il", v)
        elif kind in ("max", "imax"):
            for a in v:
                need("il", a)
        elif kind == "param":
            need("in", v)
        elif kind == "const":
            need("in", v["name"])
            constant(v["name"])
            for a in v["us"]:
                need("il", a)
        elif kind == "proj":
            need("in", v["typeName"])
            constant(v["typeName"])
            need("ie", v["struct"])
        elif kind in ("app", "lam", "forallE", "letE"):
            for k in ("fn", "arg", "type", "value", "body"):
                if k in v:
                    need("ie", v[k])
            if "name" in v:
                need("in", v["name"])
        elif kind not in ("bvar", "natVal", "strVal"):
            for c in [c for g in ("types", "ctors", "recs") for c in v[g]] if kind == "inductive" else [v]:
                need("in", c["name"])
                for k in ("type", "value"):
                    if k in c:
                        need("ie", c[k])
                for k in ("all", "ctors", "levelParams"):
                    for n in c.get(k, []):
                        need("in", n)
                for r in c.get("rules", []):
                    need("ie", r["rhs"])
    return rewrite("".join(dump(x) + "\n" for i, x in enumerate(lines) if i in keep))


def lean(version: str, text: str) -> str:
    if '"#' in text:
        raise SystemExit("make_basis: the text does not fit a raw string")
    n = sum(1 for x in text.splitlines() if x.startswith(('{"axiom"', '{"def"', '{"inductive"')))
    return f'''/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: the text below is a part of the library of Lean {version}, https://github.com/leanprover/lean4, released under the Apache License, Version 2.0.) Its declarations are from these files of that library:
{SOURCES}
Changed: written out by lean4export as records, cut to the constants that Lean's kernel knows by name and what these are made of, theorems without their proofs, and numbered anew.
GENERATED by tools/verify-bytes/make_basis.py from tools/verify-bytes/library-{version}.ndjson.xz; do not edit by hand. Part of proved-core 0.14.0. An export file of {n} records of declarations.
-/

namespace ProvedCore

def leansLibrary_{version.replace(".", "_")} : String := r#"{text}"#

end ProvedCore
'''


def main() -> int:
    check = sys.argv[1] == "--check"
    out, bad = Path(sys.argv[1 + check]), 0
    for v in VERSIONS:
        with lzma.open(Path(__file__).resolve().parent / f"library-{v}.ndjson.xz", "rt", encoding="utf-8") as f:
            s = lean(v, basis(f.read(), ROOTS))
        p = out / f"LeansLibrary_{v.replace('.', '_')}.lean"
        if check:
            same = p.read_text(encoding="utf-8") == s
            print(f"{p.name}: {'as it would be written' if same else 'DIFFERENT'}")
            bad += not same
        else:
            p.write_text(s, encoding="utf-8")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
