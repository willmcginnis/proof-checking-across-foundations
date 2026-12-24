#!/usr/bin/env python3
# SPDX-License-Identifier: MIT OR Apache-2.0
"""as_exporter.py 0.1.0 (2026-12-23): write a hand-made export file as lean4export writes one (format 3.1.0).

    as_exporter.py IN OUT          rewrite IN
    as_exporter.py --is FILE...    say of each file whether it is written so already; exit 1 if one is not

`proved-core verify` says yes only to a file that is written as the exporter writes (ProvedCore/ExportFile.lean). A file made by hand may differ in white space, in the order of keys, in
escapes, or in the numbers of its names, levels and terms. This rewrites each of these: keys in alphabetical order, no spaces, names and levels numbered from 1 and terms from 0 in the order they stand
in. Records stay in their order. It is written from the format and shares no code with the program; the tests use it as a second opinion too.
"""
import json
import sys

NAME, LEVEL, TERM = "in", "il", "ie"


def dump(x: object) -> str:
    # Lean's Json.compress: characters below U+0020 escaped, \n and \r by name, others \u00xx with small letters; everything else as it is
    if isinstance(x, str):
        out = []
        for c in x:
            if c in '"\\':
                out.append("\\" + c)
            elif c == "\n":
                out.append("\\n")
            elif c == "\r":
                out.append("\\r")
            elif ord(c) < 32:
                out.append(f"\\u{ord(c):04x}")
            else:
                out.append(c)
        return '"' + "".join(out) + '"'
    if isinstance(x, bool):
        return "true" if x else "false"
    if isinstance(x, int):
        return str(x)
    if isinstance(x, list):
        return "[" + ",".join(dump(y) for y in x) + "]"
    if isinstance(x, dict):
        return "{" + ",".join(dump(k) + ":" + dump(x[k]) for k in sorted(x)) + "}"
    raise SystemExit(f"as_exporter: a value no export has: {x!r}")


def once(pairs: list[tuple[str, object]]) -> dict[str, object]:
    d = dict(pairs)
    if len(d) != len(pairs):
        raise ValueError("a key twice")
    return d


def rewrite(text: str) -> str:
    ix = {NAME: {0: 0}, LEVEL: {0: 0}, TERM: {}}
    lines = text.split("\n")
    if lines and lines[-1] == "":
        lines.pop()
    out = []

    def fix(x: dict[str, object]) -> dict[str, object]:
        """The payload of a record with every number of a name, level or term made new."""
        n, lv, t = ix[NAME], ix[LEVEL], ix[TERM]
        kind = next(k for k in x if k not in (NAME, LEVEL, TERM))
        v = x[kind]
        if kind in ("str", "num"):
            return {kind: {**v, "pre": n[v["pre"]]}}
        if kind == "succ":
            return {kind: lv[v]}
        if kind in ("max", "imax"):
            return {kind: [lv[a] for a in v]}
        if kind == "param":
            return {kind: n[v]}
        if kind == "sort":
            return {kind: lv[v]}
        if kind == "const":
            return {kind: {"name": n[v["name"]], "us": [lv[a] for a in v["us"]]}}
        if kind == "app":
            return {kind: {"arg": t[v["arg"]], "fn": t[v["fn"]]}}
        if kind in ("lam", "forallE"):
            return {kind: {**v, "body": t[v["body"]], "type": t[v["type"]], "name": n[v["name"]]}}
        if kind == "letE":
            return {kind: {**v, "body": t[v["body"]], "type": t[v["type"]], "value": t[v["value"]], "name": n[v["name"]]}}
        if kind == "proj":
            return {kind: {**v, "struct": t[v["struct"]], "typeName": n[v["typeName"]]}}
        if kind == "inductive":
            return {kind: {k: [part(y) for y in v[k]] for k in ("ctors", "recs", "types")}}
        if kind in ("axiom", "def", "thm", "opaque", "quot"):
            return {kind: part(v)}
        return x

    def part(v: dict[str, object]) -> dict[str, object]:
        """A constant, a type, a constructor or a recursor."""
        n, t = ix[NAME], ix[TERM]
        w = dict(v)
        for k in ("name", "induct"):
            if k in w:
                w[k] = n[w[k]]
        for k in ("all", "ctors", "levelParams"):
            if k in w:
                w[k] = [n[a] for a in w[k]]
        for k in ("type", "value"):
            if k in w:
                w[k] = t[w[k]]
        if "rules" in w:
            w["rules"] = [{"ctor": n[r["ctor"]], "nfields": r["nfields"], "rhs": t[r["rhs"]]} for r in w["rules"]]
        return w

    for i, line in enumerate(lines):
        x = json.loads(line, object_pairs_hook=once)
        if i == 0:
            out.append(dump(x))
            continue
        new = fix(x)
        for k in (NAME, LEVEL, TERM):
            if k in x:
                ix[k][x[k]] = new[k] = len(ix[k])
        out.append(dump(new))
    return "".join(y + "\n" for y in out)


def main() -> int:
    if len(sys.argv) > 2 and sys.argv[1] == "--is":
        bad = 0
        for p in sys.argv[2:]:
            b = open(p, "rb").read()
            try:
                same = rewrite(b.decode()).encode() == b
            except (ValueError, KeyError, TypeError, StopIteration, RecursionError) as e:
                same, p = False, f"{p} ({type(e).__name__})"
            print(f"{'as the exporter writes' if same else 'NOT as the exporter writes'}\t{p}")
            bad += not same
        return 1 if bad else 0
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    with open(sys.argv[1], encoding="utf-8", newline="") as f:
        text = f.read()
    with open(sys.argv[2], "w", encoding="utf-8", newline="") as f:
        f.write(rewrite(text))
    return 0


if __name__ == "__main__":
    sys.exit(main())
