#!/usr/bin/env python3
# SPDX-License-Identifier: MIT OR Apache-2.0
"""lean_export_slice: cut a lean4export 3.x NDJSON export down to the closure of some roots.

Subcommands
  slice    write a self-contained export holding exactly the closure of the roots
           (optionally also the String-for-Nat swapped slice and its manifest)
  swap     swap String for Nat in an existing slice, write the swapped slice and a manifest
           (1.2.0: also String.decEq for Nat.decEq, and every String literal for a distinct Nat
           literal: the distinct values sorted, numbered from 0)
  unswap   the exact inverse of swap: swapped slice + manifest -> the unswapped slice, byte for byte
  verify   check that an export is self-contained (no dangling index, no undeclared constant,
           no two records of a table with the same content)
  closure  report the closure of some roots; compare it with a list; split roots by whether
           their closure reaches a named declaration

Closure rule: a declaration needs every constant its record names (in its type and value
expressions, and in its `all`, `ctors`, `induct` and recursor-rule `ctor` fields), and a
member of an inductive block needs the whole block (one record). A Nat literal needs the
declarations it expands to (Nat, Nat.zero, Nat.succ) and a String literal needs those and the
String support declarations (String, String.ofList, List, List.nil, List.cons, Char,
Char.ofNat), the lists con-leche checks for (`natLitNames`, `strLitNames` in its
ConLeche/Kernel/FEnv.lean). The four `quot` records go together. Names are compared by exact
string equality of their dotted form, never by pattern.

Output numbering: the kept records keep their original order, and each table (names, levels,
expressions) is renumbered densely in that order (names and levels from 1, expressions from 0;
index 0 of names and of levels stays the implicit anonymous name and zero level). The swap
then merges records it made identical (lean4export hash-conses every table) and renumbers
again.

Python 3 standard library only. Exit 0 ok, 1 a check failed, 2 usage or unreadable input.
"""

from __future__ import annotations

import argparse
import array
import datetime
import hashlib
import json
import logging
import os
import sys
from collections import Counter
from collections.abc import Callable, Iterable, Iterator
from dataclasses import dataclass, field
from typing import Any

TOOL = "lean_export_slice"
VERSION = "1.2.0"
RELEASED = "2026-12-03"
DEFAULT_PIN = "6b95af9"
# A swap that 1.1.0 could make (String -> Nat only, no String literal but "") is written exactly as
# 1.1.0 wrote it, manifest format 1.1.0 included, so committed swaps stay reproducible byte for byte.
# A swap that needs 1.2.0's wider map is written in manifest format 1.2.0.
FORMAT_1_1 = ("1.1.0", "2026-11-28")

EXIT_OK = 0
EXIT_CHECK = 1
EXIT_USAGE = 2

RENUMBERING = (
    "kept records in their original order; each table renumbered densely in that order: "
    "names and levels from 1, expressions from 0; name 0 (anonymous) and level 0 (zero) implicit"
)
# The declarations a literal expands to, as con-leche 4d39834 requires them before a literal is
# read (ConLeche/Kernel/FEnv.lean `natLitNames`, `strLitNames`; CoreDefs.lean `natLitStored`,
# `strLitStored`). The official kernel's string-literal expansion uses the same constants.
NAT_LIT_NEEDS: tuple[str, ...] = ("Nat", "Nat.zero", "Nat.succ")
STR_LIT_NEEDS: tuple[str, ...] = NAT_LIT_NEEDS + (
    "String",
    "String.ofList",
    "List",
    "List.nil",
    "List.cons",
    "Char",
    "Char.ofNat",
)
CLOSURE_RULE = (
    "every constant a record names: in its type and value expressions (const names, proj type "
    "names), and in its all/ctors/induct/rule-ctor fields; an inductive block as a whole (one "
    "record); a Nat literal needs " + ", ".join(NAT_LIT_NEEDS) + " and a String literal needs "
    + ", ".join(STR_LIT_NEEDS) + " (what each expands to); the quot records together"
)
HASH_CONSING = (
    "no two records of a table (names, levels, expressions) have the same content: records the "
    "swap makes identical are merged into the first, references rewritten (cascading in one "
    "forward pass, since every reference points back), then renumbered densely in order"
)
# The swap's constant map (1.2.0). A pair applies where the swapped closure names its source; its
# target must then be declared in the slice, with no level parameters, and with the source's type
# (constants substituted) up to binder names and binder information.
SWAP_CONSTANTS: tuple[tuple[str, str], ...] = (("String", "Nat"), ("String.decEq", "Nat.decEq"))
CONSTANT_RULE = (
    "every const record of a source the swapped closure reaches becomes a const of its target (no "
    "universe arguments on either); the target is declared in the slice, neither has level "
    "parameters, and the target's type is the source's type with the sources replaced by their "
    "targets, up to binder names and binder information (checked)"
)
STRING_LITERAL_RULE = (
    "the distinct String literal values the swapped closure reaches, sorted by Unicode code point "
    "(Python's str order), are numbered from 0: the value numbered i becomes natVal \"i\"; so the map "
    "is injective and \"\" (the least string) becomes 0 when it occurs"
)

log = logging.getLogger(TOOL)


class CheckFailed(Exception):
    """A check failed: exit 1."""


class BadInput(Exception):
    """Usage error or unreadable / malformed input: exit 2."""


# --------------------------------------------------------------------------------------------
# Serialisation and the record schema
# --------------------------------------------------------------------------------------------


def dumps(obj: Any) -> str:
    """lean4export's own serialisation: compact, keys sorted, UTF-8 kept as is."""
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


# Reference codes: n = a name (binder name, level parameter, prefix), c = a name used as a
# constant reference, a = a constant named in a thm/def/opaque `all` field (a mutual partner),
# d = the name a record declares, l = a level, e = an expression.
TABLE = {"n": "n", "c": "n", "a": "n", "d": "n", "l": "l", "e": "e"}

# A spec is None (copied as is), a code, ("ids", code) for a list of ids, ("objs", spec) for
# a list of objects, or a dict of field specs (the object's keys must be exactly these).
NAME_SPEC: dict[str, Any] = {"str": {"pre": "n", "str": None}, "num": {"i": None, "pre": "n"}}
LEVEL_SPEC: dict[str, Any] = {"succ": "l", "max": ("ids", "l"), "imax": ("ids", "l"), "param": "n"}
_BINDER = {"binderInfo": None, "body": "e", "name": "n", "type": "e"}
EXPR_SPEC: dict[str, Any] = {
    "bvar": None,
    "sort": "l",
    "const": {"name": "c", "us": ("ids", "l")},
    "app": {"arg": "e", "fn": "e"},
    "lam": _BINDER,
    "forallE": _BINDER,
    "letE": {"body": "e", "name": "n", "nondep": None, "type": "e", "value": "e"},
    "natVal": None,
    "strVal": None,
    "proj": {"idx": None, "struct": "e", "typeName": "c"},
}
_LPS = ("ids", "n")
_RULE = {"ctor": "c", "nfields": None, "rhs": "e"}
_IND_TYPE = {
    "all": ("ids", "c"),
    "ctors": ("ids", "c"),
    "isRec": None,
    "isReflexive": None,
    "isUnsafe": None,
    "levelParams": _LPS,
    "name": "d",
    "numIndices": None,
    "numNested": None,
    "numParams": None,
    "type": "e",
}
_IND_CTOR = {
    "cidx": None,
    "induct": "c",
    "isUnsafe": None,
    "levelParams": _LPS,
    "name": "d",
    "numFields": None,
    "numParams": None,
    "type": "e",
}
_IND_REC = {
    "all": ("ids", "c"),
    "isUnsafe": None,
    "k": None,
    "levelParams": _LPS,
    "name": "d",
    "numIndices": None,
    "numMinors": None,
    "numMotives": None,
    "numParams": None,
    "rules": ("objs", _RULE),
    "type": "e",
}
DECL_SPEC: dict[str, Any] = {
    "thm": {"all": ("ids", "a"), "levelParams": _LPS, "name": "d", "type": "e", "value": "e"},
    "def": {
        "all": ("ids", "a"),
        "hints": None,
        "levelParams": _LPS,
        "name": "d",
        "safety": None,
        "type": "e",
        "value": "e",
    },
    "opaque": {
        "all": ("ids", "a"),
        "isUnsafe": None,
        "levelParams": _LPS,
        "name": "d",
        "type": "e",
        "value": "e",
    },
    "axiom": {"isUnsafe": None, "levelParams": _LPS, "name": "d", "type": "e"},
    "quot": {"kind": None, "levelParams": _LPS, "name": "d", "type": "e"},
    "inductive": {
        "ctors": ("objs", _IND_CTOR),
        "recs": ("objs", _IND_REC),
        "types": ("objs", _IND_TYPE),
    },
}
TABLE_RECORDS = {"name": ("in", NAME_SPEC, "n"), "level": ("il", LEVEL_SPEC, "l"), "expr": ("ie", EXPR_SPEC, "e")}
TABLE_KEY = {"n": "in", "l": "il", "e": "ie"}

Ref = Callable[[str, int], int]
Define = Callable[[str, int], int]


def _idx(v: Any, where: str) -> int:
    if type(v) is not int or v < 0:
        raise BadInput(f"{where}: expected a non-negative integer index, got {v!r}")
    return v


def _map(val: Any, spec: Any, ref: Ref, where: str) -> Any:
    if spec is None:
        return val
    if isinstance(spec, str):
        return ref(spec, _idx(val, where))
    if isinstance(spec, tuple):
        if not isinstance(val, list):
            raise BadInput(f"{where}: expected a list, got {val!r}")
        tag, sub = spec
        if tag == "ids":
            return [ref(sub, _idx(v, where)) for v in val]
        return [_map(v, sub, ref, where) for v in val]
    if not isinstance(val, dict):
        raise BadInput(f"{where}: expected an object, got {val!r}")
    if val.keys() != spec.keys():
        raise BadInput(f"{where}: fields {sorted(val)} are not the known {sorted(spec)}")
    return {k: _map(v, spec[k], ref, f"{where}.{k}") for k, v in val.items()}


def classify(obj: Any) -> str:
    """Record kind: meta, name, level, expr, or a declaration kind (thm, def, ...)."""
    if not isinstance(obj, dict):
        raise BadInput(f"a record must be a JSON object, got {obj!r:.80}")
    if "in" in obj:
        return "name"
    if "il" in obj:
        return "level"
    if "ie" in obj:
        return "expr"
    if len(obj) == 1:
        (k,) = obj.keys()
        if k == "meta" or k in DECL_SPEC:
            return k
    raise BadInput(f"unknown record shape with keys {sorted(obj)}")


def transform(obj: dict[str, Any], ref: Ref, define: Define, where: str = "record") -> dict[str, Any]:
    """Rebuild a record with every reference passed through ref(code, id), and the table id it
    defines (if any) through define(table, id). References are mapped before the definition."""
    kind = classify(obj)
    if kind == "meta":
        return obj
    if kind in TABLE_RECORDS:
        key, spec, tab = TABLE_RECORDS[kind]
        rest = [k for k in obj if k != key]
        if len(rest) != 1 or rest[0] not in spec:
            raise BadInput(f"{where}: unknown {kind} record with keys {sorted(obj)}")
        tag = rest[0]
        body = _map(obj[tag], spec[tag], ref, f"{where}.{tag}")
        return {key: define(tab, _idx(obj[key], where)), tag: body}
    return {kind: _map(obj[kind], DECL_SPEC[kind], ref, f"{where}.{kind}")}


# --------------------------------------------------------------------------------------------
# The declaration graph (one streaming pass; memory-lean expression store)
# --------------------------------------------------------------------------------------------


@dataclass
class DeclRec:
    lineno: int
    kind: str
    members: list[tuple[int, list[int]]]  # (declared name id, its expression ids)
    consts: list[int] = field(default_factory=list)  # constants named outside expressions
    alls: list[int] = field(default_factory=list)  # thm/def/opaque `all` partners

    @property
    def exprs(self) -> list[int]:
        return [e for _, es in self.members for e in es]


class Graph:
    """Everything needed to compute closures, from one pass over the records."""

    def __init__(self) -> None:
        self.npre = array.array("q", [-1])  # -2 = undefined; name 0 is the anonymous name
        self.ncomp: list[Any] = [None]
        self.nline = array.array("q", [-1])
        self.levels: dict[int, tuple[int, dict[str, Any]]] = {}
        self.estart = array.array("q")  # -1 = undefined
        self.ecnt = bytearray()
        self.eline = array.array("q")
        self.echild = array.array("q")
        self.econst: dict[int, int] = {}
        self.eproj: dict[int, int] = {}
        self.elit: dict[int, str] = {}
        self.recs: list[DeclRec] = []
        self.decl_of: dict[str, int] = {}
        self.quot_recs: list[int] = []
        self.meta_line: int | None = None
        self.nlines = 0
        self.violations: list[str] = []
        self._disp: dict[int, str] = {0: ""}

    # -- building ---------------------------------------------------------------------------

    @classmethod
    def build(cls, lines: Iterable[tuple[int, bytes]], progress: int = 0) -> Graph:
        g = cls()
        for i, raw in lines:
            g.add(i, raw)
            if progress and i and i % progress == 0:
                log.info("pass 1: %d lines", i)
        g.finish()
        return g

    def _violation(self, msg: str) -> None:
        if len(self.violations) < 1000:
            self.violations.append(msg)

    def _name_defined(self, i: int) -> bool:
        return i == 0 or (i < len(self.npre) and self.npre[i] != -2)

    def _expr_defined(self, i: int) -> bool:
        return i < len(self.estart) and self.estart[i] != -1

    def add(self, lineno: int, raw: bytes) -> None:
        self.nlines = max(self.nlines, lineno + 1)
        try:
            o = json.loads(raw)
        except ValueError as exc:
            raise BadInput(f"line {lineno + 1}: not JSON ({exc})") from exc
        if type(o) is dict and "ie" in o:
            self._expr(lineno, o)
            return
        kind = classify(o)
        if kind == "name":
            self._name(lineno, o)
        elif kind == "level":
            self._level(lineno, o)
        elif kind == "meta":
            if self.meta_line is not None:
                raise BadInput(f"line {lineno + 1}: a second meta record")
            self.meta_line = lineno
        else:
            self._decl(lineno, kind, o[kind])

    def _expr(self, lineno: int, o: dict[str, Any]) -> None:
        ie = o["ie"]
        if type(ie) is not int or ie < 0 or len(o) != 2:
            raise BadInput(f"line {lineno + 1}: malformed expression record")
        tag = next(k for k in o if k != "ie")
        v = o[tag]
        kids: tuple[int, ...]
        try:
            if tag == "app":
                kids = (v["fn"], v["arg"])
            elif tag == "lam" or tag == "forallE":
                kids = (v["type"], v["body"])
            elif tag == "const":
                kids = ()
                self.econst[ie] = v["name"]
            elif tag == "letE":
                kids = (v["type"], v["value"], v["body"])
            elif tag == "proj":
                kids = (v["struct"],)
                self.eproj[ie] = v["typeName"]
            elif tag == "bvar" or tag == "sort":
                kids = ()
            elif tag == "natVal":
                kids = ()
                self.elit[ie] = "nat"
            elif tag == "strVal":
                kids = ()
                self.elit[ie] = "str"
            else:
                raise BadInput(f"line {lineno + 1}: expression kind {tag!r} is not supported")
        except (KeyError, TypeError) as exc:
            raise BadInput(f"line {lineno + 1}: malformed {tag} expression") from exc
        for c in kids:
            if type(c) is not int or not self._expr_defined(c):
                self._violation(f"line {lineno + 1}: expression {ie} uses expression {c} before it is defined")
        n = len(self.estart)
        if ie >= n:
            gap = ie - n
            if gap:
                self.estart.extend([-1] * gap)
                self.ecnt.extend(bytes(gap))
                self.eline.extend([-1] * gap)
            self.estart.append(len(self.echild))
            self.ecnt.append(len(kids))
            self.eline.append(lineno)
        else:
            if self.estart[ie] != -1:
                raise BadInput(f"line {lineno + 1}: expression {ie} is defined twice")
            self.estart[ie] = len(self.echild)
            self.ecnt[ie] = len(kids)
            self.eline[ie] = lineno
        self.echild.extend(kids)

    def _name(self, lineno: int, o: dict[str, Any]) -> None:
        transform(o, lambda c, i: i, lambda t, i: i, f"line {lineno + 1}")  # validate the shape
        k = o["in"]
        if k == 0:
            raise BadInput(f"line {lineno + 1}: name 0 is implicit and may not be defined")
        if "str" in o:
            pre, comp = o["str"]["pre"], o["str"]["str"]
            if not isinstance(comp, str):
                raise BadInput(f"line {lineno + 1}: a str name component must be a string")
        else:
            pre, comp = o["num"]["pre"], o["num"]["i"]
            if type(comp) is not int:
                raise BadInput(f"line {lineno + 1}: a num name component must be an integer")
        if not self._name_defined(pre):
            self._violation(f"line {lineno + 1}: name {k} uses name {pre} before it is defined")
        n = len(self.npre)
        if k >= n:
            gap = k + 1 - n
            self.npre.extend([-2] * gap)
            self.ncomp.extend([None] * gap)
            self.nline.extend([-1] * gap)
        elif self.npre[k] != -2:
            raise BadInput(f"line {lineno + 1}: name {k} is defined twice")
        self.npre[k] = pre
        self.ncomp[k] = comp
        self.nline[k] = lineno

    def _level(self, lineno: int, o: dict[str, Any]) -> None:
        def ref(code: str, i: int) -> int:
            ok = (i == 0 or i in self.levels) if TABLE[code] == "l" else self._name_defined(i)
            if not ok:
                self._violation(f"line {lineno + 1}: level {o['il']} uses {TABLE[code]}{i} before it is defined")
            return i

        transform(o, ref, lambda t, i: i, f"line {lineno + 1}")
        k = o["il"]
        if k == 0:
            raise BadInput(f"line {lineno + 1}: level 0 is implicit and may not be defined")
        if k in self.levels:
            raise BadInput(f"line {lineno + 1}: level {k} is defined twice")
        self.levels[k] = (lineno, o)

    def _decl(self, lineno: int, kind: str, body: dict[str, Any]) -> None:
        consts: list[int] = []
        alls: list[int] = []

        def ref(code: str, i: int) -> int:
            t = TABLE[code]
            if t == "e":
                ok = self._expr_defined(i)
            elif t == "l":
                ok = i == 0 or i in self.levels
            else:
                ok = self._name_defined(i)
            if not ok:
                self._violation(f"line {lineno + 1}: {kind} uses {t}{i} before it is defined")
            if code == "c":
                consts.append(i)
            elif code == "a":
                alls.append(i)
            return i

        _map(body, DECL_SPEC[kind], ref, f"line {lineno + 1}.{kind}")
        if kind == "inductive":
            members = (
                [(t["name"], [t["type"]]) for t in body["types"]]
                + [(c["name"], [c["type"]]) for c in body["ctors"]]
                + [(r["name"], [r["type"]] + [ru["rhs"] for ru in r["rules"]]) for r in body["recs"]]
            )
        else:
            members = [(body["name"], [body["type"]] + ([body["value"]] if "value" in body else []))]
        if kind == "quot":
            self.quot_recs.append(len(self.recs))
        self.recs.append(DeclRec(lineno, kind, members, consts, alls))

    def finish(self) -> None:
        for ri, rec in enumerate(self.recs):
            for nid, _ in rec.members:
                d = self.display(nid)
                if d in self.decl_of:
                    other = self.recs[self.decl_of[d]].lineno + 1
                    raise BadInput(f"line {rec.lineno + 1}: {d} is declared twice (also line {other})")
                self.decl_of[d] = ri

    # -- reading ----------------------------------------------------------------------------

    def display(self, nid: int) -> str:
        """The dotted form of a name (numeric components in decimal), as the first version built it."""
        d = self._disp.get(nid)
        if d is not None:
            return d
        chain: list[int] = []
        cur = nid
        while cur not in self._disp:
            if cur >= len(self.npre) or self.npre[cur] == -2:
                raise BadInput(f"name {cur} is used but never defined")
            chain.append(cur)
            cur = self.npre[cur]
        base = self._disp[cur]
        for c in reversed(chain):
            s = str(self.ncomp[c])
            base = f"{base}.{s}" if base else s
            self._disp[c] = base
        return base

    def kids(self, e: int) -> array.array:
        s = self.estart[e]
        return self.echild[s : s + self.ecnt[e]]

    def members_of(self, ri: int) -> list[str]:
        return [self.display(nid) for nid, _ in self.recs[ri].members]

    def declaration_count(self, recs: Iterable[int]) -> int:
        return sum(len(self.recs[ri].members) for ri in recs)


def closure(
    g: Graph,
    roots: list[str],
    subst: dict[str, str] | None = None,
    str_lit_needs: tuple[str, ...] = STR_LIT_NEEDS,
    design_rule: bool = False,
) -> tuple[set[int], bytearray]:
    """The records in the closure of the roots, and a bitmap of the expressions they reach.
    subst maps a constant name to the one it stands for (the swap treats String as Nat).
    str_lit_needs: what a string literal needs (the swap, where "" becomes 0, passes the Nat ones).
    design_rule: the rule of the first version exactly: the constants in the type and value
    expressions and the inductive block, but not `all` partners, literal needs or the quot group."""
    subst = subst or {}
    seen = bytearray(len(g.estart))
    kept: set[int] = set()
    work: list[int] = []
    missing: set[str] = set()
    disp = g.display

    def want(name: str) -> None:
        name = subst.get(name, name)
        ri = g.decl_of.get(name)
        if ri is None:
            missing.add(name)
            return
        if ri not in kept:
            kept.add(ri)
            work.append(ri)
            if g.recs[ri].kind == "quot" and not design_rule:
                for q in g.quot_recs:
                    if q not in kept:
                        kept.add(q)
                        work.append(q)

    for r in roots:
        if r not in g.decl_of:
            raise BadInput(f"root {r!r} is not declared in the export")
        want(r)
    econst, eproj, elit, estart, ecnt, echild = g.econst, g.eproj, g.elit, g.estart, g.ecnt, g.echild
    while work:
        rec = g.recs[work.pop()]
        for nid in rec.consts:
            want(disp(nid))
        if not design_rule:
            for nid in rec.alls:
                want(disp(nid))
        stack = rec.exprs
        while stack:
            e = stack.pop()
            if seen[e]:
                continue
            if estart[e] == -1:
                raise CheckFailed(f"expression {e} is referenced but never defined")
            seen[e] = 1
            n = ecnt[e]
            if n:
                s = estart[e]
                stack.extend(echild[s : s + n])
            c = econst.get(e)
            if c is not None:
                want(disp(c))
            else:
                c = eproj.get(e)
                if c is not None:
                    want(disp(c))
                else:
                    lt = elit.get(e)
                    if lt is not None and not design_rule:
                        for n in NAT_LIT_NEEDS if lt == "nat" else str_lit_needs:
                            want(n)
    if missing:
        sample = ", ".join(sorted(missing)[:20])
        raise CheckFailed(f"{len(missing)} constants are named but not declared: {sample}")
    return kept, seen


def expr_refs(g: Graph, exprs: Iterable[int], str_lit_needs: tuple[str, ...] = STR_LIT_NEEDS) -> set[str]:
    """The constants an expression set names (per declaration, with its own visited set)."""
    out: set[str] = set()
    seen: set[int] = set()
    stack = list(exprs)
    while stack:
        e = stack.pop()
        if e in seen:
            continue
        seen.add(e)
        if not g._expr_defined(e):
            raise CheckFailed(f"expression {e} is referenced but never defined")
        stack.extend(g.kids(e))
        c = g.econst.get(e, g.eproj.get(e))
        if c is not None:
            out.add(g.display(c))
        lt = g.elit.get(e)
        if lt is not None:
            out.update(NAT_LIT_NEEDS if lt == "nat" else str_lit_needs)
    return out


def decl_graph(g: Graph, recs: Iterable[int]) -> dict[int, set[int]]:
    """Record -> the records it needs, for the given records."""
    out: dict[int, set[int]] = {}
    for ri in recs:
        rec = g.recs[ri]
        names = expr_refs(g, rec.exprs) | {g.display(n) for n in rec.consts + rec.alls}
        need = {g.decl_of[n] for n in names if n in g.decl_of}
        if rec.kind == "quot":
            need |= set(g.quot_recs)
        need.discard(ri)
        out[ri] = need
    return out


def reach(dg: dict[int, set[int]], start: int) -> set[int]:
    seen = {start}
    stack = [start]
    while stack:
        for m in dg[stack.pop()]:
            if m not in seen:
                seen.add(m)
                stack.append(m)
    return seen


# --------------------------------------------------------------------------------------------
# Line sources
# --------------------------------------------------------------------------------------------


def iter_file(path: str, hasher: Any = None) -> Iterator[tuple[int, bytes]]:
    try:
        fh = open(path, "rb", buffering=16 * 1024 * 1024)
    except OSError as exc:
        raise BadInput(f"cannot read {path}: {exc}") from exc
    with fh:
        for i, raw in enumerate(fh):
            if hasher is not None:
                hasher.update(raw)
            line = raw[:-1] if raw.endswith(b"\n") else raw
            if not line:
                raise BadInput(f"{path}: line {i + 1} is empty")
            yield i, line


def read_lines(path: str) -> list[bytes]:
    return [line for _, line in iter_file(path)]


def write_lines(path: str, lines: Iterable[bytes | str]) -> tuple[str, int]:
    """Write records, one per line; return (sha256, bytes)."""
    h = hashlib.sha256()
    size = 0
    os.makedirs(os.path.dirname(os.path.abspath(path)), exist_ok=True)
    tmp = f"{path}.part"
    with open(tmp, "wb") as fh:
        for line in lines:
            b = (line.encode("utf-8") if isinstance(line, str) else line) + b"\n"
            h.update(b)
            size += len(b)
            fh.write(b)
    os.replace(tmp, path)
    return h.hexdigest(), size


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    try:
        with open(path, "rb") as fh:
            for chunk in iter(lambda: fh.read(1 << 22), b""):
                h.update(chunk)
    except OSError as exc:
        raise BadInput(f"cannot read {path}: {exc}") from exc
    return h.hexdigest()


def read_roots(path: str) -> tuple[list[str], str]:
    try:
        with open(path, "rb") as fh:
            data = fh.read()
    except OSError as exc:
        raise BadInput(f"cannot read roots file {path}: {exc}") from exc
    roots: list[str] = []
    seen: set[str] = set()
    for i, raw in enumerate(data.decode("utf-8").splitlines()):
        s = raw.strip()
        if not s or s.startswith("#"):
            continue
        if s in seen:
            raise BadInput(f"{path}: line {i + 1}: root {s!r} is listed twice")
        seen.add(s)
        roots.append(s)
    if not roots:
        raise BadInput(f"{path}: no roots")
    return roots, hashlib.sha256(data).hexdigest()


# --------------------------------------------------------------------------------------------
# Building an output export from a graph and a closure
# --------------------------------------------------------------------------------------------


def build_output(
    g: Graph,
    get_lines: Callable[[set[int]], dict[int, bytes]],
    kept: set[int],
    seen: bytearray,
    overrides: dict[int, dict[str, Any]] | None = None,
) -> tuple[list[tuple[int, str]], dict[str, int]]:
    """The kept records (and the names and levels they need), renumbered densely in original
    order. Returns [(source line, output text)] and serialiser-fidelity counts."""
    overrides = overrides or {}
    want = {g.recs[ri].lineno for ri in kept}
    e = seen.find(1)
    while e != -1:
        want.add(g.eline[e])
        e = seen.find(1, e + 1)
    fetch = set(want)
    if g.meta_line is not None:
        fetch.add(g.meta_line)
    raw = get_lines(fetch)
    name_need: set[int] = set()
    level_need: set[int] = set()

    def collect(code: str, i: int) -> int:
        t = TABLE[code]
        if t == "n":
            name_need.add(i)
        elif t == "l":
            level_need.add(i)
        return i

    def same(t: str, i: int) -> int:
        return i

    fidelity = Counter()
    objs: dict[int, dict[str, Any]] = {}
    for line in want:
        obj = json.loads(raw[line])
        if line not in overrides:
            fidelity["same" if dumps(obj).encode("utf-8") == raw[line] else "differs"] += 1
        obj = overrides.get(line, obj)
        transform(obj, collect, same, f"line {line + 1}")
        objs[line] = obj
    work = [lv for lv in level_need if lv]
    done: set[int] = set()
    while work:
        lv = work.pop()
        if lv in done:
            continue
        done.add(lv)
        if lv not in g.levels:
            raise CheckFailed(f"level {lv} is used but never defined")
        before = set(level_need)
        transform(g.levels[lv][1], collect, same)
        work.extend(x for x in level_need - before if x)
    closed: set[int] = set()
    for nid in name_need:
        cur = nid
        while cur != 0 and cur not in closed:
            if cur >= len(g.npre) or g.npre[cur] == -2:
                raise CheckFailed(f"name {cur} is used but never defined")
            closed.add(cur)
            cur = g.npre[cur]
    entries: list[tuple[int, dict[str, Any] | None]] = list(objs.items())
    for nid in closed:
        comp = g.ncomp[nid]
        rec = {"in": nid, "num": {"i": comp, "pre": g.npre[nid]}} if type(comp) is int else {"in": nid, "str": {"pre": g.npre[nid], "str": comp}}
        entries.append((g.nline[nid], rec))
    for lv in done:
        entries.append(g.levels[lv])
    if g.meta_line is not None:
        entries.append((g.meta_line, None))
    entries.sort(key=lambda x: x[0])
    maps: dict[str, dict[int, int]] = {"n": {0: 0}, "l": {0: 0}, "e": {}}
    nxt = {"n": 1, "l": 1, "e": 0}

    def define(t: str, i: int) -> int:
        if i in maps[t]:
            raise CheckFailed(f"{t}{i} is defined twice")
        maps[t][i] = nxt[t]
        nxt[t] += 1
        return maps[t][i]

    def ref(code: str, i: int) -> int:
        t = TABLE[code]
        try:
            return maps[t][i]
        except KeyError:
            raise CheckFailed(f"{t}{i} is used before it is defined") from None

    out: list[tuple[int, str]] = []
    for line, obj in entries:
        if obj is None:
            out.append((line, raw[line].decode("utf-8")))
        else:
            out.append((line, dumps(transform(obj, ref, define, f"line {line + 1}"))))
    return out, dict(fidelity)


def source_from_file(path: str, expect_sha: str | None) -> Callable[[set[int]], dict[int, bytes]]:
    def get(want: set[int]) -> dict[int, bytes]:
        h = hashlib.sha256()
        got = {i: line for i, line in iter_file(path, h) if i in want}
        if expect_sha is not None and h.hexdigest() != expect_sha:
            raise BadInput(f"{path} changed between the two passes")
        return got

    return get


def source_from_lines(lines: list[bytes]) -> Callable[[set[int]], dict[int, bytes]]:
    return lambda want: {i: lines[i] for i in want}


# --------------------------------------------------------------------------------------------
# verify
# --------------------------------------------------------------------------------------------


def verify_lines(lines: list[bytes], roots: list[str] | None = None) -> dict[str, Any]:
    """Check an export is self-contained; return statistics or raise CheckFailed."""
    problems: list[str] = []
    defined: dict[str, set[int]] = {"n": {0}, "l": {0}, "e": set()}
    nxt = {"n": 1, "l": 1, "e": 0}
    dense = {"n": True, "l": True, "e": True}
    contents: dict[str, dict[str, tuple[int, int]]] = {"n": {}, "l": {}, "e": {}}  # content -> (id, line)
    duplicates = 0
    counts: Counter[str] = Counter()
    for i, raw in enumerate(lines):
        where = f"line {i + 1}"
        try:
            obj = json.loads(raw)
            kind = classify(obj)
        except (ValueError, BadInput) as exc:
            problems.append(f"{where}: {exc}")
            continue
        if i == 0 and kind != "meta":
            problems.append("line 1 is not the meta record")
        if kind == "meta":
            if i != 0:
                problems.append(f"{where}: a meta record after line 1")
            continue
        counts[kind] += 1

        def ref(code: str, x: int, where: str = where) -> int:
            t = TABLE[code]
            if x not in defined[t]:
                problems.append(f"{where}: {t}{x} is used before it is defined (dangling)")
            return x

        def define(t: str, x: int, where: str = where) -> int:
            if x in defined[t]:
                problems.append(f"{where}: {t}{x} is defined twice")
            if x != nxt[t]:
                dense[t] = False
            nxt[t] = max(nxt[t], x + 1)
            defined[t].add(x)
            return x

        try:
            transform(obj, ref, define, where)
        except BadInput as exc:
            problems.append(str(exc))
            continue
        if kind in TABLE_RECORDS:
            # lean4export hash-conses every table, and a checker may refuse a repeat (nanoda
            # 0da9f98 src/parser.rs assert_in/assert_il/assert_ie: "Attempted to insert duplicate")
            key, _, t = TABLE_RECORDS[kind]
            content = dumps({k: v for k, v in obj.items() if k != key})
            first = contents[t].get(content)
            if first is None:
                contents[t][content] = (obj[key], i)
            else:
                duplicates += 1
                problems.append(
                    f"{where}: {t}{obj[key]} has the same content as {t}{first[0]} on line {first[1] + 1} (a duplicate record)"
                )
    if problems:
        raise CheckFailed(_problem_text(problems))
    try:
        g = Graph.build(enumerate(lines))
    except BadInput as exc:
        raise CheckFailed(str(exc)) from exc
    for ri, rec in enumerate(g.recs):
        where = f"line {rec.lineno + 1} ({g.members_of(ri)[0]})"
        for name in sorted(expr_refs(g, rec.exprs)):
            rj = g.decl_of.get(name)
            if rj is None:
                problems.append(f"{where}: names {name}, which is not declared (dangling)")
            elif rj > ri:
                problems.append(f"{where}: names {name} before its declaration on line {g.recs[rj].lineno + 1}")
        for nid in rec.consts + rec.alls:
            name = g.display(nid)
            if name not in g.decl_of:
                problems.append(f"{where}: names {name} (all/ctors/induct/rule), which is not declared")
    stats: dict[str, Any] = {
        "lines": len(lines),
        "records": dict(sorted(counts.items())),
        "decl_records": len(g.recs),
        "declarations": g.declaration_count(range(len(g.recs))),
        "dense": dense,
        "duplicate_records": duplicates,
    }
    if roots is not None:
        try:
            kept, _ = closure(g, roots)
        except BadInput as exc:
            raise CheckFailed(str(exc)) from exc
        extra = sorted(set(range(len(g.recs))) - kept)
        if extra:
            names = [g.members_of(ri)[0] for ri in extra[:20]]
            problems.append(f"{len(extra)} records are outside the closure of the roots: {names}")
        stats["closure_equals_file"] = not extra
    if problems:
        raise CheckFailed(_problem_text(problems))
    return stats


def _problem_text(problems: list[str]) -> str:
    head = "; ".join(problems[:20])
    more = f" (and {len(problems) - 20} more)" if len(problems) > 20 else ""
    return f"{len(problems)} problems: {head}{more}"


# --------------------------------------------------------------------------------------------
# swap / unswap
# --------------------------------------------------------------------------------------------


def _first_component(name: str) -> str:
    return name.split(".", 1)[0]


def _declared(g: Graph, lines: list[bytes], name: str) -> tuple[int, int, list[int]]:
    """The declared name id, type expression id and level parameters of one declaration."""
    rec = g.recs[g.decl_of[name]]
    obj = json.loads(lines[rec.lineno])
    kind = classify(obj)
    body = obj[kind]
    entries = body["types"] + body["ctors"] + body["recs"] if kind == "inductive" else [body]
    for ent in entries:
        if g.display(ent["name"]) == name:
            return ent["name"], ent["type"], ent["levelParams"]
    raise CheckFailed(f"{name} is not a member of its own record (line {rec.lineno + 1})")


def _canon_expr(g: Graph, lines: list[bytes], e: int, rename: dict[str, str]) -> Any:
    """An expression as a tree, constant names read through rename, binder names and binder
    information left out (the kernel's typing reads neither): equal trees are the same type."""
    memo: dict[int, Any] = {}
    lmemo: dict[int, Any] = {0: ("zero",)}

    def level(lv: int) -> Any:
        got = lmemo.get(lv)
        if got is None:
            if lv not in g.levels:
                raise CheckFailed(f"level {lv} is used but never defined")
            obj = g.levels[lv][1]
            tag = next(k for k in obj if k != "il")
            v = obj[tag]
            if tag == "param":
                got = ("param", g.display(v))
            elif tag == "succ":
                got = ("succ", level(v))
            else:
                got = (tag, *(level(x) for x in v))
            lmemo[lv] = got
        return got

    def go(x: int) -> Any:
        got = memo.get(x)
        if got is not None:
            return got
        obj = json.loads(lines[g.eline[x]])
        tag = next(k for k in obj if k != "ie")
        v = obj[tag]
        if tag == "app":
            got = ("app", go(v["fn"]), go(v["arg"]))
        elif tag in ("lam", "forallE"):
            got = (tag, go(v["type"]), go(v["body"]))
        elif tag == "letE":
            got = ("letE", go(v["type"]), go(v["value"]), go(v["body"]))
        elif tag == "const":
            n = g.display(v["name"])
            got = ("const", rename.get(n, n), tuple(level(u) for u in v["us"]))
        elif tag == "proj":
            n = g.display(v["typeName"])
            got = ("proj", rename.get(n, n), v["idx"], go(v["struct"]))
        elif tag == "sort":
            got = ("sort", level(v))
        else:
            got = (tag, v)
        memo[x] = got
        return got

    try:
        return go(e)
    except RecursionError:
        raise CheckFailed(f"expression {e} is too deep to compare") from None


def swap_lines(
    u_lines: list[bytes], roots: list[str], info: dict[str, Any]
) -> tuple[list[bytes], dict[str, Any]]:
    """Swap String for Nat in a dense slice: returns the swapped lines and the manifest.
    1.2.0: the constant map is SWAP_CONSTANTS (String -> Nat, String.decEq -> Nat.decEq), each pair
    applied where the swapped closure names its source, and every String literal the swapped closure
    reaches becomes a distinct Nat literal (STRING_LITERAL_RULE)."""
    ustats = verify_lines(u_lines, roots)
    if not all(ustats["dense"].values()):
        raise CheckFailed("swap needs a densely numbered slice (the output of slice)")
    g = Graph.build(enumerate(u_lines))
    if "String" not in g.decl_of:
        raise CheckFailed("String is not declared in the slice: nothing to swap")
    if "Nat" not in g.decl_of:
        raise CheckFailed("Nat is not declared in the slice, so String cannot become Nat")
    # pairs whose target is declared are substituted in the closure; a source whose target is not
    # declared stays itself there, and is refused below if the swapped closure reaches it
    subst = {src: tgt for src, tgt in SWAP_CONSTANTS if tgt in g.decl_of}
    target_nid = {src: _declared(g, u_lines, tgt)[0] for src, tgt in subst.items()}
    kept, seen = closure(g, roots, subst=subst, str_lit_needs=NAT_LIT_NEEDS)
    for src, tgt in SWAP_CONSTANTS:
        if src not in subst and g.decl_of.get(src) in kept:
            raise CheckFailed(
                f"the swapped closure needs {src}, which the swap maps to {tgt}, but {tgt} is not declared in "
                f"the slice: slice the roots with {tgt} added as a root, then swap"
            )
    family = sorted(d for ri in kept for d in g.members_of(ri) if _first_component(d) == "String")
    if family:
        raise CheckFailed(f"the swapped slice still needs String-family declarations: {family[:20]}")
    values: set[str] = set()
    e = seen.find(1)
    while e != -1:
        if g.elit.get(e) == "str":
            values.add(json.loads(u_lines[g.eline[e]])["strVal"])
        e = seen.find(1, e + 1)
    lit_map = {s: i for i, s in enumerate(sorted(values))}
    overrides: dict[int, dict[str, Any]] = {}
    changed_exprs: set[int] = set()
    const_records: Counter[str] = Counter()
    lit_records: Counter[str] = Counter()
    e = seen.find(1)
    while e != -1:
        line = g.eline[e]
        c = g.econst.get(e)
        if c is not None and g.display(c) in subst:
            src = g.display(c)
            obj = json.loads(u_lines[line])
            if obj["const"]["us"]:
                raise CheckFailed(f"line {line + 1}: {src} with universe arguments")
            overrides[line] = {"const": {"name": target_nid[src], "us": []}, "ie": e}
            changed_exprs.add(e)
            const_records[src] += 1
        c = g.eproj.get(e)
        if c is not None and g.display(c) in subst:
            raise CheckFailed(f"line {line + 1}: a projection out of {g.display(c)} is kept: cannot swap")
        if g.elit.get(e) == "str":
            val = json.loads(u_lines[line])["strVal"]
            overrides[line] = {"ie": e, "natVal": str(lit_map[val])}
            changed_exprs.add(e)
            lit_records[val] += 1
        e = seen.find(1, e + 1)
    applied = [(src, tgt) for src, tgt in SWAP_CONSTANTS if const_records[src]]
    rename = dict(applied)
    for src, tgt in applied:
        _, s_ty, s_lps = _declared(g, u_lines, src)
        _, t_ty, t_lps = _declared(g, u_lines, tgt)
        if s_lps or t_lps:
            raise CheckFailed(f"{src} or {tgt} has level parameters ({len(s_lps)}, {len(t_lps)}): the swap maps only constants without them")
        if _canon_expr(g, u_lines, s_ty, rename) != _canon_expr(g, u_lines, t_ty, rename):
            raise CheckFailed(
                f"{tgt}'s type is not {src}'s type with {', '.join(f'{a} read as {b}' for a, b in applied)} "
                "(up to binder names and binder information): cannot map one to the other"
            )
    format_1_1 = all(src == "String" for src, _ in applied) and values <= {""}
    out, _ = build_output(g, source_from_lines(u_lines), kept, seen, overrides)
    out, merged = hash_cons(out)
    s_lines = [text.encode("utf-8") for _, text in out]
    kept_lines = {line for line, _ in out}
    # A swapped record is "changed" when the plain inverse renumbering of it is not its unswapped
    # line: the substituted records, and every record whose references the merging rewrote.
    back: dict[str, dict[int, int]] = {"n": {0: 0}, "l": {0: 0}, "e": {}}
    for line, text in out:
        o = json.loads(text)
        k = classify(o)
        if k in TABLE_RECORDS:
            key, _, t = TABLE_RECORDS[k]
            back[t][o[key]] = json.loads(u_lines[line])[key]
    changed: list[dict[str, Any]] = []
    for line, text in out:
        o = json.loads(text)
        if classify(o) == "meta":
            image = text
        else:
            image = dumps(transform(o, lambda c, i: back[TABLE[c]][i], lambda t, i: back[t][i]))
        if image.encode("utf-8") != u_lines[line]:
            changed.append({"line": line, "before": u_lines[line].decode("utf-8"), "after": text})
    merged_list = [
        {"line": line, "record": u_lines[line].decode("utf-8"), "into": {"table": t, "id": sid}}
        for line, (t, sid) in sorted(merged.items())
    ]
    dropped = [
        {"line": i, "record": u_lines[i].decode("utf-8")}
        for i in range(len(u_lines))
        if i not in kept_lines and i not in merged
    ]
    decls_changed: list[str] = []
    for ri in sorted(kept, key=lambda r: g.recs[r].lineno):
        for nid, es in g.recs[ri].members:
            if _reaches(g, es, changed_exprs):
                decls_changed.append(g.display(nid))
    dropped_decls = [d for ri in sorted(set(range(len(g.recs))) - kept) for d in g.members_of(ri)]
    s_sha = hashlib.sha256(b"".join(x + b"\n" for x in s_lines)).hexdigest()
    u_sha = hashlib.sha256(b"".join(x + b"\n" for x in u_lines)).hexdigest()
    left = 0
    for _, text in out:
        if '"strVal"' in text:
            o = json.loads(text)
            left += "ie" in o and "strVal" in o
    if left:
        raise CheckFailed(f"{left} String literal records are left in the swapped slice")
    substitution: dict[str, Any]
    if format_1_1:
        version, released = FORMAT_1_1
        substitution = {
            "constant": {"from": "String", "to": "Nat"},
            "string_literal": {"from": "", "to": "natVal 0"},
        }
    else:
        version, released = VERSION, RELEASED
        substitution = {
            "constants": [{"from": src, "to": tgt, "records": const_records[src]} for src, tgt in applied],
            "constant_rule": CONSTANT_RULE,
            "string_literals": [
                {"from": val, "to": f"natVal {i}", "records": lit_records[val]} for val, i in lit_map.items()
            ],
            "string_literal_rule": STRING_LITERAL_RULE,
        }
    manifest: dict[str, Any] = {
        "tool": TOOL,
        "version": version,
        "released": released,
        "subject_pin": info.get("subject_pin", DEFAULT_PIN),
        "source_export_sha256": info.get("source_export", {}).get("sha256"),
        "roots_sha256": info.get("roots", {}).get("sha256"),
        "roots_count": len(roots),
        "substitution": substitution,
        "renumbering": RENUMBERING,
        "hash_consing": HASH_CONSING,
        "unswapped": {"sha256": u_sha, "lines": len(u_lines), "declarations": ustats["declarations"]},
        "swapped": {"sha256": s_sha, "lines": len(s_lines), "declarations": g.declaration_count(kept)},
        "declarations_changed": decls_changed,
        "declarations_dropped": dropped_decls,
        "changed_count": len(changed),
        "merged_count": len(merged_list),
        "dropped_count": len(dropped),
        "changed": changed,
        "merged": merged_list,
        "dropped": dropped,
    }
    back = unswap_lines(s_lines, manifest)
    if back != u_lines:
        first = next((i for i, (a, b) in enumerate(zip(back, u_lines, strict=False)) if a != b), min(len(back), len(u_lines)))
        raise CheckFailed(f"the inverse map does not restore the slice (first difference at line {first + 1})")
    verify_lines(s_lines, roots)
    return s_lines, manifest


def hash_cons(out: list[tuple[int, str]]) -> tuple[list[tuple[int, str]], dict[int, tuple[str, int]]]:
    """Merge table records with the same content, as lean4export's own hash-consing would have.
    out: [(source line, text)] in a define-before-use order. A record's references are rewritten
    to the first record with the same content before its own content is compared, so one forward
    pass reaches the fixpoint (a merge that makes parents identical merges them as they are read).
    The kept records are then renumbered densely in their order. Returns the kept
    [(source line, text)] and {source line: (table, kept output id)} for each merged record."""
    first_of: dict[str, dict[str, int]] = {"n": {}, "l": {}, "e": {}}  # content -> first id
    canon: dict[str, dict[int, int]] = {"n": {0: 0}, "l": {0: 0}, "e": {}}  # id -> first id
    staged: list[tuple[int, dict[str, Any] | None, str]] = []
    merged_at: dict[int, tuple[str, int]] = {}

    def to_canon(code: str, i: int) -> int:
        try:
            return canon[TABLE[code]][i]
        except KeyError:
            raise CheckFailed(f"{TABLE[code]}{i} is used before it is defined") from None

    def keep_id(t: str, i: int) -> int:
        return i

    for line, text in out:
        obj = json.loads(text)
        kind = classify(obj)
        if kind == "meta":
            staged.append((line, None, text))
            continue
        obj = transform(obj, to_canon, keep_id, f"line {line + 1}")
        if kind in TABLE_RECORDS:
            key, _, t = TABLE_RECORDS[kind]
            own = obj[key]
            content = dumps({k: v for k, v in obj.items() if k != key})
            first = first_of[t].get(content)
            if first is not None:
                canon[t][own] = first
                merged_at[line] = (t, first)
                continue
            first_of[t][content] = own
            canon[t][own] = own
        staged.append((line, obj, text))
    new: dict[str, dict[int, int]] = {"n": {0: 0}, "l": {0: 0}, "e": {}}
    nxt = {"n": 1, "l": 1, "e": 0}

    def define(t: str, i: int) -> int:
        new[t][i] = nxt[t]
        nxt[t] += 1
        return new[t][i]

    def ref(code: str, i: int) -> int:
        return new[TABLE[code]][i]

    kept = [(line, text if obj is None else dumps(transform(obj, ref, define))) for line, obj, text in staged]
    return kept, {line: (t, new[t][first]) for line, (t, first) in merged_at.items()}


def _reaches(g: Graph, exprs: list[int], targets: set[int]) -> bool:
    seen: set[int] = set()
    stack = list(exprs)
    while stack:
        e = stack.pop()
        if e in targets:
            return True
        if e in seen:
            continue
        seen.add(e)
        stack.extend(g.kids(e))
    return False


def unswap_lines(s_lines: list[bytes], manifest: dict[str, Any]) -> list[bytes]:
    """The exact inverse of swap_lines, from the swapped lines and the manifest alone."""
    try:
        n_u = manifest["unswapped"]["lines"]
        dropped = {d["line"]: d["record"] for d in manifest["dropped"]}
        # a merged record has no swapped line: like a dropped one, it is put back as recorded
        # (every record that named it is in `changed`, so nothing maps to it otherwise)
        merged = {d["line"]: d["record"] for d in manifest.get("merged", [])}
        changed = {c["line"]: (c["before"], c["after"]) for c in manifest["changed"]}
    except (KeyError, TypeError) as exc:
        raise BadInput(f"the manifest is missing a field: {exc}") from exc
    if dropped.keys() & merged.keys():
        raise CheckFailed("a line is listed as both dropped and merged")
    dropped.update(merged)
    if len(s_lines) + len(dropped) != n_u:
        raise CheckFailed(
            f"{len(s_lines)} swapped lines + {len(dropped)} dropped or merged records != {n_u} unswapped lines"
        )
    smap: dict[str, dict[int, int]] = {"n": {0: 0}, "l": {0: 0}, "e": {}}
    nxt = {"n": 1, "l": 1, "e": 0}

    def table_of(obj: dict[str, Any]) -> str | None:
        kind = classify(obj)
        return TABLE_RECORDS[kind][2] if kind in TABLE_RECORDS else None

    def consume(t: str, uid: int, line: int) -> None:
        if uid != nxt[t]:
            raise CheckFailed(f"unswapped line {line + 1}: {t}{uid} is not the next id {nxt[t]}")
        nxt[t] += 1

    out: list[bytes] = []
    si = 0
    for line in range(n_u):
        if line in dropped:
            text = dropped[line]
            t = table_of(json.loads(text))
            if t is not None:
                consume(t, json.loads(text)[TABLE_KEY[t]], line)
            out.append(text.encode("utf-8"))
            continue
        if si >= len(s_lines):
            raise CheckFailed("the swapped file ended early")
        s = s_lines[si]
        si += 1
        if line in changed:
            before, after = changed[line]
            if s.decode("utf-8") != after:
                raise CheckFailed(f"swapped line {si} is not the manifest's 'after' for unswapped line {line + 1}")
            b, a = json.loads(before), json.loads(after)
            t = table_of(b)
            if t is not None:
                consume(t, b[TABLE_KEY[t]], line)
                smap[t][a[TABLE_KEY[t]]] = b[TABLE_KEY[t]]
            out.append(before.encode("utf-8"))
            continue
        obj = json.loads(s)
        if classify(obj) == "meta":
            out.append(s)
            continue

        def define(t: str, i: int, line: int = line) -> int:
            uid = nxt[t]
            consume(t, uid, line)
            smap[t][i] = uid
            return uid

        def ref(code: str, i: int, si: int = si) -> int:
            try:
                return smap[TABLE[code]][i]
            except KeyError:
                raise CheckFailed(f"swapped line {si}: {TABLE[code]}{i} has no unswapped id") from None

        out.append(dumps(transform(obj, ref, define, f"swapped line {si}")).encode("utf-8"))
    if si != len(s_lines):
        raise CheckFailed(f"{len(s_lines) - si} swapped lines were not used")
    return out


# --------------------------------------------------------------------------------------------
# Commands
# --------------------------------------------------------------------------------------------


def _swap_paths(out: str) -> tuple[str, str]:
    stem = out[: -len(".ndjson")] if out.endswith(".ndjson") else out
    return f"{stem}.string-as-nat.ndjson", f"{stem}.string-as-nat.manifest.json"


def _write_json(path: str, obj: Any) -> None:
    os.makedirs(os.path.dirname(os.path.abspath(path)), exist_ok=True)
    with open(f"{path}.part", "w", encoding="utf-8") as fh:
        json.dump(obj, fh, indent=1, ensure_ascii=False)
        fh.write("\n")
    os.replace(f"{path}.part", path)


def _read_json(path: str) -> Any:
    try:
        with open(path, encoding="utf-8") as fh:
            return json.load(fh)
    except (OSError, ValueError) as exc:
        raise BadInput(f"cannot read {path}: {exc}") from exc


def do_swap(u_path: str, roots: list[str], info: dict[str, Any], s_path: str, m_path: str) -> dict[str, Any]:
    u_lines = read_lines(u_path)
    log.info("swap: %d lines from %s", len(u_lines), u_path)
    s_lines, manifest = swap_lines(u_lines, roots, info)
    sha, size = write_lines(s_path, s_lines)
    if sha != manifest["swapped"]["sha256"]:
        raise CheckFailed("the written swapped file's sha256 is not the manifest's")
    manifest["swapped"]["bytes"] = size
    manifest["swapped"]["path"] = s_path
    manifest["unswapped"]["path"] = u_path
    _write_json(m_path, manifest)
    log.info(
        "swap: %d -> %d declarations; %d records changed, %d merged as duplicates, %d dropped; changed declarations %s",
        manifest["unswapped"]["declarations"],
        manifest["swapped"]["declarations"],
        manifest["changed_count"],
        manifest["merged_count"],
        manifest["dropped_count"],
        manifest["declarations_changed"],
    )
    log.info(
        "swap: written by %s %s in manifest format %s; substitution %s",
        TOOL,
        VERSION,
        manifest["version"],
        json.dumps(manifest["substitution"], ensure_ascii=False),
    )
    log.info("swap: no duplicate records; unswap restores the slice byte for byte (checked in memory)")
    keys = ("unswapped", "swapped", "declarations_changed", "changed_count", "merged_count", "dropped_count")
    return {k: manifest[k] for k in keys}


def cmd_slice(a: argparse.Namespace) -> int:
    roots, roots_sha = read_roots(a.roots)
    log.info("slice: %d roots from %s (sha256 %s)", len(roots), a.roots, roots_sha)
    h = hashlib.sha256()
    g = Graph.build(iter_file(a.export, h), progress=2_000_000)
    src_sha = h.hexdigest()
    log.info("pass 1: %d lines, %d declaration records, %d expressions; sha256 %s", g.nlines, len(g.recs), len(g.estart), src_sha)
    if g.violations:
        raise BadInput(f"the export is not define-before-use: {g.violations[:5]}")
    kept, seen = closure(g, roots)
    log.info("closure: %d records, %d declarations, %d expressions", len(kept), g.declaration_count(kept), seen.count(1))
    out, fidelity = build_output(g, source_from_file(a.export, src_sha), kept, seen)
    log.info("pass 2: serialiser fidelity on kept records %s", fidelity)
    sha, size = write_lines(a.out, (text for _, text in out))
    stats = verify_lines(read_lines(a.out), roots)
    info = {
        "tool": TOOL,
        "version": VERSION,
        "released": RELEASED,
        "subject_pin": a.pin,
        "closure_rule": CLOSURE_RULE,
        "renumbering": RENUMBERING,
        "source_export": {"path": a.export, "sha256": src_sha, "lines": g.nlines},
        "roots": {"path": a.roots, "sha256": roots_sha, "count": len(roots)},
        "slice": {"path": a.out, "sha256": sha, "bytes": size, **stats},
        "serialiser_fidelity": fidelity,
    }
    _write_json(a.out + ".info.json", info)
    log.info("slice: wrote %s (%d bytes, sha256 %s): %d declarations, self-contained", a.out, size, sha, stats["declarations"])
    summary: dict[str, Any] = {"slice": info["slice"]}
    if a.swap_string_for_nat:
        s_path, m_path = _swap_paths(a.out)
        summary["swap"] = do_swap(a.out, roots, info, a.swap_out or s_path, a.manifest or m_path)
    print(json.dumps(summary, indent=1))
    return EXIT_OK


def cmd_swap(a: argparse.Namespace) -> int:
    roots, _ = read_roots(a.roots)
    info = _read_json(a.info or a.slice + ".info.json")
    s_path, m_path = _swap_paths(a.slice)
    print(json.dumps(do_swap(a.slice, roots, info, a.out or s_path, a.manifest or m_path), indent=1))
    return EXIT_OK


def cmd_unswap(a: argparse.Namespace) -> int:
    manifest = _read_json(a.manifest)
    s_sha = sha256_file(a.swapped)
    if s_sha != manifest.get("swapped", {}).get("sha256"):
        raise CheckFailed(f"{a.swapped} (sha256 {s_sha}) is not the swapped file this manifest describes")
    u_lines = unswap_lines(read_lines(a.swapped), manifest)
    sha, size = write_lines(a.out, u_lines)
    want = manifest["unswapped"]["sha256"]
    log.info("unswap: wrote %s (%d bytes, sha256 %s)", a.out, size, sha)
    if sha != want:
        raise CheckFailed(f"the restored file's sha256 {sha} is not the unswapped slice's {want}")
    log.info("unswap: byte-for-byte equal to the unswapped slice (sha256 matches the manifest)")
    print(json.dumps({"out": a.out, "sha256": sha, "bytes": size, "identical": True}))
    return EXIT_OK


def cmd_verify(a: argparse.Namespace) -> int:
    roots = read_roots(a.roots)[0] if a.roots else None
    stats = verify_lines(read_lines(a.file), roots)
    stats["sha256"] = sha256_file(a.file)
    log.info("verify: %s is self-contained: %s", a.file, stats)
    print(json.dumps(stats, indent=1))
    return EXIT_OK


def cmd_closure(a: argparse.Namespace) -> int:
    roots, _ = read_roots(a.roots)
    g = Graph.build(iter_file(a.export), progress=2_000_000)
    kept, _ = closure(g, roots, design_rule=a.design_rule)
    names = sorted(d for ri in kept for d in g.members_of(ri))
    rule = "design" if a.design_rule else "full"
    result: dict[str, Any] = {"roots": len(roots), "rule": rule, "records": len(kept), "declarations": len(names)}
    log.info("closure (%s rule) of %d roots: %d declarations in %d records", rule, len(roots), len(names), len(kept))
    if a.names_out:
        write_lines(a.names_out, names)
    rc = EXIT_OK
    if a.compare:
        ref = {line.decode("utf-8").strip() for line in read_lines(a.compare)}
        extra, miss = sorted(set(names) - ref), sorted(ref - set(names))
        result["compare"] = {"file": a.compare, "listed": len(ref), "extra": len(extra), "missing": len(miss), "extra_sample": extra[:10], "missing_sample": miss[:10]}
        log.info("compare with %s: %d listed, %d extra, %d missing", a.compare, len(ref), len(extra), len(miss))
        if extra or miss:
            rc = EXIT_CHECK
    if a.avoid:
        if a.avoid not in g.decl_of:
            raise BadInput(f"--avoid {a.avoid!r} is not declared in the export")
        dg = decl_graph(g, kept)
        target = g.decl_of[a.avoid]
        avoiding = [r for r in roots if target not in reach(dg, g.decl_of[r])]
        result["avoid"] = {"name": a.avoid, "roots_avoiding": len(avoiding), "roots_reaching": len(roots) - len(avoiding)}
        log.info("%d of %d roots have a closure that does not reach %s", len(avoiding), len(roots), a.avoid)
        if a.roots_out:
            write_lines(a.roots_out, avoiding)
    print(json.dumps(result, indent=1))
    return rc


class _IsoFormatter(logging.Formatter):
    def formatTime(self, record: logging.LogRecord, datefmt: str | None = None) -> str:  # noqa: N802 (stdlib API)
        t = datetime.datetime.fromtimestamp(record.created, datetime.UTC)
        return t.isoformat(timespec="milliseconds").replace("+00:00", "Z")


def _parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        prog="lean_export_slice.py",
        description="Cut a lean4export 3.x NDJSON export down to the closure of some roots; "
        "swap String for Nat in a slice, and undo the swap exactly.",
        epilog="Exit status: 0 ok, 1 a check failed, 2 usage or unreadable input. "
        f"Version {VERSION} (released {RELEASED}). See README.md beside this file.",
    )
    p.add_argument("--version", action="version", version=f"{TOOL} {VERSION} (released {RELEASED})")
    p.add_argument("-v", "--verbose", action="store_true", help="debug logging")
    sub = p.add_subparsers(dest="cmd", required=True)

    s = sub.add_parser("slice", help="write the closure of the roots as a self-contained export")
    s.add_argument("--export", required=True, help="the source lean4export NDJSON file")
    s.add_argument("--roots", required=True, help="a file of root declaration names, one per line")
    s.add_argument("--out", required=True, help="the slice to write (an .info.json is written beside it)")
    s.add_argument("--pin", default=DEFAULT_PIN, help=f"the subject's pin, recorded (default {DEFAULT_PIN})")
    s.add_argument(
        "--swap-string-for-nat",
        action="store_true",
        help="also write the String-for-Nat swapped slice and its manifest (the swap subcommand's map)",
    )
    s.add_argument("--swap-out", help="the swapped slice (default <out>.string-as-nat.ndjson)")
    s.add_argument("--manifest", help="the manifest (default <out>.string-as-nat.manifest.json)")
    s.set_defaults(func=cmd_slice)

    w = sub.add_parser(
        "swap",
        help="swap String for Nat in a slice written by slice (and String.decEq for Nat.decEq, "
        "String literals for distinct Nat literals)",
    )
    w.add_argument("--slice", required=True)
    w.add_argument("--roots", required=True)
    w.add_argument("--info", help="the slice's .info.json (default <slice>.info.json)")
    w.add_argument("--out", help="the swapped slice (default <slice>.string-as-nat.ndjson)")
    w.add_argument("--manifest", help="the manifest (default <slice>.string-as-nat.manifest.json)")
    w.set_defaults(func=cmd_swap)

    u = sub.add_parser("unswap", help="restore the unswapped slice from a swapped slice and its manifest")
    u.add_argument("--swapped", required=True)
    u.add_argument("--manifest", required=True)
    u.add_argument("--out", required=True)
    u.set_defaults(func=cmd_unswap)

    v = sub.add_parser("verify", help="check that an export is self-contained")
    v.add_argument("--file", required=True)
    v.add_argument("--roots", help="also check the file is exactly the closure of these roots")
    v.set_defaults(func=cmd_verify)

    c = sub.add_parser("closure", help="report the closure of some roots")
    c.add_argument("--export", required=True)
    c.add_argument("--roots", required=True)
    c.add_argument("--names-out", help="write the closure's declaration names, sorted")
    c.add_argument("--compare", help="a list of names the closure must equal (exit 1 if not)")
    c.add_argument("--design-rule", action="store_true",
                   help="the closure rule of the first version exactly: no all partners, literal needs or quot group; "
                   "slice always uses the full rule, a superset")
    c.add_argument("--avoid", help="a declaration name: split the roots by whether their closure reaches it")
    c.add_argument("--roots-out", help="with --avoid: write the roots whose closure does not reach it")
    c.set_defaults(func=cmd_closure)
    return p


def main(argv: list[str] | None = None) -> int:
    p = _parser()
    a = p.parse_args(argv)
    handler = logging.StreamHandler(sys.stderr)
    handler.setFormatter(_IsoFormatter("%(asctime)s %(levelname)s %(name)s: %(message)s"))
    log.handlers[:] = [handler]
    log.setLevel(logging.DEBUG if a.verbose else logging.INFO)
    log.propagate = False
    try:
        return a.func(a)
    except CheckFailed as exc:
        log.error("check failed: %s", exc)
        return EXIT_CHECK
    except (BadInput, OSError, UnicodeDecodeError) as exc:
        log.error("bad input: %s", exc)
        return EXIT_USAGE


if __name__ == "__main__":
    sys.exit(main())
