# SPDX-License-Identifier: MIT OR Apache-2.0
"""Tests for lean_export_slice, on small hand-made lean4export 3.x NDJSON fixtures.

Run: python3 -m unittest -v   (from this directory)
"""

from __future__ import annotations

import hashlib
import io
import json
import os
import subprocess
import sys
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from typing import Any

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import lean_export_slice as les  # noqa: E402

TOOL = os.path.join(os.path.dirname(os.path.abspath(__file__)), "lean_export_slice.py")
META = {"meta": {"exporter": {"name": "lean4export", "version": "3.1.0"}, "format": {"version": "3.1.0"}, "lean": {"githash": "x", "version": "4.34.1"}}}


class Builder:
    """Writes a define-before-use export, hash-consing names, levels and expressions."""

    def __init__(self) -> None:
        self.lines: list[str] = [les.dumps(META)]
        self.names: dict[str, int] = {"": 0}
        self.levels: dict[str, int] = {"zero": 0}
        self.exprs: dict[str, int] = {}
        self.nn, self.nl, self.ne = 1, 1, 0

    def emit(self, obj: dict[str, Any]) -> None:
        self.lines.append(les.dumps(obj))

    def name(self, s: str) -> int:
        if s in self.names:
            return self.names[s]
        pre, _, last = s.rpartition(".")
        p = self.name(pre)
        k = self.nn
        self.nn += 1
        if last.isdigit():
            self.emit({"in": k, "num": {"i": int(last), "pre": p}})
        else:
            self.emit({"in": k, "str": {"pre": p, "str": last}})
        self.names[s] = k
        return k

    def succ(self, lv: int) -> int:
        key = f"succ {lv}"
        if key not in self.levels:
            self.levels[key] = self.nl
            self.emit({"il": self.nl, "succ": lv})
            self.nl += 1
        return self.levels[key]

    def param(self, s: str) -> int:
        n = self.name(s)
        key = f"param {n}"
        if key not in self.levels:
            self.levels[key] = self.nl
            self.emit({"il": self.nl, "param": n})
            self.nl += 1
        return self.levels[key]

    def e(self, tag: str, payload: Any) -> int:
        key = les.dumps({tag: payload})
        if key not in self.exprs:
            self.exprs[key] = self.ne
            self.emit({"ie": self.ne, tag: payload})
            self.ne += 1
        return self.exprs[key]

    def sort(self, lv: int) -> int:
        return self.e("sort", lv)

    def const(self, s: str, us: tuple[int, ...] = ()) -> int:
        return self.e("const", {"name": self.name(s), "us": list(us)})

    def app(self, f: int, a: int) -> int:
        return self.e("app", {"arg": a, "fn": f})

    def pi(self, x: str, ty: int, body: int) -> int:
        return self.e("forallE", {"binderInfo": "default", "body": body, "name": self.name(x), "type": ty})

    def lam(self, x: str, ty: int, body: int) -> int:
        return self.e("lam", {"binderInfo": "default", "body": body, "name": self.name(x), "type": ty})

    def bvar(self, i: int) -> int:
        return self.e("bvar", i)

    def nat(self, n: int) -> int:
        return self.e("natVal", str(n))

    def str_(self, s: str) -> int:
        return self.e("strVal", s)

    def thm(self, s: str, ty: int, val: int) -> None:
        n = self.name(s)
        self.emit({"thm": {"all": [n], "levelParams": [], "name": n, "type": ty, "value": val}})

    def defn(self, s: str, ty: int, val: int) -> None:
        n = self.name(s)
        self.emit({"def": {"all": [n], "hints": {"regular": 1}, "levelParams": [], "name": n, "safety": "safe", "type": ty, "value": val}})

    def axiom(self, s: str, ty: int) -> None:
        self.emit({"axiom": {"isUnsafe": False, "levelParams": [], "name": self.name(s), "type": ty}})

    def quot(self, s: str, kind: str, ty: int) -> None:
        self.emit({"quot": {"kind": kind, "levelParams": [], "name": self.name(s), "type": ty}})

    def inductive(self, tname: str, ty: int, ctors: list[tuple[str, int, int]], rec_ty: int, rules: list[int]) -> None:
        t = self.name(tname)
        cn = [self.name(c) for c, _, _ in ctors]
        r = self.name(tname + ".rec")
        self.emit(
            {
                "inductive": {
                    "ctors": [
                        {"cidx": i, "induct": t, "isUnsafe": False, "levelParams": [], "name": cn[i], "numFields": nf, "numParams": 0, "type": cty}
                        for i, (_, cty, nf) in enumerate(ctors)
                    ],
                    "recs": [
                        {
                            "all": [t],
                            "isUnsafe": False,
                            "k": False,
                            "levelParams": [],
                            "name": r,
                            "numIndices": 0,
                            "numMinors": len(ctors),
                            "numMotives": 1,
                            "numParams": 0,
                            "rules": [{"ctor": cn[i], "nfields": ctors[i][2], "rhs": rhs} for i, rhs in enumerate(rules)],
                            "type": rec_ty,
                        }
                    ],
                    "types": [
                        {"all": [t], "ctors": cn, "isRec": False, "isReflexive": False, "isUnsafe": False, "levelParams": [], "name": t, "numIndices": 0, "numNested": 0, "numParams": 0, "type": ty}
                    ],
                }
            }
        )

    def data(self) -> bytes:
        return ("\n".join(self.lines) + "\n").encode("utf-8")


STRING_SUPPORT = {"Char", "Char.mk", "Char.rec", "Char.ofNat", "List", "List.nil", "List.cons", "List.rec", "String.ofList"}


def nat_block(b: Builder) -> tuple[int, int]:
    type1 = b.sort(b.succ(0))
    nat = b.const("Nat")
    b.inductive(
        "Nat", type1, [("Nat.zero", nat, 0), ("Nat.succ", b.pi("n", nat, nat), 1)],
        b.pi("motive", b.pi("t", nat, type1), b.bvar(0)), [b.lam("z", nat, b.bvar(0)), b.lam("s", nat, b.bvar(1))],
    )
    return nat, type1


def string_blocks(b: Builder, nat: int, type1: int, support: bool = True) -> int:
    """Char, Char.ofNat and List (before String), String over Nat, and String.ofList after it:
    the declarations a string literal expands to (support=False leaves out all but String)."""
    lst = 0
    if support:
        char = b.const("Char")
        b.inductive("Char", type1, [("Char.mk", b.pi("n", nat, char), 1)], b.pi("motive", b.pi("t", char, type1), b.bvar(0)), [b.lam("m", nat, b.bvar(0))])
        b.defn("Char.ofNat", b.pi("n", nat, char), b.lam("n", nat, b.app(b.const("Char.mk"), b.bvar(0))))
        lst = b.const("List")
        b.inductive(
            "List", type1, [("List.nil", lst, 0), ("List.cons", b.pi("h", char, b.pi("t", lst, lst)), 2)],
            b.pi("motive", b.pi("t", lst, type1), b.bvar(0)), [b.lam("z", lst, b.bvar(0)), b.lam("c", char, b.bvar(1))],
        )
    string = b.const("String")
    b.inductive(
        "String", type1, [("String.mk", b.pi("n", nat, string), 1)],
        b.pi("motive", b.pi("t", string, type1), b.bvar(0)), [b.lam("m", nat, b.bvar(0))],
    )
    if support:
        b.defn("String.ofList", b.pi("l", lst, string), b.lam("l", lst, b.app(b.const("String.mk"), b.const("Nat.zero"))))
    return string


def mini(nth_literal: str = "", support: bool = True) -> Builder:
    """Nat, Char, List, a String structure over Nat, String.ofList, String.length (unused by the
    subject), F with F.var : String -> F, nth_f := F.var "<literal>", and theorems over them."""
    b = Builder()
    nat, type1 = nat_block(b)
    string = string_blocks(b, nat, type1, support)
    b.defn("String.length", b.pi("s", string, nat), b.lam("s", string, b.const("Nat.zero")))
    f = b.const("PM.F")
    var_ty = b.pi("a", string, f)
    imp_ty = b.pi("p", f, b.pi("q", f, f))
    motive_ty = b.pi("t", f, type1)
    rec_ty = b.pi("motive", motive_ty, b.pi("var", b.pi("a", string, b.app(b.bvar(1), b.app(b.const("PM.F.var"), b.bvar(0)))), b.bvar(1)))
    b.inductive(
        "PM.F", type1, [("PM.F.var", var_ty, 1), ("PM.F.imp", imp_ty, 2)], rec_ty,
        [b.lam("motive", motive_ty, b.lam("a", string, b.bvar(0))), b.lam("motive", motive_ty, b.lam("p", f, b.bvar(0)))],
    )
    b.defn("PM.Pf.nth._f", f, b.app(b.const("PM.F.var"), b.str_(nth_literal)))
    prop = b.sort(0)
    b.axiom("PM.Pf", b.pi("p", f, prop))
    b.thm("PM.t_uses_nth", b.app(b.const("PM.Pf"), b.const("PM.Pf.nth._f")), b.const("PM.Pf.nth._f"))
    b.thm("PM.t_imp", b.pi("p", f, b.app(b.const("PM.Pf"), b.app(b.app(b.const("PM.F.imp"), b.bvar(0)), b.bvar(0)))), b.lam("p", f, b.bvar(0)))
    b.thm("PM.t_nat", nat, b.nat(3))
    b.thm("PM.t_strlen", nat, b.app(b.const("String.length"), b.str_("abc")))
    b.axiom("unused.axiom", prop)
    eq = b.const("Eq")
    b.axiom("Eq", b.pi("a", type1, prop))
    b.quot("Quot", "type", b.pi("r", eq, type1))
    b.quot("Quot.mk", "ctor", b.pi("r", eq, type1))
    b.thm("PM.t_quot", prop, b.const("Quot.mk"))
    return b


def decode(lines: list[bytes]) -> dict[str, Any]:
    """Each declaration as a tree of plain values (names as strings, expressions as nested
    tuples), so two exports can be compared whatever their numbering."""
    names: dict[int, str] = {0: ""}
    levels: dict[int, Any] = {0: "zero"}
    exprs: dict[int, Any] = {}
    decls: dict[str, Any] = {}

    def lv(i: int) -> Any:
        return levels[i]

    for raw in lines:
        o = json.loads(raw)
        if "in" in o:
            tag = "str" if "str" in o else "num"
            p = names[o[tag]["pre"]]
            c = str(o[tag]["str" if tag == "str" else "i"])
            names[o["in"]] = f"{p}.{c}" if p else c
        elif "il" in o:
            tag = next(k for k in o if k != "il")
            v = o[tag]
            levels[o["il"]] = (tag, names[v] if tag == "param" else tuple(lv(x) for x in v) if isinstance(v, list) else lv(v))
        elif "ie" in o:
            tag = next(k for k in o if k != "ie")
            v = o[tag]
            if tag == "app":
                t: Any = ("app", exprs[v["fn"]], exprs[v["arg"]])
            elif tag in ("lam", "forallE"):
                t = (tag, names[v["name"]], v["binderInfo"], exprs[v["type"]], exprs[v["body"]])
            elif tag == "const":
                t = ("const", names[v["name"]], tuple(lv(x) for x in v["us"]))
            elif tag == "sort":
                t = ("sort", lv(v))
            else:
                t = (tag, v)
            exprs[o["ie"]] = t
        elif "meta" in o:
            continue
        else:
            (kind,) = o.keys()
            body = o[kind]

            def conv(x: Any, key: str = "") -> Any:
                if isinstance(x, dict):
                    return {k: conv(v, k) for k, v in x.items()}
                if isinstance(x, list):
                    return [conv(v, key) for v in x]
                if key in ("type", "value", "rhs"):
                    return exprs[x]
                if key in ("name", "induct", "ctor", "all", "ctors", "levelParams"):
                    return names[x]
                return x

            key =names[body["name"]] if "name" in body else names[body["types"][0]["name"]]
            decls[key] = (kind, conv(body))
    return decls


CASCADE_ROOTS = ["PM.P", "PM.Q", "PM.An", "PM.As"]


def cascade() -> Builder:
    """Pairs of terms that differ only in String against Nat, so the swap makes them equal at
    several levels: K (∀ x : Nat, Prop) and K (∀ x : String, Prop); G (natVal 0) and G ""."""
    b = Builder()
    nat, type1 = nat_block(b)
    string = string_blocks(b, nat, type1)
    prop = b.sort(0)
    b.axiom("PM.K", b.pi("t", type1, prop))
    b.axiom("PM.G", b.pi("n", nat, prop))
    k, g = b.const("PM.K"), b.const("PM.G")
    b.axiom("PM.P", b.app(k, b.pi("x", nat, prop)))
    b.axiom("PM.Q", b.app(k, b.pi("x", string, prop)))
    b.axiom("PM.An", b.app(g, b.nat(0)))
    b.axiom("PM.As", b.app(g, b.str_("")))
    return b


def decidable_eq_type(b: Builder, ty: int, x: str, y: str) -> int:
    """Π (x y : ty), Decidable (Eq ty x y), with Eq and Decidable as in atoms()."""
    eq = b.app(b.app(b.app(b.const("Eq"), ty), b.bvar(1)), b.bvar(0))
    return b.pi(x, ty, b.pi(y, ty, b.app(b.const("Decidable"), eq)))


def atoms(
    literals: tuple[str, ...] = ("", "p", "q"),
    target: str = "ok",
    nat_one: str = "",
    bad_universe: bool = False,
) -> tuple[Builder, list[str]]:
    """A ✱9-like slice source: formulas over String atoms, compared with String.decEq.
    Nat, Eq, Decidable; Nat.decEq (target: "ok", "absent", "wrong-type" or "level-param"),
    then Char, List, String, String.ofList, String.decEq (its value names String.decEq.aux),
    PM.F with PM.F.var : String -> PM.F, one PM.atom<i> := PM.F.var "<literal>" per literal,
    PM.decAtoms := String.decEq, PM.dec01 := String.decEq lit0 lit1 (two literals or more);
    nat_one "before" or "after": PM.one := natVal 1 before Nat.decEq or after everything (a Nat
    literal that the String literal "p" is mapped onto when "" is present). Returns the builder and
    the roots (every PM declaration, and Nat.decEq when it is declared)."""
    b = Builder()
    nat, type1 = nat_block(b)
    prop = b.sort(0)
    roots: list[str] = []
    b.axiom("Eq", b.pi("α", type1, b.pi("a", b.bvar(0), b.pi("b", b.bvar(1), prop))))
    b.axiom("Decidable", b.pi("p", prop, type1))
    if nat_one == "before":
        b.defn("PM.one", nat, b.nat(1))
        roots.append("PM.one")
    if target != "absent":
        b.axiom("Nat.decEq.aux", prop)
        val = b.lam("n", nat, b.lam("m", nat, b.const("Nat.decEq.aux")))
        if target == "wrong-type":
            b.defn("Nat.decEq", b.pi("n", nat, b.app(b.const("Decidable"), prop)), val)
        elif target == "level-param":
            n, u = b.name("Nat.decEq"), b.name("u")
            b.emit({"def": {"all": [n], "hints": {"regular": 1}, "levelParams": [u], "name": n, "safety": "safe",
                            "type": decidable_eq_type(b, nat, "n", "m"), "value": val}})
        else:
            b.defn("Nat.decEq", decidable_eq_type(b, nat, "n", "m"), val)
        # nothing else names it, so it is a root (as the slicer's refusal says to do): in the slice
        roots.append("Nat.decEq")
    string = string_blocks(b, nat, type1)
    b.axiom("String.decEq.aux", prop)
    b.defn("String.decEq", decidable_eq_type(b, string, "a", "b"), b.lam("a", string, b.lam("b", string, b.const("String.decEq.aux"))))
    f = b.const("PM.F")
    motive_ty = b.pi("t", f, type1)
    rec_ty = b.pi("motive", motive_ty, b.pi("var", b.pi("a", string, b.app(b.bvar(1), b.app(b.const("PM.F.var"), b.bvar(0)))), b.bvar(1)))
    b.inductive("PM.F", type1, [("PM.F.var", b.pi("a", string, f), 1)], rec_ty, [b.lam("motive", motive_ty, b.lam("a", string, b.bvar(0)))])
    for i, lit in enumerate(literals):
        b.defn(f"PM.atom{i}", f, b.app(b.const("PM.F.var"), b.str_(lit)))
        roots.append(f"PM.atom{i}")
    dec = b.const("String.decEq", (b.succ(0),)) if bad_universe else b.const("String.decEq")
    b.defn("PM.decAtoms", decidable_eq_type(b, string, "x", "y"), dec)
    roots.append("PM.decAtoms")
    if len(literals) >= 2:
        l0, l1 = b.str_(literals[0]), b.str_(literals[1])
        ty = b.app(b.const("Decidable"), b.app(b.app(b.app(b.const("Eq"), string), l0), l1))
        b.defn("PM.dec01", ty, b.app(b.app(b.const("String.decEq"), l0), l1))
        roots.append("PM.dec01")
    if nat_one == "after":
        b.defn("PM.one", nat, b.nat(1))
        roots.append("PM.one")
    return b, roots


# The 1.1.0 swap's in-memory outputs on three fixtures (sha256 of the slice, the swapped lines and
# les.dumps(manifest)), measured with 1.1.0 itself
# on 2026-12-03. 1.2.0 must give the same.
GOLDEN_1_1_0 = {
    "mini-2roots": ("91213c2661d8d9dbc45253550276a73022cec8a5df2b1f86fdf59566e29e70be",
                    "5139002ac0c40fffc128d72983320d5696a502cdee2c2cfc9ab907af913e9f9b",
                    "a80030f1a2c3187a0b15f70c437cff862e6c341c91044e7ae5451041c3f80fb5"),
    "mini-imp": ("8eb2a9764f04123fe425a609f214322040c74c8a89d65c29a9ee29af1b786dc4",
                 "506613d5658281bd477a64c17c97c28f590963100238f17f355eb255e1e47133",
                 "c22b746f29c8d99930409a3e96cb4f979405002cbe146e3a3e55dd28e351aa1e"),
    "cascade": ("ee8ef3bef13dc107b1feadc2ac7c8294dbc1d2a8c333f0cf99176795cc1665b1",
                "211b2f83dedb4b51dce409ddce78e4a5410c5a2eee386c53e8c53d3e81bfab2e",
                "fde8e9b1b3270de3c8801ff19be86044ff78ded97a1e2879ca3de3648529bc2a"),
}
GOLDEN_INFO = {"subject_pin": "6b95af9", "source_export": {"sha256": "a" * 64}, "roots": {"sha256": "b" * 64}}


def decode_names(lines: list[bytes]) -> dict[int, str]:
    names: dict[int, str] = {0: ""}
    for raw in lines:
        o = json.loads(raw)
        if "in" in o:
            tag = "str" if "str" in o else "num"
            p = names[o[tag]["pre"]]
            c = str(o[tag]["str" if tag == "str" else "i"])
            names[o["in"]] = f"{p}.{c}" if p else c
    return names


def run_cli(*args: str) -> tuple[int, str, str]:
    out, err = io.StringIO(), io.StringIO()
    with redirect_stdout(out), redirect_stderr(err):
        try:
            rc = les.main(list(args))
        except SystemExit as exc:  # argparse --version / errors
            rc = int(exc.code or 0)
    return rc, out.getvalue(), err.getvalue()


class Fixture(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        self.d = self.tmp.name

    def tearDown(self) -> None:
        self.tmp.cleanup()

    def path(self, name: str) -> str:
        return os.path.join(self.d, name)

    def write(self, name: str, data: bytes | str) -> str:
        p = self.path(name)
        with open(p, "wb") as fh:
            fh.write(data.encode("utf-8") if isinstance(data, str) else data)
        return p

    def slice_of(self, b: Builder, roots: list[str], swap: bool = False) -> tuple[int, str]:
        exp = self.write("export.ndjson", b.data())
        rp = self.write("roots.txt", "\n".join(roots) + "\n")
        args = ["slice", "--export", exp, "--roots", rp, "--out", self.path("slice.ndjson")]
        if swap:
            args.append("--swap-string-for-nat")
        rc, _, err = run_cli(*args)
        return rc, err

    def graph(self, data: bytes) -> les.Graph:
        return les.Graph.build(enumerate(data.rstrip(b"\n").split(b"\n")))


class TestSerialiser(unittest.TestCase):
    def test_dumps_matches_lean4export_lines(self) -> None:
        for line in [
            '{"in":1,"str":{"pre":0,"str":"List"}}',
            '{"forallE":{"binderInfo":"default","body":0,"name":3,"type":0},"ie":1}',
            '{"in":3,"str":{"pre":0,"str":"α"}}',
            '{"ie":608,"natVal":"0"}',
            '{"def":{"all":[51],"hints":{"regular":1},"levelParams":[],"name":51,"safety":"safe","type":140,"value":203}}',
        ]:
            self.assertEqual(les.dumps(json.loads(line)), line)


class TestClosure(Fixture):
    def names(self, b: Builder, roots: list[str]) -> set[str]:
        g = self.graph(b.data())
        kept, _ = les.closure(g, roots)
        return {d for ri in kept for d in g.members_of(ri)}

    def test_nat_only(self) -> None:
        self.assertEqual(self.names(mini(), ["PM.t_nat"]), {"PM.t_nat", "Nat", "Nat.zero", "Nat.succ", "Nat.rec"})

    def test_subject_closure(self) -> None:
        got = self.names(mini(), ["PM.t_uses_nth", "PM.t_imp"])
        want = {"PM.t_uses_nth", "PM.t_imp", "PM.Pf", "PM.Pf.nth._f", "PM.F", "PM.F.var", "PM.F.imp", "PM.F.rec",
                "String", "String.mk", "String.rec", "Nat", "Nat.zero", "Nat.succ", "Nat.rec"} | STRING_SUPPORT
        self.assertEqual(got, want)
        self.assertNotIn("String.length", got)
        self.assertNotIn("unused.axiom", got)

    def test_block_pulled_whole_by_one_member(self) -> None:
        got = self.names(mini(), ["PM.Pf.nth._f"])  # names only PM.F.var
        self.assertTrue({"PM.F", "PM.F.var", "PM.F.imp", "PM.F.rec"} <= got)

    def test_quot_records_go_together(self) -> None:
        got = self.names(mini(), ["PM.t_quot"])
        self.assertTrue({"Quot", "Quot.mk", "Eq"} <= got)

    def test_all_partner_full_rule_vs_design_rule(self) -> None:
        b = mini()
        a, p = b.name("PM.mut_a"), b.name("PM.mut_b")
        prop = b.sort(0)
        b.emit({"thm": {"all": [a, p], "levelParams": [], "name": a, "type": prop, "value": b.const("PM.Pf.nth._f")}})
        b.emit({"thm": {"all": [a, p], "levelParams": [], "name": p, "type": prop, "value": prop}})
        g = self.graph(b.data())
        full = {d for ri in les.closure(g, ["PM.mut_a"])[0] for d in g.members_of(ri)}
        design = {d for ri in les.closure(g, ["PM.mut_a"], design_rule=True)[0] for d in g.members_of(ri)}
        # the partner, and the string literal's support declarations (PM.Pf.nth._f has a literal)
        self.assertEqual(full - design, {"PM.mut_b"} | STRING_SUPPORT)
        # the slice uses the full rule, so the partner named in `all` is never left dangling
        rc, err = self.slice_of(b, ["PM.mut_a"])
        self.assertEqual(rc, 0, err)
        self.assertIn("PM.mut_b", decode(les.read_lines(self.path("slice.ndjson"))))

    def test_design_rule_drops_literal_types(self) -> None:
        g = self.graph(mini().data())
        self.assertEqual({d for ri in les.closure(g, ["PM.t_nat"], design_rule=True)[0] for d in g.members_of(ri)}, {"PM.t_nat", "Nat", "Nat.zero", "Nat.succ", "Nat.rec"})
        b = Builder()
        b.axiom("Nat", b.sort(b.succ(0)))
        b.axiom("Nat.zero", b.const("Nat"))
        b.axiom("Nat.succ", b.pi("n", b.const("Nat"), b.const("Nat")))
        b.thm("t", b.const("Nat"), b.nat(0))
        b.thm("u", b.sort(0), b.nat(1))  # names the Nat declarations only through the literal
        g = self.graph(b.data())
        self.assertEqual({d for ri in les.closure(g, ["u"])[0] for d in g.members_of(ri)}, {"u", "Nat", "Nat.zero", "Nat.succ"})
        self.assertEqual({d for ri in les.closure(g, ["u"], design_rule=True)[0] for d in g.members_of(ri)}, {"u"})

    def test_string_literal_needs_its_support_declarations(self) -> None:
        g = self.graph(mini().data())
        got = {d for ri in les.closure(g, ["PM.Pf.nth._f"])[0] for d in g.members_of(ri)}
        self.assertTrue(set(les.STR_LIT_NEEDS) <= got, set(les.STR_LIT_NEEDS) - got)
        self.assertTrue(STRING_SUPPORT <= got)
        design = {d for ri in les.closure(g, ["PM.Pf.nth._f"], design_rule=True)[0] for d in g.members_of(ri)}
        self.assertEqual(design & STRING_SUPPORT, set())  # the design rule follows no literal
        # the swap's rule ("" becomes 0): a string literal needs only the Nat declarations
        swap = {d for ri in les.closure(g, ["PM.Pf.nth._f"], subst={"String": "Nat"}, str_lit_needs=les.NAT_LIT_NEEDS)[0] for d in g.members_of(ri)}
        self.assertEqual(swap & (STRING_SUPPORT | {"String"}), set())

    def test_con_leche_string_support_list(self) -> None:
        # natLitNames ++ [String, String.ofList, List, List.nil, List.cons, Char, Char.ofNat]
        # (con-leche 4d39834, ConLeche/Kernel/FEnv.lean)
        self.assertEqual(les.NAT_LIT_NEEDS, ("Nat", "Nat.zero", "Nat.succ"))
        self.assertEqual(les.STR_LIT_NEEDS[3:], ("String", "String.ofList", "List", "List.nil", "List.cons", "Char", "Char.ofNat"))

    def test_string_literal_without_support_is_refused(self) -> None:
        rc, err = self.slice_of(mini(support=False), ["PM.Pf.nth._f"])
        self.assertEqual(rc, 1)
        self.assertIn("String.ofList", err)
        self.assertIn("not declared", err)
        # and verify refuses a file whose string literal has no support declarations
        with self.assertRaisesRegex(les.CheckFailed, "Char.ofNat"):
            les.verify_lines(mini(support=False).data().rstrip(b"\n").split(b"\n"))

    def test_unknown_root_is_usage_error(self) -> None:
        g = self.graph(mini().data())
        with self.assertRaises(les.BadInput):
            les.closure(g, ["PM.no_such_thing"])

    def test_avoid_split(self) -> None:
        exp = self.write("e.ndjson", mini().data())
        rp = self.write("r.txt", "PM.t_uses_nth\nPM.t_imp\nPM.t_nat\n")
        rc, out, _ = run_cli("closure", "--export", exp, "--roots", rp, "--avoid", "PM.Pf.nth._f", "--roots-out", self.path("avoid.txt"))
        self.assertEqual(rc, 0)
        with open(self.path("avoid.txt")) as fh:
            self.assertEqual(fh.read().split(), ["PM.t_imp", "PM.t_nat"])
        self.assertEqual(json.loads(out)["avoid"]["roots_reaching"], 1)

    def test_compare(self) -> None:
        exp = self.write("e.ndjson", mini().data())
        rp = self.write("r.txt", "PM.t_nat\n")
        good = self.write("good.txt", "Nat\nNat.rec\nNat.succ\nNat.zero\nPM.t_nat\n")
        bad = self.write("bad.txt", "Nat\nPM.t_nat\n")
        self.assertEqual(run_cli("closure", "--export", exp, "--roots", rp, "--compare", good)[0], 0)
        self.assertEqual(run_cli("closure", "--export", exp, "--roots", rp, "--compare", bad)[0], 1)


class TestSlice(Fixture):
    ROOTS = ["PM.t_uses_nth", "PM.t_imp"]

    def sliced(self) -> list[bytes]:
        rc, err = self.slice_of(mini(), self.ROOTS)
        self.assertEqual(rc, 0, err)
        return les.read_lines(self.path("slice.ndjson"))

    def test_self_contained_and_dense(self) -> None:
        lines = self.sliced()
        stats = les.verify_lines(lines, self.ROOTS)
        self.assertEqual(stats["dense"], {"n": True, "l": True, "e": True})
        self.assertTrue(stats["closure_equals_file"])
        self.assertEqual(stats["declarations"], 15 + len(STRING_SUPPORT))
        self.assertEqual(stats["duplicate_records"], 0)

    def test_string_support_comes_before_the_literal(self) -> None:
        names = list(decode(self.sliced()))
        for n in ("Char", "Char.ofNat", "List", "String", "String.ofList"):
            self.assertLess(names.index(n), names.index("PM.Pf.nth._f"), n)

    def test_semantics_preserved(self) -> None:
        src = decode(mini().data().rstrip(b"\n").split(b"\n"))
        out = decode(self.sliced())
        self.assertEqual(set(out), {"PM.t_uses_nth", "PM.t_imp", "PM.Pf", "PM.Pf.nth._f", "PM.F", "String", "Nat",
                                    "Char", "Char.ofNat", "List", "String.ofList"})
        for k, v in out.items():
            self.assertEqual(v, src[k], k)

    def test_original_order_kept(self) -> None:
        src_order = list(decode(mini().data().rstrip(b"\n").split(b"\n")))
        out_order = list(decode(self.sliced()))
        self.assertEqual(out_order, [k for k in src_order if k in out_order])

    def test_meta_first_and_verbatim(self) -> None:
        self.assertEqual(self.sliced()[0], les.dumps(META).encode())

    def test_info_sidecar(self) -> None:
        self.sliced()
        with open(self.path("slice.ndjson.info.json")) as fh:
            info = json.load(fh)
        self.assertEqual(info["version"], "1.2.0")
        self.assertEqual(info["subject_pin"], "6b95af9")
        self.assertEqual(info["roots"]["count"], 2)
        self.assertEqual(info["slice"]["sha256"], les.sha256_file(self.path("slice.ndjson")))
        self.assertEqual(len(info["source_export"]["sha256"]), 64)

    def test_gappy_input_gives_dense_output(self) -> None:
        # shift every expression id by 1000 (a gap at the start) and renumber names with gaps
        lines = mini().data().rstrip(b"\n").split(b"\n")
        shifted = [les.dumps(les.transform(json.loads(x), lambda c, i: i + 1000 if les.TABLE[c] == "e" else (i * 3 if les.TABLE[c] == "n" else i),
                                           lambda t, i: i + 1000 if t == "e" else (i * 3 if t == "n" else i))) for x in lines]
        self.assertFalse(les.verify_lines([x.encode() for x in shifted])["dense"]["e"])
        exp = self.write("gappy.ndjson", "\n".join(shifted) + "\n")
        rp = self.write("roots.txt", "\n".join(self.ROOTS) + "\n")
        rc, _, err = run_cli("slice", "--export", exp, "--roots", rp, "--out", self.path("g.ndjson"))
        self.assertEqual(rc, 0, err)
        g_lines = les.read_lines(self.path("g.ndjson"))
        self.assertTrue(all(les.verify_lines(g_lines)["dense"].values()))
        self.assertEqual(g_lines, self.sliced())


class TestVerify(Fixture):
    def test_dangling_expression(self) -> None:
        lines = mini().data().rstrip(b"\n").split(b"\n")
        lines.insert(5, b'{"app":{"arg":999999,"fn":0},"ie":424242}')
        with self.assertRaisesRegex(les.CheckFailed, "dangling"):
            les.verify_lines(lines)

    def test_dangling_constant(self) -> None:
        b = Builder()
        b.thm("t", b.sort(0), b.const("Missing"))
        with self.assertRaisesRegex(les.CheckFailed, "not declared"):
            les.verify_lines(b.data().rstrip(b"\n").split(b"\n"))

    def test_constant_used_before_declaration(self) -> None:
        b = Builder()
        b.thm("t", b.sort(0), b.const("later"))
        b.axiom("later", b.sort(0))
        with self.assertRaisesRegex(les.CheckFailed, "before its declaration"):
            les.verify_lines(b.data().rstrip(b"\n").split(b"\n"))

    def test_rebinding_is_bad_input_for_the_source(self) -> None:
        lines = mini().data().rstrip(b"\n").split(b"\n")
        lines.append(b'{"in":1,"str":{"pre":0,"str":"again"}}')
        with self.assertRaises(les.BadInput):
            les.Graph.build(enumerate(lines))

    def test_unknown_expression_kind(self) -> None:
        lines = mini().data().rstrip(b"\n").split(b"\n")
        lines.append(b'{"ie":5000,"mdata":{"data":{},"expr":0}}')
        with self.assertRaises(les.BadInput):
            les.Graph.build(enumerate(lines))

    def test_duplicate_record_in_each_table(self) -> None:
        base = mini().data().rstrip(b"\n").split(b"\n")
        self.assertEqual(les.verify_lines(base)["duplicate_records"], 0)
        g = self.graph(mini().data())
        ne, nn, nl = len(g.estart), len(g.npre), max(g.levels) + 1
        nat_line = next(x for x in base if b'"str":"Nat"' in x)
        dup_name = json.loads(nat_line)
        dup_name["in"] = nn
        for extra, table in [
            (b'{"ie":%d,"sort":0}' % ne, "e0"),
            (les.dumps(dup_name).encode(), "n"),
            (b'{"il":%d,"succ":0}' % nl, "l"),
        ]:
            with self.subTest(table=table), self.assertRaisesRegex(les.CheckFailed, "duplicate"):
                les.verify_lines(base + [extra])
        p = self.write("dup.ndjson", b"\n".join(base + [b'{"ie":%d,"sort":0}' % ne]) + b"\n")
        rc, _, err = run_cli("verify", "--file", p)
        self.assertEqual(rc, 1)
        self.assertIn("same content", err)

    def test_cli_verify_exit_codes(self) -> None:
        good = self.write("good.ndjson", mini().data())
        self.assertEqual(run_cli("verify", "--file", good)[0], 0)
        lines = mini().data().rstrip(b"\n").split(b"\n") + [b'{"app":{"arg":999999,"fn":0},"ie":424242}']
        bad = self.write("bad.ndjson", b"\n".join(lines) + b"\n")
        self.assertEqual(run_cli("verify", "--file", bad)[0], 1)
        self.assertEqual(run_cli("verify", "--file", self.path("missing.ndjson"))[0], 2)


class TestSwap(Fixture):
    ROOTS = ["PM.t_uses_nth", "PM.t_imp"]

    def swapped(self) -> tuple[list[bytes], list[bytes], dict[str, Any]]:
        rc, err = self.slice_of(mini(), self.ROOTS, swap=True)
        self.assertEqual(rc, 0, err)
        u = les.read_lines(self.path("slice.ndjson"))
        s = les.read_lines(self.path("slice.string-as-nat.ndjson"))
        with open(self.path("slice.string-as-nat.manifest.json")) as fh:
            m = json.load(fh)
        return u, s, m

    def test_string_replaced_by_nat(self) -> None:
        _, s, _ = self.swapped()
        d = decode(s)
        self.assertNotIn("String", d)
        self.assertNotIn(b"strVal", b"".join(s))
        nat, f = ("const", "Nat", ()), ("const", "PM.F", ())
        ctors = {c["name"]: c["type"] for c in d["PM.F"][1]["ctors"]}
        self.assertEqual(ctors["PM.F.var"], ("forallE", "a", "default", nat, f))
        self.assertEqual(d["PM.Pf.nth._f"][1]["value"], ("app", ("const", "PM.F.var", ()), ("natVal", "0")))
        les.verify_lines(s, self.ROOTS)

    def test_manifest(self) -> None:
        u, s, m = self.swapped()
        # const String becomes const Nat, which the slice already has: it is merged into it, and
        # every record that named it is rewritten (changed); "" becomes natVal "0" (changed)
        string_ids = [json.loads(x)["ie"] for x in u if b'"const"' in x and json.loads(x)["const"]["name"] == self.name_id(u, "String")]
        self.assertEqual(len(string_ids), 1)
        sid = string_ids[0]
        dropped = {d["line"] for d in m["dropped"]}
        parents = [i for i, x in enumerate(u) if i not in dropped and b'"ie"' in x and sid in self.expr_children(json.loads(x))]
        self.assertTrue(parents)
        self.assertEqual(m["merged_count"], 1)
        self.assertEqual(m["merged"][0]["record"], u[m["merged"][0]["line"]].decode())
        self.assertIn('"const"', m["merged"][0]["record"])
        strval = [i for i, x in enumerate(u) if b'"strVal"' in x]
        self.assertEqual(sorted(c["line"] for c in m["changed"]), sorted(parents + strval))
        self.assertEqual(m["declarations_changed"], ["PM.F.var", "PM.F.rec", "PM.Pf.nth._f"])
        self.assertEqual(sorted(m["declarations_dropped"]), sorted(STRING_SUPPORT | {"String", "String.mk", "String.rec"}))
        self.assertEqual(m["unswapped"]["sha256"], les.sha256_file(self.path("slice.ndjson")))
        self.assertEqual(m["swapped"]["sha256"], les.sha256_file(self.path("slice.string-as-nat.ndjson")))
        self.assertEqual(m["subject_pin"], "6b95af9")
        self.assertEqual(m["version"], "1.1.0")
        self.assertEqual(len(m["source_export_sha256"]), 64)
        self.assertEqual(len(m["roots_sha256"]), 64)
        self.assertEqual(len(s) + m["dropped_count"] + m["merged_count"], len(u))
        for c in m["changed"]:
            self.assertEqual(u[c["line"]].decode(), c["before"])

    @staticmethod
    def name_id(lines: list[bytes], dotted: str) -> int:
        names = decode_names(lines)
        return next(k for k, v in names.items() if v == dotted)

    @staticmethod
    def expr_children(o: dict[str, Any]) -> list[int]:
        tag = next(k for k in o if k != "ie")
        v = o[tag]
        return [v[k] for k in ("fn", "arg", "type", "body", "value", "struct") if isinstance(v, dict) and k in v]

    def test_swapped_slice_has_no_duplicates(self) -> None:
        _, s, _ = self.swapped()
        self.assertEqual(les.verify_lines(s, self.ROOTS)["duplicate_records"], 0)
        exprs = [les.dumps({k: v for k, v in json.loads(x).items() if k != "ie"}) for x in s if b'"ie"' in x]
        self.assertEqual(len(exprs), len(set(exprs)))

    def test_unswap_round_trip_identity(self) -> None:
        u, _, _ = self.swapped()
        rc, out, err = run_cli("unswap", "--swapped", self.path("slice.string-as-nat.ndjson"),
                               "--manifest", self.path("slice.string-as-nat.manifest.json"), "--out", self.path("back.ndjson"))
        self.assertEqual(rc, 0, err)
        with open(self.path("back.ndjson"), "rb") as a, open(self.path("slice.ndjson"), "rb") as b:
            self.assertEqual(a.read(), b.read())
        self.assertTrue(json.loads(out)["identical"])

    def test_unswap_refuses_a_tampered_file(self) -> None:
        self.swapped()
        p = self.path("slice.string-as-nat.ndjson")
        with open(p, "ab") as fh:
            fh.write(b'{"in":999,"str":{"pre":0,"str":"x"}}\n')
        rc, _, _ = run_cli("unswap", "--swapped", p, "--manifest", self.path("slice.string-as-nat.manifest.json"), "--out", self.path("back.ndjson"))
        self.assertEqual(rc, 1)

    def test_unswap_lines_detects_a_changed_line(self) -> None:
        _, s, m = self.swapped()
        line = next(c for c in m["changed"])
        gone = {d["line"] for d in m["dropped"]} | {d["line"] for d in m["merged"]}
        i = len([x for x in range(line["line"]) if x not in gone])
        self.assertEqual(s[i].decode(), line["after"])
        s2 = list(s)
        s2[i] = s2[i].replace(b'"0"', b'"1"') if b"natVal" in s2[i] else s2[i] + b" "
        with self.assertRaises(les.CheckFailed):
            les.unswap_lines(s2, m)

    def test_swap_subcommand_matches_slice_flag(self) -> None:
        _, s, _ = self.swapped()
        rp = self.path("roots.txt")
        rc, _, err = run_cli("swap", "--slice", self.path("slice.ndjson"), "--roots", rp, "--out", self.path("s2.ndjson"), "--manifest", self.path("m2.json"))
        self.assertEqual(rc, 0, err)
        self.assertEqual(les.read_lines(self.path("s2.ndjson")), s)

    def test_swap_merges_a_cascade_of_duplicates(self) -> None:
        # PM.Q's type K (∀ x : String, Prop) becomes K (∀ x : Nat, Prop), PM.P's type: the
        # const, the forallE and the app all become duplicates (three levels); "" becomes
        # natVal "0", already present, and so does its parent app.
        rc, err = self.slice_of(cascade(), CASCADE_ROOTS, swap=True)
        self.assertEqual(rc, 0, err)
        u = les.read_lines(self.path("slice.ndjson"))
        s = les.read_lines(self.path("slice.string-as-nat.ndjson"))
        with open(self.path("slice.string-as-nat.manifest.json")) as fh:
            m = json.load(fh)
        self.assertEqual(les.verify_lines(u, CASCADE_ROOTS)["duplicate_records"], 0)
        stats = les.verify_lines(s, CASCADE_ROOTS)
        self.assertEqual(stats["duplicate_records"], 0)
        self.assertTrue(all(stats["dense"].values()))
        self.assertEqual(m["merged_count"], 5)
        kinds = sorted(next(k for k in json.loads(d["record"]) if k != "ie") for d in m["merged"])
        self.assertEqual(kinds, ["app", "app", "const", "forallE", "strVal"])
        self.assertTrue(all(d["into"]["table"] == "e" for d in m["merged"]))
        # each merged record's swapped image is the record it was merged into
        by_id = {json.loads(x)["ie"]: x for x in s if b'"ie"' in x}
        for d in m["merged"]:
            self.assertIn(d["into"]["id"], by_id)
        d = decode(s)
        self.assertEqual(d["PM.Q"][1]["type"], d["PM.P"][1]["type"])
        self.assertEqual(d["PM.As"][1]["type"], d["PM.An"][1]["type"])
        self.assertEqual(len(s) + m["dropped_count"] + m["merged_count"], len(u))
        rc, _, err = run_cli("unswap", "--swapped", self.path("slice.string-as-nat.ndjson"),
                             "--manifest", self.path("slice.string-as-nat.manifest.json"), "--out", self.path("back.ndjson"))
        self.assertEqual(rc, 0, err)
        self.assertEqual(les.read_lines(self.path("back.ndjson")), u)

    def test_unswap_refuses_a_tampered_merge(self) -> None:
        self.assertEqual(self.slice_of(cascade(), CASCADE_ROOTS, swap=True)[0], 0)
        s = les.read_lines(self.path("slice.string-as-nat.ndjson"))
        with open(self.path("slice.string-as-nat.manifest.json")) as fh:
            m = json.load(fh)
        m2 = json.loads(json.dumps(m))
        m2["merged"].pop()
        with self.assertRaises(les.CheckFailed):
            les.unswap_lines(s, m2)
        m3 = json.loads(json.dumps(m))
        m3["dropped"].append(m3["merged"][0])
        with self.assertRaises(les.CheckFailed):
            les.unswap_lines(s, m3)

    def test_nonempty_literal_mapped_since_1_2_0(self) -> None:
        # 1.1.0 refused a kept String literal other than ""; 1.2.0 maps it (here the only one: to 0)
        rc, err = self.slice_of(mini(nth_literal="x"), self.ROOTS, swap=True)
        self.assertEqual(rc, 0, err)
        s = les.read_lines(self.path("slice.string-as-nat.ndjson"))
        with open(self.path("slice.string-as-nat.manifest.json")) as fh:
            m = json.load(fh)
        self.assertEqual(m["version"], "1.2.0")
        self.assertEqual(m["substitution"]["string_literals"], [{"from": "x", "to": "natVal 0", "records": 1}])
        self.assertEqual(decode(s)["PM.Pf.nth._f"][1]["value"], ("app", ("const", "PM.F.var", ()), ("natVal", "0")))
        rc, _, err = run_cli("unswap", "--swapped", self.path("slice.string-as-nat.ndjson"),
                             "--manifest", self.path("slice.string-as-nat.manifest.json"), "--out", self.path("back.ndjson"))
        self.assertEqual(rc, 0, err)
        self.assertEqual(les.read_lines(self.path("back.ndjson")), les.read_lines(self.path("slice.ndjson")))

    def test_no_string_in_slice(self) -> None:
        rc, err = self.slice_of(mini(), ["PM.t_nat"], swap=True)
        self.assertEqual(rc, 1)
        self.assertIn("nothing to swap", err)


class TestSwapWidened(Fixture):
    """1.2.0: String.decEq -> Nat.decEq and every String literal -> a distinct Nat literal."""

    def swap_atoms(self, **kw: Any) -> tuple[int, str, list[str]]:
        b, roots = atoms(**kw)
        rc, err = self.slice_of(b, roots, swap=True)
        return rc, err, roots

    def outputs(self) -> tuple[list[bytes], list[bytes], dict[str, Any]]:
        u = les.read_lines(self.path("slice.ndjson"))
        s = les.read_lines(self.path("slice.string-as-nat.ndjson"))
        with open(self.path("slice.string-as-nat.manifest.json")) as fh:
            return u, s, json.load(fh)

    def round_trip(self) -> None:
        rc, out, err = run_cli("unswap", "--swapped", self.path("slice.string-as-nat.ndjson"),
                               "--manifest", self.path("slice.string-as-nat.manifest.json"), "--out", self.path("back.ndjson"))
        self.assertEqual(rc, 0, err)
        self.assertTrue(json.loads(out)["identical"])
        with open(self.path("back.ndjson"), "rb") as a, open(self.path("slice.ndjson"), "rb") as b:
            self.assertEqual(a.read(), b.read())

    def test_dec_eq_and_literals_swapped(self) -> None:
        rc, err, roots = self.swap_atoms()
        self.assertEqual(rc, 0, err)
        u, s, m = self.outputs()
        d = decode(s)
        for gone in ("String", "String.decEq", "String.decEq.aux", "String.ofList", "Char", "List"):
            self.assertNotIn(gone, d)
        self.assertIn("Nat.decEq", d)
        self.assertNotIn(b"strVal", b"".join(s))
        nat = ("const", "Nat", ())
        self.assertEqual(d["PM.decAtoms"][1]["value"], ("const", "Nat.decEq", ()))
        self.assertEqual(d["PM.decAtoms"][1]["type"][3], nat)
        var = ("const", "PM.F.var", ())
        self.assertEqual([d[f"PM.atom{i}"][1]["value"] for i in range(3)],
                         [("app", var, ("natVal", str(i))) for i in range(3)])
        self.assertEqual(d["PM.dec01"][1]["value"], ("app", ("app", ("const", "Nat.decEq", ()), ("natVal", "0")), ("natVal", "1")))
        stats = les.verify_lines(s, roots)
        self.assertTrue(stats["closure_equals_file"])
        self.assertEqual(stats["duplicate_records"], 0)
        self.assertTrue(all(stats["dense"].values()))
        self.assertEqual(m["version"], "1.2.0")
        self.assertEqual(m["released"], "2026-12-03")
        sub = m["substitution"]
        self.assertEqual(sub["constants"], [{"from": "String", "to": "Nat", "records": 1},
                                            {"from": "String.decEq", "to": "Nat.decEq", "records": 1}])
        self.assertEqual(sub["string_literals"], [{"from": "", "to": "natVal 0", "records": 1},
                                                  {"from": "p", "to": "natVal 1", "records": 1},
                                                  {"from": "q", "to": "natVal 2", "records": 1}])
        self.assertIn("sorted by Unicode code point", sub["string_literal_rule"])
        self.assertIn("up to binder names", sub["constant_rule"])
        self.assertEqual(m["declarations_changed"], ["PM.F.var", "PM.F.rec", "PM.atom0", "PM.atom1", "PM.atom2", "PM.decAtoms", "PM.dec01"])
        self.assertTrue({"String", "String.decEq", "String.decEq.aux"} <= set(m["declarations_dropped"]))
        self.assertNotIn("Nat.decEq", m["declarations_dropped"])
        # the swap makes PM.decAtoms's Decidable (Eq Nat x y) the same record as Nat.decEq's: merged
        self.assertGreaterEqual(m["merged_count"], 2)
        self.assertEqual(len(s) + m["dropped_count"] + m["merged_count"], len(u))
        self.round_trip()

    def test_literal_mapped_onto_an_existing_nat_literal(self) -> None:
        # "p" becomes natVal "1", which PM.one already has: before it (the swapped "p" is merged into
        # it) or after it (it is merged into the swapped "p"); unswap is exact either way
        for where in ("before", "after"):
            with self.subTest(nat_one=where):
                rc, err, roots = self.swap_atoms(nat_one=where)
                self.assertEqual(rc, 0, err)
                u, s, m = self.outputs()
                kinds = [next(k for k in json.loads(x["record"]) if k != "ie") for x in m["merged"]]
                self.assertIn("natVal" if where == "after" else "strVal", kinds)
                stats = les.verify_lines(s, roots)
                self.assertEqual(stats["duplicate_records"], 0)
                d = decode(s)
                self.assertEqual(d["PM.one"][1]["value"], ("natVal", "1"))
                self.assertEqual(d["PM.atom1"][1]["value"], ("app", ("const", "PM.F.var", ()), ("natVal", "1")))
                self.round_trip()

    def test_literals_sorted_from_zero_without_empty(self) -> None:
        b, _ = atoms(literals=("q", "p", "pq"))
        roots = ["PM.atom0", "PM.atom1", "PM.atom2"]
        rc, err = self.slice_of(b, roots, swap=True)
        self.assertEqual(rc, 0, err)
        _, s, m = self.outputs()
        self.assertEqual([(x["from"], x["to"]) for x in m["substitution"]["string_literals"]],
                         [("p", "natVal 0"), ("pq", "natVal 1"), ("q", "natVal 2")])
        # String.decEq is not reached: only String -> Nat is applied
        self.assertEqual(m["substitution"]["constants"], [{"from": "String", "to": "Nat", "records": 1}])
        self.assertEqual(m["version"], "1.2.0")
        d = decode(s)
        self.assertEqual([d[f"PM.atom{i}"][1]["value"][2] for i in range(3)], [("natVal", "2"), ("natVal", "0"), ("natVal", "1")])
        self.round_trip()

    def test_missing_target_refused(self) -> None:
        rc, err, _ = self.swap_atoms(target="absent")
        self.assertEqual(rc, 1)
        self.assertIn("the swapped closure needs String.decEq, which the swap maps to Nat.decEq, "
                      "but Nat.decEq is not declared in the slice", err)
        self.assertFalse(os.path.exists(self.path("slice.string-as-nat.ndjson")))

    def test_target_not_needed_when_source_unreached(self) -> None:
        # the first subject's case: no String.decEq in the swapped closure, no Nat.decEq in the slice
        b, _ = atoms(literals=("",), target="absent")
        rc, err = self.slice_of(b, ["PM.atom0"], swap=True)
        self.assertEqual(rc, 0, err)
        _, _, m = self.outputs()
        self.assertEqual(m["version"], "1.1.0")
        self.assertEqual(m["substitution"], {"constant": {"from": "String", "to": "Nat"}, "string_literal": {"from": "", "to": "natVal 0"}})
        self.round_trip()

    def test_target_with_another_type_refused(self) -> None:
        rc, err, _ = self.swap_atoms(target="wrong-type")
        self.assertEqual(rc, 1)
        self.assertIn("Nat.decEq's type is not String.decEq's type with String read as Nat, String.decEq read as Nat.decEq", err)

    def test_target_with_level_parameters_refused(self) -> None:
        rc, err, _ = self.swap_atoms(target="level-param")
        self.assertEqual(rc, 1)
        self.assertIn("String.decEq or Nat.decEq has level parameters (0, 1)", err)

    def test_source_with_universe_arguments_refused(self) -> None:
        rc, err, _ = self.swap_atoms(bad_universe=True)
        self.assertEqual(rc, 1)
        self.assertIn("String.decEq with universe arguments", err)

    def test_swap_subcommand_and_tampered_manifest(self) -> None:
        rc, err, roots = self.swap_atoms()
        self.assertEqual(rc, 0, err)
        _, s, m = self.outputs()
        rc, _, err = run_cli("swap", "--slice", self.path("slice.ndjson"), "--roots", self.path("roots.txt"),
                             "--out", self.path("s2.ndjson"), "--manifest", self.path("m2.json"))
        self.assertEqual(rc, 0, err)
        self.assertEqual(les.read_lines(self.path("s2.ndjson")), s)
        lit = next(c for c in m["changed"] if '"natVal":"1"' in c["after"] and "strVal" in c["before"])
        m2 = json.loads(json.dumps(m))
        for c in m2["changed"]:
            if c["line"] == lit["line"]:
                c["before"] = c["before"].replace('"p"', '"r"')
        self.assertNotEqual(les.unswap_lines(s, m2), les.unswap_lines(s, m))  # the manifest is what restores "p"
        s2 = [x.replace(b'"natVal":"1"', b'"natVal":"9"') for x in s]
        with self.assertRaises(les.CheckFailed):
            les.unswap_lines(s2, m)


class TestFormat110Unchanged(unittest.TestCase):
    """On inputs 1.1.0 accepted, 1.2.0's outputs are 1.1.0's, byte for byte (golden values)."""

    def test_golden_fixture_outputs(self) -> None:
        cases = [("mini-2roots", mini(), ["PM.t_uses_nth", "PM.t_imp"]), ("mini-imp", mini(), ["PM.t_imp"]),
                 ("cascade", cascade(), CASCADE_ROOTS)]

        def h(lines: list[bytes]) -> str:
            return hashlib.sha256(b"".join(x + b"\n" for x in lines)).hexdigest()

        for name, b, roots in cases:
            with self.subTest(fixture=name):
                src = b.data().rstrip(b"\n").split(b"\n")
                g = les.Graph.build(enumerate(src))
                kept, seen = les.closure(g, roots)
                out, _ = les.build_output(g, les.source_from_lines(src), kept, seen)
                u = [x.encode("utf-8") for _, x in out]
                s, m = les.swap_lines(u, roots, GOLDEN_INFO)
                self.assertEqual(m["version"], "1.1.0")
                self.assertEqual(m["released"], "2026-11-28")
                got = (h(u), h(s), hashlib.sha256(les.dumps(m).encode("utf-8")).hexdigest())
                self.assertEqual(got, GOLDEN_1_1_0[name])


class TestHashCons(unittest.TestCase):
    def test_one_pass_reaches_the_fixpoint(self) -> None:
        meta = les.dumps(META)
        out = [
            (0, meta),
            (1, '{"ie":0,"natVal":"0"}'),
            (2, '{"ie":1,"natVal":"0"}'),  # duplicate of e0
            (3, '{"app":{"arg":1,"fn":0},"ie":2}'),  # becomes app(e0, e0)
            (4, '{"app":{"arg":0,"fn":0},"ie":3}'),  # duplicate of the rewritten e2
            (5, '{"app":{"arg":3,"fn":2},"ie":4}'),  # becomes app(e2', e2'); new content
            (6, '{"in":1,"str":{"pre":0,"str":"a"}}'),
            (7, '{"in":2,"str":{"pre":0,"str":"a"}}'),  # duplicate name
            (8, '{"il":1,"param":2}'),  # becomes param 1
            (9, '{"il":2,"param":1}'),  # duplicate of the rewritten l1
            (10, '{"axiom":{"isUnsafe":false,"levelParams":[2],"name":1,"type":4}}'),
        ]
        kept, merged = les.hash_cons(out)
        self.assertEqual(merged, {2: ("e", 0), 4: ("e", 1), 7: ("n", 1), 9: ("l", 1)})
        self.assertEqual(
            [t for _, t in kept],
            [
                meta,
                '{"ie":0,"natVal":"0"}',
                '{"app":{"arg":0,"fn":0},"ie":1}',
                '{"app":{"arg":1,"fn":1},"ie":2}',
                '{"in":1,"str":{"pre":0,"str":"a"}}',
                '{"il":1,"param":1}',
                '{"axiom":{"isUnsafe":false,"levelParams":[1],"name":1,"type":2}}',
            ],
        )
        self.assertEqual([line for line, _ in kept], [0, 1, 3, 5, 6, 8, 10])

    def test_nothing_to_merge_is_the_identity(self) -> None:
        lines = mini().data().rstrip(b"\n").split(b"\n")
        out = [(i, x.decode()) for i, x in enumerate(lines)]
        kept, merged = les.hash_cons(out)
        self.assertEqual(merged, {})
        self.assertEqual(kept, out)


class TestCli(unittest.TestCase):
    def test_version(self) -> None:
        r = subprocess.run([sys.executable, TOOL, "--version"], capture_output=True, text=True, check=False)
        self.assertEqual(r.returncode, 0)
        self.assertIn("1.2.0 (released 2026-12-03)", r.stdout)

    def test_help(self) -> None:
        r = subprocess.run([sys.executable, TOOL, "--help"], capture_output=True, text=True, check=False)
        self.assertEqual(r.returncode, 0)
        for word in ("slice", "swap", "unswap", "verify", "closure"):
            self.assertIn(word, r.stdout)

    def test_usage_error_is_2(self) -> None:
        r = subprocess.run([sys.executable, TOOL, "slice"], capture_output=True, text=True, check=False)
        self.assertEqual(r.returncode, 2)

    def test_log_lines_carry_iso_timestamps_and_levels(self) -> None:
        r = subprocess.run([sys.executable, TOOL, "verify", "--file", "/nonexistent/x.ndjson"], capture_output=True, text=True, check=False)
        self.assertEqual(r.returncode, 2)
        first = r.stderr.splitlines()[0]
        stamp, level = first.split(" ")[:2]
        self.assertTrue(stamp.endswith("Z") and "T" in stamp, first)
        self.assertEqual(level, "ERROR")

    def test_no_regular_expressions_in_the_tool(self) -> None:
        with open(TOOL, encoding="utf-8") as fh:
            src = fh.read()
        self.assertNotIn("import re", src)


if __name__ == "__main__":
    unittest.main()
