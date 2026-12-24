#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""structure_files.py 0.3.0 (Apache-2.0 only: the type `Nat` of arithmetic-wrong is restated from Lean's own library, Apache-2.0; the rest is ours. 2026-12-24; 0.3.0: stmt-*, all-*): files with a recursive structure and projections of it, right ones and wrong ones.

    python3 -I structure_files.py OUTDIR

From recursive-structure.ndjson (an export; its source is RecursiveStructure.lean), a structure W with the fields a and w, w recursive:
  rs-right           as it is
  rs-wrong-type      W.a, which is fun s => s.0, with the type of `other` (W -> N) in place of its own, and nothing after it: false. A reader that writes another term of that type for s.0 makes it a yes about something else
  rs-not-recursive   the record of W says "isRec":false, which is wrong; nothing compares it, and no clause of the specification uses it
  rs-indices         the record of W says "numIndices":1, which is wrong. The check compares it with nothing and no clause uses it, but the reader does not take W for a structure then, and declines
  rs-rec-is-proj     and the theorem forall (s : W) (P : A -> Prop), P s.0 -> P (R s) by fun s P h => h, where A is the type of the field a and R s is W.rec (fun _ => A) (fun a w ih => a) s. It is true. Lean's kernel does not
                     take h for a proof: the recursor of a recursive structure does not reduce at a variable. The program checks what is written for s.0, which is R s
  stmt-needs-rec-is-proj  forall (s : W) (F : A -> Type) (x : F s.0) (Q : F (R s) -> Prop), Q x -> Q x, by fun ... h => h: Lean refuses the STATEMENT, because Q x is well typed only if s.0 is R s
  stmt-control       the same with Q : F s.0 -> Prop
  all-recursor       the list "all" of W's recursor is empty: Lean's kernel never reads it, and Lean's program for export files compares it
  all-type           the list "all" of the type W names N and not W: that program makes the block from this list
Made by hand, written as the exporter writes:
  arithmetic-wrong   Nat with its two constructors, Nat.add := fun a b => a, Nat.mul := fun a b => a, and big : Nat := 1000. Everything in it is well typed. The short term for 1000 is not 1000 there
"""
import json
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
out = Path(sys.argv[1])
out.mkdir(parents=True, exist_ok=True)


def put(name: str, lines: list[str]) -> None:
    (out / f"{name}.ndjson").write_text("".join(x + "\n" for x in lines), encoding="utf-8")


def once(s: str, a: str, b: str) -> str:
    if s.count(a) != 1:
        raise SystemExit(f"structure_files: {a!r} {s.count(a)} times in a line")
    return s.replace(a, b)


L = (here / "recursive-structure.ndjson").read_text(encoding="utf-8").splitlines()
put("rs-right", L)
defs = [i for i, x in enumerate(L) if x.startswith('{"def"')]
other, wa = json.loads(L[defs[0]])["def"], json.loads(L[defs[1]])["def"]
put("rs-wrong-type", [*L[: defs[1]], once(L[defs[1]], f'"type":{wa["type"]},', f'"type":{other["type"]},')])
w = next(i for i, x in enumerate(L) if '"isRec":true' in x and '"numFields":2' in x)
put("rs-not-recursive", [*L[:w], once(L[w], '"isRec":true', '"isRec":false'), *L[w + 1 :]])
head, types = L[w].split('"types":')
put("rs-indices", [*L[:w], head + '"types":' + once(types, '"numIndices":0', '"numIndices":1'), *L[w + 1 :]])

# s.0 is term 75 with s for variable 0; W 42 (constant), A 41 is its field's type under a binder
R: list[str] = []
top = 0
made: dict[str, int] = {}


def start() -> None:
    """Begin another file: the export as it is."""
    global top
    R[:] = L
    top = max(json.loads(x)["ie"] for x in L[1:] if '"ie"' in x)
    made.clear()
    for x in map(json.loads, L[1:]):
        if "ie" in x:
            made[json.dumps({k: v for k, v in x.items() if k != "ie"}, sort_keys=True, separators=(",", ":"))] = x["ie"]


start()


def add(kind: str, payload: object) -> int:
    global top
    k = json.dumps({kind: payload}, sort_keys=True, separators=(",", ":"))
    if k not in made:
        top += 1
        made[k] = top
        R.append(json.dumps({"ie": top, kind: payload}, sort_keys=True, separators=(",", ":")))
    return made[k]


name_of = {}
for x in map(json.loads, L[1:]):
    if "in" in x:
        k = "str" if "str" in x else "num"
        name_of[(x[k]["pre"], str(x[k].get("str", x[k].get("i"))))] = x["in"]
E_, N_, W_ = name_of[(0, "E")], name_of[(0, "N")], name_of[(0, "W")]


def rc(n: int, *us: int) -> int:
    return add("const", {"name": n, "us": list(us)})


def rv(i: int) -> int:
    return add("bvar", i)


def ra(f: int, *xs: int) -> int:
    for x in xs:
        f = add("app", {"fn": f, "arg": x})
    return f


def rb(kind: str, *ts: int) -> int:
    *ds, b = ts
    for d in reversed(ds):
        b = add(kind, {"binderInfo": "default", "name": name_of[(0, "x")], "type": d, "body": b})
    return b


def parts() -> tuple[int, int, int, int]:
    """A, the type of the field a; Prop; W; and R, without its last argument."""
    ty = rb("forallE", rb("forallE", rc(E_), rc(N_)), rc(N_))
    p, wt = add("sort", 0), rc(W_)
    return ty, p, wt, ra(rc(name_of[(W_, "rec")], 1), rb("lam", wt, ty), rb("lam", ty, rb("forallE", rc(E_), wt), rb("forallE", rc(E_), ty), rv(2)))


def s_dot_0(i: int) -> int:
    return add("proj", {"idx": 0, "struct": rv(i), "typeName": W_})


tyA, prop, con_w, rec_at = parts()
pred = rb("forallE", tyA, prop)
s0 = s_dot_0(1)
stmt = rb("forallE", con_w, pred, ra(rv(0), s0), ra(rv(1), ra(rec_at, rv(2))))
proof = rb("lam", con_w, pred, ra(rv(0), s0), rv(0))
R.append(f'{{"in":{max(name_of.values()) + 1},"str":{{"pre":0,"str":"rec_is_proj"}}}}')
nn = max(name_of.values()) + 1
R.append(json.dumps({"thm": {"all": [nn], "levelParams": [], "name": nn, "type": stmt, "value": proof}}, sort_keys=True, separators=(",", ":")))
put("rs-rec-is-proj", R)

for stmt_name in ("stmt-needs-rec-is-proj", "stmt-control"):
    start()
    tyA, prop, con_w, rec_at = parts()
    fam = rb("forallE", tyA, add("sort", 1))
    q_dom = ra(rv(1), ra(rec_at, rv(2)) if stmt_name != "stmt-control" else s_dot_0(2))
    ds = (con_w, fam, ra(rv(0), s_dot_0(1)), rb("forallE", q_dom, prop), ra(rv(0), rv(1)))
    stmt, proof = rb("forallE", *ds, ra(rv(1), rv(2))), rb("lam", *ds, rv(0))
    R.append(f'{{"in":{nn},"str":{{"pre":0,"str":"stmt"}}}}')
    R.append(json.dumps({"thm": {"all": [nn], "levelParams": [], "name": nn, "type": stmt, "value": proof}}, sort_keys=True, separators=(",", ":")))
    put(stmt_name, R)

for all_name, part, value in (("all-recursor", "recs", []), ("all-type", "types", [N_])):
    block_w = json.loads(L[w])
    block_w["inductive"][part][0]["all"] = value
    put(all_name, [*L[:w], json.dumps(block_w, sort_keys=True, separators=(",", ":"), ensure_ascii=False), *L[w + 1 :]])

# names 1 Nat, 2 zero, 3 succ, 4 rec, 5 add, 6 mul, 7 big, 8 u, 9 x; levels 1 = 1, 2 = u
names = [(0, "Nat"), (1, "zero"), (1, "succ"), (1, "rec"), (1, "add"), (1, "mul"), (0, "big"), (0, "u"), (0, "x")]
A = [L[0]]
A += [f'{{"in":{i + 1},"str":{{"pre":{p},"str":"{s}"}}}}' for i, (p, s) in enumerate(names)]
A += ['{"il":1,"succ":0}', '{"il":2,"param":8}']
terms: list[str] = []


def term(kind: str, payload: object) -> int:
    k = json.dumps({kind: payload}, sort_keys=True, separators=(",", ":"))
    if k not in terms:
        terms.append(k)
        A.append(json.dumps({"ie": len(terms) - 1, kind: payload}, sort_keys=True, separators=(",", ":")))
    return terms.index(k)


def const(n: int, us: list[int] | None = None) -> int:
    return term("const", {"name": n, "us": us or []})


def app(f: int, *xs: int) -> int:
    for x in xs:
        f = term("app", {"fn": f, "arg": x})
    return f


def bind(kind: str, t: int, b: int) -> int:
    return term(kind, {"binderInfo": "default", "name": 9, "type": t, "body": b})


def pi(t: int, b: int) -> int:
    return bind("forallE", t, b)


def lam(t: int, b: int) -> int:
    return bind("lam", t, b)


def var(i: int) -> int:
    return term("bvar", i)


typ, nat, zero, succ = term("sort", 1), const(1), const(2), const(3)
motive = pi(nat, term("sort", 2))
base = app(var(0), zero)
step = pi(nat, pi(app(var(2), var(0)), app(var(3), app(succ, var(1)))))
rec_type = pi(motive, pi(base, pi(step, pi(nat, app(var(3), var(0))))))
rule_zero = lam(motive, lam(base, lam(step, var(1))))
rule_succ = lam(motive, lam(base, lam(step, lam(nat, app(var(1), var(0), app(const(4, [2]), var(3), var(2), var(1), var(0)))))))
one = {"isUnsafe": False, "levelParams": []}
block = {
    "ctors": [
        {**one, "cidx": 0, "induct": 1, "name": 2, "numFields": 0, "numParams": 0, "type": nat},
        {**one, "cidx": 1, "induct": 1, "name": 3, "numFields": 1, "numParams": 0, "type": pi(nat, nat)},
    ],
    "recs": [
        {
            "all": [1], "isUnsafe": False, "k": False, "levelParams": [8], "name": 4, "numIndices": 0, "numMinors": 2, "numMotives": 1, "numParams": 0, "type": rec_type,
            "rules": [{"ctor": 2, "nfields": 0, "rhs": rule_zero}, {"ctor": 3, "nfields": 1, "rhs": rule_succ}],
        }
    ],
    "types": [{**one, "all": [1], "ctors": [2, 3], "isRec": True, "isReflexive": False, "name": 1, "numIndices": 0, "numNested": 0, "numParams": 0, "type": typ}],
}


def record(kind: str, payload: object) -> None:
    A.append(json.dumps({kind: payload}, sort_keys=True, separators=(",", ":")))


def defn(n: int, t: int, v: int) -> None:
    record("def", {"all": [n], "hints": "abbrev", "levelParams": [], "name": n, "safety": "safe", "type": t, "value": v})


record("inductive", block)
for op in (5, 6):
    defn(op, pi(nat, pi(nat, nat)), lam(nat, lam(nat, var(1))))
defn(7, nat, term("natVal", "1000"))
put("arithmetic-wrong", A)
