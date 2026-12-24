#!/usr/bin/env python3
# SPDX-License-Identifier: MIT OR Apache-2.0
# ruff: noqa: E701, E702, E731, E501  # reason: a test program, written densely
"""axiom_mutants.py 0.3.0 (2026-12-23; 0.3.0: each file is written as lean4export writes, by as_exporter.py, so that a refusal is about the change and not about the writing; 0.2.0: the malformed ones counted apart, in the line of each record and at the end): a fixed set of changes, each at one place, of an axiom, a quotient constant, or the types and rules of Iff, Eq and Nonempty in files that get a yes: does
`proved-core verify` say yes to one?

    python3 -I axiom_mutants.py PROVED-CORE WORKDIR FILE.ndjson...

It prints the count of all files, wants at least one changed file for each, and ends with exit code 1 when any
answer to a changed file is neither a reject (exit 1) nor a decline (2), nor, for a changed kind of quotient record, malformed input (3): the reader takes a record of the kind "x"
for no export at all. Those are counted apart: they show that the reader refuses, and nothing about the check. The control: the unchanged term written out once more
gets a yes each time.
"""
import json, subprocess, sys, copy
from collections import Counter
from pathlib import Path
sys.dont_write_bytecode = True; sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools" / "verify-bytes"))
from as_exporter import rewrite  # noqa: E402  # reason: the path is set the line above
pc, out = sys.argv[1], Path(sys.argv[2]); out.mkdir(exist_ok=True, parents=True); tried = looks = 0; answers = Counter()
def tables(lines):
    N, L, E = {0: ()}, {0: "0"}, {}
    for x in lines:
        if "in" in x:
            k = "str" if "str" in x else "num"; N[x["in"]] = N[x[k]["pre"]] + (x[k].get("str", x[k].get("i")),)
        elif "il" in x:
            if "param" in x: L[x["il"]] = ("P", x["param"])
            elif "succ" in x: L[x["il"]] = ("S", x["succ"])
            else:
                k = "max" if "max" in x else "imax"; L[x["il"]] = (k, *x[k])
        elif "ie" in x: E[x["ie"]] = x
    return N, L, E
def tree(T, i):
    N, L, E = T; x = E[i]
    if "bvar" in x: return ["b", x["bvar"]]
    if "sort" in x: return ["s", x["sort"]]
    if "const" in x: return ["c", x["const"]["name"], list(x["const"]["us"])]
    if "app" in x: return ["a", tree(T, x["app"]["fn"]), tree(T, x["app"]["arg"])]
    k = "lam" if "lam" in x else "forallE"
    return [k, tree(T, x[k]["type"]), tree(T, x[k]["body"])]
def places(t, pre=()):
    yield pre
    if t[0] in ("a", "lam", "forallE"):
        yield from places(t[1], pre + (1,)); yield from places(t[2], pre + (2,))
def get(t, p):
    for i in p: t = t[i]
    return t
def put(t, p, n):
    if not p: return n
    t = copy.deepcopy(t); q = t
    for i in p[:-1]: q = q[i]
    q[p[-1]] = n; return t
def changes(t, levels, consts):
    for p in places(t):
        x = get(t, p)
        if x[0] == "b":
            for j in range(0, 8):
                if j != x[1]: yield put(t, p, ["b", j])
        elif x[0] == "s":
            for l in levels:
                if l != x[1]: yield put(t, p, ["s", l])
        elif x[0] == "c":
            for i, u in enumerate(x[2]):
                for l in levels:
                    if l != u: yield put(t, p, ["c", x[1], x[2][:i] + [l] + x[2][i+1:]])
            for c in consts:
                if c != x[1]: yield put(t, p, ["c", c, x[2]])
        elif x[0] == "a":
            yield put(t, p, ["a", x[2], x[1]]); yield put(t, p, x[1]); yield put(t, p, x[2])
            if x[1][0] == "a": yield put(t, p, ["a", ["a", x[1][1], x[2]], x[1][2]])
        else:
            yield put(t, p, [{"lam": "forallE", "forallE": "lam"}[x[0]], x[1], x[2]]); yield put(t, p, x[2]); yield put(t, p, x[1])
            yield put(t, p, [x[0], x[2], x[1]])
        yield put(t, p, ["a", ["lam", ["s", 0], ["b", 0]], x])
def emit(t, new, nxt):
    if t[0] == "b": y = {"bvar": t[1]}
    elif t[0] == "s": y = {"sort": t[1]}
    elif t[0] == "c": y = {"const": {"name": t[1], "us": t[2]}}
    elif t[0] == "a": y = {"app": {"fn": emit(t[1], new, nxt), "arg": emit(t[2], new, nxt)}}
    else: y = {t[0]: {"binderInfo": "default", "name": 1, "type": emit(t[1], new, nxt), "body": emit(t[2], new, nxt)}}
    i = nxt[0]; nxt[0] += 1; new.append({"ie": i, **y}); return i
def shift(x, at, k):
    x = copy.deepcopy(x); f = lambda i: i + k if i >= at else i
    if "ie" in x:
        x["ie"] = f(x["ie"])
        if "app" in x: x["app"] = {a: f(b) for a, b in x["app"].items()}
        for q in ("lam", "forallE"):
            if q in x: x[q]["type"], x[q]["body"] = f(x[q]["type"]), f(x[q]["body"])
        return x
    def go(y):
        if isinstance(y, dict): return {a: (f(b) if a in ("type", "value", "rhs") and isinstance(b, int) else go(b)) for a, b in y.items()}
        return [go(b) for b in y] if isinstance(y, list) else y
    return go(x)
def ask(lines):
    f = out / "m.ndjson"; f.write_text(rewrite("".join(json.dumps(x) + "\n" for x in lines)), encoding="utf-8", newline="")
    p = subprocess.run([pc, "verify", str(f)], capture_output=True, text=True, timeout=60)
    return p.returncode, p.stdout.split("\n")[0]
def places_of(z, kind):
    return [(z[kind], "type")] if kind != "inductive" else [(c, "type") for g in ("types", "ctors", "recs") for c in z[kind][g]] + [(r, "rhs") for q in z[kind]["recs"] for r in q["rules"]]
for path in sys.argv[3:]:
    lines = [json.loads(x) for x in Path(path).read_text().split("\n") if x]
    rc, first = ask(lines); print("RIGHT", Path(path).name, rc, first[:150])
    assert rc == 0
    T = tables(lines); N, L, E = T
    consts = [n for n, s in N.items() if s in (("Quot",), ("Quot", "mk"), ("Quot", "lift"), ("Eq",), ("Iff",), ("Nonempty",))]
    for at, x in enumerate(lines):
        kind = next((k for k in ("axiom", "quot", "inductive") if k in x), None)
        if not kind: continue
        recs = places_of(x, kind)
        nm = ".".join(map(str, N[(recs[0][0])["name"]]))
        if kind == "inductive" and nm not in ("Iff", "Eq", "Nonempty"): continue
        before = tables(lines[:at])
        levels, cs = list(before[1]), [c for c in consts if c in before[0]]
        res, yes = Counter(), []
        nE = 1 + max([y["ie"] for y in lines[:at] if "ie" in y], default=-1)
        def variant(edit, new=()):
            z = copy.deepcopy(x); edit(z)
            r = ask(lines[:at] + list(new) + [z] + [shift(y, nE, len(new)) for y in lines[at+1:]])
            res[r[0]] += 1; return r
        same = 0
        for j, (rec, field) in enumerate(recs):
            old = tree(T, rec[field])
            # control: the same tree written out again is a yes
            new, nxt = [], [nE]; i = emit(old, new, nxt)
            r = variant(lambda z: places_of(z, kind)[j][0].__setitem__(field, i), new); assert r[0] == 0, r; res[0] -= 1; same += 1
            for t in changes(old, levels, cs):
                if t == old: continue
                new, nxt = [], [nE]; i = emit(t, new, nxt)
                r = variant(lambda z: places_of(z, kind)[j][0].__setitem__(field, i), new)
                if r[0] not in (1, 2): yes.append((j, field, json.dumps(t)[:300], r))
        if kind != "inductive":
            lp = x[kind]["levelParams"]; every = [n for n in before[0] if n and len(N[n]) == 1][:6]
            for w in [lp[::-1], lp[:-1], lp + lp[:1], lp + every[:1], *[[a] for a in every], *[[a, b] for a in every for b in every], []]:
                if w != lp:
                    r = variant(lambda z: z[kind].__setitem__("levelParams", w))
                    if r[0] not in (1, 2): yes.append(("lparams", [N[a] for a in w], r))
            for n in before[0]:
                if n != x[kind]["name"]:
                    r = variant(lambda z: z[kind].__setitem__("name", n))
                    if r[0] not in (1, 2): yes.append(("name", N[n], r))
            if kind == "axiom":
                r = variant(lambda z: z[kind].__setitem__("isUnsafe", True))
                if r[0] not in (1, 2): yes.append(("unsafe", r))
            else:
                for k in ("type", "ctor", "lift", "ind", "x"):
                    if k != x[kind]["kind"]:
                        r = variant(lambda z: z[kind].__setitem__("kind", k))
                        if r[0] not in (1, 2, 3): yes.append(("kind", k, r))
        print("MUT", Path(path).name, kind, nm, "controls", same, "rejected", res[1], "declined", res[2], "malformed", res[3], "| none of these, or malformed where that is not expected:", len(yes))
        for y in yes[:12]: print("   LOOK", y)
        tried += sum(res.values()); looks += len(yes); answers.update(res)
        if not sum(res.values()): sys.exit("nothing tried")
        sys.stdout.flush()
print(f"RESULT axiom-mutants {'pass' if tried and not looks else 'FAIL'} {tried} trials of single changes, counting repeated inputs: {answers[1]} rejected, {answers[2]} declined, {answers[3]} malformed input (a quotient record of another kind); {looks} with another answer; {answers[0]} with a yes")
sys.exit(0 if tried and not looks else 1)
