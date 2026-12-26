#!/usr/bin/env python3
# SPDX-License-Identifier: MIT OR Apache-2.0
"""shape_files.py 0.3.3 (2026-12-25; 0.3.3: the opaque constant gets a yes; 0.3.2: the helpers can be imported, and take fields and an axiom's level parameters, for propext_files.py; the files are the same): small export files for `proved-core verify`.

    python3 -I shape_files.py OUTDIR

Writes, with what `verify` must do with each (OUTDIR/expected.tsv: name, exit code, bound, a text its output must hold):
  pempty, never-param     inductive types without constructors, with a level parameter and with a parameter: both named in the yes
  two, two-refute         inductive Two : Type | a | b, with the identity theorem idp, and with a proof that a = b implies every proposition: yes
  two-bad                 the same with a false proof of `forall P : Two -> Prop, P a -> P b` (a = b): no
  two-rec-into-prop-only  the same type with a recursor that eliminates into Prop only, not the one Lean generates: no
  eq-always-true          a type called Eq that is always true, `inductive Eq (a b : A) : Prop | refl : Eq a b`, and with it a theorem
                          Eq Two a b: yes, for nothing false is in it, and the yes says that the file has no equality (0.2.0)
  same                    a type of the shape of Lean's Eq called Same, and Same Two a a by refl: yes, and it names Same
  same-bad                the same with Same Two a b by refl: no
  prop-two-eq             (0.3.0) inductive Two : Prop | a | b, that Same, and the theorem Same Two a b by refl: yes, rightly (in a proposition
                          any two terms are equal), and the yes must say that it speaks of types that are never propositions. Its twin
                          with a data type is same-bad: the same theorem and proof, rejected
  prop-two-leibniz        (0.3.0) the same Two : Prop with no equality in the file, and forall P : Two -> Prop, P a -> P b by the identity: yes,
                          with the same words. Its twin with a data type is two-bad, rejected
  axiom                   a file with an axiom that is not Lean's: declined
  opaque                  (0.3.3) an opaque constant: yes, and a line that names it (until proved-core 0.18.0: declined)
  header-only             a header and nothing else: yes to 0 records
  zero-bytes, no-header   an empty file, and one whose first line is a declaration: malformed
  version-99, version-none, version-twice   a header with another format version, with none, with two: declined
  version-spaced          (0.3.0) the version "3. 1.0": declined, as another version
  version-elsewhere       (0.3.0) the version 3.1.0 stated for the exporter only, at meta.exporter.format.version: declined
  version-key-twice, format-key-twice   (0.3.0) a header with a member of that name twice: declined
  version-number          (0.3.0) a version that is a number: declined
  cut-at-line-end         a file of two theorems cut after the first: yes, to 1 theorem, and the output says how to notice
  unknown-key, unknown-record   malformed
Standard library only.
"""
import json
import sys
from pathlib import Path

out = Path(sys.argv[1])
out.mkdir(exist_ok=True, parents=True)
rows = []
META = {"meta": {"exporter": {"name": "handcrafted", "version": "0"}, "format": {"version": "3.1.0"},
                 "lean": {"githash": "0" * 40, "version": "4.34.1"}}}


class File:
    def __init__(self):
        self.lines, self.names, self.levels, self.exprs = [json.loads(json.dumps(META))], {}, {}, {}

    def name(self, x):
        if x not in self.names:
            pre, q = (self.name(x.rsplit(".", 1)[0]), x.rsplit(".", 1)[1]) if "." in x else (0, x)
            self.names[x] = len(self.names) + 1
            self.lines.append({"in": self.names[x], "str": {"pre": pre, "str": q}})
        return self.names[x]

    def lev(self, u):
        if u == 0:
            return 0
        if u not in self.levels:
            p = {"param": self.name(u)} if isinstance(u, str) else {"succ": self.lev(u - 1)}
            self.levels[u] = len(self.levels) + 1
            self.lines.append({"il": self.levels[u], **p})
        return self.levels[u]

    def ex(self, e):
        k = repr(e)
        if k in self.exprs:
            return self.exprs[k]
        t = e[0]
        if t == "b":
            p = {"bvar": e[1]}
        elif t == "s":
            p = {"sort": self.lev(e[1])}
        elif t == "c":
            p = {"const": {"name": self.name(e[1]), "us": [self.lev(u) for u in e[2]]}}
        elif t == "a":
            fn, arg = self.ex(e[1]), self.ex(e[2])
            p = {"app": {"fn": fn, "arg": arg}}
        else:
            ty, bo = self.ex(e[1]), self.ex(e[2])
            p = {"lam" if t == "l" else "forallE": {"binderInfo": "default", "name": self.name("x"), "type": ty, "body": bo}}
        self.exprs[k] = len(self.exprs)
        self.lines.append({"ie": self.exprs[k], **p})
        return self.exprs[k]

    def thm(self, n, t, v):
        t, v, n = self.ex(t), self.ex(v), self.name(n)
        self.lines.append({"thm": {"all": [n], "levelParams": [], "name": n, "type": t, "value": v}})

    def axiom(self, n, t, lps=(), unsafe=False):
        t, n = self.ex(t), self.name(n)
        self.lines.append({"axiom": {"isUnsafe": unsafe, "levelParams": [self.name(p) for p in lps], "name": n, "type": t}})

    def opaque(self, n, t, v):
        t, v, n = self.ex(t), self.ex(v), self.name(n)
        self.lines.append({"opaque": {"all": [n], "isUnsafe": False, "levelParams": [], "name": n, "type": t, "value": v}})

    def ind(self, n, t, lps, np, ctors, rt, rlps, rules, ni=0, k=False, nf=None):
        nf = nf or [0] * len(ctors)
        t = self.ex(t)
        cs = [(self.name(c), self.ex(ct)) for c, ct in ctors]
        rt, i, r = self.ex(rt), self.name(n), self.name(n + ".rec")
        lp, rl = [self.name(p) for p in lps], [self.name(p) for p in rlps]
        ru = [{"ctor": self.name(c), "nfields": m, "rhs": self.ex(x)} for m, (c, x) in zip(nf, rules)]
        self.lines.append({"inductive": {
            "ctors": [{"cidx": k, "induct": i, "isUnsafe": False, "levelParams": lp, "name": c, "numFields": nf[k],
                       "numParams": np, "type": ct} for k, (c, ct) in enumerate(cs)],
            "recs": [{"all": [i], "isUnsafe": False, "k": k, "levelParams": rl, "name": r, "numIndices": ni,
                      "numMinors": len(cs), "numMotives": 1, "numParams": np, "rules": ru, "type": rt}],
            "types": [{"all": [i], "ctors": [c for c, _ in cs], "isRec": False, "isReflexive": False, "isUnsafe": False,
                       "levelParams": lp, "name": i, "numIndices": ni, "numNested": 0, "numParams": np, "type": t}]}})

    def write(self, name, code, bound, text=""):
        (out / f"{name}.ndjson").write_text("".join(json.dumps(x) + "\n" for x in self.lines))
        rows.append(f"{name}\t{code}\t{bound}\t{text}\n")


def pi(a, b):
    return ("p", a, b)


def lam(a, b):
    return ("l", a, b)


def app(f, *xs):
    for x in xs:
        f = ("a", f, x)
    return f


def var(i):
    return ("b", i)


def sort(u):
    return ("s", u)


def const(c, *us):
    return ("c", c, us)


false = pi(sort(0), var(0))
true = pi(sort(0), pi(var(0), var(1)))


def idp(f, name="idp"):
    f.thm(name, true, lam(sort(0), lam(var(0), var(0))))


def two(f, small=False, prop=False):
    """inductive Two : Type | a | b (small: with a recursor into Prop only), or, with prop, inductive Two : Prop | a | b."""
    small = small or prop
    ty, a, b, u = const("Two"), const("Two.a"), const("Two.b"), 0 if small else "u"
    mot = pi(ty, sort(u))

    def rule(x):
        return lam(mot, lam(app(var(0), a), lam(app(var(1), b), x)))

    f.ind("Two", sort(0 if prop else 1), [], 0, [("Two.a", ty), ("Two.b", ty)],
          pi(mot, pi(app(var(0), a), pi(app(var(1), b), pi(ty, app(var(3), var(0)))))), [] if small else ["u"],
          [("Two.a", rule(var(1))), ("Two.b", rule(var(0)))])


def eq_always_true(f):
    """inductive Eq.{u} (A : Sort u) (a b : A) : Prop | refl : Eq A a b."""
    def e(*x):
        return app(const("Eq", "u"), *x)

    def refl(*x):
        return app(const("Eq.refl", "u"), *x)

    m = pi(e(var(2), var(1), var(0)), sort("v"))
    f.ind("Eq", pi(sort("u"), pi(var(0), pi(var(1), sort(0)))), ["u"], 3,
          [("Eq.refl", pi(sort("u"), pi(var(0), pi(var(1), e(var(2), var(1), var(0))))))],
          pi(sort("u"), pi(var(0), pi(var(1), pi(m, pi(app(var(0), refl(var(3), var(2), var(1))),
                                                       pi(e(var(4), var(3), var(2)), app(var(2), var(0)))))))), ["v", "u"],
          [("Eq.refl", lam(sort("u"), lam(var(0), lam(var(1), lam(m, lam(app(var(0), refl(var(3), var(2), var(1))), var(0)))))))],
          k=True)


def same(f):
    """inductive Same.{u} (A : Sort u) (a : A) : A -> Prop | refl : Same A a a: Lean's Eq under another name."""
    def e(*x):
        return app(const("Same", "u"), *x)

    def refl(*x):
        return app(const("Same.refl", "u"), *x)

    # under A, a: the motive, forall (b : A), Same A a b -> Sort v
    m = pi(var(1), pi(e(var(2), var(1), var(0)), sort("v")))
    f.ind("Same", pi(sort("u"), pi(var(0), pi(var(1), sort(0)))), ["u"], 2,
          [("Same.refl", pi(sort("u"), pi(var(0), e(var(1), var(0), var(0)))))],
          pi(sort("u"), pi(var(0), pi(m, pi(app(var(0), var(1), refl(var(2), var(1))),
                                            pi(var(3), pi(e(var(4), var(3), var(0)), app(var(3), var(1), var(0)))))))), ["v", "u"],
          [("Same.refl", lam(sort("u"), lam(var(0), lam(m, lam(app(var(0), var(1), refl(var(2), var(1))), var(0))))))],
          ni=1, k=True)


def main():
    f, e = File(), const("PEmpty", "u")
    f.ind("PEmpty", sort("u"), ["u"], 0, [], pi(pi(e, sort("v")), pi(e, app(var(1), var(0)))), ["v", "u"], [])
    idp(f)
    f.write("pempty", 0, 3, "no constructor (PEmpty)")
    f = File()

    def never(x):
        return app(const("Never"), x)

    f.ind("Never", pi(sort(0), sort(0)), [], 1, [],
          pi(sort(0), pi(pi(never(var(0)), sort("v")), pi(never(var(1)), app(var(1), var(0))))), ["v"], [])
    idp(f)
    f.write("never-param", 0, 3, "no constructor (Never)")

    f = File()
    two(f)
    idp(f)
    f.write("two", 0, 3, "every inductive type of the file has a constructor")
    f = File()
    two(f, True)
    idp(f)
    f.write("two-rec-into-prop-only", 1, "none", "REJECTED")
    a_is_b = pi(pi(const("Two"), sort(0)), pi(app(var(0), const("Two.a")), app(var(1), const("Two.b"))))
    f = File()
    two(f)
    f.thm("refute", pi(a_is_b, false), lam(a_is_b, app(
        var(0), lam(const("Two"), app(const("Two.rec", 1), lam(const("Two"), sort(0)), true, false, var(0))),
        lam(sort(0), lam(var(0), var(0))))))
    f.write("two-refute", 0, 3, "(theorems: 1)")
    f = File()
    two(f)
    f.thm("bad", a_is_b, lam(pi(const("Two"), sort(0)), lam(app(var(0), const("Two.a")), var(0))))
    f.write("two-bad", 1, "none", "REJECTED: theorem bad")

    ty, a, b = const("Two"), const("Two.a"), const("Two.b")
    f = File()
    two(f)
    eq_always_true(f)
    f.thm("a_eq_b", app(const("Eq", 1), ty, a, b), app(const("Eq.refl", 1), ty, a, b))
    f.write("eq-always-true", 0, 3, "(the file has no equality of the shape of Lean's Eq, whatever its types are called:")
    for name, code, bound, text, y in (("same", 0, 3, "by an equality of the shape of Lean's Eq (in this file: Same).", a),
                                       ("same-bad", 1, "none", "REJECTED: theorem a_same", b)):
        f = File()
        two(f)
        same(f)
        f.thm("a_same", app(const("Same", 1), ty, a, y), app(const("Same.refl", 1), ty, a))
        f.write(name, code, bound, text)

    # what the yes says it speaks of, which leaves these two theorems out
    apart = "well-typed, fully applied terms%s of different constructors of an inductive type that is never a proposition"
    f = File()
    two(f, prop=True)
    same(f)
    f.thm("a_eq_b", app(const("Same", 0), ty, a, b), app(const("Same.refl", 0), ty, a))
    f.write("prop-two-eq", 0, 3, "or an equation, such as Nat.zero = Nat.succ Nat.zero, between " + apart % "" + ", by an equality of the shape of Lean's Eq (in this file: Same).")
    f = File()
    two(f, prop=True)
    f.thm("a_leibniz_b", a_is_b, lam(pi(ty, sort(0)), lam(app(var(0), a), var(0))))
    f.write("prop-two-leibniz", 0, 3, "or \u2200 P : A \u2192 Prop, P a \u2192 P b for " + apart % " a, b" + " (the file has no equality of the shape of Lean's Eq")

    f = File()
    idp(f)
    f.axiom("ax", false)
    f.write("axiom", 2, "", "axiom")
    f = File()
    f.opaque("o", sort(1), sort(0))
    f.write("opaque", 0, 3, 'opaque constants: 1 ("o"): ')
    f = File()
    f.write("header-only", 0, 3, "all 0 declaration records")
    f.lines = []
    f.write("zero-bytes", 3, "none", "the file is empty")
    f = File()
    idp(f)
    f.lines = f.lines[1:]
    f.write("no-header", 3, "", "the first line is not the meta header")
    for name, change in (("version-99", lambda m: m["format"].update(version="99.0.0")),
                         ("version-none", lambda m: m.pop("format")),
                         ("version-spaced", lambda m: m["format"].update(version="3. 1.0")),
                         ("version-elsewhere", lambda m: m["exporter"].update(format=m.pop("format"))),
                         ("version-number", lambda m: m["format"].update(version=3.1)),
                         ("version-twice", lambda m: m["exporter"].update(format={"version": "3.1.0"}))):
        f = File()
        idp(f)
        change(f.lines[0]["meta"])
        f.write(name, 2, "none", {"version-99": "export format 99.0.0", "version-spaced": "export format 3. 1.0,"}.get(name, "does not state one export format"))
    member, version = '"format": {"version": "3.1.0"}', '"version": "3.1.0"'
    for name, once in (("version-key-twice", version), ("format-key-twice", member)):
        f = File()
        idp(f)
        f.write(name, 2, "none", "does not state one export format")
        path = out / f"{name}.ndjson"
        text = path.read_text()
        if text.count(once) != 1:
            sys.exit(f"{name}: the header is not the one expected")
        path.write_text(text.replace(once, once + ", " + once))
    f = File()
    idp(f)
    n = len(f.lines)
    idp(f, "idq")
    f.lines = f.lines[:n]
    f.write("cut-at-line-end", 0, 3, "last declaration read: idp ")
    f = File()
    idp(f)
    f.lines[-1]["thm"]["note"] = "?"
    f.write("unknown-key", 3, "", "malformed")
    f = File()
    idp(f)
    f.lines.append({"instance": {"name": 1}})
    f.write("unknown-record", 3, "", "malformed")
    (out / "expected.tsv").write_text("".join(rows))


if __name__ == "__main__":
    main()
