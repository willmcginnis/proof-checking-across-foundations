#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""propext_files.py 0.1.1 (Apache-2.0 only: `STATEMENT`, the statement of `propext`, and the types `Iff` and `Eq` that it writes are restated from Lean's own library, Apache-2.0; the rest is ours. 2026-12-23; 0.1.1: the helpers can be imported, by quot_files.py; the files are the same): small export files with the axiom propext, right ones and wrong ones, for `proved-core verify`.

    python3 -I propext_files.py OUTDIR

Writes the files and OUTDIR/expected.tsv: name, exit code of verify, bound, a text its output must hold; and OUTDIR/referees.tsv: name, whether
nanoda (told that propext is permitted, and nothing else) and con-leche (--verified) accept it. A bound "-" is no line with a bound. What each file is,
is in the calls of `write` below. In our tests nanoda accepted altered well-typed statements under permitted axiom names (and refused axioms marked unsafe): those
files are not Lean's library, and `verify` must not say yes to them.
"""
import json
import sys
from pathlib import Path

sys.dont_write_bytecode = True  # reason: this imports a file of this folder, which is under git

sys.path.insert(0, str(Path(__file__).resolve().parent))
from shape_files import File, app, const, false, idp, lam, out, pi, rows, same, sort, var, eq_always_true  # noqa: E402  # reason: the path is set above

P = sort(0)
referees = []
A = {}  # name -> what the file is


def iff(a, b):
    return app(const("Iff"), a, b)


def eq(u, t, a, b):
    return app(const("Eq", u), t, a, b)


def add_eq(f, u="u_1", v="u"):
    """Lean's Eq, with its level parameters called u and v."""
    def e(*x):
        return app(const("Eq", u), *x)

    refl = app(const("Eq.refl", u), var(2), var(1))
    m = pi(var(1), pi(e(var(2), var(1), var(0)), sort(v)))
    f.ind("Eq", pi(sort(u), pi(var(0), pi(var(1), P))), [u], 2, [("Eq.refl", pi(sort(u), pi(var(0), e(var(1), var(0), var(0)))))],
          pi(sort(u), pi(var(0), pi(m, pi(app(var(0), var(1), refl), pi(var(3), pi(e(var(4), var(3), var(0)), app(var(3), var(1), var(0)))))))), [v, u],
          [("Eq.refl", lam(sort(u), lam(var(0), lam(m, lam(app(var(0), var(1), refl), var(0))))))], ni=1, k=True)


def add_iff(f, w="u", fields="both"):
    """Lean's Iff, its elimination level called w. fields: both; swapped (mpr before mp); mp (the second field left out, which makes propext false)."""
    mp, mpr = (lambda a, b: pi(a, b_(b))), (lambda a, b: pi(b, b_(a)))

    def b_(x):  # x, under one more binder
        return var(x[1] + 1)

    fs = {"both": [mp, mpr], "swapped": [mpr, mp], "mp": [mp]}[fields]
    n = len(fs)

    def tele(outer, end):  # the fields, with a and b at outer + 1 and outer binders up
        doms = [g(var(outer + 1 + i), var(outer + i)) for i, g in enumerate(fs)]
        return doms, end

    ct = iff(var(1 + n), var(n))
    for d in reversed(tele(0, None)[0]):
        ct = pi(d, ct)
    ct = pi(P, pi(P, ct))
    mot = pi(iff(var(1), var(0)), sort(w))
    minor = app(var(n), app(const("Iff.intro"), var(2 + n), var(1 + n), *[var(n - 1 - i) for i in range(n)]))
    for d in reversed(tele(1, None)[0]):
        minor = pi(d, minor)
    rhs = app(var(n), *[var(n - 1 - i) for i in range(n)])
    for d in reversed(tele(2, None)[0]):
        rhs = lam(d, rhs)
    f.ind("Iff", pi(P, pi(P, P)), [], 2, [("Iff.intro", ct)],
          pi(P, pi(P, pi(mot, pi(minor, pi(iff(var(3), var(2)), app(var(2), var(0))))))), [w],
          [("Iff.intro", lam(P, lam(P, lam(mot, lam(minor, rhs)))))], nf=[n])


STATEMENT = pi(P, pi(P, pi(iff(var(1), var(0)), eq(1, P, var(2), var(1)))))
TRUE = pi(P, pi(var(0), var(1)))
FALSE = false


def base(eqn=add_eq, iffn=add_iff):
    f = File()
    iffn(f)
    eqn(f)
    return f


def use(f):
    """theorem use : forall a b : Prop, (a <-> b) -> a = b := fun a b h => propext a b h"""
    f.thm("use", STATEMENT, lam(P, lam(P, lam(iff(var(1), var(0)), app(const("propext"), var(2), var(1), var(0))))))


def write(f, name, what, code, bound, text, nanoda, conleche):
    A[name] = what
    f.write(name, code, bound, text)
    referees.append(f"{name}\t{'yes' if nanoda else 'no'}\t{'yes' if conleche else 'no'}\n")


def main():
    f = base()
    f.axiom("propext", STATEMENT)
    use(f)
    write(f, "right", "Lean's Iff, Eq and propext, and a theorem that uses it", 0, 3, "axioms: propext", True, True)
    f = base(lambda f: add_eq(f, "x", "y"), lambda f: add_iff(f, "z"))
    f.axiom("propext", STATEMENT)
    use(f)
    write(f, "right-other-level-names", "the same, the level parameters called x, y and z (con-leche compares the names too, and declines)", 0, 3, "axioms: propext", True, False)
    f = base()
    f.axiom("propext", STATEMENT)
    write(f, "right-not-used", "the axiom, and no theorem", 0, 3, "(theorems: 0; axioms: propext)", True, True)
    f = base()
    idp(f, "propext")
    write(f, "theorem-of-that-name", "a theorem called propext, forall p : Prop, p -> p, and no axiom: today's words", 0, 3, "The file has no axioms.", True, True)

    declined = "DECLINED: axioms: propext: propext is not one of the axioms covered"
    f = base()
    f.axiom("propext", pi(P, pi(P, eq(1, P, var(1), var(0)))))
    f.thm("bad", eq(1, P, FALSE, TRUE), app(const("propext"), FALSE, TRUE))
    write(f, "other-statement-false", "axiom propext : forall a b : Prop, a = b, and False = True from it", 2, "none", declined, True, False)
    f = base()
    f.axiom("propext", pi(P, pi(P, pi(iff(var(1), var(0)), eq(1, P, var(1), var(2))))))
    write(f, "other-statement-true", "the statement with b = a at its end: true, and not Lean's", 2, "none", declined, True, False)
    f = base()
    f.axiom("propext", STATEMENT, ["u"])
    write(f, "level-parameter", "Lean's statement, and a level parameter it does not use", 2, "none", declined, True, False)
    f = base(iffn=lambda f: add_iff(f, fields="mp"))
    f.axiom("propext", STATEMENT)
    f.thm("bad", eq(1, P, FALSE, TRUE), app(const("propext"), FALSE, TRUE, app(const("Iff.intro"), FALSE, TRUE, lam(FALSE, app(var(0), TRUE)))))
    write(f, "iff-one-field", "an Iff that asks for a -> b alone, so that propext gives False = True, a theorem of the file", 2, "none", declined, True, False)
    f = base(iffn=lambda f: add_iff(f, fields="swapped"))
    f.axiom("propext", STATEMENT)
    use(f)
    write(f, "iff-fields-swapped", "an Iff with its two fields in the other order: harmless, and not Lean's", 2, "none", declined, True, False)
    f = File()
    add_eq(f)
    f.lines.append({"def": {"all": [f.name("Iff")], "hints": "opaque", "levelParams": [], "name": f.name("Iff"), "safety": "safe",
                            "type": f.ex(pi(P, pi(P, P))), "value": f.ex(lam(P, lam(P, pi(var(1), var(1)))))}})
    f.axiom("propext", STATEMENT)
    f.thm("bad", eq(1, P, FALSE, TRUE), app(const("propext"), FALSE, TRUE, lam(FALSE, app(var(0), TRUE))))
    write(f, "iff-a-definition", "Iff defined as a -> b, and False = True from it", 2, "none", declined, True, False)
    f = base(eqn=eq_always_true)
    f.axiom("propext", STATEMENT)
    write(f, "eq-always-true", "a type called Eq that is always true", 2, "none", declined, True, False)

    f = base(eqn=lambda f: add_eq(f, "u", "u"))
    f.axiom("propext", STATEMENT)
    write(f, "eq-one-level-name", "an Eq whose recursor has the level parameter u twice: refused as a block, before the axiom", 1, "none", "REJECTED", False, False)
    f = base()
    f.axiom("propext", STATEMENT)
    f.lines.append(json.loads(json.dumps(f.lines[-1])))
    write(f, "twice", "the axiom twice", 1, "none", "REJECTED: axioms: propext: propext is declared twice", False, False)
    f = base()
    idp(f, "propext")
    f.axiom("propext", STATEMENT)
    write(f, "after-a-theorem-of-that-name", "a theorem called propext, then the axiom", 1, "none", "REJECTED: axioms: propext: propext is declared twice", False, False)
    f = base()
    f.axiom("propext", STATEMENT)
    idp(f, "propext")
    write(f, "before-a-theorem-of-that-name", "the axiom, then a theorem called propext", 1, "none", "REJECTED: theorem propext", False, False)
    early = "REJECTED: axioms: propext: its statement speaks of a constant that is not declared before it"
    f = File()
    f.axiom("propext", STATEMENT)
    add_iff(f)
    add_eq(f)
    write(f, "before-both", "the axiom before Iff and Eq", 1, "none", early, False, False)
    f = File()
    add_iff(f)
    f.axiom("propext", STATEMENT)
    add_eq(f)
    write(f, "before-eq", "the axiom between Iff and Eq (con-leche knows Eq before it is declared, and accepts; nanoda does not)", 1, "none", early, False, True)

    f = base()
    f.axiom("propext", STATEMENT)
    f.thm("bad", pi(P, pi(P, pi(pi(var(1), var(1)), eq(1, P, var(2), var(1))))), lam(P, lam(P, lam(pi(var(1), var(1)), app(const("propext"), var(2), var(1), var(0))))))
    write(f, "false-theorem", "(a -> b) -> a = b by propext: the proof is wrong", 1, "none", "REJECTED: theorem bad", False, False)
    f = base()
    same(f)
    f.axiom("propext", STATEMENT)
    use(f)
    f.axiom("sorryAx", pi(sort("u"), var(0)), ["u"])
    f.thm("bad", FALSE, app(const("sorryAx", 0), FALSE))
    write(f, "sorry", "propext as it should be, and sorryAx with a false theorem", 2, "-", "DECLINED: the file's axioms are not all covered: sorryAx (", False, False)
    f = base()
    f.axiom("ax", FALSE)
    write(f, "another-axiom", "an axiom ax : forall p : Prop, p", 2, "-", "DECLINED: the file's axioms are not all covered: ax (", False, False)
    f = base()
    f.axiom("propExt", STATEMENT)
    write(f, "another-name", "Lean's statement under the name propExt", 2, "-", "DECLINED: the file's axioms are not all covered: propExt (", False, False)
    f = base()
    f.axiom("propext", STATEMENT, unsafe=True)
    write(f, "unsafe", "the axiom marked unsafe", 2, "-", "DECLINED: outside the supported part: axiom", False, False)
    (out / "expected.tsv").write_text("".join(rows))
    (out / "referees.tsv").write_text("".join(referees))


if __name__ == "__main__":
    main()
