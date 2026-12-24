#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""quot_files.py 0.3.0 (Apache-2.0 only: the types of the quotient constants and of `Nonempty`, and the statements of `Quot.sound` and `Classical.choice`, are restated from Lean's own library, Apache-2.0; the rest is ours. 2026-12-23; 0.3.0: a file that ends with the quotient records, each way; one axiom declined and another rejected; 0.2.0: every order of the four quotient records, Quot.mk and Quot.ind altered alone, Quot.sound and Classical.choice unsafe or with a level parameter more): small export files with Lean's quotient constants, Quot.sound and Classical.choice, right ones and wrong ones, for
`proved-core verify`.

    python3 -I quot_files.py OUTDIR

Writes the files, OUTDIR/expected.tsv and OUTDIR/referees.tsv, as propext_files.py does (nanoda is told that Lean's three axioms are permitted, and nothing
else). What each file is, is in the calls of `write` below. In our tests nanoda accepted altered well-typed statements under permitted axiom names (and refused axioms marked unsafe),
and with them proofs of false statements: those files are not Lean's library, and `verify` must not say yes to them.
"""
import itertools
import json
import sys
from pathlib import Path

sys.dont_write_bytecode = True  # reason: this imports files of this folder, which is under git
sys.path.insert(0, str(Path(__file__).resolve().parent))
from propext_files import FALSE, TRUE, STATEMENT, P, add_eq, base, eq, referees, use, write  # noqa: E402  # reason: the path is set above
from shape_files import File, app, const, eq_always_true, idp, lam, out, pi, rows, sort, var  # noqa: E402  # reason: the same; propext_files.py found it

AUX_SOUND = "the statement of Quot.sound"
AUX_LIFT = "Quot.lift, its levels in the order v, u"
OURS = "DECLINED: a constant of the file has a name this program keeps for itself"
NOT_LEANS = "DECLINED: quotient constants: the file's quotient constants are not Lean's own"
RUNS = "DECLINED: the file's quotient records are not the four of Lean's quotient constants, one after the other"


def rel(i):
    """a -> a -> Prop, for a the variable i"""
    return pi(var(i), pi(var(i + 1), P))


def quot(u, a, r):
    return app(const("Quot", u), a, r)


def mk(u, a, r, x):
    return app(const("Quot.mk", u), a, r, x)


def lift_h(v):
    """forall a b, r a b -> f a = f b, under alpha r beta f"""
    return pi(var(3), pi(var(4), pi(app(var(4), var(1), var(0)), eq(v, var(4), app(var(3), var(2)), app(var(3), var(1))))))


def types(u="u", v="v"):
    """The types of Lean's four quotient constants."""
    return {
        "type": ("Quot", [u], pi(sort(u), pi(rel(0), sort(u)))),
        "ctor": ("Quot.mk", [u], pi(sort(u), pi(rel(0), pi(var(1), quot(u, var(2), var(1)))))),
        "lift": ("Quot.lift", [u, v], pi(sort(u), pi(rel(0), pi(sort(v), pi(pi(var(2), var(1)), pi(lift_h(v), pi(quot(u, var(4), var(3)), var(3)))))))),
        "ind": ("Quot.ind", [u], pi(sort(u), pi(rel(0), pi(pi(quot(u, var(1), var(0)), P), pi(pi(var(2), app(var(1), mk(u, var(3), var(2), var(0)))),
                                                                                            pi(quot(u, var(3), var(2)), app(var(2), var(0)))))))),
    }


def put(f, kind, name, lps, ty):
    t, n = f.ex(ty), f.name(name)
    f.lines.append({"quot": {"kind": kind, "levelParams": [f.name(p) for p in lps], "name": n, "type": t}})


def quots(f, order=("type", "ctor", "lift", "ind"), u="u", v="v", **changed):
    """The four records; changed: kind=(name, level parameters, type) in the place of Lean's."""
    for k in order:
        put(f, k, *changed.get(k, types(u, v)[k]))


def sound(u="u", premise=True):
    """forall {a : Sort u} {r : a -> a -> Prop} {x y : a}, r x y -> Quot.mk r x = Quot.mk r y; without the premise: for all x y"""
    if premise:
        return pi(sort(u), pi(rel(0), pi(var(1), pi(var(2), pi(app(var(2), var(1), var(0)),
                  eq(u, quot(u, var(4), var(3)), mk(u, var(4), var(3), var(2)), mk(u, var(4), var(3), var(1))))))))
    return pi(sort(u), pi(rel(0), pi(var(1), pi(var(2), eq(u, quot(u, var(3), var(2)), mk(u, var(3), var(2), var(1)), mk(u, var(3), var(2), var(0)))))))


def add_nonempty(f, u="u", field=True):
    """Lean's Nonempty; without field: a constructor that asks for nothing, so that every type is Nonempty."""
    def ne(a):
        return app(const("Nonempty", u), a)

    intro = const("Nonempty.intro", u)
    m, lps = pi(ne(var(0)), P if field else sort("v")), [u] if field else ["v", u]
    if field:
        minor, rhs = pi(var(1), app(var(1), app(intro, var(2), var(0)))), lam(var(2), app(var(1), var(0)))
        ct = pi(sort(u), pi(var(0), ne(var(1))))
    else:
        minor, rhs, ct = app(var(0), app(intro, var(1))), var(0), pi(sort(u), ne(var(0)))
    f.ind("Nonempty", pi(sort(u), P), [u], 1, [("Nonempty.intro", ct)], pi(sort(u), pi(m, pi(minor, pi(ne(var(2)), app(var(2), var(0)))))), lps,
          [("Nonempty.intro", lam(sort(u), lam(m, lam(minor, rhs))))], nf=[1 if field else 0], k=not field)


CHOICE = pi(sort("u"), pi(app(const("Nonempty", "u"), var(0)), var(1)))


def with_quot(eqn=add_eq):
    f = File()
    eqn(f)
    quots(f)
    return f


def computes(f, end=0):
    """theorem comp: Quot.lift f h (Quot.mk r a) = f a, by Eq.refl (f a), at level 1; with end = 1, for a second element b, ... = f b: false"""
    a1 = 1 if end else 0
    doms = [sort(1), rel(0), sort(1), pi(var(2), var(1)), lift_h(1), var(4)] + ([var(5)] if end else [])
    ty = eq(1, var(3 + a1), app(const("Quot.lift", 1, 1), var(5 + a1), var(4 + a1), var(3 + a1), var(2 + a1), var(1 + a1),
                                mk(1, var(5 + a1), var(4 + a1), var(a1))), app(var(2 + a1), var(0)))
    val = app(const("Eq.refl", 1), var(3 + a1), app(var(2 + a1), var(0)))
    for d in reversed(doms):
        ty, val = pi(d, ty), lam(d, val)
    f.thm("comp", ty, val)


def ind_use(f):
    """theorem ind: every element of a quotient at level 1 is a class, by Quot.ind"""
    m = lam(quot(1, var(1), var(0)), pi(pi(var(2), pi(eq(1, quot(1, var(3), var(2)), mk(1, var(3), var(2), var(0)), var(1)), FALSE)), FALSE))
    # for each a: (forall x, mk x = mk a -> False) -> False
    step = lam(var(1), lam(pi(var(2), pi(eq(1, quot(1, var(3), var(2)), mk(1, var(3), var(2), var(0)), mk(1, var(3), var(2), var(1))), FALSE)),
                           app(var(0), var(1), app(const("Eq.refl", 1), quot(1, var(3), var(2)), mk(1, var(3), var(2), var(1))))))
    ty = pi(sort(1), pi(rel(0), pi(quot(1, var(1), var(0)), pi(pi(var(2), pi(eq(1, quot(1, var(3), var(2)), mk(1, var(3), var(2), var(0)), var(1)), FALSE)), FALSE))))
    f.thm("ind", ty, lam(sort(1), lam(rel(0), app(const("Quot.ind", 1), var(1), var(0), m, step))))


def sound_use(f, name="sound1", const_name="Quot.sound"):
    f.thm(name, sound(1), const(const_name, 1))


def tower(f, n):
    """A closed proposition in n steps, each K e e for K = fun a b => a: they add 2n application records; expanded as a tree it has 2^n occurrences of the starting proposition"""
    k, i = f.ex(lam(P, lam(P, var(1)))), f.ex(TRUE)
    for _ in range(n):
        for fn, arg in ((k, i), (len(f.exprs), i)):
            j = len(f.exprs)
            f.exprs[repr(("tower", j))] = j
            f.lines.append({"ie": j, "app": {"fn": fn if fn == k else j - 1, "arg": arg}})
        i = j
    return ("tower", i)


# r : Prop -> Prop -> Prop that never holds
NEVER = lam(P, lam(P, FALSE))


def false_from_sound(f):
    """False = True from a Quot.sound without its premise: lift the identity of Prop to the quotient by the relation that never holds"""
    q = quot(1, P, NEVER)
    h = lam(P, lam(P, lam(FALSE, app(var(0), eq(1, P, var(2), var(1))))))
    lifted = app(const("Quot.lift", 1, 1), P, NEVER, P, lam(P, var(0)), h)
    a, b = mk(1, P, NEVER, FALSE), mk(1, P, NEVER, TRUE)
    e = app(const("Quot.sound", 1), P, NEVER, FALSE, TRUE)
    mot = lam(q, lam(eq(1, q, a, var(0)), eq(1, P, FALSE, app(lifted, var(1)))))
    f.thm("bad", eq(1, P, FALSE, TRUE), app(const("Eq.rec", 0, 1), q, a, mot, app(const("Eq.refl", 1), P, FALSE), b, e))


def main():
    f = with_quot()
    computes(f)
    ind_use(f)
    write(f, "quot", "the four quotient constants; Quot.lift computes, Quot.ind", 0, 3, "axioms: none", True, True)
    f = with_quot()
    f.axiom("Quot.sound", sound(), ["u"])
    sound_use(f)
    computes(f)
    write(f, "sound", "and Quot.sound, used", 0, 3, "axioms: Quot.sound", True, True)
    f = File()
    add_nonempty(f)
    f.axiom("Classical.choice", CHOICE, ["u"])
    f.thm("use", pi(P, pi(app(const("Nonempty", 0), var(0)), var(1))), const("Classical.choice", 0))
    write(f, "choice", "Nonempty and Classical.choice, used at Prop", 0, 3, "axioms: Classical.choice", True, True)
    f = base()
    f.axiom("propext", STATEMENT)
    use(f)
    quots(f)
    f.axiom("Quot.sound", sound(), ["u"])
    sound_use(f)
    add_nonempty(f)
    f.axiom("Classical.choice", CHOICE, ["u"])
    write(f, "all-three", "all of them", 0, 3, "axioms: propext, Quot.sound, Classical.choice", True, True)
    f = with_quot(lambda f: add_eq(f, "x", "y"))
    computes(f)
    add_nonempty(f, "z")
    f.axiom("Classical.choice", CHOICE, ["u"])
    write(f, "other-level-names-below", "Eq and Nonempty with level parameters of other names (con-leche compares them too, and declines)", 0, 3, "axioms: Classical.choice", True, False)
    f = File()
    add_eq(f)
    quots(f, ("type", "ctor", "ind", "lift"))
    computes(f)
    write(f, "quot-another-order", "the four records with Quot.ind before Quot.lift", 0, 3, "quotient constants: Quot, Quot.mk, Quot.lift, Quot.ind", True, True)
    f = File()
    add_eq(f)
    quots(f)
    write(f, "quot-last", "nothing after the four records: the last declaration is Quot.ind", 0, 3, "last declaration read: Quot.ind (", True, True)
    f = File()
    add_eq(f)
    quots(f, ("type", "ctor", "ind", "lift"))
    write(f, "quot-last-other-order", "the same with Quot.lift for the last record: it is the one named", 0, 3, "last declaration read: Quot.lift (", True, True)
    for order in itertools.permutations(("type", "ctor", "lift", "ind")):
        if order[:2] == ("type", "ctor"):
            continue  # the two orders above, which nanoda takes
        f = File()
        add_eq(f)
        quots(f, order)
        computes(f)
        write(f, "quot-order-" + "-".join(order), "the four records in another order than the two above (nanoda takes only those; con-leche knows the four without their records)", 2, "-", RUNS, False, True)

    f = with_quot()
    f.thm("shared", TRUE, app(lam(P, lam(P, lam(var(0), var(0)))), tower(f, 400)))
    write(f, "shared-after-quot", "a proposition of 400 steps, 800 application records, which has 2^400 occurrences of the starting proposition as a tree: whether it names one of our constants is not asked part by part of the tree", 0, 3, "(theorems: 1;", True, True)

    f = File()
    add_eq(f)
    quots(f, u="x", v="y")
    write(f, "quot-other-level-names", "Lean's four, their own level parameters called x and y, not as Lean names them (con-leche does not mind here)", 2, "none", NOT_LEANS, True, True)
    f = File()
    add_eq(f)
    t = types()
    t["type"] = ("Quot", ["u"], pi(sort("u"), pi(rel(0), P)))
    quots(f, **t)
    write(f, "quot-in-prop", "Quot in Prop", 2, "none", NOT_LEANS, False, False)
    f = File()
    add_eq(f)
    t = types()
    t["lift"] = ("Quot.lift", ["u", "v"], pi(sort("u"), pi(rel(0), pi(sort("v"), pi(pi(var(2), var(1)), pi(quot("u", var(3), var(2)), var(2)))))))
    quots(f, **t)
    write(f, "lift-without-premise", "Quot.lift for every function, whether it respects r or not", 2, "none", NOT_LEANS, False, False)
    f = File()
    add_eq(f)
    t = types()
    t["type"], t["ctor"] = ("Kvot",) + t["type"][1:], ("Quot.mk", ["u"], pi(sort("u"), pi(rel(0), pi(var(1), app(const("Kvot", "u"), var(2), var(1))))))
    t["lift"] = ("Quot.lift", ["u", "v"], pi(sort("u"), pi(rel(0), pi(sort("v"), pi(pi(var(2), var(1)), pi(lift_h("v"), pi(app(const("Kvot", "u"), var(4), var(3)), var(3))))))))
    quots(f, ("type", "ctor", "lift"), **t)
    m = pi(app(const("Kvot", "u"), var(1), var(0)), P)
    put(f, "ind", "Quot.ind", ["u"], pi(sort("u"), pi(rel(0), pi(m, pi(pi(var(2), app(var(1), mk("u", var(3), var(2), var(0)))),
                                                                pi(app(const("Kvot", "u"), var(3), var(2)), app(var(2), var(0))))))))
    write(f, "quot-another-name", "Quot under the name Kvot", 2, "none", NOT_LEANS, False, False)
    f = File()
    add_eq(f)
    t = types()
    t["ctor"] = ("Quot.mk", ["u"], pi(sort("u"), pi(rel(0), pi(var(1), pi(app(var(1), var(0), var(0)), quot("u", var(3), var(2)))))))
    quots(f, **t)
    write(f, "mk-altered", "Quot.mk alone altered: a class only of an element related to itself", 2, "none", NOT_LEANS, False, False)
    f = File()
    add_eq(f)
    t = types()
    t["ind"] = ("Quot.ind", ["u"], pi(sort("u"), pi(rel(0), pi(pi(quot("u", var(1), var(0)), P), pi(quot("u", var(2), var(1)), app(var(1), var(0)))))))
    quots(f, **t)
    f.thm("bad", FALSE, app(const("Quot.ind", 1), P, NEVER, lam(quot(1, P, NEVER), FALSE), mk(1, P, NEVER, FALSE)))
    write(f, "ind-altered-false", "Quot.ind alone altered: without its premise, and a theorem False from it", 2, "none", NOT_LEANS, False, False)
    f = with_quot(eq_always_true)
    write(f, "quot-over-another-eq", "an Eq that is always true, so that every function lifts", 2, "none", NOT_LEANS, False, False)
    f = File()
    quots(f)
    add_eq(f)
    write(f, "quot-before-eq", "the quotient constants before Eq (con-leche knows Eq before it is declared)", 1, "none", "REJECTED: quotient constants: Quot.lift: its statement speaks of a constant that is not declared before it", False, True)
    f = with_quot()
    quots(f)
    write(f, "quot-twice", "the four records twice", 1, "none", "REJECTED: quotient constants: Quot: Quot is declared twice", False, False)
    f = File()
    add_eq(f)
    idp(f, "Quot")
    quots(f)
    write(f, "quot-name-taken", "a theorem called Quot before them", 1, "none", "REJECTED: quotient constants: Quot: Quot is declared twice", False, False)
    f = File()
    add_eq(f)
    quots(f, ("type", "ctor", "lift"))
    write(f, "quot-three-records", "no Quot.ind", 2, "-", RUNS, True, True)
    f = File()
    add_eq(f)
    quots(f, ("type", "ctor"))
    idp(f)
    quots(f, ("lift", "ind"))
    write(f, "quot-apart", "a theorem between the records", 2, "-", RUNS, True, True)
    f = File()
    add_eq(f)
    t = types()
    for k, k2 in (("type", "type"), ("ctor", "ctor"), ("lift", "ind"), ("ind", "lift")):
        put(f, k2, *t[k])
    write(f, "quot-kinds-confused", "Quot.lift's record says ind, and Quot.ind's says lift", 2, "none", NOT_LEANS, True, False)
    f = with_quot()
    computes(f, end=1)
    write(f, "computes-wrong", "Quot.lift f h (Quot.mk r a) = f b by refl: false", 1, "none", "REJECTED: theorem comp", False, False)

    covered = "is not one of the axioms covered"
    f = with_quot()
    f.axiom("Quot.sound", sound(premise=False), ["u"])
    false_from_sound(f)
    write(f, "sound-altered-false", "Quot.sound without its premise, and False = True from it", 2, "none", "DECLINED: axioms: Quot.sound: Quot.sound " + covered, True, False)
    f = with_quot()
    f.axiom("Quot.sound", sound("v"), ["v"])
    write(f, "sound-other-level-name", "Lean's statement, its level parameter called v", 2, "none", "DECLINED: axioms: Quot.sound: Quot.sound " + covered, True, True)
    f = with_quot()
    f.lev("w")  # nanoda wants a level that is named to be in the export
    f.axiom("Quot.sound", sound(), ["u", "w"])
    write(f, "sound-extra-level", "Lean's statement, with a level parameter more", 2, "none", "DECLINED: axioms: Quot.sound: Quot.sound " + covered, True, False)
    f = with_quot()
    f.axiom("Quot.sound", sound(), ["u"], unsafe=True)
    write(f, "sound-unsafe", "the axiom marked unsafe", 2, "-", "DECLINED: outside the supported part: axiom", False, False)
    f = File()
    add_eq(f)
    f.axiom("Quot.sound", sound(), ["u"])
    write(f, "sound-before-quot", "Quot.sound and no quotient records in the file (con-leche knows the four without their records)", 1, "none", "REJECTED: axioms: Quot.sound: its statement speaks of a constant", False, True)
    f = File()
    add_eq(f)
    n = f.name("Quot")
    f.lines.append({"def": {"all": [n], "hints": "opaque", "levelParams": [f.name("u")], "name": n, "safety": "safe",
                            "type": f.ex(types()["type"][2]), "value": f.ex(lam(sort("u"), lam(rel(0), var(1))))}})
    n = f.name("Quot.mk")
    f.lines.append({"def": {"all": [n], "hints": "opaque", "levelParams": [f.name("u")], "name": n, "safety": "safe",
                            "type": f.ex(types()["ctor"][2]), "value": f.ex(lam(sort("u"), lam(rel(0), lam(var(1), var(0)))))}})
    f.axiom("Quot.sound", sound(), ["u"])
    always = lam(P, lam(P, TRUE))
    f.thm("bad", eq(1, P, FALSE, TRUE), app(const("Quot.sound", 1), P, always, FALSE, TRUE, lam(P, lam(var(0), var(0)))))
    write(f, "sound-over-another-quot", "Quot and Quot.mk defined as the type itself, and False = True from Quot.sound", 2, "none", "DECLINED: axioms: Quot.sound: Quot.sound " + covered, True, False)
    f = with_quot()
    f.axiom("Quot.sound", sound(), ["u"])
    f.lines.append(json.loads(json.dumps(f.lines[-1])))
    write(f, "sound-twice", "Quot.sound twice", 1, "none", "REJECTED: axioms: Quot.sound: Quot.sound is declared twice", False, False)
    f = with_quot()
    f.axiom("Quot.sound", sound(premise=False), ["u"])
    f.lines.append(json.loads(json.dumps(f.lines[-1])))
    write(f, "sound-altered-and-twice", "a Quot.sound that is not Lean's, twice: the first is declined, the second rejected, and so the file", 1, "none", "REJECTED: axioms: Quot.sound: Quot.sound is declared twice", False, False)
    f = with_quot(eq_always_true)
    f.axiom("Quot.sound", sound(), ["u"])
    f.lines.append(json.loads(json.dumps(f.lines[-1])))
    write(f, "quot-declined-sound-twice", "quotient constants over another Eq, which are declined, and then Quot.sound twice, which is rejected", 1, "none", "REJECTED: axioms: Quot.sound: Quot.sound is declared twice", False, False)
    f = with_quot()
    f.axiom("Quot.sound'", sound(), ["u"])
    write(f, "sound-another-name", "Lean's statement under the name Quot.sound'", 2, "-", "DECLINED: the file's axioms are not all covered: Quot.sound' (", False, False)
    f = with_quot()
    f.axiom("Quot.sound", sound(), ["u"])
    f.thm("bad", sound(1, premise=False), lam(sort(1), lam(rel(0), lam(var(1), lam(var(2), app(const("Quot.sound", 1), var(3), var(2), var(1), var(0)))))))
    write(f, "sound-false-theorem", "every two classes are equal, by Quot.sound: the proof leaves its premise out", 1, "none", "REJECTED: theorem bad", False, False)

    f = File()
    add_nonempty(f)
    f.axiom("Classical.choice", pi(sort("u"), var(0)), ["u"])
    f.thm("bad", FALSE, app(const("Classical.choice", 0), FALSE))
    write(f, "choice-altered-false", "choice without its hypothesis, and a theorem False", 2, "none", "DECLINED: axioms: Classical.choice: Classical.choice " + covered, True, False)
    f = File()
    add_nonempty(f, field=False)
    f.axiom("Classical.choice", CHOICE, ["u"])
    f.thm("bad", FALSE, app(const("Classical.choice", 0), FALSE, app(const("Nonempty.intro", 0), FALSE)))
    write(f, "choice-over-another-nonempty", "a Nonempty that holds of everything, and a theorem False", 2, "none", "DECLINED: axioms: Classical.choice: Classical.choice " + covered, True, False)
    f = File()
    add_nonempty(f)
    f.lev("w")  # nanoda wants a level that is named to be in the export
    f.axiom("Classical.choice", CHOICE, ["u", "w"])
    write(f, "choice-extra-level", "Lean's statement, with a level parameter more", 2, "none", "DECLINED: axioms: Classical.choice: Classical.choice " + covered, True, False)
    f = File()
    add_nonempty(f)
    f.axiom("Classical.choice", CHOICE, ["u"], unsafe=True)
    write(f, "choice-unsafe", "the axiom marked unsafe", 2, "-", "DECLINED: outside the supported part: axiom", False, False)
    f = File()
    f.axiom("Classical.choice", CHOICE, ["u"])
    add_nonempty(f)
    write(f, "choice-before-nonempty", "the axiom before Nonempty", 1, "none", "REJECTED: axioms: Classical.choice: its statement speaks of a constant", False, False)
    f = File()
    add_nonempty(f)
    f.axiom("Classical.choice", CHOICE, ["u"])
    f.lines.append(json.loads(json.dumps(f.lines[-1])))
    write(f, "choice-twice", "Classical.choice twice", 1, "none", "REJECTED: axioms: Classical.choice: Classical.choice is declared twice", False, False)
    f = File()
    add_nonempty(f)
    f.axiom("choice", CHOICE, ["u"])
    write(f, "choice-another-name", "Lean's statement under the name choice", 2, "-", "DECLINED: the file's axioms are not all covered: choice (", False, False)

    f = with_quot()
    f.axiom("Quot.sound", sound(), ["u"])
    f.axiom("sorryAx", pi(sort("u"), var(0)), ["u"])
    f.thm("bad", FALSE, app(const("sorryAx", 0), FALSE))
    write(f, "sorry", "all as it should be, and sorryAx with a theorem False", 2, "-", "DECLINED: the file's axioms are not all covered: sorryAx (", False, False)
    # the two names the core keeps for itself
    f = with_quot()
    sound_use(f, "sneaky", AUX_SOUND)
    write(f, "ours-used", "the statement of Quot.sound proved by our constant, in a file without the axiom", 2, "-", OURS, False, False)
    f = with_quot()
    idp(f, AUX_SOUND)
    write(f, "ours-declared", "a theorem with that name (nothing is wrong with it but the name)", 2, "-", OURS, True, True)
    f = with_quot()
    u1 = [sort(1), rel(0), sort(1), pi(var(2), var(1)), lift_h(1), quot(1, var(4), var(3))]
    ty, val = eq(1, var(3), app(const("Quot.lift", 1, 1), *[var(i) for i in (5, 4, 3, 2, 1, 0)]), app(const(AUX_LIFT, 1, 1), *[var(i) for i in (5, 4, 3, 2, 1, 0)])), None
    val = app(const("Eq.refl", 1), var(3), app(const("Quot.lift", 1, 1), *[var(i) for i in (5, 4, 3, 2, 1, 0)]))
    for d in reversed(u1):
        ty, val = pi(d, ty), lam(d, val)
    f.thm("sneaky", ty, val)
    write(f, "ours-lift-used", "a theorem that names our recursor", 2, "-", OURS, False, False)
    f = File()
    idp(f, AUX_SOUND)
    write(f, "ours-in-a-plain-file", "a theorem with that name in a file without axioms and quotients: a yes like any other", 0, 3, "The file has no axioms.", True, True)
    (out / "expected.tsv").write_text("".join(rows))
    (out / "referees.tsv").write_text("".join(referees))


main()
