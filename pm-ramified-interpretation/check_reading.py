#!/usr/bin/env python3
"""check_reading.py 1.2.0: put the database together, and compare what it assumes and what it states with the file and with reading.txt.

usage: check_reading.py PM_RAMIFIED_MM OUT_DIR [--metamath EXE]

PM_RAMIFIED_MM   metamath/pm-ramified.mm of the Principia formalization, release 18.0.0 (commit 75b7083)
OUT_DIR          a folder for interpretation.mm (that file, then setting.mm, then the proofs) and altered.mm, which has one proved statement turned round and which a verifier has to refuse
--metamath EXE   metamath.exe, to compare its list of the statements assumed under each conclusion with ours

That file, setting.mm, the proofs and the export have to be the ones with the sums below. What it checks:
  1. What setting.mm assumes, besides syntax rules: the 12 rules that assert a formula and the 49 judgment rules named here, and definitions. A rule is one of pm-ramified.mm with letters of other kinds,
     or is written out here (FORMS); its premises, their kind too, and the conditions on letters ($d) are compared. A definition has a sign that is new (`ex`: new for its kind of variable), signs on its right that come before it, no letter free
     there that is not on its left, and $d for its bound letters. setting.mm holds no proof.
  2. The proofs' text assumes nothing, leaves no step open, and uses no judgment [ A =Df B ] as a proposition.
  3. reading.txt: each line is read, no name stands twice; it has the seven abbreviations and the 22 definitions named here (SHORT, DEFINED). These are all that the eight statements need beside the signs of the
     file's functions and `Tcl`. The 22 definitions are those of setting.mm; with the abbreviations written out, `slice`, `codes` and `notall` are those of the proofs' text; all up to the names of bound letters.
  4. declarations.tsv lists the 364 records of the file, which are what its 192 theorems use; none is an axiom. For each of the 169 functions and 192 theorems the statement is the one that this program makes from the
     file, and part-0, part-2 to part-5 are the 361 of them joined by "and", each once.
  5. Each of the eight conclusions rests on all of the 26 rules named here that assert a formula (the 25 and `cv-mp`), and on no other.
Left to a reader: what the rules, the signs and reading.txt mean, and the way in which 4. makes a statement. It checks no proof: the verifiers do.
Python 3.11 or later, standard library only. Exit 0: all of it holds. 1: something does not. 2: a file or a program is missing, or a file is another one.
"""
import hashlib, json, lzma, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "metamath-harness"))
sys.setrecursionlimit(100000)
import axiom_dependence, mmlib  # noqa: E402

EXPORT = os.path.join(HERE, "..", "finite-tower-acceptance", "files", "star1-5-192.ndjson.xz")
SHA = {"pm-ramified.mm": "fa21ca4fef1a8250965c4a3feca7ea6d43d8c7621811910adb8d917e8d78ba10", "setting.mm": "4f0f472efc4e40b4380acbed3a5a7c243a9fb7b61344a070c7f50e713ebf05e4",
       "proofs.mm": "3f90224af141407778aa84bd8af5c4f40dccea4a2135821a4bd81fd80b53e3c1", "the file": "60951dbb78c132d31a2daab2ed816adb5d3b877ccd44b6519719cc1aea03e4be"}
CONCLUSIONS = ["slice", "part-0", "part-2", "part-3", "part-4", "part-5", "codes", "notall"]
ADDED = [f"ax-10.{n}-{k}" for k in ("q1", "q2", "q3") for n in (1, 11, 12)] + ["ax-12.1-q1", "ax-12.1-q2", "ax-12.11-q3"]
BOOK = ["ax-mp", "ax-taut", "ax-add", "ax-perm", "ax-assoc", "ax-sum", "ax-10.1", "ax-10.11", "ax-10.12", "ax-10.1-p1", "ax-10.11-p1", "ax-10.12-p1", "ax-12.1"]
RULES = set(ADDED + BOOK + ["cv-mp"])
# Each judgment rule of setting.mm, and each of its rules from *10, with the rule of pm-ramified.mm that it is with other letters. Those for which there is none are written out: hypotheses none, the formula, the $d.
LIKE = {f"ax-10.{n}-q{k}": f"ax-10.{n}-p1" for n in (1, 11, 12) for k in "123"} | {f"cv-{w}-q{k}": f"cv-{w}1" for w in ("bvac", "bneg", "bor", "bap", "all", "red", "cbv") for k in "123"}
LIKE |= {f"cv-ball-{a}-{b}": "cv-ball11" for a in ("0", "1", "q1", "q2", "q3") for b in ("0", "1", "q1", "q2", "q3") if "q" in a + b}
LIKE |= {"cv-bapp-q1": "cv-bapp1", "cv-bapp-q2": "cv-bapp1", "cv-bapp-q1a": "cv-bapp0", "cv-bapp-q2a": "cv-bapp0", "cv-bapp-q3a": "cv-bapp2a", "cv-bapp-q3b": "cv-bapp2b"}
FORMS = {"ax-12.1-q1": (r"( ex ( \ N!' . ( all ( \ f! . ( p <-> ( N!' f! ) ) ) ) ) )", "N!' p, N!' f!"),
         "ax-12.1-q2": (r"( ex ( \ S!'' . ( all ( \ N!' . ( p <-> ( S!'' N!' ) ) ) ) ) )", "S!'' p, S!'' N!'"),
         "ax-12.11-q3": (r"( ex ( \ R!!'' . ( all ( \ M!' . ( all ( \ N!' . ( p <-> ( R!!'' M!' N!' ) ) ) ) ) ) ) )", "R!!'' p, R!!'' M!', R!!'' N!', M!' N!'"),
         "cv-bapp-q3": (r"[ ( ( \ R!!'' . ( R!!'' M!' N!' ) ) Q!!'' ) =Df ( Q!!'' M!' N!' ) ]", "")}
DEFINED = set("Rem Eqn Zero Suc Her Nci Infin Op Recc Recr One Two Dbl Pair Var Neg Dis Fcl Fml Thm Nrec Frec".split())
SHORT = {"Fn1", "Fn2", "Fn3", "Fn4", "NatHolds", "FHolds", "ThmHolds"}
LETTER_KINDS = {"ind", "p1", "p2", "q1", "q2", "q3"}   # only letters are of these kinds, so two letters of two of them are never the same one, and no $d is needed
PARAMS, LETTERS = "PQRMN", [*"ABDEGHIJKLOSTUVWXYZ"] + [a + b for a in "ABC" for b in "ABCDEFGH"]
bad = 0


def say(ok, text):
    global bad
    bad |= not ok
    print("yes " if ok else "NO  ", text)


def text(name, path):
    data = (lzma.open if path.endswith(".xz") else open)(path, "rb").read()
    if name in SHA and hashlib.sha256(data).hexdigest() != SHA[name]: raise OSError(f"{name} is another file")
    return data.decode()


# ---- ordinary notation into Metamath's tokens

def letter(w):
    if w.endswith("''"): return w[:-2] + "!!''"
    if w.endswith("'"): return w[:-1] + "!''"
    return w if w in "uy" else w + "!" if w in "fg" else w + "!'"


def is_letter(w): return bool(re.fullmatch(r"[A-Z]'{0,2}|[fguy]", w))


class Notation:
    """∀ ∃ → ↔ ∨ ∧ ¬ and application; "short" names are written out."""
    def __init__(self): self.short = {}

    def __call__(self, text):
        self.t = re.findall(r"[A-Za-z0-9]+'*|[^\sA-Za-z0-9]", text); self.i = 0
        out = self.arrow(); assert self.i == len(self.t), (text, self.t[self.i:])
        return out

    def peek(self): return self.t[self.i] if self.i < len(self.t) else ""
    def take(self): self.i += 1; return self.t[self.i - 1]

    def arrow(self):
        a = self.joined("∧", self.negation)
        if self.peek() in ("→", "↔"):
            op = {"→": "->", "↔": "<->"}[self.take()]; return f"( {a} {op} {self.arrow()} )"
        return a

    def joined(self, sign, below):
        a = below()
        if self.peek() == sign: self.take(); return f"( {a} /\\ {self.joined(sign, below)} )"
        return a

    def negation(self):
        w = self.peek()
        if w == "¬": self.take(); return "-. " + self.negation()
        if w in "∀∃" and w:
            self.take(); vs = []
            while self.peek() != ",": vs.append(self.take())
            self.take(); body = self.arrow()
            for v in reversed(vs): body = f"( {'all' if w == '∀' else 'ex'} ( \\ {letter(v)} . {body} ) )"
            return body
        if w == "(": self.take(); a = self.arrow(); assert self.take() == ")"; return a
        words = [self.take()]
        while re.fullmatch(r"[A-Za-z0-9]+'*", self.peek()): words.append(self.take())
        if self.peek() == "=": self.take(); return f"( {letter(words[0])} = {letter(self.take())} )"
        return self.apply(words[0], words[1:])

    def apply(self, head, args):
        if head in self.short:
            params, body = self.short[head]; put = dict(zip(params, args)); assert len(params) == len(args)
            old = self.t, self.i
            words = re.findall(r"[A-Za-z0-9]+'*|[^\sA-Za-z0-9]", body); out = Notation(); out.short = self.short
            text = out(" ".join(put.get(w, w) for w in words)); self.t, self.i = old
            return text
        if not args: return head
        return "( " + " ".join([letter(head) if is_letter(head) else head] + [letter(a) for a in args]) + " )"


def plain(tokens):
    """A formula with its bound letters numbered from the outside in, so that two formulas differ only where more than such names differs."""
    if isinstance(tokens, str): tokens = tokens.split()
    out, scope, stack = [], {}, []
    for i, w in enumerate(tokens):
        if w == "(":
            bound = tokens[i + 2] if tokens[i + 1] == "\\" else None
            stack.append((bound, scope.get(bound)))
            if bound: scope[bound] = "#" + str(sum(b is not None for b, _ in stack)) + re.sub(r"[^!']", "", bound)
        out.append(scope.get(w) or w)
        if w == ")":
            bound, was = stack.pop()
            if bound: scope[bound] = was
    return out


def same(a, b): return plain(a) == plain(b)
def left(xs, op="/\\"): return xs[0] if len(xs) == 1 else f"( {left(xs[:-1], op)} {op} {xs[-1]} )"
def right(xs): return xs[0] if len(xs) == 1 else f"( {xs[0]} /\\ {right(xs[1:])} )"
def every(vs, body): return body if not vs else f"( all ( \\ {letter(vs[0])} . {every(vs[1:], body)} ) )"
def some(vs, body): return body if not vs else f"( ex ( \\ {letter(vs[0])} . {some(vs[1:], body)} ) )"
def of(sign, xs): return f"( {sign} {' '.join(letter(x) for x in xs)} )"


# ---- the file

class File:
    def __init__(self, text):
        self.names, self.expr, self.decl, self.kind = {0: ""}, {}, {}, {}; self.records = []
        for line in text.splitlines():
            r = json.loads(line)
            if "in" in r:
                s = r.get("str") or r["num"]; p = self.names[s["pre"]]; self.names[r["in"]] = (p + "." if p else "") + str(s.get("str", s.get("i")))
            elif "ie" in r: self.expr[r["ie"]] = r
            elif "il" not in r and "meta" not in r:
                k = next(iter(r)); q = r[k]; parts = [q] if "name" in q else q["types"] + q["ctors"] + q["recs"]
                self.records.append((k, self.names[parts[0]["name"]]))
                for t in parts: self.decl[self.names[t["name"]]] = t; self.kind[self.names[t["name"]]] = k

    def term(self, i):
        r = self.expr[i]
        if "bvar" in r: return ("v", r["bvar"])
        if "const" in r: return ("c", self.names[r["const"]["name"]])
        if "app" in r: return ("a", self.term(r["app"]["fn"]), self.term(r["app"]["arg"]))
        if "letE" in r: return ("let", *(self.term(r["letE"][k]) for k in ("type", "value", "body")))
        for k in ("lam", "forallE"):
            if k in r: return (k, self.term(r[k]["type"]), self.term(r[k]["body"]))
        if "sort" in r: return ("sort",)
        raise ValueError(f"an expression this program does not read: {r}")

    def uses(self, name):
        def consts(t): return {t[1]} if t[0] == "c" else set().union(*(consts(x) for x in t[1:] if isinstance(x, tuple)))
        d = self.decl[name]; return consts(self.term(d["type"])) | (consts(self.term(d["value"])) if "value" in d else set())


class Said:
    """What one declaration says: its letters, one fact for each application of a function, its premises, its value. Nothing is unfolded, and the same application gets the same letter."""
    def __init__(self, f, sign, name):
        self.sign, self.seen, self.facts, self.free = sign, {}, [], list(LETTERS); d = f.decl[name]
        self.function = f.kind[name] == "def"; t = f.term(d["value" if self.function else "type"]); types = []
        while t[0] in ("lam", "forallE"): types.append(t[1]); t = t[2]
        n = sum(x == ("c", "PM.F") for x in types); assert all(x == ("c", "PM.F") for x in types[:n]), name
        self.params = list(PARAMS[:n]); env = self.params + [None] * (len(types) - n); self.premises = []
        for i, x in enumerate(types[n:]): assert x[:2] == ("a", ("c", "PM.Thm")), name; self.premises.append(self.value(x[2], env[:n + i]))
        if not self.function: assert t[:2] == ("a", ("c", "PM.Thm")), name; t = t[2]
        self.root = self.value(t, env)

    def value(self, t, env):
        if t[0] == "v": return env[-1 - t[1]]
        h, args = t, []
        while h[0] == "a": args.append(h[2]); h = h[1]
        assert h[0] == "c", t
        xs = [self.value(x, env) for x in reversed(args)]; key = (h[1], *xs)
        if key not in self.seen: self.seen[key] = self.free.pop(0); self.facts.append((h[1], xs, self.seen[key]))
        return self.seen[key]

    def all_facts(self): return left([of(self.sign[h], xs + [v]) for h, xs, v in self.facts])

    def definition(self, name):
        """( SIGN p.. C ) =Df: for some values of the inner applications, each fact holds and the last one's value is C"""
        inner = [v for _, _, v in self.facts if v != self.root]; text = some(inner, self.all_facts())
        return of(self.sign[name], self.params + [self.root]), text

    def theorem(self, thm="Thm"):
        fml = left([of("Fml", [p]) for p in self.params]); hyp = f"( {fml} /\\ {self.all_facts()} )" if self.facts else fml
        if self.premises: hyp = f"( {hyp} /\\ {left([of(thm, [p]) for p in self.premises])} )"
        return every(self.params + [v for _, _, v in self.facts], f"( {hyp} -> {of(thm, [self.root])} )")


# ---- what is assumed

def kinds_of(db): return {db.varof[l]: db.stmts[l].typecode for l in db.varof}


def conditions(pairs, kind): return {frozenset(d) for d in pairs if not {kind[x] for x in d} <= LETTER_KINDS or len({kind[x] for x in d}) == 1}


def same_rule(db, new, old, kind):
    """Is the rule `new` the rule `old` with other letters, one for one, and with the same conditions on them?"""
    lines = lambda s: [[x.typecode, *x.expr] for x in [db.stmts[h] for h in s.mand if db.stmts[h].kind == "e"] + [s]]
    a, b = lines(db.stmts[new]), lines(db.stmts[old]); put = {}
    if [len(x) for x in a] != [len(x) for x in b]: return False
    for x, y in zip(sum(a, []), sum(b, [])):
        if (x in kind) != (y in kind) or (x not in kind or kind[x] == "wff") and x != y or put.setdefault(y, x) != x: return False
    return len(set(put.values())) == len(put) and conditions(db.stmts[new].dvs, kind) == conditions(({put[x] for x in d} for d in db.stmts[old].dvs), kind)


def definition_fault(db, l, kind, signs, known):
    """What is wrong with the definition `l`, or None. `signs`: the (sign, kinds of its letters) defined so far; `known`: the constants that may stand on its right."""
    s = db.stmts[l]; e = s.expr
    if e.count("=Df") != 1 or e[0] != "[" or e[-1] != "]" or s.mand != [h for h in s.mand if db.stmts[h].kind == "f"]: return "is not [ A =Df B ]"
    i = e.index("=Df"); lhs, rhs = e[1:i], e[i + 1:-1]; sign, letters = (lhs[1], lhs[2:-1]) if lhs[0] == "(" else (lhs[0], [])
    if len(lhs) != (len(letters) + 3 if letters else 1) or sign in kind or any(x not in kind for x in letters) or len(set(letters)) != len(letters): return "has more on its left than a sign and its letters"
    key = (sign, *(kind[x] for x in letters))
    if key in signs or sign != "ex" and sign in known: return "defines a sign that is not new"
    if set(rhs) - set(kind) - known or sign in rhs: return "uses a sign that does not come before it"
    bound = {rhs[k + 1] for k, w in enumerate(rhs) if w == "\\"}; free, scope = set(), []
    for k, w in enumerate(rhs):
        if w == "(": scope.append(rhs[k + 2] if rhs[k + 1] == "\\" else None)
        elif w == ")": scope.pop()
        elif w in kind and w not in scope: free.add(w)
    if not free <= set(letters) or bound & set(letters): return "has a letter that is free on its right alone, or bound though it is on its left"
    need = conditions(({b, x} for b in bound for x in bound | set(letters) if x != b), kind)
    if not need <= s.dvs: return "lacks a $d"
    if not any(x.kind == "a" and x.typecode == "wff" and x.expr == lhs for x in db.stmts.values()): return "has a left side that no line builds"
    signs.add(key); known.add(sign)


def main():
    if len(sys.argv) < 3: print(__doc__); sys.exit(2)
    exe = sys.argv[sys.argv.index("--metamath") + 1] if "--metamath" in sys.argv else None
    at = lambda name: os.path.join(HERE, name)
    try:
        base, setting, proofs, export = text("pm-ramified.mm", sys.argv[1]), text("setting.mm", at("setting.mm")), text("proofs.mm", at("proofs.mm.xz")), text("the file", EXPORT)
        table, reading = text("declarations.tsv", at("declarations.tsv")), text("reading.txt", at("reading.txt"))
        if exe and not os.access(exe, os.X_OK): raise OSError(f"{exe} is not a program")
    except OSError as e: print("NO READING:", e); sys.exit(2)
    f = File(export)
    os.makedirs(sys.argv[2], exist_ok=True); whole = base + "\n" + setting + "\n" + proofs; path = os.path.join(sys.argv[2], "interpretation.mm"); open(path, "w").write(whole)
    bare = lambda s: re.sub(r"\$\(.*?\$\)", " ", s, flags=re.S).split()
    db = mmlib.DB(whole, allow_d=True); st = db.stmts; old = set(mmlib.DB(base, allow_d=True).stmts); mine = [l for l in db.order if l not in old]

    say("$p" not in bare(setting), "setting.mm holds no proof")
    new = [l for l in mine if st[l].kind == "a"]; claims = [l for l in new if st[l].typecode == "|-"]; asserting = [l for l in claims if st[l].expr[0] != "["]; kind = kinds_of(db)
    defs = [l for l in claims if l.startswith("df-")]; judging = [l for l in claims if st[l].expr[0] == "[" and l not in defs]; named = set(LIKE) | set(FORMS)
    say(asserting == [l for l in db.order if l in ADDED] and len(asserting) == 12, f"it adds {len(new)} assumed statements; {len(asserting)} of them assert a formula, the twelve named here")
    say(set(judging) == named - set(ADDED) and len(judging) == 49, f"{len(judging)} are judgment rules, those named here")
    odd = [l for l in asserting + judging if l in named and not (same_rule(db, l, LIKE[l], kind) if l in LIKE else [st[l].expr, conditions(st[l].dvs, kind)] == [FORMS[l][0].split(), conditions((d.split() for d in FORMS[l][1].split(", ") if d), kind)] and not hyps(st, st[l]))]
    say(not odd, "each of these is a rule of pm-ramified.mm with other letters, or as written out here" + (": not " + " ".join(odd) if odd else ""))
    signs, known, faults = set(), set(mmlib.DB(base, allow_d=True).consts) | {"all"}, []
    for l in defs:
        why = definition_fault(db, l, kind, signs, known)
        if why: faults.append(f"{l} {why}")
    say(not faults, f"{len(defs)} are definitions, each of a new sign, by signs before it" + (": not so: " + "; ".join(faults) if faults else ""))
    say(all(st[l].typecode in ("wff", "ab-q1", "ab-q2", "ab-q3") for l in new if l not in claims), "the others are syntax rules")
    say(not set(bare(proofs)) & {"$a", "$c", "$v", "$f", "$["} and "?" not in "".join(w for w in bare(proofs) if "?" in w), f"the proofs' text has {bare(proofs).count('$p')} theorems, assumes nothing and leaves nothing open")
    try: direct, closure, _ = axiom_dependence.closures(db)
    except (mmlib.MMError, KeyError) as e: print("NO   the proofs do not fit what is assumed:", e, "\nRESULT something does not hold"); sys.exit(1)
    say(not [l for l in direct if "wdf" in direct[l]], "no proof uses a judgment as a proposition")

    rows = [l.split("\t") for l in table.splitlines()][1:]; rows = [(r + [""] * 5)[:5] for r in rows]; sign = {r[0]: r[2] for r in rows if r[1] == "function"}; label = {r[0]: r[3] for r in rows}; part = {r[0]: r[4] for r in rows}
    sign |= {"PM.F.neg": "Neg", "PM.F.or": "Dis"}; kinds = {"def": "function", "thm": "theorem", "inductive": "data type"}
    say([(kinds.get(k), n) for k, n in f.records] == [(r[1], r[0]) for r in rows] and len(rows) == 364, f"declarations.tsv has the {len(f.records)} records of the file, in order: {', '.join(f'{sum(k == x for k, _ in f.records)} {w}s' for x, w in kinds.items())}; none is an axiom")
    roots = [n for k, n in f.records if k == "thm"]; block = {n: [m for m in f.decl if m == r or m.startswith(r + ".") and f.kind[m] == "inductive"] for r in ("Nat", "PM.F", "PM.Thm") for n in f.decl if f.kind[n] == "inductive" and (n == r or n.startswith(r + "."))}
    seen, todo = set(), list(roots)
    while todo:
        n = todo.pop()
        if n not in seen: seen.add(n); todo += f.uses(n) | set(block.get(n, ()))
    say(seen == set(f.decl), "they are all that the theorems use, and everything that they use")
    other = [r[3] for r in rows if r[1] != "data type"]
    say(len(set(sign.values())) == len(sign) and len(set(other)) == len(other) == 361 and not set(other) & set(CONCLUSIONS), "each function has a sign of its own, and each function and theorem a statement of its own")
    say(all(r[2:] == ["-", "slice", "slice"] for r in rows if r[1] == "data type") and all(r[2] == "-" for r in rows if r[1] == "theorem") and {r[4] for r in rows if r[1] != "data type"} == {"part-0", "part-2", "part-3", "part-4", "part-5"}, "the three data types are put down for `slice`, the others for the five parts")

    definition = {}
    for l in new:
        if l.startswith("df-"): e = st[l].expr; i = e.index("=Df"); definition[e[2] if e[1] == "(" else e[1]] = (" ".join(e[1:i]), " ".join(e[i + 1:-1]))
    read, wrong, n = Notation(), [], 0; ctors = [x for x in ("mp", "taut", "add", "perm", "assoc", "sum")]
    say({n for n in f.decl if f.kind[n] == "inductive"} == {"Nat", "Nat.zero", "Nat.succ", "Nat.rec", "PM.F", "PM.F.var", "PM.F.neg", "PM.F.or", "PM.F.rec", "PM.Thm", "PM.Thm.rec"} | {"PM.Thm." + c for c in ctors}
        and [f.term(f.decl[n]["type"]) for n in ("PM.F.var", "PM.F.neg", "PM.F.or")] == [("forallE", ("c", "Nat"), ("c", "PM.F")), ("forallE", ("c", "PM.F"), ("c", "PM.F")), ("forallE", ("c", "PM.F"), ("forallE", ("c", "PM.F"), ("c", "PM.F")))],
        "the data types are Nat; PM.F, with a letter for each number, \"not\" and \"or\"; PM.Thm, with its rule and five axioms")
    made = {c: Said(f, sign, "PM.Thm." + c) for c in ctors}
    def closed(s): return f"( {made['mp'].theorem(s)} /\\ {right([made[c].theorem(s) for c in ctors[1:]])} )"
    lhs, rhs = definition["Tcl"]; say(same(rhs, closed("S'").replace("( S' ", "( S!'' ")) and lhs == "( Tcl S!'' )", "what Tcl asks is what the six constructors of PM.Thm in the file say")
    stated, names, unread, defined = {}, [], [], set()
    for line in reading.splitlines():
        line = line.strip()
        if not line or line[0] == "#": continue
        m = re.fullmatch(r"(short )?([A-Za-z0-9]+)((?: [A-Z]'{0,2}| [fguy])*) := (.+)|(codes|notall) : (.+)", line)
        if not m: unread.append(line[:60]); continue
        name = m[2] or m[5]; names.append(name); params = (m[3] or "").split()
        if m[5]: stated[name] = read(m[6])
        elif m[1]: read.short[name] = (params, m[4])
        elif name not in definition: unread.append(name)
        else:
            defined.add(name); lhs, rhs = definition[name]; want = "( " + " ".join([name] + [letter(x) for x in params]) + " )" if params else name; n += 1
            if not (len(want.split()) == len(lhs.split()) and want.split()[:2] == lhs.split()[:2] and same(every_of(want, read(m[4])), every_of(lhs, rhs))): wrong.append(name)
    need, todo = set(), [w for l in CONCLUSIONS for w in st[l].expr]
    while todo:
        w = todo.pop()
        if w in definition and w != "ex" and w not in need: need.add(w); todo += definition[w][1].split()
    need -= set(sign.values()) - {"Neg", "Dis"} | {"Tcl"}
    say(not unread and len(set(names)) == len(names) and defined == need == DEFINED and set(read.short) == SHORT and set(stated) == {"codes", "notall"}, f"reading.txt has the {len(DEFINED)} definitions that the eight statements need beside the functions' and Tcl, and the {len(SHORT)} abbreviations, each once" + (": not read: " + "; ".join(unread) if unread else ""))
    say(not wrong, f"the {n} definitions of reading.txt are those of setting.mm" + (": not " + " ".join(wrong) if wrong else ""))
    if set(stated) != {"codes", "notall"} or not SHORT <= set(read.short): print("RESULT something does not hold"); sys.exit(1)

    said, off = {}, []
    for k, name in f.records:
        if k == "inductive": continue
        s = Said(f, sign, name)
        if k == "def":
            lhs, rhs = s.definition(name); l2, r2 = definition[sign[name]]
            if not same(every_of(lhs, rhs), every_of(l2, r2)): off.append("the sign of " + name)
            said[name] = read(f"Fn{len(s.params)} Fml Fml {sign[name]}")
        else: said[name] = s.theorem()
        e = st[label[name]]
        if e.kind != "p" or e.typecode != "|-" or hyps(st, e) or not same(e.expr, f"( Infin -> {said[name]} )"): off.append(name)
    say(not off, "the statement of each of the 169 functions and 192 theorems is the one made from the file" + (": not " + " ".join(off[:5]) if off else ""))
    for p in ("part-0", "part-2", "part-3", "part-4", "part-5"):
        names = [n for k, n in f.records if k == "def" and part[n] == p] + [n for k, n in f.records if k == "thm" and part[n] == p]
        say(st[p].kind == "p" and not hyps(st, st[p]) and same(st[p].expr, f"( Infin -> {right([said[n] for n in names])} )"), f"{p} joins the statements of {len(names)} declarations")
    say(sorted(n for n in said) == sorted(n for n in part if part[n] != "slice"), "no declaration is left out")
    body = read.short.pop("ThmHolds")[1]
    thm = read_with(read, body, {"Mp Thm": made["mp"].theorem("Thm"), "Axs Thm": right([made[c].theorem("Thm") for c in ctors[1:]]), "Axs S'": right([made[c].theorem("S'") for c in ctors[1:]]).replace("( S' ", "( S!'' ")})
    first = [n for k, n in f.records if k != "inductive" and re.fullmatch(r"PM\.[st]2_0[1-8]", n)]; first.sort(key=lambda n: n[3] != "s")
    want = f"( Infin -> ( ( {read('NatHolds')} /\\ ( {read('FHolds')} /\\ ( {said['PM.F.imp']} /\\ {thm} ) ) ) /\\ {right([said[n] for n in first])} ) )"
    say(st["slice"].kind == "p" and not hyps(st, st["slice"]) and same(st["slice"].expr, want), "`slice` says of the three data types what reading.txt says, and of \"implies\" and *2.01 to *2.08 the same as the parts")
    for l in ("codes", "notall"): say(st[l].kind == "p" and not hyps(st, st[l]) and same(st[l].expr, stated[l]), f"`{l}` is as in reading.txt")

    for l in CONCLUSIONS:
        rules = {r for r in closure[l] if st[r].typecode == "|-" and st[r].expr[0] != "["}; line = f"{l} rests on the {len(rules)} rules that assert a formula" + ("" if rules == RULES else ": but for " + " ".join(rules ^ RULES))
        if exe:
            log = subprocess.run([exe, f'read "{path}"', "set width 99999", f"show trace_back {l} /axioms", "quit"], capture_output=True, text=True).stdout
            m = re.search(r"assumes the following axioms \(\$a statements\):\n((?:  .*\n?)*)", log); line += "; metamath.exe lists the same"; rules = rules if m and set(m[1].split()) == closure[l] else {"metamath.exe lists others"}
        say(rules == RULES, line)
    print("     the rules:", " ".join(r for r in db.order if r in RULES))

    head = next(m for m in re.finditer(r"  notall \$p .*?\$=", proofs, re.S)); t = head[0].replace("-. ( Thm C!' ) ) ) ) ) )", "( Thm C!' ) ) ) ) ) )", 1)
    if t == head[0]: print("NO   altered.mm is not altered"); sys.exit(1)
    open(os.path.join(sys.argv[2], "altered.mm"), "w").write(base + "\n" + setting + "\n" + proofs[:head.start()] + t + proofs[head.end():])
    print("RESULT", "something does not hold" if bad else f"all of it holds. Now the verifiers: {path} has to be accepted, altered.mm beside it refused"); sys.exit(int(bad))


def hyps(st, e): return [h for h in e.mand if st[h].kind == "e"]


def every_of(lhs, rhs):
    """a definition with its own letters bound too, in their order"""
    for v in reversed([w for w in lhs.split() if re.search(r"!|^[a-z]$", w)]): rhs = f"( all ( \\ {v} . {rhs} ) )"
    return rhs


def read_with(read, text, put):
    """text in ordinary notation, in which the pieces named in `put` stand for finished formulas"""
    names = {}
    for i, (k, v) in enumerate(put.items()): text = text.replace(k, f"Piece{i}"); names[f"Piece{i}"] = v
    return " ".join(names.get(w, w) for w in read(text).split())


if __name__ == "__main__": main()
