#!/usr/bin/env python3
"""axiom_audit.py 0.1.0 (2026-11-29): which $a statements each $p of pm.mm rests on.

usage: axiom_audit.py PM_MM INDEX_JSON METAMATH_EXE METAMATH_KNIFE OUT_DIR

Written for this pm.mm audit.
1. Classifies every $a: A (PM's primitive propositions, rule and definitions, with PM number),
   B (syntax for PM's signs), C (not PM's: the judgment and the cv- rules), D (anything else, or a
   known label whose statement is not the expected text).
2. For every $p, the $a statements its proof uses, directly and transitively (own proof reader,
   mmlib.py).
3. Cross-checks: metamath.exe `show trace_back L /axioms` for every $p; metamath-knife -X (its
   file lists ax- labels only); the companion project's index (`axioms` field).
Prints tab-separated tables between BEGIN-x / END-x lines; exit 1 if a cross-check disagrees or
a class-D statement exists. Run only inside a throwaway container.
"""
import collections, json, os, re, subprocess, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mmlib  # noqa: E402

pm_mm, index_json, mm_exe, knife, out = sys.argv[1:6]
os.makedirs(out, exist_ok=True)
db = mmlib.DB(open(pm_mm, encoding="utf-8").read())

# label -> (class, PM reference, expected hypotheses, expected statement). The statements were
# read against PM's text as the companion project's comments quote it (*1.1-*1.6 p. 98-101, *1.01 p. 98,
# *3.01 p. 116, *4.01 p. 122); the expected text pins the classification to content, not labels.
KNOWN = {
    "ax-mp": ("A", "*1.1 (and *1.11)", ["|- p", "|- ( p -> q )"], "|- q"),
    "ax-taut": ("A", "*1.2 Taut", [], "|- ( ( p \\/ p ) -> p )"),
    "ax-add": ("A", "*1.3 Add", [], "|- ( q -> ( p \\/ q ) )"),
    "ax-perm": ("A", "*1.4 Perm", [], "|- ( ( p \\/ q ) -> ( q \\/ p ) )"),
    "ax-assoc": ("A", "*1.5 Assoc", [], "|- ( ( p \\/ ( q \\/ r ) ) -> ( q \\/ ( p \\/ r ) ) )"),
    "ax-sum": ("A", "*1.6 Sum", [], "|- ( ( q -> r ) -> ( ( p \\/ q ) -> ( p \\/ r ) ) )"),
    "df-imp": ("A", "*1.01 Df", [], "|- [ ( p -> q ) =Df ( -. p \\/ q ) ]"),
    "df-and": ("A", "*3.01 Df", [], "|- [ ( p /\\ q ) =Df -. ( -. p \\/ -. q ) ]"),
    "df-iff": ("A", "*4.01 Df", [], "|- [ ( p <-> q ) =Df ( ( p -> q ) /\\ ( q -> p ) ) ]"),
    "wn": ("B", "syntax; counterpart of *1.7", [], "wff -. p"),
    "wo": ("B", "syntax; counterpart of *1.71", [], "wff ( p \\/ q )"),
    "wi": ("B", "syntax for the defined sign of *1.01", [], "wff ( p -> q )"),
    "wa": ("B", "syntax for the defined sign of *3.01", [], "wff ( p /\\ q )"),
    "wb": ("B", "syntax for the defined sign of *4.01", [], "wff ( p <-> q )"),
    "wdf": ("C", "syntax of the judgment; PM has no such sign", [], "wff [ p =Df q ]"),
    "cv-refl": ("C", "not PM's", [], "|- [ p =Df p ]"),
    "cv-sym": ("C", "not PM's", ["|- [ p =Df q ]"], "|- [ q =Df p ]"),
    "cv-trans": ("C", "not PM's", ["|- [ p =Df q ]", "|- [ q =Df r ]"], "|- [ p =Df r ]"),
    "cv-neg": ("C", "not PM's", ["|- [ p =Df q ]"], "|- [ -. p =Df -. q ]"),
    "cv-or": ("C", "not PM's", ["|- [ p =Df q ]", "|- [ r =Df s ]"], "|- [ ( p \\/ r ) =Df ( q \\/ s ) ]"),
    "cv-mp": ("C", "not PM's", ["|- p", "|- [ p =Df q ]"], "|- q"),
}


def text(st):
    return " ".join([st.typecode] + st.expr)


bad = 0
cls = {}
print("BEGIN-AXIOMS")
print("label\tclass\tpm\thypotheses\tstatement\tnote")
for st in db.assertions("a"):
    hyps = [text(db.stmts[h]) for h in st.mand if db.stmts[h].kind == "e"]
    k = KNOWN.get(st.label)
    note = ""
    if k is None:
        c, ref, note = "D", "", "label not in the audit's table"
    elif k[2] != hyps or k[3] != text(st):
        c, ref, note = "D", k[1], "statement is not the expected text"
    else:
        c, ref = k[0], k[1]
    if c == "D":
        bad = 1
    cls[st.label] = c
    print(f"{st.label}\t{c}\t{ref}\t{' ; '.join(hyps)}\t{text(st)}\t{note}")
print("END-AXIOMS")
missing = sorted(set(KNOWN) - set(cls))
print("known labels absent from the database:", " ".join(missing) or "none")

# ---- proofs: round trip of the compressed encoding (a control on the reader), direct use, closure
rt_ok = rt_n = 0
direct, closure = {}, {}
for st in db.assertions("p"):
    comp = mmlib.split_compressed(st)
    if comp:
        rt_n += 1
        rt_ok += mmlib.encode_nums(mmlib.decode_letters(comp[1])) == comp[1]
    used = mmlib.used_labels(mmlib.proof_tree(db, st))
    d = {l for l in used if db.stmts[l].kind in ("a", "p")}
    direct[st.label] = d
    clo = set()
    for l in d:
        clo |= {l} if db.stmts[l].kind == "a" else closure[l]
    closure[st.label] = clo
print(f"compressed-proof round trip: {rt_ok} of {rt_n} re-encode to the same letters")
if rt_ok != rt_n:
    bad = 1

thms = [st.label for st in db.assertions("p")]
print("BEGIN-THEOREMS")
print("label\tA\tB\tC\tD\tdirect_C")
for t in thms:
    by = collections.defaultdict(list)
    for a in sorted(closure[t]):
        by[cls[a]].append(a)
    dc = sorted(l for l in direct[t] if db.stmts[l].kind == "a" and cls[l] == "C")
    print(t + "\t" + "\t".join(" ".join(by[c]) or "-" for c in "ABCD") + "\t" + (" ".join(dc) or "-"))
print("END-THEOREMS")

print("BEGIN-USE-COUNTS")
print("label\tclass\ttheorems_using_transitively\ttheorems_using_directly")
for st in db.assertions("a"):
    nt = sum(st.label in closure[t] for t in thms)
    nd = sum(st.label in direct[t] for t in thms)
    print(f"{st.label}\t{cls[st.label]}\t{nt}\t{nd}")
print("END-USE-COUNTS")
noc_t = [t for t in thms if not any(cls[a] == "C" for a in closure[t])]
noc_d = [t for t in thms if not any(db.stmts[l].kind == "a" and cls[l] == "C" for l in direct[t])]
print(f"theorems ({len(thms)}) using no class-C statement transitively: {len(noc_t)}: {' '.join(noc_t) or '-'}")
print(f"theorems using no class-C statement in their own proof: {len(noc_d)}: {' '.join(noc_d) or '-'}")
noa = [t for t in thms if not any(cls[a] == "A" and a.startswith("df-") for a in closure[t])]
print(f"theorems using no definition (df-) transitively: {len(noa)}: {' '.join(noa) or '-'}")

# ---- cross-check 1: metamath.exe trace_back /axioms
proved = {t: {a for a in closure[t] if db.stmts[a].typecode == "|-"} for t in thms}
cmds = [f'read "{pm_mm}"', "set width 99999"] + [f"show trace_back {t} /axioms" for t in thms] + ["quit"]
mm_out = subprocess.run([mm_exe] + cmds, capture_output=True, text=True).stdout
open(os.path.join(out, "metamath-trace-back.txt"), "w").write(mm_out)
mm = {}
for m in re.finditer(r'Statement "([^"]+)" assumes the following axioms \(\$a statements\):\n((?:  .*\n?)*)', mm_out):
    mm[m.group(1)] = set(m.group(2).split()) - {"(None)"}  # metamath.exe prints (None) for an empty list
for m in re.finditer(r'Statement "([^"]+)" assumes no axioms', mm_out):
    mm[m.group(1)] = set()
# metamath.exe's /axioms list includes the syntax $a statements, so it is compared with the whole closure
agree = [t for t in thms if mm.get(t) == closure[t]]
print(f"metamath.exe trace_back /axioms: read for {len(mm)} of {len(thms)} theorems; "
      f"equal to this audit's closure (all $a, syntax included) for {len(agree)}")
for t in [t for t in thms if t not in agree][:5]:
    print(f"  DIFF {t}: metamath.exe {sorted(mm.get(t, ['<none read>']))} audit {sorted(closure[t])}")
if len(agree) != len(thms):
    bad = 1

# ---- cross-check 2: metamath-knife -X (ax- labels only)
axf = os.path.join(out, "knife-axiom-use.txt")
if os.access(knife, os.X_OK):
    r = subprocess.run([knife, pm_mm, "-X", axf], capture_output=True, text=True)
else:
    r = subprocess.CompletedProcess([knife], 127, "", "NOT RUN: no metamath-knife binary at " + knife)
kn = {}
if r.returncode == 0 and os.path.exists(axf):
    for line in open(axf, encoding="utf-8"):
        lab, sep, rest = line.partition(":")
        if sep:
            kn[lab.strip()] = set(rest.split())
kagree = [t for t in thms if t in kn and kn[t] == {a for a in proved[t] if a.startswith("ax-")}]
kall = [t for t in thms if t in kn and kn[t] == proved[t]]
print(f"metamath-knife -X: rc={r.returncode}; read for {len(kn)} labels; equal to this audit's ax- part "
      f"for {len(kagree)} of {len(thms)} (equal to the whole |- closure for {len(kall)})")
if kn:
    t0 = thms[0]
    print(f"  sample: knife {t0}: {sorted(kn.get(t0, []))}")
if r.returncode != 0:
    print("  knife stderr: " + r.stderr.strip()[:500])
for t in [t for t in thms if t not in kagree][:5]:
    print(f"  DIFF {t}: knife {sorted(kn.get(t, ['<none read>']))} audit {sorted(a for a in proved[t] if a.startswith('ax-'))}")
if len(kagree) != len(thms):
    bad = 1

# ---- cross-check 3: the companion project's index
idx = json.load(open(index_json, encoding="utf-8"))
iagree, iseen = 0, 0
for th in idx["theorems"]:
    iseen += 1
    a = th.get("axioms", {})
    s = set(a.get("pm_primitive", [])) | set(a.get("pm_definitions", [])) | set(a.get("scaffolding", []))
    if th["label"] in proved and s == proved[th["label"]]:
        iagree += 1
    elif th["label"] in proved:
        print(f"  INDEX DIFF {th['label']}: index {sorted(s)} audit {sorted(proved[th['label']])}")
print(f"index axioms field: {iagree} of {iseen} equal to this audit's |- closure")
if iagree != iseen or iseen != len(thms):
    bad = 1
print(f"axiom_audit: {'OK' if not bad else 'SOMETHING DISAGREES OR IS CLASS D'}")
sys.exit(bad)
