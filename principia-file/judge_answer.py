#!/usr/bin/env python3
# SPDX-License-Identifier: MIT OR Apache-2.0
"""judge_answer.py 0.3.2 (2026-12-24; 0.3.2: it counts "declaration records"; 0.3.1: the words of proved-core 0.14.3; 0.2.0: stops; 0.3.0: files without axioms: plain, and declines reads their answers too): is an answer of `proved-core verify --list` the one wanted, in every line that says something?

    python3 -I judge_answer.py yes      ANSWER RC ROOTS AXIOMS quotients|no-quotients
    python3 -I judge_answer.py plain    ANSWER RC ROOTS BOUND
    python3 -I judge_answer.py declines ANSWER RC NAMES budget|any
    python3 -I judge_answer.py refuses  ANSWER RC UNREAD
    python3 -I judge_answer.py stops    ANSWER RC

yes: exit code 0, the first line of a yes, universe levels below 4 there and in the line `bound:`, the axioms AXIOMS (names with commas between) and with them the quotient constants, or no line about these,
     and every name of ROOTS (a file, one a line) among the theorems listed; as many are listed as the first line says.
plain: the same for a file without axioms and quotient constants: the first line names none, there is no line about them, and the bound is BOUND.
declines: exit code 2, no bound; the declarations declined are the definitions and theorems NAMES (commas or blanks between), no others, each once; none rejected, and no member of an inductive
     block declined or assumed. With `budget` the reason for each is its work budget.
refuses: exit code 2 from the reader, for exactly the kinds of declaration that UNREAD (not_read.py's lines) lists, and nothing said about any declaration.
stops: exit code 2, the reader stopped because the projections of the file cost more than the one budget it has for them; no bound, and nothing said about any declaration.
Prints one line; exit 0 only if everything is as wanted. test_judge_answer.py feeds it altered answers.
"""
import re
import sys

QUOTIENTS = "Quot, Quot.mk, Quot.lift, Quot.ind"
WORDS = {"nested inductive type": "nested", "opaque constant": "opaque", "mutual inductive types": "mutual"}  # not_read.py's kinds, the reader's words


def said(lines, start):
    return [x[len(start):] for x in lines if x.startswith(start)]


def about_declarations(lines):
    """The lines of the detail that give a declaration another verdict than accepted: (verdict, rest)."""
    big = [(m[1], m[2]) for m in (re.match(r"(DECLINED|REJECTED|ASSUMED) (.*)", x) for x in lines[1:]) if m]
    # the answer on a file without axioms has these lines only once, in small letters
    return big or [(m[1].upper(), m[2]) for m in (re.match(r"  (declined|rejected|assumed) (.*)", x) for x in lines[1:]) if m]


def yes(lines, roots, axioms, quotients):
    bad = []
    first = re.fullmatch(r"ACCEPTED: all (\d+) (?:declaration )?records of the file \(theorems: (\d+); axioms: (.*?)(; with Lean's quotient constants)?\), universe levels below (\d+)", lines[0])
    if not first:
        return ["the first line is not that of a yes with axioms"]
    if first[5] != "4" or said(lines, "bound: ") != ["4"]:
        bad.append(f"the bound is not 4: {first[5]}, {said(lines, 'bound: ')}")
    if first[3] != ", ".join(axioms) or said(lines, "axioms: ") != [", ".join(axioms)]:
        bad.append(f"the axioms are not {', '.join(axioms)}: {first[3]}; {said(lines, 'axioms: ')}")
    if bool(first[4]) != quotients or said(lines, "quotient constants: ") != ([QUOTIENTS] if quotients else []):
        bad.append(f"the quotient constants are not {'the four' if quotients else 'absent'}: {first[4]}; {said(lines, 'quotient constants: ')}")
    if about_declarations(lines):
        bad.append(f"a yes with a declaration not accepted: {about_declarations(lines)[:3]}")
    listed = said(lines, "theorem: ")
    if len(listed) != int(first[2]):
        bad.append(f"{len(listed)} theorems listed, the first line says {first[2]}")
    missing = sorted(set(roots) - set(listed))
    if missing or not roots:
        bad.append(f"of {len(roots)} theorems asked for {len(missing)} are not listed: {missing[:5]}")
    return bad or f"yes, {first[1]} declaration records, bound 4, the axioms and quotient constants wanted; theorems listed: {len(listed)}; of the {len(roots)} asked for: {len(roots)}"


def plain(lines, roots, bound):
    first = re.fullmatch(r"ACCEPTED: all (\d+) (?:declaration )?records of the file \(theorems: (\d+)\), universe levels below (\d+)", lines[0])
    if not first:
        return ["the first line is not that of a yes without axioms"]
    bad = []
    if first[3] != bound or said(lines, "bound: ") != [bound]:
        bad.append(f"the bound is not {bound}: {first[3]}, {said(lines, 'bound: ')}")
    if said(lines, "axioms: ") or said(lines, "quotient constants: "):
        bad.append("a line about axioms or quotient constants")
    if about_declarations(lines):
        bad.append(f"a yes with a declaration not accepted: {about_declarations(lines)[:3]}")
    listed = said(lines, "theorem: ")
    if len(listed) != int(first[2]):
        bad.append(f"{len(listed)} theorems listed, the first line says {first[2]}")
    missing = sorted(set(roots) - set(listed))
    if missing or not roots:
        bad.append(f"of {len(roots)} theorems asked for {len(missing)} are not listed: {missing[:5]}")
    return bad or f"yes, {first[1]} declaration records, bound {bound}, no axioms; theorems listed: {len(listed)}; of the {len(roots)} asked for: {len(roots)}"


def declines(lines, names, budget):
    bad = []
    first = re.fullmatch(r"DECLINED: \d+ of \d+ declarations accepted \(theorems accepted: \d+ of \d+\); (\d+) declined; (\d+) members of (\d+) declined inductive blocks assumed", lines[0])
    if not first:
        return ["the first line is not that of a file read whole with declarations declined"]
    if first[1] != str(len(names)):
        bad.append(f"{first[1]} declined, {len(names)} wanted")
    if (first[2], first[3]) != ("0", "0"):
        bad.append(f"the first line says {first[2]} members of {first[3]} inductive blocks are assumed")
    if [x.split(" ")[0] for x in said(lines, "bound: ")] != ["none"]:
        bad.append("the line of the bound is not `none`")
    got = []
    for verdict, rest in about_declarations(lines):
        m = re.fullmatch(r"(?:theorem|definition) (\S+): (.*)", rest)
        if verdict != "DECLINED" or not m:
            bad.append(f"not a declined theorem or definition: {verdict} {rest[:120]}")
            continue
        got.append(m[1])
        if budget and not m[2].startswith("budget: "):
            bad.append(f"declined for another reason than its budget: {m[1]}")
    if sorted(got) != sorted(names):
        bad.append(f"declined and not named: {sorted(set(got) - set(names))}; named and not declined: {sorted(set(names) - set(got))}" + ("; a name twice" if len(set(got)) != len(got) else ""))
    return bad or f"declined: the {len(names)} declarations named before the run, and nothing else{', each for its budget' if budget else ''}"


def refuses(lines, kinds):
    unknown = [k for k in kinds if k not in WORDS]
    if unknown or not kinds:
        return [f"no word of the reader known for {unknown}" if unknown else "nothing to refuse the file for"]
    want = "DECLINED: outside the supported part: " + " ".join(sorted(WORDS[k] for k in kinds))
    if lines[0] != want:
        return [f"the first line is not `{want}`"]
    more = [x for x in lines[1:] if re.match("(ACCEPTED|DECLINED|REJECTED|ASSUMED|theorem: )", x)]
    return [f"more is said: {more[:3]}"] if more else f"refused by the reader for {', '.join(sorted(kinds))}, and for nothing else"


def stops(lines):
    want = ["DECLINED: a projection could not be rewritten: translation work budget exhausted (a higher --budget raises it)", "bound: none"]
    got = [x for x in lines if x]
    return f"the answer is not the two lines {want}: {got[:3]}".splitlines() if got != want else "declined by the reader, whose budget for the projections of a file ran out, and nothing else said"


def judge(what, path, rc, *rest):
    lines = open(path, encoding="utf-8").read().split("\n")
    if rc != {"yes": "0", "plain": "0", "declines": "2", "refuses": "2", "stops": "2"}[what]:
        return [f"exit code {rc}"]
    if what == "yes":
        return yes(lines, [x for x in open(rest[0], encoding="utf-8").read().split("\n") if x], rest[1].split(","), {"quotients": True, "no-quotients": False}[rest[2]])
    if what == "plain":
        return plain(lines, [x for x in open(rest[0], encoding="utf-8").read().split("\n") if x], rest[1])
    if what == "stops":
        return stops(lines)
    if what == "declines":
        return declines(lines, rest[0].replace(",", " ").split(), {"budget": True, "any": False}[rest[1]])
    return refuses(lines, {x.split("\t")[1] for x in open(rest[0], encoding="utf-8").read().split("\n") if x})


if __name__ == "__main__":
    r = judge(*sys.argv[1:])
    print(r + ": as wanted" if isinstance(r, str) else "NOT AS WANTED: " + "; ".join(r))
    sys.exit(0 if isinstance(r, str) else 1)
