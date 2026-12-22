"""mmlib 0.2.0 (2026-12-22): a small Metamath reader for the pm-mm audit.

Written for this audit (not from the harness). It reads a database without file inclusion
($[ $]), works out each assertion's
mandatory hypotheses, and turns a proof (compressed or normal) into a tree of steps. It checks
nothing about validity: the six verifiers do that. pm.mm has no $d, so a $d makes it stop unless the
caller asks for them: DB(text, allow_d=True) reads them (0.2.0) and keeps, per assertion, `dvs`, the pairs
among its mandatory variables; it checks none of them. Tests: test_mmlib_and_axiom_dependence.py. Run only inside a throwaway container.
"""
import re


class MMError(Exception):
    pass


class Stmt:
    __slots__ = ("label", "kind", "typecode", "expr", "proof", "mand", "seq", "scope_e", "dvs")

    def __init__(self, label, kind, typecode, expr, seq):
        self.label, self.kind, self.typecode, self.expr, self.seq = label, kind, typecode, expr, seq
        self.proof, self.mand, self.scope_e, self.dvs = None, [], [], frozenset()


class Node:
    __slots__ = ("label", "kids")

    def __init__(self, label, kids):
        self.label, self.kids = label, kids


def tokens(text):
    out, incomment = [], False
    for w in text.split():
        if incomment:
            if w == "$)":
                incomment = False
            continue
        if w == "$(":
            incomment = True
            continue
        if w in ("$[", "$]"):
            raise MMError("file inclusion is not supported")
        out.append(w)
    return out


class DB:
    def __init__(self, text, allow_d=False):
        self.stmts, self.order, self.consts, self.vars, self.varof = {}, [], [], [], {}
        toks, i, seq = tokens(text), 0, 0
        frames = [{"f": [], "e": [], "d": []}]
        while i < len(toks):
            t = toks[i]
            if t == "${":
                frames.append({"f": [], "e": [], "d": []}); i += 1; continue
            if t == "$}":
                frames.pop(); i += 1; continue
            if t in ("$c", "$v", "$d"):
                j = toks.index("$.", i)
                if t == "$d":
                    if not allow_d:
                        raise MMError("$d is not supported")
                    vs = toks[i + 1:j]
                    frames[-1]["d"] += [frozenset((a, b)) for k, a in enumerate(vs) for b in vs[k + 1:]]
                    i = j + 1; continue
                (self.consts if t == "$c" else self.vars).extend(toks[i + 1:j]); i = j + 1; continue
            label, kw = t, toks[i + 1]
            seq += 1
            if kw in ("$f", "$e", "$a"):
                j = toks.index("$.", i + 2)
                body = toks[i + 2:j]
                st = Stmt(label, kw[1], body[0], body[1:], seq)
                i = j + 1
            elif kw == "$p":
                j = toks.index("$=", i + 2)
                k = toks.index("$.", j)
                body = toks[i + 2:j]
                st = Stmt(label, "p", body[0], body[1:], seq)
                st.proof = toks[j + 1:k]
                i = k + 1
            else:
                raise MMError(f"unexpected token {kw!r} after {label!r}")
            if label in self.stmts:
                raise MMError(f"duplicate label {label}")
            self.stmts[label] = st
            self.order.append(label)
            if st.kind == "f":
                frames[-1]["f"].append(label); self.varof[label] = st.expr[0]
            elif st.kind == "e":
                frames[-1]["e"].append(label)
            else:
                active_f = [l for fr in frames for l in fr["f"]]
                active_e = [l for fr in frames for l in fr["e"]]
                vs = set(x for x in st.expr if x in self.vars)
                for e in active_e:
                    vs |= set(x for x in self.stmts[e].expr if x in self.vars)
                mf = [l for l in active_f if self.varof[l] in vs]
                st.mand = sorted(mf + active_e, key=lambda l: self.stmts[l].seq)
                st.scope_e = active_e
                st.dvs = frozenset(d for fr in frames for d in fr["d"] if d <= vs)

    def assertions(self, kind=None):
        return [self.stmts[l] for l in self.order
                if self.stmts[l].kind in ("a", "p") and (kind is None or self.stmts[l].kind == kind)]


def decode_letters(letters):
    """Compressed proof letters -> list of ints (0 = Z, a save)."""
    nums, n = [], 0
    for ch in letters:
        if "U" <= ch <= "Y":
            n = n * 5 + (ord(ch) - ord("U") + 1)
        elif "A" <= ch <= "T":
            nums.append(n * 20 + (ord(ch) - ord("A") + 1)); n = 0
        elif ch == "Z":
            if n:
                raise MMError("Z inside a number")
            nums.append(0)
        else:
            raise MMError(f"bad proof letter {ch!r}")
    if n:
        raise MMError("proof ends inside a number")
    return nums


def encode_num(n):
    s = chr(ord("A") + (n - 1) % 20); n = (n - 1) // 20
    while n > 0:
        s = chr(ord("U") + (n - 1) % 5) + s; n = (n - 1) // 5
    return s


def encode_nums(nums):
    return "".join("Z" if n == 0 else encode_num(n) for n in nums)


def split_compressed(st):
    p = st.proof
    if not p or p[0] != "(":
        return None
    k = p.index(")")
    return p[1:k], "".join(p[k + 1:])


def proof_tree(db, st):
    """The proof of $p st as a tree (shared subtrees are the same Node object)."""
    stack, saved = [], []

    def apply(lab):
        s = db.stmts.get(lab)
        if s is None:
            raise MMError(f"{st.label}: unknown label {lab}")
        if s.kind in ("f", "e"):
            return Node(lab, [])
        k = len(s.mand)
        if len(stack) < k:
            raise MMError(f"{st.label}: stack underflow at {lab}")
        kids = stack[len(stack) - k:] if k else []
        del stack[len(stack) - k:]
        return Node(lab, kids)

    comp = split_compressed(st)
    if comp is None:
        for lab in st.proof:
            stack.append(apply(lab))
    else:
        labels, letters = comp
        m, L = len(st.mand), len(labels)
        for n in decode_letters(letters):
            if n == 0:
                saved.append(stack[-1]); continue
            if n <= m:
                stack.append(Node(st.mand[n - 1], []))
            elif n <= m + L:
                stack.append(apply(labels[n - m - 1]))
            else:
                stack.append(saved[n - m - L - 1])
    if len(stack) != 1:
        raise MMError(f"{st.label}: proof leaves {len(stack)} items on the stack")
    return stack[0]


def used_labels(root):
    seen, out, todo = set(), set(), [root]
    while todo:
        n = todo.pop()
        if id(n) in seen:
            continue
        seen.add(id(n)); out.add(n.label); todo.extend(n.kids)
    return out


def proof_span(text, label):
    """(start, end) of the text between '$=' and '$.' of $p LABEL in the source text."""
    m = re.search(r"(?:^|\s)" + re.escape(label) + r"\s+\$p\s.*?\$=(.*?)\$\.", text, re.S)
    if not m:
        raise MMError(f"no $p {label} in the text")
    return m.start(1), m.end(1)


def statement_span(text, label):
    m = re.search(r"(?:^|\s)" + re.escape(label) + r"\s+\$p\s(.*?)\$=", text, re.S)
    if not m:
        raise MMError(f"no $p {label} in the text")
    return m.start(1), m.end(1)


def format_compressed(labels, letters, indent="    ", width=95):
    lines, cur = [], indent + "("
    for lab in labels + [")"]:
        if len(cur) + 1 + len(lab) > width:
            lines.append(cur); cur = indent + lab
        else:
            cur += " " + lab
    lines.append(cur)
    w = width - len(indent)
    for i in range(0, len(letters), w):
        lines.append(indent + letters[i:i + w])
    return "\n" + "\n".join(lines) + " "
