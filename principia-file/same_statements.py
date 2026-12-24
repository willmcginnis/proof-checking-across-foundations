#!/usr/bin/env python3
# SPDX-License-Identifier: MIT OR Apache-2.0
"""same_statements.py 1.0.0 (2026-12-23): [--theorems PREFIX OUT] FULL PART: is every declaration of the export PART one of the export FULL, the same in every field?
Two exports number their names, levels and terms differently, so each name, level and term gets a digest (sha256) of all it is made of, and a declaration
the digest of its record with every number that points at one of them replaced by its digest: kind, name, level parameters, type, value, hints, constructors, recursors with
their rules, and the names listed with it. Binder names and binder kinds count too. Prints the counts, by kind, and every declaration of PART that differs from FULL's of that name or that FULL lacks;
exit 0 only when there is none. With --theorems the names of FULL's theorems that begin with PREFIX go to OUT. FULL is read once and needs some 40 bytes of memory for each of its terms."""
import collections
import hashlib
import json
import sys

ZERO = b"\0" * 32
NAMES = ("name", "ctor", "induct")  # fields that hold the number of a name
NAME_LISTS = ("all", "levelParams", "ctors")
TERMS = ("type", "value", "rhs")


class Table:
    """32 bytes for each number, for numbers given out in order from `first` on."""

    def __init__(self, first):
        self.first, self.b = first, bytearray()

    def add(self, i, d):
        if i != self.first + len(self.b) // 32:
            sys.exit(f"not in order: {i}")
        self.b += d

    def __getitem__(self, i):
        if i < self.first:
            return ZERO
        k = 32 * (i - self.first)
        d = bytes(self.b[k:k + 32])
        if len(d) != 32:
            sys.exit(f"no entry {i}")
        return d


def h(*parts):
    m = hashlib.sha256()
    for p in parts:
        p = p if isinstance(p, bytes) else str(p).encode("utf-8", "surrogatepass")
        m.update(len(p).to_bytes(8, "little"))
        m.update(p)
    return m.digest()


class Export:
    def __init__(self):
        self.n, self.l, self.e = Table(1), Table(1), Table(0)

    def field(self, k, v):
        if k in NAME_LISTS:
            if k == "ctors" and v and isinstance(v[0], dict):
                return [self.plain(x) for x in v]
            return [self.n[i].hex() for i in v]
        if k in NAMES:
            return self.n[v].hex()
        if k in TERMS:
            return self.e[v].hex()
        if isinstance(v, dict):
            return self.plain(v)
        if isinstance(v, list):
            return [self.plain(x) for x in v]
        return v

    def plain(self, d):
        return {k: self.field(k, v) for k, v in d.items()}

    def line(self, o):
        """None for a name, a level, a term or the header; else (kind, digest of the first name, digest of the record)."""
        n, l, e = self.n, self.l, self.e
        if "ie" in o:
            i = o.pop("ie")
            (k, v), = o.items()
            if k == "app":
                d = h(k, e[v["fn"]], e[v["arg"]])
            elif k in ("lam", "forallE"):
                d = h(k, n[v["name"]], v["binderInfo"], e[v["type"]], e[v["body"]])
            elif k == "const":
                d = h(k, n[v["name"]], *[l[u] for u in v["us"]])
            elif k == "sort":
                d = h(k, l[v])
            elif k == "letE":
                d = h(k, n[v["name"]], v["nondep"], e[v["type"]], e[v["value"]], e[v["body"]])
            elif k == "proj":
                d = h(k, n[v["typeName"]], v["idx"], e[v["struct"]])
            else:  # bvar, natVal, strVal
                d = h(k, v)
            e.add(i, d)
        elif "in" in o:
            i = o.pop("in")
            (k, v), = o.items()
            n.add(i, h(k, n[v["pre"]], v["str"] if k == "str" else v["i"]))
        elif "il" in o:
            i = o.pop("il")
            (k, v), = o.items()
            l.add(i, h(k, n[v]) if k == "param" else h(k, l[v]) if k == "succ" else h(k, l[v[0]], l[v[1]]))
        elif "meta" not in o:
            (k, v), = o.items()
            first = v["types"][0]["name"] if k == "inductive" else v["name"]
            return k, n[first], h(k, json.dumps(self.plain(v), sort_keys=True))
        return None


def main():
    args, prefix, out = sys.argv[1:], None, None
    if args[0] == "--theorems":
        prefix, out, args = args[1], args[2], args[3:]
    full, part = args
    want, text, p = {}, {0: ""}, Export()
    for line in open(part, encoding="utf-8"):
        o = json.loads(line)
        if "in" in o:
            q = o.get("str") or o["num"]
            s = str(q.get("str", q.get("i")))
            text[o["in"]] = text[q["pre"]] + "." + s if q["pre"] else s
        r = p.line(dict(o))
        if r:
            k, name, d = r
            if name in want:
                sys.exit("a name declared twice in PART")
            v = o[k]
            want[name] = (k, d, text[v["types"][0]["name"] if k == "inductive" else v["name"]])
    same, bad, met = collections.Counter(), [], set()
    f, seen, parts, thms = Export(), 0, [(0, "")], []
    for line in open(full, encoding="utf-8"):
        o = json.loads(line)
        if prefix is not None:
            if "in" in o:
                q = o.get("str") or o["num"]
                parts.append((q["pre"], str(q.get("str", q.get("i")))))
            elif "thm" in o:
                x, i = [], o["thm"]["name"]
                while i:
                    i, s = parts[i]
                    x.append(s)
                x = ".".join(reversed(x))
                if x.startswith(prefix):
                    thms.append(x)
        r = f.line(o)
        if r:
            seen += 1
            k, name, d = r
            if name in want:
                met.add(name)
                if want[name][:2] == (k, d):
                    same[k] += 1
                else:
                    bad.append(want[name][2])
    if out:
        with open(out, "w") as g:
            g.writelines(x + "\n" for x in thms)
    lacking = [v[2] for name, v in want.items() if name not in met]
    print(f"declarations: {len(want)} in the part, {seen} in the full export; the same in every field: {sum(same.values())} ({', '.join(f'{k} {n}' for k, n in sorted(same.items()))}); "
          f"different: {len(bad)}; not in the full export: {len(lacking)}")
    for x in bad:
        print(f"  different: {x}")
    for x in lacking:
        print(f"  not in the full export: {x}")
    return 1 if bad or lacking or not want else 0


if __name__ == "__main__":
    sys.exit(main())
