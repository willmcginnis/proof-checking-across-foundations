#!/usr/bin/env python3
# SPDX-License-Identifier: MIT OR Apache-2.0
"""byte_files.py 0.1.0 (2026-12-23): byte_files.py FILE OUTDIR: copies of an accepted export, each changed a little in how it is written, and expected.tsv: name, yes or no.

Every copy whose name does not begin with `right` says the same as FILE, or nothing, but is not written as the exporter writes; each has to get no yes."""
import os
import re
import sys

src, out = sys.argv[1], sys.argv[2]
os.makedirs(out, exist_ok=True)
b = open(src, "rb").read()
lines = b.split(b"\n")[:-1]
want = {}


def put(name: str, data: bytes, yes: bool = False) -> None:
    if data == b and name != "right-same":
        sys.exit(f"byte_files: {name} changes nothing")
    open(os.path.join(out, name + ".ndjson"), "wb").write(data)
    want[name] = yes


def with_line(i: int, new: bytes) -> bytes:
    return b"\n".join([*lines[:i], new, *lines[i + 1:]]) + b"\n"


def first(start: bytes, has: bytes = b"") -> int:
    return next(i for i, x in enumerate(lines) if x.startswith(start) and has in x)


app = first(b'{"app":')
nam = first(b'{"in":', b'"str":"')
lev = first(b'{"il":')
thm = len(lines) - 1 - next(i for i, x in enumerate(reversed(lines)) if x.startswith(b'{"thm":'))
lam = first(b'{"ie":', b'"lam"')
put("right-same", b, True)
# spacing and key order
put("space-after-colon", with_line(app, lines[app].replace(b'"arg":', b'"arg": ')))
put("space-at-line-end", with_line(app, lines[app] + b" "))
put("space-at-line-start", with_line(app, b" " + lines[app]))
put("tab-in-list", with_line(thm, lines[thm].replace(b"[", b"[\t", 1)))
put("header-space", with_line(0, lines[0].replace(b'"meta":', b'"meta": ')))
put("keys-swapped", with_line(app, re.sub(rb'"arg":(\d+),"fn":(\d+)', rb'"fn":\2,"arg":\1', lines[app])))
put("index-first", with_line(app, re.sub(rb'^\{(.*),("ie":\d+)\}$', rb"{\2,\1}", lines[app])))
put("header-keys-swapped", with_line(0, re.sub(rb'("githash":"[^"]*"),("version":"[^"]*")', rb"\2,\1", lines[0])))
# records twice, out of order, numbers
put("term-twice", with_line(app, lines[app] + b"\n" + lines[app]))
put("term-again-with-its-own-number", with_line(app, lines[app] + b"\n" + re.sub(rb'"ie":\d+', b'"ie":99999999', lines[app])))
put("name-twice", with_line(nam, lines[nam] + b"\n" + lines[nam]))
put("level-twice", with_line(lev, lines[lev] + b"\n" + lines[lev]))
put("theorem-twice", with_line(thm, lines[thm] + b"\n" + lines[thm]))
put("header-twice", with_line(0, lines[0] + b"\n" + lines[0]))
two = next(i for i in range(1, len(lines) - 1) if lines[i].startswith(b'{"ie":') and lines[i + 1].startswith((b'{"ie":', b'{"app":', b'{"bvar"')) and
           re.search(rb'"ie":(\d+)', lines[i]).group(1) not in re.findall(rb":(\d+)", lines[i + 1].replace(b'"ie":', b'"x":')))
put("two-terms-exchanged", b"\n".join([*lines[:two], lines[two + 1], lines[two], *lines[two + 2:]]) + b"\n")
put("theorem-before-its-terms", b"\n".join([lines[0], lines[thm], *lines[1:thm], *lines[thm + 1:]]) + b"\n")
last_term = max(i for i, x in enumerate(lines) if b'"ie":' in x)
n = re.search(rb'"ie":(\d+)', lines[last_term]).group(1)
gap = with_line(last_term, lines[last_term].replace(b'"ie":' + n, b'"ie":' + str(int(n) + 1).encode()))
put("a-number-left-out", re.sub(rb'"(type|value|rhs)":' + n + rb"\b", rb'"\1":' + str(int(n) + 1).encode(), gap))
put("binder-name-that-is-not-there", with_line(lam, re.sub(rb'"name":\d+', b'"name":99999999', lines[lam])))
put("leading-zero", with_line(app, lines[app].replace(b'"ie":', b'"ie":0')))
put("leading-zero-in-list", with_line(thm, lines[thm].replace(b"[", b"[0", 1)))
put("number-with-exponent", with_line(app, re.sub(rb'"ie":(\d+)', rb'"ie":\1e0', lines[app])))
put("number-with-fraction", with_line(app, re.sub(rb'"ie":(\d+)', rb'"ie":\1.0', lines[app])))
put("number-as-string", with_line(app, re.sub(rb'"ie":(\d+)', rb'"ie":"\1"', lines[app])))
# strings
c = re.search(rb'"str":"([A-Za-z])', lines[nam]).group(1)
put("letter-as-escape", with_line(nam, lines[nam].replace(b'"str":"' + c, b'"str":"\\u%04x' % c[0])))
put("key-as-escape", with_line(app, lines[app].replace(b'"app"', b'"\\u0061pp"')))


def named(text: bytes) -> bytes:
    """The theorem's last name with `text` put before its last part."""
    k = int(re.search(rb'"name":(\d+)', lines[thm]).group(1))
    i = first(b'{"in":%d,"str"' % k)
    return with_line(i, lines[i].replace(b'"str":"', b'"str":"' + text))


for good, others in (("\\u001f", ["\\u001F", "\x1f"]), ("\\n", ["\\u000a", "\\u000A"]), ("\\r", ["\\u000d"]), ("\\u0009", ["\\t", "\t"]), ("\\u0008", ["\\b"]), ("\\u000c", ["\\f"]),
                     ('\\"', ["\\u0022"]), ("\\\\", ["\\u005c"]), ("/", ["\\/"]), ("\u00e9", ["\\u00e9"]), ("\x7f", ["\\u007f"]), ("\U0001d538", ["\\ud835\\udd38"])):
    code = "-".join(f"{ord(x):x}" for x in good[-4:]) if len(good) > 1 else f"{ord(good):x}"
    put(f"right-name-{code}", named(good.encode()), True)
    for j, o in enumerate(others):
        put(f"name-{code}-otherwise-{j}", named(o.encode()))
# ends
put("empty-line-at-end", b + b"\n")
put("space-at-end", b + b" ")
put("letter-at-end", b + b"x")
put("nul-at-end", b + b"\0")
put("no-last-line-feed", b[:-1])
put("cut-in-the-last-line", b[:-9])
put("cut-in-the-middle", b[: len(b) // 2] if b[len(b) // 2 - 1] != 10 else b[: len(b) // 2 - 2])
put("empty", b"")
put("header-alone-no-line-feed", lines[0])
put("crlf", b.replace(b"\n", b"\r\n"))
put("crlf-once", with_line(app, lines[app] + b"\r"))
put("byte-order-mark", b"\xef\xbb\xbf" + b)
put("empty-line-inside", with_line(app, lines[app] + b"\n"))
put("not-utf8", named(b"\xff"))
put("utf8-too-long", named(b"\xc1\xa1"))
# keys
put("key-more", with_line(app, lines[app].replace(b'{"app"', b'{"aaa":0,"app"')))
put("all-left-out", with_line(thm, re.sub(rb'"all":\[[\d,]*\],', b"", lines[thm])))
put("key-twice", with_line(lam, lines[lam].replace(b'"body":', b'"binderInfo":"default","body":')))
put("other-version", with_line(0, lines[0].replace(b'"format":{"version":"3.1.0"}', b'"format":{"version":"3.2.0"}')))
put("right-other-exporter", with_line(0, re.sub(rb'"name":"[^"]*"', b'"name":"by hand"', lines[0])), True)
# a file cut off at the end of a line is a shorter export: a yes, to what is left (`verify` names the last declaration)
put("right-last-theorem-cut-off", b"\n".join(lines[:thm]) + b"\n", True)
with open(os.path.join(out, "expected.tsv"), "w") as f:
    f.writelines(f"{k}\t{'yes' if v else 'no'}\n" for k, v in want.items())
print(f"{len(want)} files, {sum(want.values())} of them right")
