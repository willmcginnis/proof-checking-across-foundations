#!/usr/bin/env python3
# SPDX-License-Identifier: MIT OR Apache-2.0
"""book_propositions.py 1.0.0 (2026-12-23): ITEMS PROGRESS NAME=FILE...: how many of Principia Mathematica's numbered propositions stand for theorems of each list.

The rule is the formalization's own (its scripts/progress.py and docs/PROGRESS.md, "Units", at the commit the export was made from): ITEMS (its data/vol1_items.json) lists the
numbered items of volume I and says which are assertions: printed with the sign of assertion, and no definition, no primitive proposition, no rule in words. An assertion *C.D is stated when a theorem
is named for its number, PM.tC_D for *2 to *5 and PM.qC_D (or qC_D_neg) from *9 on. It is proved when it is stated and is not one of the primitive rules of the embedding said again
(PROGRESS, its data/progress.json, lists those: four). Copies (PM.QL.*, the theorems of *2 to *5 for formulas with apparent variables), variants, helpers and *9 by its own method (PM.F9.*) are not counted.
A FILE holds theorem names, one a line ("theorem: " in front is taken off). Prints, for each list, the count by chapter and in all, and against the first list what is missing."""
import collections
import json
import re
import sys


def main():
    items, progress = json.load(open(sys.argv[1])), json.load(open(sys.argv[2]))
    assertion = [x["id"] for x in items if x["cat"] == "assertion"]
    chapter = {x["id"]: x["chapter"] for x in items}
    again = set(progress["restated_primitives"])
    first = None
    for a in sys.argv[3:]:
        label, path = a.split("=", 1)
        names = {x.strip().removeprefix("theorem: ") for x in open(path) if x.strip()}
        stated = set()
        for x in names:
            m = re.fullmatch(r"PM\.(t|q)(\d+)_(\d+)(_neg)?", x)
            if m and (m[1] == "t") == (int(m[2]) <= 5) and not (m[4] and int(m[2]) < 11):
                stated.add(f"*{m[2]}.{m[3]}")
        stated &= set(assertion)
        proved = stated - again
        by = collections.Counter(chapter[i] for i in proved)
        print(f"{label}: {len(names)} theorems; numbered assertions of volume I stated {len(stated)}, proved {len(proved)} of {len(assertion)}; by chapter: "
              + ", ".join(f"*{c}: {by[c]}" for c in sorted(by)))
        if first is None:
            first = proved
        else:
            gone = sorted(first - proved, key=lambda i: [int(k) for k in i[1:].split(".")])
            print(f"  proved in the first list and not here: {len(gone)}{': ' + ', '.join(gone) if gone else ''}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
