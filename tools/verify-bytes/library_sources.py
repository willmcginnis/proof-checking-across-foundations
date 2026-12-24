#!/usr/bin/env python3
# SPDX-License-Identifier: MIT OR Apache-2.0
"""library_sources.py 0.1.0 (2026-12-24): from which source files of Lean the constants of an export of Lean's library are, each with its copyright and author lines. Needs that Lean.

    python3 -I library_sources.py EXPORT.ndjson TOOLCHAIN_DIR        TOOLCHAIN_DIR: bin/lean, src/lean

Asks Lean itself for the module of every constant that the export declares (each proof declaration too), and reads the heads of those modules' sources."""
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

export, tool = Path(sys.argv[1]), Path(sys.argv[2])
names: dict[int, list[object]] = {0: []}
wanted: list[int] = []
for z in map(json.loads, export.read_text(encoding="utf-8").splitlines()[1:]):
    if "in" in z:
        w = z.get("str") or z["num"]
        names[z["in"]] = [*names[w["pre"]], w["str"] if "str" in w else w["i"]]
    for k in ("def", "thm", "axiom", "opaque", "quot"):
        if k in z and isinstance(z[k], dict):
            wanted.append(z[k]["name"])
    if b := z.get("inductive"):
        wanted += [x["name"] for part in ("types", "ctors", "recs") for x in b[part]]
SCRIPT = """import Lean
open Lean
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Init, importAll := true }] {} (level := .private)
  for l in (← IO.FS.lines args.head!) do
    let j ← IO.ofExcept (Json.parse l)
    let ps ← IO.ofExcept j.getArr?
    let n := ps.foldl (init := Name.anonymous) fun n p => match p with | .str s => .str n s | p => .num n (p.getNat?.toOption.getD 0)
    match env.getModuleIdxFor? n with
    | some i => IO.println s!"{env.header.moduleNames[i.toNat]!}\\t{n}"
    | none => IO.println s!"NONE\\t{n}"
"""
with tempfile.TemporaryDirectory() as t:
    d = Path(t)
    (d / "m.lean").write_text(SCRIPT, encoding="utf-8")
    (d / "names").write_text("".join(json.dumps(names[n], ensure_ascii=False) + "\n" for n in wanted), encoding="utf-8")
    r = subprocess.run([str(tool / "bin/lean"), "--run", str(d / "m.lean"), str(d / "names")], capture_output=True, text=True, check=False, cwd=d, env={**os.environ, "PATH": f"{tool / 'bin'}:{os.environ['PATH']}"})
if r.returncode:
    sys.exit(r.stdout[-500:] + r.stderr[-2000:])
mods: dict[str, list[str]] = {}
for x in r.stdout.splitlines():
    m, n = x.split("\t", 1)
    mods.setdefault(m, []).append(n)
print(f"{export.name}: {len(wanted)} constants, {len(mods)} source files")
for m in sorted(mods):
    f = tool / "src/lean" / (m.replace(".", "/") + ".lean")
    head = f.read_text(encoding="utf-8")[:900] if f.is_file() else ""
    who = " ".join(x.strip() for x in re.findall(r"(?m)^(?:Copyright.*|Authors?:.*(?:\n(?!-/).+)*)$", head.split("-/")[0]))
    print(f"  {m.replace('.', '/')}.lean\t{len(mods[m])} constants, e.g. {mods[m][0]}\t{who}")
