#!/usr/bin/env bash
# SPDX-License-Identifier: MIT OR Apache-2.0
# run.sh 0.1.0 (2026-12-22): tests of the command `proved-core verify`, on small files made here.
#   bash verify-tests/run.sh [ARENA-DIR]       from the repository root (elsewhere, with the path to this file); needs bash, python3 and elan
# Builds proved-core, then prints one line "RESULT <name> pass|FAIL ..." for each of:
#   command  proved-core/ProvedCoreTests/EveryFileCommand.lean: `verify` runs ProvedCore.checkFile, and exit code 0 is its
#            yes, for a file that was read and whose header was taken
#   levels   the 14 files of level_files.py, each with the exit code and the bound written beside it
#   shapes   the 27 files of shape_files.py, each with the exit code, the bound and the text written beside it
#   arena    only with ARENA-DIR: no file of its bad/ gets a yes, and at least one file of its good/ does. ARENA-DIR is
#            con-leche's tests/arena/lean-arena-tests.tar.gz at its commit 4d39834, unpacked
# Exit: 0 all passed, 1 a check failed, 2 usage or setup.
set -u
here=$(cd "$(dirname "$0")" && pwd) || exit 2
core=$here/../proved-core
arena=${1:-}
if [ $# -gt 1 ] || { [ -n "$arena" ] && [ ! -d "$arena/bad" ]; }; then sed -n '3,12p' "$0"; exit 2; fi
work=$(mktemp -d) || exit 2
trap 'find "$work" -depth -delete' EXIT
fails=0
result() { if [ "$2" = yes ]; then echo "RESULT $1 pass $3"; else echo "RESULT $1 FAIL $3"; fails=$((fails + 1)); fi; }

(cd "$core" && lake build proved-core ProvedCoreMain) >"$work/build.log" 2>&1 || { tail -n 40 "$work/build.log"; echo "the build of proved-core failed"; exit 2; }
pc=$core/.lake/build/bin/proved-core
"$pc" --version

# verify FILE: sets rc and bound; the output is in $work/v.out
verify() {
  "$pc" verify "$1" >"$work/v.out" 2>&1
  rc=$?
  bound=$(sed -n 's/^bound: \([0-9a-z]*\).*/\1/p' "$work/v.out" | head -n 1)
}

(cd "$core" && lake env lean ProvedCoreTests/EveryFileCommand.lean) >"$work/cmd.out" 2>&1
rc=$?
n=$(grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]$' "$work/cmd.out")
result command "$([ $rc -eq 0 ] && [ "$n" -eq 5 ] && echo yes || echo no)" "lean exit code $rc; theorems with the three standard axioms: $n (want 5)"

for kind in level shape; do
  python3 -I "$here/${kind}_files.py" "$work/$kind" || exit 2
  ok=yes n=0
  # an empty field is written as "-" first: `read` would join two tabs
  while IFS=$'\t' read -r name want wantb text; do
    verify "$work/$kind/$name.ndjson"
    n=$((n + 1))
    if [ "$rc" != "$want" ] || { [ "$wantb" != - ] && [ "$bound" != "$wantb" ]; } || ! grep -qF -- "${text:-}" "$work/v.out"; then
      ok=no
      echo "  $name: exit code $rc, bound ${bound:-none printed}; want $want, $wantb, and the text: ${text:-}"
      sed 's/^/    /' "$work/v.out"
    fi
  done < <(sed 's/\t\t/\t-\t/' "$work/$kind/expected.tsv")
  want=14
  [ $kind = level ] || want=27
  result "${kind}s" "$([ $ok = yes ] && [ $n -eq $want ] && echo yes || echo no)" "$n files (want $want)"
done

if [ -n "$arena" ]; then
  bad=0 badyes=0 good=0 goodyes=0
  while IFS= read -r f; do
    verify "$f"
    case $f in
      "$arena"/bad/*) bad=$((bad + 1)); [ $rc -ne 0 ] || { badyes=$((badyes + 1)); echo "  a yes to $f"; } ;;
      *) good=$((good + 1)); [ $rc -ne 0 ] || goodyes=$((goodyes + 1)) ;;
    esac
  done < <(find "$arena/bad" "$arena/good" -name '*.ndjson' | LC_ALL=C sort)
  result arena "$([ $bad -gt 0 ] && [ $badyes -eq 0 ] && [ $goodyes -gt 0 ] && echo yes || echo no)" "bad files: $bad, of them a yes: $badyes (want 0); good files: $good, of them a yes: $goodyes (want at least 1)"
fi
echo "DONE failed=$fails"
[ $fails -eq 0 ]
