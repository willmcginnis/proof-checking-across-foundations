#!/usr/bin/env bash
# SPDX-License-Identifier: MIT OR Apache-2.0
# run.sh 0.2.0 (2026-12-23; 0.2.0: files with axioms and quotient constants): tests of the command `proved-core verify`, on small files made here.
#   bash verify-tests/run.sh [ARENA-DIR]       from the repository root (elsewhere, with the path to this file); needs bash, python3 and elan
# Builds proved-core, then prints one line "RESULT <name> pass|FAIL ..." for each of:
#   command  proved-core/ProvedCoreTests/EveryFileCommand.lean: `verify` runs ProvedCore.checkFile, or ProvedCore.checkFileA
#            when the file has an axiom or a quotient constant, and exit code 0 is its yes, for a file that was read and translated and whose header was taken
#   levels   the 14 files of level_files.py, each with the exit code and the bound written beside it
#   shapes   the 27 files of shape_files.py, each with the exit code, the bound and the text written beside it
#   propext  the 22 files of propext_files.py, in the same way
#   quot     the 68 files of quot_files.py (quotient constants, Quot.sound, Classical.choice), in the same way
#   library  lean-funext.ndjson and lean-em.ndjson, two pieces of Lean's own library: yes at the bound 3, with the axioms each uses
#   changes  axiom_mutants.py on four files with a yes: each change it makes of one place of an axiom, a quotient constant, or the types and rules of
#            Iff, Eq and Nonempty is a no. It asks `verify` some 6,000 times
#   leanchecker  seven files with a yes of `verify` at the bound 3. leanchecker, Lean's program for export files (of the Lean that builds proved-core), accepts three of them, the controls;
#            of three it says that Lean's kernel refuses a declaration, and of one that its recursor is not the kernel's: a yes does not say that Lean takes the file
#   arena    only with ARENA-DIR: no file of its bad/ gets a yes, and at least one file of its good/ does. ARENA-DIR is
#            con-leche's tests/arena/lean-arena-tests.tar.gz at its commit 4d39834, unpacked
# (The files referees.tsv that two of the programs write are not read here: they say what con-leche and nanoda are expected to answer.)
# Exit: 0 all passed, 1 a check failed, 2 usage or setup.
set -u
here=$(cd "$(dirname "$0")" && pwd) || exit 2
core=$here/../proved-core
arena=${1:-}
if [ $# -gt 1 ] || { [ -n "$arena" ] && [ ! -d "$arena/bad" ]; }; then sed -n '3,20p' "$0"; exit 2; fi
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
result command "$([ $rc -eq 0 ] && [ "$n" -eq 9 ] && echo yes || echo no)" "lean exit code $rc; theorems with the three standard axioms: $n (want 9)"

for kind in level shape propext quot; do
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
  case $kind in level) want=14 what=levels ;; shape) want=27 what=shapes ;; propext) want=22 what=propext ;; quot) want=68 what=quot ;; esac
  result "$what" "$([ $ok = yes ] && [ $n -eq "$want" ] && echo yes || echo no)" "$n files (want $want)"
done

ok=yes
while IFS='|' read -r name line; do
  verify "$here/$name.ndjson"
  if [ "$rc" != 0 ] || [ "$bound" != 3 ] || ! grep -qxF -- "$line" "$work/v.out"; then
    ok=no
    echo "  $name: exit code $rc, bound ${bound:-none printed}; want 0, 3, and the line: $line"
  fi
done <<'END'
lean-funext|axioms: Quot.sound
lean-em|axioms: propext, Quot.sound, Classical.choice
END
result library $ok "2 files"

mkdir "$work/right"
cp "$work/propext/right-not-used.ndjson" "$work/quot/all-three.ndjson" "$work/quot/sound.ndjson" "$work/quot/choice.ndjson" "$work/right/"
python3 -I "$here/axiom_mutants.py" "$pc" "$work/changes" "$work"/right/*.ndjson >"$work/changes.out" 2>&1
rc=$?
last=$(tail -n 1 "$work/changes.out")
result changes "$([ $rc -eq 0 ] && [[ $last == 'RESULT axiom-mutants pass '* ]] && echo yes || echo no)" "exit code $rc; ${last#RESULT axiom-mutants }"

ok=yes lean='' lc=$(cd "$core" && lean --print-prefix)/bin/leanchecker
for name in rs-right rs-rec-is-proj own-nat-foo own-nat-add rec-level-name levels-max-same levels-max-imax; do
  verify "$here/$name.ndjson"
  [ "$rc" = 0 ] && [ "$bound" = 3 ] || { ok=no; echo "  $name: exit code $rc, bound ${bound:-none printed}; want 0, 3"; }
  "$lc" --from-export "$here/$name.ndjson" >"$work/lean.out" 2>&1
  case "$?: $(head -n 1 "$work/lean.out")" in
    '0: Lean default kernel accepts'*) lean="$lean $name yes" ;;
    '1: Lean default kernel rejects the solution: while replaying declaration'*) lean="$lean $name kernel-no" ;;
    '1: Lean default kernel rejects the solution: Invalid recursor'*) lean="$lean $name recursor-no" ;;
    *) lean="$lean $name NO-ANSWER"; cat "$work/lean.out" ;;
  esac
done
[ "$lean" = " rs-right yes rs-rec-is-proj kernel-no own-nat-foo yes own-nat-add kernel-no rec-level-name recursor-no levels-max-same yes levels-max-imax kernel-no" ] || ok=no
result leanchecker $ok "verify says yes to all seven; leanchecker:$lean"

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
