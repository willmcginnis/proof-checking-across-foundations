#!/usr/bin/env bash
# SPDX-License-Identifier: MIT OR Apache-2.0
# run.sh 0.6.0 (2027-01-02; 0.6.0: beta, and for each arena file its name and its answer; 0.5.0: opaque constants; 0.4.0: the two kinds of yes; 0.3.0: a yes is about the bytes of the file; 0.2.0: files with axioms and quotient constants): tests of the command `proved-core verify`, on small files made here.
#   bash verify-tests/run.sh [ARENA-DIR]       from the repository root (elsewhere, with the path to this file); needs bash, python3, xz and elan
# Builds proved-core, then prints one line "RESULT <name> pass|FAIL ..." for each of:
#   command  proved-core/ProvedCoreTests/EveryFileCommand.lean: twenty-four theorems about the command, among them that it gives the bytes of the file to ProvedCore.verifyBytes and that
#            exit code 0 is a yes of that function, of one of its two kinds
#   levels   the 14 files of level_files.py, each with the exit code and the bound written beside it
#   shapes   the 27 files of shape_files.py, each with the exit code, the bound and the text written beside it. (shapes, propext and quot: a file that is not written as lean4export writes
#            is first rewritten so, by ../tools/verify-bytes/as_exporter.py; without that `verify` declines it)
#   propext  the 22 files of propext_files.py, in the same way
#   quot     the 68 files of quot_files.py (quotient constants, Quot.sound, Classical.choice), in the same way
#   library  lean-funext.ndjson and lean-em.ndjson, two pieces of Lean's own library: yes at the bound 3, with the axioms each uses
#   changes  axiom_mutants.py on four files with a yes: each change it makes of one place of an axiom, a quotient constant, or the types and rules of
#            Iff, Eq and Nonempty is a no. It asks `verify` some 6,000 times
#   bytes    byte_files.py: lean-em.ndjson written otherwise in 59 ways gets no yes, and 15 right copies get one
#   library-texts  the two texts of Lean's library in proved-core/ProvedCore/ are what make_basis.py makes from the two exports beside it
#   structures     structure_files.py: a structure with a recursive field, right and with wrong records, and a number over a Nat.add that is not Lean's
#   literals       literal_files.py: numbers and strings over constants that are not Lean's get no yes; three files with Lean's own, a yes for the two that are right
#   kernel         kernel_files.py: 43 files that try what Lean's kernel does by a constant's name or beyond con-leche's rules: `verify` and Lean's kernel (official-lean.lean) each answer as
#                  written beside the file
#   leanchecker    six files with a yes of `verify` that leanchecker, Lean's program for export files, refuses, and four controls that it accepts
#   opaque   opaque_files.py: 61 tests of opaque constants, comparisons with `def` among them: `verify` and Lean's kernel each answer as written beside the file
#   eta      two files with the second kind of yes, with structure eta: exit code 0, and the line that names the declaration that needs the rule
#   beta     beta-right.ndjson gets a yes and beta-wrong.ndjson is rejected, by `verify` and by Lean's kernel: one theorem each, and they differ in what (fun x => a) b is said to be
#   arena    only with ARENA-DIR: one line "ANSWER arena FILE ..." for each file, with the exit code of `verify` and, where it is no yes, the first line of its answer;
#            no file of its bad/ gets a yes, and at least one file of its good/ does
#   named    only with ARENA-DIR: twenty-seven of these files, written below by name, each with the answer wanted: a yes, a yes with structure eta, or no yes
#            ARENA-DIR is con-leche's tests/arena/lean-arena-tests.tar.gz at its commit 4d39834, unpacked
# (The files referees.tsv that two of the programs write are not read here: they say what con-leche and nanoda are expected to answer.)
# Exit: 0 all passed, 1 a check failed, 2 usage or setup.
set -u
here=$(cd "$(dirname "$0")" && pwd) || exit 2
core=$here/../proved-core
made=$here/../tools/verify-bytes
arena=${1:-}
if [ $# -gt 1 ] || { [ -n "$arena" ] && [ ! -d "$arena/bad" ]; }; then sed -n '3,39p' "$0"; exit 2; fi
work=$(mktemp -d) || exit 2
trap 'find "$work" -depth -delete' EXIT
fails=0
result() { if [ "$2" = yes ]; then echo "RESULT $1 pass $3"; else echo "RESULT $1 FAIL $3"; fails=$((fails + 1)); fi; }

(cd "$core" && lake build proved-core ProvedCoreMain) >"$work/build.log" 2>&1 || { tail -n 40 "$work/build.log"; echo "the build of proved-core failed"; exit 2; }
pc=$core/.lake/build/bin/proved-core
"$pc" --version
prefix=$(cd "$core" && lean --print-prefix) || exit 2

# verify FILE: sets rc and bound; the output is in $work/v.out
verify() {
  "$pc" verify "$1" >"$work/v.out" 2>&1
  rc=$?
  bound=$(sed -n 's/^bound: \([0-9a-z]*\).*/\1/p' "$work/v.out" | head -n 1)
  ! head -n 1 "$work/v.out" | grep -q '^ACCEPTED: yes, with structure eta: ' || echo "${1##*/}" >>"$work/with-eta"
}
# rewritten FILE: the file as lean4export writes it; one that cannot be rewritten (malformed, cut in a line) stays as it is
rewritten() { if python3 -I "$made/as_exporter.py" "$1" "$work/x.ndjson" 2>/dev/null; then echo "$work/x.ndjson"; else echo "$1"; fi; }

(cd "$core" && lake env lean ProvedCoreTests/EveryFileCommand.lean) >"$work/cmd.out" 2>&1
rc=$?
n=$(grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]$' "$work/cmd.out")
result command "$([ $rc -eq 0 ] && [ "$n" -eq 24 ] && [ "$(wc -l <"$work/cmd.out")" -eq 24 ] && echo yes || echo no)" "lean exit code $rc; theorems with the three standard axioms: $n (want 24)"

for kind in level shape propext quot; do
  python3 -I "$here/${kind}_files.py" "$work/$kind" >/dev/null || exit 2
  ok=yes n=0
  # an empty field is written as "-" first: `read` would join two tabs
  while IFS=$'\t' read -r name want wantb text; do
    n=$((n + 1))
    verify "$(rewritten "$work/$kind/$name.ndjson")"
    if [ "$rc" != "$want" ] || { [ "$wantb" != - ] && [ "${bound:-}" != "$wantb" ]; } || { [ -n "${text:-}" ] && ! grep -qF -- "$text" "$work/v.out"; }; then
      ok=no
      echo "  $name: exit code $rc, bound ${bound:-none printed}; want $want, $wantb, and the text: ${text:-(none)}"
      sed -n 1p "$work/v.out" | cut -c1-200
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
for f in propext/right-not-used quot/all-three quot/sound quot/choice; do cp "$(rewritten "$work/$f.ndjson")" "$work/right/${f#*/}.ndjson"; done
python3 -I "$here/axiom_mutants.py" "$pc" "$work/changes" "$work"/right/*.ndjson >"$work/changes.out" 2>&1
rc=$?
last=$(tail -n 1 "$work/changes.out")
result changes "$([ $rc -eq 0 ] && [[ $last == 'RESULT axiom-mutants pass '* ]] && echo yes || echo no)" "exit code $rc; ${last#RESULT axiom-mutants }"

python3 -I "$made/byte_files.py" "$here/lean-em.ndjson" "$work/bytes" >/dev/null || exit 2
ok=yes yes=0 no=0
while IFS=$'\t' read -r name want; do
  verify "$work/bytes/$name.ndjson"
  case $want:$rc in yes:0) yes=$((yes + 1)) ;; no:[123]) no=$((no + 1)) ;; *) ok=no; echo "  $name: exit code $rc, want $want" ;; esac
done <"$work/bytes/expected.tsv"
result bytes "$([ $ok = yes ] && [ $yes -eq 15 ] && [ $no -eq 59 ] && echo yes || echo no)" "right copies with a yes: $yes (want 15); others without one: $no (want 59)"

python3 -I "$made/make_basis.py" --check "$core/ProvedCore" >"$work/basis.out" 2>&1
rc=$?
result library-texts "$([ $rc -eq 0 ] && [ "$(grep -c 'as it would be written' "$work/basis.out")" -eq 2 ] && echo yes || echo no)" "exit code $rc; $(paste -sd ' ' "$work/basis.out" | cut -c1-200)"

xz -dc "$made/library-4.36.0.ndjson.xz" >"$work/library.ndjson" || exit 2
# answers NAME DIR: reads lines "file|exit code|text of the output"
answers() {
  local ok=yes n=0 name want text
  while IFS='|' read -r name want text; do
    n=$((n + 1))
    verify "$2/$name.ndjson"
    if [ "$rc" != "$want" ] || ! grep -qF -- "$text" "$work/v.out"; then ok=no; echo "  $name: exit code $rc, want $want and the text: $text"; sed -n 1p "$work/v.out" | cut -c1-200; fi
  done
  result "$1" $ok "$n files"
}
python3 -I "$made/structure_files.py" "$work/structures" || exit 2
answers structures "$work/structures" <<'END'
rs-right|0|bound: 3
rs-not-recursive|0|bound: 3
rs-wrong-type|1|bound: none
rs-indices|2|bound: none
arithmetic-wrong|2|DECLINED: Lean's kernel knows Nat.
END
python3 -I "$made/literal_files.py" "$work/literals" "$work/library.ndjson" || exit 2
answers literals "$work/literals" <<'END'
A-zero-is-one|2|DECLINED: Lean's kernel knows
B-seven-is-a-Foo|2|DECLINED: Lean's kernel knows
C-a-is-b|2|DECLINED: Lean's kernel knows
D-a-is-a-Foo|2|DECLINED: Lean's kernel knows
E-zero-is-Prop|2|DECLINED: Lean's kernel knows
A0-zero-is-one-honest-Nat|1|REJECTED
B0-seven-is-a-Nat|0|bound: 3
F-a-string|0|bound: 3
END

# what Lean's kernel says by itself: official-lean.lean gives it the declarations one by one, and it makes the recursors
echo Nat.pow >"$work/roots"
python3 -I "$here/../principia-file/lean_export_slice.py" slice --export "$work/library.ndjson" --roots "$work/roots" --out "$work/pow.ndjson" >/dev/null || exit 2
python3 -I "$made/kernel_files.py" "$work/kernel" "$work/pow.ndjson" || exit 2
# both NAME WANT: the files of $work/NAME, whose expected.tsv has a file, the answer of `verify` and the answer of Lean's kernel in each line
both() {
  local ok=yes n=0 apart='' name ours lean
  (cd "$core" && lean --run "$made/official-lean.lean" "$work/$1"/*.ndjson) >"$work/$1.out" 2>&1
  while IFS=$'\t' read -r name ours lean _; do
    n=$((n + 1))
    verify "$work/$1/$name.ndjson"
    case $ours in
      yes) [ $rc -eq 0 ] && ! head -n 1 "$work/v.out" | grep -q '^ACCEPTED: yes, with structure eta: ' ;;
      eta:*) [ $rc -eq 0 ] && head -n 1 "$work/v.out" | grep -q '^ACCEPTED: yes, with structure eta: ' && grep '^with structure eta: declined without the rule' "$work/v.out" | grep -qF -- ": ${ours#eta:}" ;;
      'declined:the check') [ $rc -eq 2 ] && grep -q '^DECLINED: [0-9]* of [0-9]* declarations accepted' "$work/v.out" ;;
      declined:*) [ $rc -eq 2 ] && grep -qF -- "${ours#declined:}" "$work/v.out" ;;
      'no:the check') [ $rc -eq 1 ] && grep -q '^REJECTED: ' "$work/v.out" ;;
      no:*) [ $rc -eq 1 ] && grep -qF -- "${ours#no:}" "$work/v.out" ;;
      *) false ;;
    esac || { ok=no; echo "  $name: exit code $rc, want $ours"; sed -n 1p "$work/v.out" | cut -c1-200; }
    case $(sed -n "s/^ *LEANFILE|$name|\([A-Z]*\)|.*/\1/p" "$work/$1.out"):$lean in
      ACCEPT:yes) [ $rc -ne 0 ] || continue ;;
      REJECT:no*) [ $rc -eq 0 ] || continue ;;
      *) ok=no; echo "  $name: Lean's kernel does not answer as wanted: $lean" ;;
    esac
    apart="$apart $name"
  done <"$work/$1/expected.tsv"
  result "$1" "$([ $ok = yes ] && [ $n -eq "$2" ] && echo yes || echo no)" "$n files (want $2); where the two answers differ:$apart"
}
both kernel 43
xz -dc "$made/library-4.34.1.ndjson.xz" >"$work/library-4.34.1.ndjson" || exit 2
python3 -I "$made/opaque_files.py" "$work/opaque" "$work/library-4.34.1.ndjson" "$here/lean-funext.ndjson" || exit 2
both opaque 61

ok=yes said='' lc=$prefix/bin/leanchecker
for name in rs-right rs-rec-is-proj stmt-control stmt-needs-rec-is-proj levels-max-same levels-max-imax own-nat-foo name-quot-lift rs-rec-level-name all-recursor; do
  verify "$here/$name.ndjson"
  [ "$rc" = 0 ] && [ "$bound" = 3 ] || { ok=no; echo "  $name: exit code $rc, bound ${bound:-none printed}; want 0, 3"; }
  "$lc" --from-export "$here/$name.ndjson" >"$work/lean.out" 2>&1
  case "$?: $(head -n 1 "$work/lean.out")" in
    '0: Lean default kernel accepts'*) said="$said $name yes" ;;
    '1: Lean default kernel rejects the solution: while replaying declaration'*) said="$said $name refused-in-replay" ;;
    '1: Lean default kernel rejects the solution: Invalid recursor'*) said="$said $name refused-recursor" ;;
    1:*) said="$said $name no" ;;
    *) said="$said $name NO-ANSWER" ;;
  esac
  sed -n 1,2p "$work/lean.out" | cut -c1-200 | sed "s/^/  $name: /"
done
[ "$said" = " rs-right yes rs-rec-is-proj refused-in-replay stmt-control yes stmt-needs-rec-is-proj refused-in-replay levels-max-same yes levels-max-imax refused-in-replay own-nat-foo yes name-quot-lift refused-in-replay rs-rec-level-name refused-recursor all-recursor refused-recursor" ] || ok=no
result leanchecker $ok "verify says yes to all ten; leanchecker:$said (name-quot-lift, because leanchecker leaves its Quot.lift out: Lean's kernel by itself accepts it, test kernel)"
answers names "$here" <<'END'
own-nat-add|2|DECLINED: Lean's kernel knows Nat.add by name
rec-level-name|2|DECLINED: Lean's kernel knows
END
answers eta "$here" <<'END'
eta-yes|0|with structure eta: declined without the rule within this budget, 1 definition or theorem: "EtaFiles.Yes.one"
eta-major|0|with structure eta: declined without the rule within this budget, 1 definition or theorem: "At.major"
END

mkdir "$work/beta" && cp "$here/beta-right.ndjson" "$here/beta-wrong.ndjson" "$work/beta/"
printf 'beta-right\tyes\tyes\nbeta-wrong\tno:the check\tno\n' >"$work/beta/expected.tsv"
both beta 2
for name in beta-right beta-wrong; do verify "$here/$name.ndjson"; echo "ANSWER beta $name exit $rc | $(head -n 1 "$work/v.out" | cut -c1-160)"; done
sed 's/^/  Lean: /' "$work/beta.out" | cut -c1-200

if [ -n "$arena" ]; then
  bad=0 badyes=0 good=0 goodyes=0
  while IFS= read -r f; do
    verify "$f"
    first=$(head -n 1 "$work/v.out")
    case $rc:$first in
      0:'ACCEPTED: yes, with structure eta: '*) answer=eta ;;
      0:*) answer=yes ;;
      *) answer="no | ${first:0:160}" ;;
    esac
    echo "ANSWER arena ${f#"$arena"/} exit $rc $answer" | tee -a "$work/arena.out"
    case $f in
      "$arena"/bad/*) bad=$((bad + 1)); [ $rc -ne 0 ] || { badyes=$((badyes + 1)); echo "  a yes to $f"; } ;;
      *) good=$((good + 1)); [ $rc -ne 0 ] || goodyes=$((goodyes + 1)) ;;
    esac
  done < <(find "$arena/bad" "$arena/good" -name '*.ndjson' | LC_ALL=C sort)
  result arena "$([ $bad -gt 0 ] && [ $badyes -eq 0 ] && [ $goodyes -gt 0 ] && echo yes || echo no)" "bad files: $bad, of them a yes: $badyes (want 0); good files: $good, of them a yes: $goodyes (want at least 1)"
  ok=yes n=0
  while read -r name want; do
    n=$((n + 1))
    got=$(grep -F -- "ANSWER arena $name.ndjson exit " "$work/arena.out" | cut -d' ' -f6)
    [ "$got" = "$want" ] || { ok=no; echo "  $name: ${got:-not asked}, want $want"; }
  done <<'END'
good/tutorial/003_arrowType yes
good/tutorial/004_dependentType yes
good/tutorial/006_betaReduction yes
good/tutorial/007_betaReduction2 yes
bad/tutorial/009_forallSortBad no
good/tutorial/102_proofIrrelevance yes
good/tutorial/104_proofIrrelevanceWhnf yes
bad/tutorial/103_proofIrrelevanceBad no
bad/tutorial/098_ruleKbad no
good/tutorial/082_Prod.snd yes
good/tutorial/096_projRed yes
good/tutorial/105_unitEta1 eta
good/tutorial/106_unitEta2 eta
good/tutorial/109_structEta eta
bad/tutorial/085_projOutOfRange no
bad/tutorial/108_indexedUnitEta no
bad/tutorial/110_indexedStructEta no
good/tutorial/067_eqRec yes
good/tutorial/078_nRecReduction yes
good/tutorial/097_ruleK yes
good/tutorial/121_rtreeRecReduction yes
bad/tutorial/049_inductWrongCtorResParams no
bad/tutorial/052_indNeg no
bad/tutorial/071_BogusRecursor no
good/tutorial/022_levelMaxComm yes
good/tutorial/021_imax2 yes
bad/tutorial/050_inductWrongCtorResLevel no
END
  result named "$([ $ok = yes ] && [ $n -eq 27 ] && echo yes || echo no)" "$n files, each with the answer written beside it (want 27)"
fi
echo "INFO files with the yes with structure eta: $(LC_ALL=C sort -u "$work/with-eta" 2>/dev/null | paste -sd ' ')"
echo "DONE failed=$fails"
[ $fails -eq 0 ]
