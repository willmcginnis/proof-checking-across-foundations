#!/usr/bin/env bash
# check_ramified.sh 0.1.0 (2026-12-22): the six verifiers on pm.mm, pm-ramified.mm and pm-ramified-compr.mm of the companion
# project principia-mathematica-lean, with altered copies of each and the assumption audit of the third.
#
# usage: check_ramified.sh WORK_DIR COMPANION_DIR OUT_DIR
#   WORK_DIR       where build_verifiers.sh WORK_DIR built the verifiers
#   COMPANION_DIR  a checkout of https://github.com/willmcginnis/principia-mathematica-lean at commit 1679157
#   OUT_DIR        a new directory for the altered copies, the tables and the logs
# The three files must have the sha256 below. Prints one RESULT line per step, then the number of verdicts and how many were
# not as expected; exit = number of failed steps (90: setup). Assembled for publication from the script that made the run of
# 2026-12-22; its timing pass and its call of the companion project's own model scripts are left out.
# Run only inside a throwaway container.
set -u
(( $# == 3 )) || { sed -n '2,13p' "$0"; exit 90; }
here=$(cd "$(dirname "$0")" && pwd) || exit 90
work=$(cd "$1" && pwd) || exit 90
comp=$(cd "$2" && pwd) || exit 90
[ ! -e "$3" ] || { echo "check_ramified: $3 exists; name a new directory" >&2; exit 90; }
mkdir -p "$3" && out=$(cd "$3" && pwd) || exit 90
frag=$here/fixtures/ramified
export PYTHONDONTWRITEBYTECODE=1
fails=0
result() { if [ "$2" -eq 0 ]; then echo "RESULT $1 pass"; else echo "RESULT $1 FAIL rc=$2"; fails=$((fails + 1)); fi; }
( cd "$comp/metamath" && sha256sum -c - ) <<'S' || { echo "check_ramified: the files are not those of commit 1679157" >&2; exit 90; }
84943fbd748c1c01cb602b6985003e47bd4f3493155a321c3e27e0f7f04c97e1  pm.mm
65506d158df45ab857cafc3c646de1e9783d859c48b063ab012f339ab382d9fe  pm-ramified.mm
3873a9b8f9f1b3f4c17e2b5d366f3c970e894e399c2eb0da40d9617b6f83c725  pm-ramified-compr.mm
S
for t in pm ramified compr; do mkdir -p "$out/in-$t" "$out/$t" || exit 90; done
pm=$out/in-pm/pm.mm ram=$out/in-ramified/pm-ramified.mm compr=$out/in-compr/pm-ramified-compr.mm
cp "$comp/metamath/pm.mm" "$pm" && cp "$comp/metamath/pm-ramified.mm" "$ram" && cp "$comp/metamath/pm-ramified-compr.mm" "$compr" || exit 90

python3 "$here/test_mmlib_and_axiom_dependence.py" > "$out/script-tests.txt" 2>&1; result script-tests $?
python3 "$here/comprehension_audit.py" --self-test "$compr" "$ram" > "$out/audit-self-test.txt"; result audit-self-test $?
python3 "$here/comprehension_audit.py" - "$ram" "$compr" "$out/audit" > "$out/audit.txt"; result comprehension-audit $?
python3 "$here/axiom_dependence.py" "$ram" "$out/dependence-ramified" --roots "$comp/data/pm_mm_ramified_roots.txt" --strip PM. \
  --focus ax-12.1 ax-12.11 --metamath "$work/bin/metamath" --knife "$work/bin/metamath-knife" > "$out/dependence-ramified.txt"; result dependence-ramified $?
python3 "$here/axiom_dependence.py" "$compr" "$out/dependence-compr" --focus cmp-1 cmp-2 lo-app1 lo-app2 lo-neg lo-or lo-all lo-conv \
  --metamath "$work/bin/metamath" --knife "$work/bin/metamath-knife" > "$out/dependence-compr.txt"; result dependence-compr $?

python3 "$here/make_mutants.py" "$pm" "$out/in-pm" > "$out/pm/mutants.txt"; result pm-mutants $?
python3 "$here/make_mutants.py" "$ram" "$out/in-ramified" > "$out/ramified/mutants.txt"; result ramified-mutants $?
python3 "$here/make_mutants_general.py" "$ram" "$out/in-ramified" --target q13_101 --hyp-target qsyl \
  --drop-dv q10_12:x:p q10_11:y:ph \
  --remove r1-without-12.1:accept:-:ax-12.1,q12_1,q13_101 r2-without-12.11:accept:-:ax-12.11,q12_11 \
           r3-12.1-gone-13.101-kept:reject:q13_101:ax-12.1,q12_1 \
  --append x1-capture:reject:capture:"$frag/capture-bad.mmf" x2-capture-twin:accept:capture:"$frag/capture-twin.mmf" \
           x3-comprehension-from-12.1:accept:weaker:"$frag/comprehension-from-reducibility.mmf" \
  >> "$out/ramified/mutants.txt"; result ramified-mutants-general $?
ten=c13.101,c13.12,c13.101-left,c13.101-right,c13.101-both,c13.101-all,c13.12-all,c13.12-all-p1,c13.12-ident,c13.16
unused=lo-or,lo-conv,cmp-2,df-ex-p2,cv-all-p2,cv-red-p2,cv-beta0,cv-bsh0,cv-ball01,cv-beta1,cv-ball11,cv-bsh1,cv-eta1,cv-bap3b,cv-bap3c,cv-bap3d
python3 "$here/make_mutants.py" "$compr" "$out/in-compr" > "$out/compr/mutants.txt"; result compr-mutants $?
python3 "$here/make_mutants_general.py" "$compr" "$out/in-compr" --target c13.101 --hyp-target impIff_or \
  --drop-dv q10_12:x:p c13.101-all:y:z c13.101:g!:p \
  --swap k1-clause-for-fx-at-fxz:c13.101-left:lo-app2:lo-app1 k2-primitive-10.1-for-10.11:q10_11:ax-10.11:ax-10.1 \
  --remove r1-without-comprehension:accept:-:"cmp-1,$ten" r2-comprehension-gone-theorems-kept:reject:c13.101:cmp-1 \
           r3-without-lo-all:accept:-:lo-all,c13.101-all r4-lo-all-gone-theorem-kept:reject:c13.101-all:lo-all \
           r5-without-the-16-unused:accept:-:"$unused" \
  --append x1-capture:reject:capture:"$frag/capture-bad.mmf" x2-capture-twin:accept:capture:"$frag/capture-twin.mmf" \
           y1-comprehension-dv:reject:cdv:"$frag/comprehension-dv-bad.mmf" y2-comprehension-dv-twin:accept:cdv:"$frag/comprehension-dv-twin.mmf" \
           y3-comprehension-at-a-letter:reject:letter:"$frag/comprehension-letter-bad.mmf" \
           y4-letter-clause-added:accept:letter:"$frag/comprehension-letter-with-clause.mmf" \
  >> "$out/compr/mutants.txt"; result compr-mutants-general $?

six="checkmm metamath smetamath knife mmj2 mmverify"
matrix() {  # matrix NAME FILE VERIFIERS [extra specs]: the file and its altered copies through all six
  local name=$1 f=$2 vs=$3 tag want _; shift 3
  local specs=("$@" "$(basename "$f" .mm):accept:$f")
  while IFS=$'\t' read -r tag want _; do specs+=("$tag:$want:$out/in-$name/$tag.mm")
  done < <(grep -v -E '^(BEGIN|END)-MUTANTS$|^tag	' "$out/$name/mutants.txt")
  VERIFIERS=$vs bash "$here/verify_matrix.sh" "$work" "$out/$name/matrix" "${specs[@]}" > "$out/$name/matrix.txt" 2>&1; result "matrix-$name" $?
  [ "$(wc -l < "$out/$name/matrix/results.tsv")" -eq $((6 * ${#specs[@]} + 1)) ]; result "matrix-$name-row-count" $?
}
fixtures=("fixture-good:accept:$here/fixtures/good.mm" "fixture-bad:reject:$here/fixtures/bad.mm")
matrix pm "$pm" "$six" "${fixtures[@]}"
matrix ramified "$ram" "$six"
# mmj2's grammar pass refuses the typecode Lowest (E-GR-0031), whatever the proofs. So here it checks proofs only, and its
# whole run is made on a rewritten copy, where `Lowest p` is a formula asserted by |- and no proof is changed.
matrix compr "$compr" "${six/mmj2/mmj2proofs}" "${fixtures[@]}"
rewrite() { sed -e 's/^\$c Lowest \$\.$/&\nwlow $a wff Lowest p $./' -e 's/\(\$[ae]\) Lowest /\1 |- Lowest /g' "$1" > "$2"; }
rewrite "$compr" "$out/in-compr/rewritten.mm"
rewrite "$out/in-compr/y1-comprehension-dv.mm" "$out/in-compr/rewritten-y1.mm"
rewrite "$out/in-compr/y3-comprehension-at-a-letter.mm" "$out/in-compr/rewritten-y3.mm"
VERIFIERS=$six bash "$here/verify_matrix.sh" "$work" "$out/compr/rewritten" "rewritten:accept:$out/in-compr/rewritten.mm" \
  "rewritten-y1:reject:$out/in-compr/rewritten-y1.mm" "rewritten-y3:reject:$out/in-compr/rewritten-y3.mm" > "$out/compr/rewritten.txt" 2>&1
result compr-rewritten $?
VERIFIERS=mmj2 bash "$here/verify_matrix.sh" "$work" "$out/compr/mmj2-whole" "pm-ramified-compr:reject:$compr" > "$out/compr/mmj2-whole.txt" 2>&1
result compr-mmj2-whole-refuses $?
codes=$(grep -o -E '[EA]-[A-Z]{2}-[0-9]{4}' "$out/compr/mmj2-whole/mmj2-pm-ramified-compr.log" | sort | uniq -c | tr -s ' \n' ' ')
[ "$codes" = " 4 E-GR-0031 " ]; result compr-mmj2-only-grammar-errors $?
cat "$out"/{pm,ramified,compr}/matrix/results.tsv "$out/compr/rewritten/results.tsv" |
  awk -F '\t' '$1 != "verifier" { n++; bad += ($3 != $4) } END { printf "VERDICTS %d, not as expected %d\n", n, bad; exit !n || bad > 0 }'
result verdicts $?
echo "DONE failed=$fails"
exit "$fails"
