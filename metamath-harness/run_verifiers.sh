#!/usr/bin/env bash
# metamath-harness copy 1.0.0 (2026-11-29): the script with which milestone M1 was met on 2026-10-15.
# run_verifiers.sh WORK_DIR [DB ...] — run the six verifiers that metamath/set.mm's CI used at commit 405ce88 on the fixtures and on
# each DB (default: WORK_DIR/set.mm/set.mm), reading each verdict by this script's own rules (see the README). Fixture expectations: good.mm must be
# ACCEPTED, bad.mm must be REJECTED, by every verifier. Every DB must be ACCEPTED.
# Writes WORK_DIR/results/<run>/{results.tsv, *.log}; exits 1 if any surviving result row records a mismatch (see the README, Known gaps).
# Build the tools first with build_verifiers.sh WORK_DIR.

die() { printf 'run_verifiers: %s\n' "$*" >&2; exit 2; }
(( $# >= 1 )) || die "usage: $0 WORK_DIR [DB ...]"
work=$(cd "$1" && pwd) || die "no such WORK_DIR: $1"; shift
here=$(cd "$(dirname "$0")" && pwd)
export PATH="$work/bin:$HOME/.cargo/bin:$PATH"
jobs=${JOBS:-4}
run_id=$(date -u +%Y%m%dT%H%M%SZ); out=$work/results/$run_id; mkdir -p "$out"
dbs=("$@"); (( ${#dbs[@]} )) || dbs=("$work/set.mm/set.mm")

# Each v_* takes FILE LOG and returns 0 = the verifier accepts, 1 = it reports an error.
v_checkmm()   { checkmm "$1" > "$2" 2>&1; }
v_metamath()  { metamath "read \"$1\"" "verify proof *" "quit" > "$2" 2>&1
                ! grep -q -E '^\?(Error|Warning)|\?Error' "$2"; }
v_smetamath() { smetamath --verify --split --jobs "$jobs" --timing "$1" > "$2" 2>&1
                ! grep -q -E ':Error:|:Warning:' "$2"; }
v_knife()     { # as set.mm's scripts/verify-knife: for set.mm also axiom-usage comments, markup, and the discouraged list
                if [[ $1 == */set.mm ]]; then
                  metamath-knife "$1" --verify --verify-parse-stmt --verify-usage --verify-markup > "$2" 2>&1 || return 1
                  metamath-knife "$1" -D "$out/discouraged.new" >> "$2" 2>&1 &&
                    diff "$(dirname "$1")/discouraged" "$out/discouraged.new" >> "$2" 2>&1
                else metamath-knife "$1" --verify --verify-parse-stmt > "$2" 2>&1; fi; }
v_mmj2()      { local rp; rp=$(mktemp "$out/runparams.XXXX")
                { printf 'LoadFile,%s\nSetParser,mmj.verify.LRParser\nVerifyProof,*\nParse,*\n' "$1"
                  [[ $1 == */set.mm ]] && printf 'RunMacro,definitionCheck,ax-*,df-bi,df-clab,df-cleq,df-clel\n'
                } > "$rp"
                ( cd "$work/mmj2" && "$work/jdk11/bin/java" -Xms512M -Xmx4096M -jar mmj2.jar "$rp" ) > "$2" 2>&1
                ! grep -E 'Exception|.-..-[0-9]{4}' "$2" | grep -q -v -E 'I-UT-0015|I-MA-0001'; }
v_mmverify()  { mmverify.faster.py "$1" > "$2" 2>&1; }

verifiers=(checkmm metamath smetamath knife mmj2 mmverify)
check() {  # check VERIFIER FILE EXPECTED(accept|reject) TAG — writes one row to its own file (safe in parallel)
  local v=$1 f=$2 want=$3 tag=$4 s e got
  s=$(date +%s); if "v_$v" "$f" "$out/$v-$tag.log"; then got=accept; else got=reject; fi; e=$(date +%s)
  printf '%s\t%s\t%s\t%s\t%s\n' "$v" "$tag" "$want" "$got" "$((e - s))" > "$out/row-$v-$tag.tsv"
}
for v in "${verifiers[@]}"; do
  check "$v" "$here/fixtures/good.mm" accept fixture-good
  check "$v" "$here/fixtures/bad.mm"  reject fixture-bad
done
for db in "${dbs[@]}"; do
  tag=$(basename "$db" .mm)
  for v in "${verifiers[@]}"; do check "$v" "$db" accept "$tag" & done
  wait
done
{ printf 'verifier\ttarget\texpected\tgot\tseconds\n'; cat "$out"/row-*.tsv; } > "$out/results.tsv" && rm -f "$out"/row-*.tsv
column -t -s $'\t' "$out/results.tsv"
fail=0
while IFS=$'\t' read -r v tag want got secs; do
  [[ $v == verifier || $got == "$want" ]] && continue
  fail=1; printf 'MISMATCH: %s on %s: expected %s, got %s (log %s)\n' "$v" "$tag" "$want" "$got" "$out/$v-$tag.log"
done < "$out/results.tsv"
(( fail == 0 )) && echo "ALL EXPECTATIONS HOLD ($out)" || echo "SOME EXPECTATION FAILED ($out)"
exit "$fail"
