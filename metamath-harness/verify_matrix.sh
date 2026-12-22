#!/usr/bin/env bash
# verify_matrix.sh 0.3.0 (2026-12-22; 0.3.0: seconds to the hundredth, the optional verifier mmj2proofs; no rule changed): run the six verifiers of set.mm's CI on a list of inputs, each
# with its expected verdict, and record per verifier per input: verdict, the process's own exit
# code, seconds, and the first error line of its log. Derived from run_verifiers.sh in this
# directory: the six v_* verdict rules are that script's rules for a database not named set.mm,
# except that each also keeps the raw exit code and (0.2.0) three are stricter. For metamath.exe,
# smetamath and mmj2, which exit 0 even when they find an error, an accept now also needs exit
# status 0, and for metamath.exe and smetamath the line that shows the run finished: metamath.exe's "All proofs in the database were verified in" (it
# prints it after errors too, so it marks completion, not acceptance) and smetamath's "verify Nms"
# timing line (from --timing; also printed after errors). mmj2 prints no completion line that
# these logs show, so for it only exit 0 is added. A crash or a run that never started, printing
# no error line, now reads as reject. Build the tools first with build_verifiers.sh WORK_DIR.
#
# mmj2proofs is mmj2 without its last command, `Parse,*`: it checks every proof and $d but not whether the statements
# form a grammar. mmj2 takes every typecode but |- as one that builds expressions, so it refuses a file that has a
# second typecode for assertions with essential hypotheses ($e); no other verifier here has such a rule.
#
# usage: verify_matrix.sh WORK_DIR OUT_DIR TAG:EXPECT:ABS_PATH ...   (EXPECT = accept | reject)
# env VERIFIERS (default: all six) selects a subset, e.g. VERIFIERS="checkmm metamath".
# Writes OUT_DIR/results.tsv and OUT_DIR/<verifier>-<tag>.log; exit 0 when every recorded row
# matches its expectation. The number of rows is not checked: count them (one per verifier and
# input). Give an absolute OUT_DIR (mmj2 runs from inside WORK_DIR/mmj2, so a relative OUT_DIR
# breaks its parameter file) and a distinct TAG per input (rows and logs are named by tag).
# Run only inside a throwaway container.
die() { printf 'verify_matrix: %s\n' "$*" >&2; exit 2; }
(( $# >= 3 )) || die "usage: $0 WORK_DIR OUT_DIR TAG:EXPECT:ABS_PATH ..."
work=$(cd "$1" && pwd) || die "no such WORK_DIR: $1"
out=$2; mkdir -p "$out" || die "cannot create $out"; shift 2
export PATH="$work/bin:$HOME/.cargo/bin:$PATH"
jobs=${JOBS:-4}
read -r -a verifiers <<< "${VERIFIERS:-checkmm metamath smetamath knife mmj2 mmverify}"

# Each v_* takes FILE LOG, sets RAW (the verifier process's exit code) and returns 0 = accept, 1 = reject.
v_checkmm()   { checkmm "$1" > "$2" 2>&1; RAW=$?; [[ $RAW == 0 ]]; }
v_metamath()  { metamath "read \"$1\"" "verify proof *" "quit" > "$2" 2>&1; RAW=$?
                [[ $RAW == 0 ]] && grep -q -F 'All proofs in the database were verified in' "$2" \
                  && ! grep -q -E '^\?(Error|Warning)|\?Error' "$2"; }
v_smetamath() { smetamath --verify --split --jobs "$jobs" --timing "$1" > "$2" 2>&1; RAW=$?
                [[ $RAW == 0 ]] && grep -q -E '^verify [0-9]+ms' "$2" \
                  && ! grep -q -E ':Error:|:Warning:' "$2"; }
v_knife()     { metamath-knife "$1" --verify --verify-parse-stmt > "$2" 2>&1; RAW=$?; [[ $RAW == 0 ]]; }
run_mmj2()    { local rp; rp=$(mktemp "$out/runparams.XXXX")   # FILE LOG LAST_COMMANDS
                printf 'LoadFile,%s\nSetParser,mmj.verify.LRParser\nVerifyProof,*\n%b' "$1" "$3" > "$rp"
                ( cd "$work/mmj2" && "$work/jdk11/bin/java" -Xms512M -Xmx4096M -jar mmj2.jar "$rp" ) > "$2" 2>&1; RAW=$?
                [[ $RAW == 0 ]] && ! grep -E 'Exception|.-..-[0-9]{4}' "$2" | grep -q -v -E 'I-UT-0015|I-MA-0001'; }
v_mmj2()      { run_mmj2 "$1" "$2" 'Parse,*\n'; }
v_mmj2proofs() { run_mmj2 "$1" "$2" ''; }
v_mmverify()  { mmverify.faster.py "$1" > "$2" 2>&1; RAW=$?; [[ $RAW == 0 ]]; }

first_error() {  # VERIFIER LOG: the first error line of a log (and, for metamath.exe, the two after it)
  case $1 in
    mmj2*) grep -m 3 -E '[EW]-[A-Z][A-Z]-[0-9]{4}' "$2" ;;
    metamath) grep -m 1 -A 2 '^?Error' "$2" ;;
    *) grep -v -i -E 'no errors were found|^MM>|^Reading source' "$2" \
         | grep -m 1 -A 1 -i -E 'error|exception|panic|wrong statement|does not match|unification failed' ;;
  esac | sed 's/\x1b\[[0-9;]*m//g' | tr '\t\n' '  ' | tr -s ' ' | cut -c1-260
}
check() {  # check VERIFIER TAG EXPECT FILE: one row in its own file (safe in parallel)
  local v=$1 tag=$2 want=$3 f=$4 s e got RAW=""
  s=$EPOCHREALTIME; if "v_$v" "$f" "$out/$v-$tag.log"; then got=accept; else got=reject; fi; e=$EPOCHREALTIME
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$v" "$tag" "$want" "$got" "$RAW" "$(awk -v a="$s" -v b="$e" 'BEGIN{printf "%.2f", b - a}')" \
    "$(first_error "$v" "$out/$v-$tag.log")" > "$out/row-$v-$tag.tsv"
}
for spec in "$@"; do
  IFS=: read -r tag want f <<< "$spec"
  [[ -f $f && $f == /* ]] || die "input must be an existing absolute path: $f"
  for v in "${verifiers[@]}"; do check "$v" "$tag" "$want" "$f" & done
  wait
done
{ printf 'verifier\tinput\texpected\tverdict\texit_code\tseconds\tfirst_error_line\n'; cat "$out"/row-*.tsv; } > "$out/results.tsv" \
  && rm -f "$out"/row-*.tsv
fail=0
while IFS=$'\t' read -r v tag want got raw secs err; do
  [[ $v == verifier || $got == "$want" ]] && continue
  fail=1; printf 'MISMATCH: %s on %s: expected %s, got %s (exit %s; log %s)\n' "$v" "$tag" "$want" "$got" "$raw" "$out/$v-$tag.log"
done < "$out/results.tsv"
(( fail == 0 )) && echo "ALL EXPECTATIONS HOLD ($out)" || echo "SOME EXPECTATION FAILED ($out)"
exit "$fail"
