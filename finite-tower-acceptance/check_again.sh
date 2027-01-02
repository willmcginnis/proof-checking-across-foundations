#!/usr/bin/env bash
# check_again.sh 1.1.0: the proofs of finite-tower/ and finite-tower-acceptance/ checked again, once the second is built; it builds the first.
# usage: check_again.sh NANODA_BIN      NANODA_BIN: nanoda (https://github.com/ammkrn/nanoda_lib), built with `cargo build --release`
# 1. Lean's `leanchecker` gives every module of the two packages to Lean's kernel again, a process for each. What they import from other packages is not replayed.
# 2. `leanexport` writes out each main theorem with everything it uses, and nanoda checks that. Lean's three axioms are allowed and no other.
# 3. A theorem with `sorry` is added to a copy of a test file; the list of its axioms has to show it.
# Exit 0: all of it holds. MIT OR Apache-2.0, at your option.
set -u
here=$(cd "$(dirname "$0")" && pwd); tower=$here/../finite-tower; nanoda=$(realpath -e "${1:?usage: check_again.sh NANODA_BIN}") || exit 2; tmp=$(mktemp -d); bad=0
[ -x "$nanoda" ] || { echo "not a program: $nanoda"; exit 2; }
no() { echo "NO: $*"; bad=1; }

(cd "$tower" && lake build) > "$tmp/out" 2>&1 || { echo "finite-tower/ does not build: $(tail -c 600 "$tmp/out")"; exit 2; }

for dir in "$tower" "$here"; do
  cd "$dir" || exit 2; yes=0
  for m in $(find FiniteTower FiniteTowerAcceptance FiniteTowerAcceptanceFiles FiniteTowerAcceptanceTests -name '*.lean' 2> /dev/null | sort | sed 's|/|.|g; s|\.lean$||'); do
    if lake env leanchecker "$m" > "$tmp/out" 2>&1; then yes=$((yes + 1)); else no "leanchecker, $m: $(head -c 600 "$tmp/out")"; fi
  done
  echo "leanchecker accepts $yes modules of $(basename "$dir")"; [ "$yes" -gt 0 ] || no "no module in $dir"
done

second() { # DIRECTORY MODULE PREFIX THEOREM...
  local dir=$1 module=$2 prefix=$3 names=(); shift 3; cd "$dir" || exit 2
  for t in "$@"; do names+=("$prefix.$t"); done
  lake env leanexport "$module" -- "${names[@]}" > "$tmp/export.ndjson" 2> "$tmp/out" || { no "export of $module: $(head -c 600 "$tmp/out")"; return; }
  printf '{"export_file_path":"%s","permitted_axioms":["propext","Classical.choice","Quot.sound"],"unpermitted_axiom_hard_error":true,"num_threads":4,"nat_extension":true,"string_extension":true,"print_success_message":true}' "$tmp/export.ndjson" > "$tmp/config.json"
  if "$nanoda" "$tmp/config.json" > "$tmp/out" 2>&1 && grep -q 'with no typechecker errors' "$tmp/out"; then
    echo "nanoda, $module, $*: $(grep -o 'Checked [0-9]* declarations with no typechecker errors' "$tmp/out")"
  else no "nanoda, $module: $(head -c 600 "$tmp/out")"; fi
}
second "$tower" FiniteTower.Main FiniteTower tower_model no_proof_of_empty not_every_proposition no_proof_of_empty_of_relabels not_every_proposition_of_relabels no_definition_of_empty no_definition_of_every_proposition
second "$here" FiniteTowerAcceptanceFiles.Star1To5Strings FiniteTowerAcceptance.Star1To5Strings relabels accepted model all_read not_every_proposition no_proof_of_False
second "$here" FiniteTowerAcceptanceFiles.Star1To5Numbers FiniteTowerAcceptance.Star1To5Numbers relabels accepted model all_read not_every_proposition
second "$here" FiniteTowerAcceptanceFiles.Star1To5 FiniteTowerAcceptance.Star1To5 accepted model model_and_theorems all_read

cd "$tower" && cp FiniteTowerTests/Whole.lean "$tmp/planted.lean" && printf '\ntheorem planted : (1 : Nat) = 2 := sorry\n#print axioms planted\n' >> "$tmp/planted.lean"
lake env lean "$tmp/planted.lean" > "$tmp/out" 2>&1
if grep -q "'planted' depends on axioms: \[sorryAx\]" "$tmp/out"; then echo "the added sorry shows"; else no "the added sorry does not show"; fi
rm -rf "$tmp"
[ $bad = 0 ] && echo "all of it holds" || echo "something does not hold"; exit $bad
