# SPDX-License-Identifier: MIT OR Apache-2.0
# Part of proved-core 0.2.0 (2026-11-29). Test tooling, not part of the core; run by
# this project's build-and-test script as
#   jq -r -s -f ProvedCoreTests/hole-deps.jq --argjson A '[accepted theorems]' \
#     --argjson T '[declined theorems]' --argjson D '[declined definitions]' SUBJECT.ndjson
# with the three name lists taken from the proved core's own --list output.
#
# Reads a lean4export 3.1 stream (slurped) and prints:
#  - which declarations have a projection node in their type (statement) or value, so
#    which statements the projection rewrite touches;
#  - which accepted theorems depend on a declined declaration (a hole), directly (its
#    statement or proof names one) or through other declarations (types and values,
#    transitively: a theorem whose proof uses an accepted theorem that depends on a hole
#    depends on it too);
#  - a positive control: the same closure from PM.F.imp and from PM.t2_02.
# Expression ids are bottom-up (the reader refuses forward references), so one pass in
# file order gives each node its constants and whether a projection is below it. The
# measurement is on the export, before the rewrite. The rewrite changes only the values
# that hold a projection (the third MEASURE line), so where no accepted theorem reaches
# any of those declarations (the fourth), the dependency counts hold for the rewritten
# input too.
#
# What the counts count: each "projection nodes in a declaration's ..." line counts
# declarations containing a projection there (and lists them), not projection nodes.
# The last line, DEPENDENT-ON-HOLES N, is the number of accepted theorems (A) that reach a
# declined declaration (T or D), directly or through other declarations. Its starting set
# is the declined declarations only: the inductive-block members, which the proved core
# stores as assumptions too, are not in it.

def sid: tostring;

(reduce (.[] | select(has("in"))) as $r ({"0": ""};
   . as $m
   | if $r.str then .[$r.in|sid] = (if $r.str.pre == 0 then $r.str.str else $m[$r.str.pre|sid] + "." + $r.str.str end)
     else .[$r.in|sid] = ($m[$r.num.pre|sid] + "." + ($r.num.i|sid)) end)) as $names

| (reduce (.[] | select(has("ie"))) as $e ({};
   . as $m
   | ($e.ie|sid) as $k
   | if $e.const then .[$k] = {c: {($names[$e.const.name|sid]): true}, p: false}
     elif $e.app then .[$k] = {c: ($m[$e.app.fn|sid].c + $m[$e.app.arg|sid].c), p: ($m[$e.app.fn|sid].p or $m[$e.app.arg|sid].p)}
     elif $e.lam then .[$k] = {c: ($m[$e.lam.type|sid].c + $m[$e.lam.body|sid].c), p: ($m[$e.lam.type|sid].p or $m[$e.lam.body|sid].p)}
     elif $e.forallE then .[$k] = {c: ($m[$e.forallE.type|sid].c + $m[$e.forallE.body|sid].c), p: ($m[$e.forallE.type|sid].p or $m[$e.forallE.body|sid].p)}
     elif $e.letE then .[$k] = {c: ($m[$e.letE.type|sid].c + $m[$e.letE.value|sid].c + $m[$e.letE.body|sid].c), p: ($m[$e.letE.type|sid].p or $m[$e.letE.value|sid].p or $m[$e.letE.body|sid].p)}
     elif $e.proj then .[$k] = {c: ($m[$e.proj.struct|sid].c + {($names[$e.proj.typeName|sid]): true}), p: true}
     else .[$k] = {c: {}, p: false} end)) as $ex

| [ .[] | select(has("def") or has("thm") or has("inductive"))
    | if .def then {name: $names[.def.name|sid], kind: "definition", tref: $ex[.def.type|sid].c, vref: $ex[.def.value|sid].c, tproj: $ex[.def.type|sid].p, vproj: $ex[.def.value|sid].p}
      elif .thm then {name: $names[.thm.name|sid], kind: "theorem", tref: $ex[.thm.type|sid].c, vref: $ex[.thm.value|sid].c, tproj: $ex[.thm.type|sid].p, vproj: $ex[.thm.value|sid].p}
      else .inductive as $b
        | (($b.types + $b.ctors + $b.recs)[] | {name: $names[.name|sid], kind: "block member", tref: $ex[.type|sid].c, vref: {}, tproj: $ex[.type|sid].p, vproj: ([.rules[]?.rhs | $ex[sid].p] | any)})
      end ] as $ds

| ($ds | map({key: .name, value: (.tref + .vref)}) | from_entries) as $refs
| def closure($seed):
    {s: ($seed | map({key: ., value: true}) | from_entries), n: -1}
    | until(.n == (.s | length);
        .n = (.s | length)
        | .s as $s
        | .s += ([$ds[] | select(any($refs[.name] | keys[]; $s[.] == true)) | {key: .name, value: true}] | from_entries))
    | .s;
  def direct($set): [$ARGS.named.A[] | select(any($refs[.] | keys[]; . as $x | $set | index($x) != null))];
  def names: if length == 0 then "none" else join(" ") end;
  $ARGS.named.A as $A | $ARGS.named.T as $T | $ARGS.named.D as $D
| closure($T) as $cT | closure($D) as $cD | closure($T + $D) as $cA
| ([$ds[] | select(.kind == "theorem")] | length) as $nthm
| [$ds[] | select(.tproj) | .name] as $pt
| [$ds[] | select(.vproj) | .name] as $pv
| [$A[] | select($cA[.] == true)] as $depAny
| "MEASURE declarations in the export: \($ds | length) (\([$ds[] | select(.kind == "definition")] | length) definitions, \($nthm) theorems, \([$ds[] | select(.kind == "block member")] | length) block members); accepted theorems given: \($A | length); unknown names given: \([($A + $T + $D)[] | select($refs[.] == null)] | names)",
  "MEASURE projection nodes in a declaration's type (statement): \($pt | length) [\($pt | names)]",
  "MEASURE projection nodes in a declaration's value (or a recursor rule): \($pv | length) [\($pv | names)]",
  (closure($pv) as $cP | [$A[] | select($cP[.] == true)] as $r
   | "MEASURE accepted theorems reaching a declaration whose value holds a projection: \($r | length) [\($r | names)]"),
  "MEASURE accepted theorems naming a declined theorem (\($T | names)) in their statement or proof: \(direct($T) | length) [\(direct($T) | names)]",
  "MEASURE accepted theorems naming a declined definition (\($D | names)) in their statement or proof: \(direct($D) | length) [\(direct($D) | names)]",
  "MEASURE accepted theorems depending on a declined theorem, directly or through other declarations: \([$A[] | select($cT[.] == true)] | length) [\([$A[] | select($cT[.] == true)] | names)]",
  "MEASURE accepted theorems depending on a declined definition, directly or through other declarations: \([$A[] | select($cD[.] == true)] | length) [\([$A[] | select($cD[.] == true)] | names)]",
  "MEASURE the other declarations depending on a declined declaration, directly or through others: \([$cA | keys[] | select(. as $x | ($T + $D) | index($x) == null)] | names)",
  (($T + $D)[] as $t | "MEASURE   declarations naming \($t): \([$ds[] | select($refs[.name][$t] == true) | .name] | names)"),
  (["PM.F.imp", "PM.t2_02"][] as $s | closure([$s]) as $c | "CONTROL accepted theorems depending on \($s), directly or through other declarations: \([$A[] | select($c[.] == true)] | length)"),
  "DEPENDENT-ON-HOLES \($depAny | length)"
