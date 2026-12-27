/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.4.0. Test tooling, not part of the core. Changed in proved-core 0.5.0
(2026-12-03): the K-like block's ι on a variable major is now accepted (ι by K); the declined case moved to a
block that is not K-like.
-/
import Checker.Level
import Checker.Check
import ProvedCore
import ProvedCore.EveryFile

/-!
# Unit tests

1. The level procedure is the small checker's: on hand-written and
   pseudo-random pairs our `le`/`eq` give the vendored `Checker.Level`'s
   answers, and every `true` is confirmed by evaluating both levels at
   every small valuation. (0.3.0) The capped forms `leD`/`eqD`/`eqListD`
   (and the Booleans `leC`/`eqC`/`eqListC`) give checker 0.3.2's
   `Checker.Level` answers on the same pairs and on pairs at and above
   its 16-parameter split cap.
2. The budgeted term operations compute the fragment's functions;
   `PEnv.scoped?` gives the three walks' answer on small terms and
   finishes on 60-level doubling towers (2^60 nodes as a tree).
3. Declaration lists through `run`, the proof slice's cases: three that
   must be accepted, six that must be rejected; and (0.3.0) blocks: one
   built from the fragment's generated terms, accepted as one `Decl.ind`
   with ACCEPTED member lines; the same with a rule changed, rejected; one
   whose recursor eliminates into `Prop` where Lean's would not, rejected
   (0.3.2's verdicts); a mutual block, declined and stored as holes, and a
   theorem naming its recursor, declined by the scan; ι: a
   theorem that type-checks only by `B.rec`'s rule on `B.mk`, accepted,
   and (0.5.0) the same with the major a variable, accepted by K (`B` is
   K-like; 0.3.2 and proved-core up to 0.4.1 declined it); on a block that
   is not K-like (`C`, one field), a variable major declined with 0.3.2's
   text.
4. An inductive block with no members (the reader allows one): it is
   stored as assumed but gives no report line, and the exit code must
   still be 2, never 0.
5. (0.3.2) Rendering: a name holding a line feed
   or a carriage return gives one physical line per report line, with
   `\n`/`\r` written out; a line with neither prints unchanged.
6. The work budget: on small files (blocks with parameters, fields, a
   recursive field and an index; ι; definitions) the full verdict is
   checker 0.3.2's, and every budget from 0 until 50 past the first full
   verdict gives that verdict or a decline that names the budget; controls
   show each case reaches its expected verdict and declines for its budget
   on the way. (Until 0.7.0: equal to 0.3.2's at every budget. The cache
   spends less, so since 0.8.0 the budgets where a run is cut short
   differ.)
7. (0.3.2) Which ι rule is taken: on a block in `Type` the proved step
   is `Red.iotaStrict`, on the block in `Prop` `Red.iotaSlot` (read
   through `ProvedCore.iotaRule`), and a theorem that checks only by
   `Red.iotaStrict` is accepted.

8. (0.6.2, 0.6.3) The report: every code point of `escapedAsHex` in a
   printed line is escaped, one-to-one; a name
   that holds an accepting summary line and terminal sequences prints on
   one line that starts with REJECTED; when the projection rewrite stops,
   a false theorem before the projection is rejected.
9. (0.8.0) The core's own terms (`Tm`): converting gives the same term
   back, equality and the values kept at a node are con-leche's, a table
   answers only the question it was asked; two separately built 60-level
   towers convert and compare at once. η: accepted where the λ is the
   other side applied to the variable, on either side, not otherwise.
10. (0.8.1) Levels with shared parts: the walks give the plain functions'
   answers and end on 60-level towers. (0.8.2) What is kept with a level is
   right, and levels that differ only below their first thousand layers have
   different hashes. A try inside a try never takes the outer one's budget
   running out for an answer. The level check that the program runs answers
   as the one the theorems speak of, on both sides of the size where it
   changes method. Terms nested 2900 deep in the last
   of 1, 3, 9 and 300 arguments are accepted. (Files that would hang, run
   out of depth or stop early are made and run by this project's
   build script, which is not published.)

Exit code: 0 when every test passes, else 1.
-/

open Fragment

namespace UnitTests

def u : Level := .param "u"
def v : Level := .param "v"
def w : Level := .param "w"
def one : Level := .succ .zero

def nextSeed (s : Nat) : Nat := (s * 1103515245 + 12345) % 2147483648

def genLeaf (s : Nat) : Level × Nat :=
  let s1 := nextSeed s
  match (s1 / 65536) % 5 with
  | 0 => (.zero, s1)
  | 1 => (one, s1)
  | 2 => (u, s1)
  | 3 => (v, s1)
  | _ => (w, s1)

def genLevel : Nat → Nat → Level × Nat
  | 0, s => genLeaf s
  | d + 1, s =>
    let s1 := nextSeed s
    match (s1 / 65536) % 7 with
    | 0 => genLeaf s1
    | 1 => let (a, s2) := genLevel d s1; (.succ a, s2)
    | 2 | 3 => let (a, s2) := genLevel d s1; let (b, s3) := genLevel d s2; (.max a b, s3)
    | 4 | 5 => let (a, s2) := genLevel d s1; let (b, s3) := genLevel d s2; (.imax a b, s3)
    | _ => genLeaf s1

/-- `eval φ a ≤ eval φ b` at every valuation of u, v, w in `0..5`. -/
def bruteLe (a b : Level) : Bool := Id.run do
  for x in List.range 6 do
    for y in List.range 6 do
      for z in List.range 6 do
        let φ : Name → Nat := fun n => if n == "u" then x else if n == "v" then y else if n == "w" then z else 0
        if Level.eval φ a > Level.eval φ b then return false
  return true

def handPairs : List (Level × Level) :=
  [(.zero, u), (one, u), (u, .max u v), (.imax u v, .max u v), (.max u v, .imax u v),
   (.imax u .zero, .zero), (.imax u (.succ v), .max u (.succ v)), (.imax .zero u, u),
   (.imax u u, u), (.succ u, u), (.max u u, u), (.imax (.succ u) v, .max (.succ u) v),
   (.max one (.imax u v), .max one (.max u v)), (.imax u (.imax v w), .imax (.max u v) w),
   (.max (.succ u) (.succ v), .succ (.max u v)), (.imax u v, u), (.imax one one, one),
   (.max one (.imax u one), .max one u), (.imax u v, .imax v u)]

def levelFailures : List String := Id.run do
  let mut fails : List String := []
  let mut s := 20261129
  let mut pairs := handPairs
  for _ in [0:2000] do
    let (a, s1) := genLevel 3 s
    let (b, s2) := genLevel 3 s1
    s := s2
    pairs := pairs ++ [(a, b)]
  for (a, b) in pairs do
    let mine := ProvedCore.Level.le a b
    if mine != Checker.Level.le a b then fails := fails ++ [s!"le differs from the small checker's on {repr a} {repr b}"]
    if ProvedCore.Level.eq a b != Checker.Level.eq a b then fails := fails ++ [s!"eq differs on {repr a} {repr b}"]
    if mine && !bruteLe a b then fails := fails ++ [s!"le says true, a valuation says no: {repr a} {repr b}"]
    -- the capped forms against checker 0.3.2's (`Checker.Level.leD`/`eqD`, 65a990d)
    if ProvedCore.Level.leD a b != Checker.Level.leD a b then fails := fails ++ [s!"leD differs from 0.3.2's on {repr a} {repr b}"]
    if ProvedCore.Level.eqD a b != Checker.Level.eqD a b then fails := fails ++ [s!"eqD differs from 0.3.2's on {repr a} {repr b}"]
  -- pairwise lists: consecutive pairs taken three at a time, and with one list a level short
  for i in [0:pairs.length / 3] do
    let (as, bs) := ((pairs.drop (3 * i)).take 3).unzip
    for (xs, ys) in [(as, bs), (as, bs.drop 1)] do
      if ProvedCore.Level.eqListD xs ys != Checker.Level.eqListD xs ys then
        fails := fails ++ [s!"eqListD differs from 0.3.2's on {repr xs} {repr ys}"]
  return fails

/-- `imax 0 (max (max 0 pre0) … pre(n-1))`: a level whose comparison splits
on its `n` parameters (each is in the second argument of an `imax`). -/
def wide (n : Nat) (pre : String) : Level :=
  .imax .zero ((List.range n).foldl (fun acc i => .max acc (.param s!"{pre}{i}")) .zero)

/-- Pairs at and above 0.3.2's split cap (16 parameters, counted over both
levels together). -/
def capPairs : List (Level × Level) :=
  [(wide 17 "p", u), (u, wide 17 "p"), (wide 17 "p", wide 17 "p"), (wide 9 "p", wide 8 "q"),
   (wide 16 "p", wide 16 "p"), (wide 8 "p", wide 8 "q"), (wide 16 "p", .max (wide 16 "p") u)]

/-- Level lists where a declined pair meets a decided one, and lengths differ. -/
def capLists : List (List Level × List Level) :=
  [([wide 17 "p", u], [wide 17 "p", v]), ([wide 17 "p", u], [wide 17 "p", u]),
   ([u, wide 17 "p"], [v, wide 17 "p"]), ([wide 17 "p"], []), ([u], [u, v]),
   ([wide 9 "p", u], [wide 8 "q", u])]

/-- The capped comparisons (`leD`/`eqD`/`eqListD` and the Booleans
`leC`/`eqC`/`eqListC`) give checker 0.3.2's answers at and above the cap,
and the cap really declines (a control that the pairs reach it). -/
def capFailures : List String := Id.run do
  let mut fails : List String := []
  let mut declined := 0
  for (a, b) in capPairs do
    let d := ProvedCore.Level.leD a b
    if d == none then declined := declined + 1
    if d != Checker.Level.leD a b then fails := fails ++ [s!"leD differs from 0.3.2's at the cap: {repr a} {repr b}"]
    if ProvedCore.Level.eqD a b != Checker.Level.eqD a b then fails := fails ++ [s!"eqD differs at the cap: {repr a} {repr b}"]
    if ProvedCore.Level.leC a b != Checker.Level.le a b then fails := fails ++ [s!"leC differs from 0.3.2's le: {repr a} {repr b}"]
    if ProvedCore.Level.eqC a b != Checker.Level.eq a b then fails := fails ++ [s!"eqC differs from 0.3.2's eq: {repr a} {repr b}"]
  for (xs, ys) in capLists do
    if ProvedCore.Level.eqListD xs ys != Checker.Level.eqListD xs ys then
      fails := fails ++ [s!"eqListD differs at the cap: {repr xs} {repr ys}"]
    if ProvedCore.Level.eqListC xs ys != Checker.Level.eqList xs ys then
      fails := fails ++ [s!"eqListC differs from 0.3.2's eqList: {repr xs} {repr ys}"]
  if declined != 4 then fails := fails ++ [s!"cap control: {declined} of the pairs declined by leD, want 4"]
  return fails

def ok {α : Type} (x : ProvedCore.CM Env.empty α) : Option α :=
  match ProvedCore.runCM 1000000 x with
  | .ok a => some a
  | .error _ => none

/-- The core's term of one of con-leche's (0.8.0), on an empty pool. -/
def toT (e : Expr) : ProvedCore.Tm := (ProvedCore.toTm (Squash.mk {}) e).1

def termSamples : List Expr :=
  [.bvar 0, .bvar 3, .app (.bvar 1) (.lam (.sort .zero) (.bvar 0)),
   .pi (.bvar 0) (.letE (.bvar 1) (.bvar 0) (.app (.bvar 2) (.const "c" [u]))),
   .lam (.sort (.max u v)) (.pi (.bvar 0) (.bvar 2))]

def termFailures : List String := Id.run do
  let mut fails : List String := []
  let a : Expr := .app (.const "f" [u]) (.bvar 0)
  for e in termSamples do
    for k in [0, 1, 2] do
      if (ok (ProvedCore.liftN 2 (toT e) k)).map (·.1.toExpr) != some (e.liftN 2 k) then fails := fails ++ ["liftN"]
      if (ok (ProvedCore.subGo (.cons (toT a) .nil) ProvedCore.termDepth (toT e) k)).map (·.1.toExpr) != some (e.inst a k) then fails := fails ++ ["inst"]
    -- (0.8.0) three variables in one walk are three single ones
    let b : Expr := .app (.bvar 1) (.lam (.bvar 0) (.bvar 2))
    let c : Expr := .pi (.bvar 0) (.bvar 0)
    let rs : ProvedCore.Ctx := .cons (toT a) (.cons (toT b) (.cons (toT c) .nil))
    if (ok (ProvedCore.sub rs (toT e))).map (·.1.toExpr) != some (((e.inst c 2).inst b 1).inst a 0) then
      fails := fails ++ ["sub"]
    if (ok (ProvedCore.instL ["u", "v"] [.succ .zero, .zero] (toT e))).map (·.1.toExpr) != some (e.instL ["u", "v"] [one, .zero]) then
      fails := fails ++ ["instL"]
  return fails

/-! ## The core's own terms (0.8.0) -/

/-- Every number below which a free index of `e` can lie, by con-leche's `closedAt`: the least `k` that closes `e`. -/
def leastClosed (e : Expr) : Nat := ((List.range 20).find? fun k => e.closedAt k).getD 99

/-- `toTm` gives con-leche's term back, keeps equal terms equal and different ones different, and the values at a
node are what they say; a comparison or a table lookup never says yes to different terms, even at one hash. -/
def ownTermFailures : List String := Id.run do
  let mut fails : List String := []
  let more : List Expr := [.sort .zero, .sort (.succ .zero), .sort (.param "u"), .const "c" [], .const "c" [u], .const "d" [],
    .app (.bvar 0) (.bvar 1), .app (.bvar 1) (.bvar 0), .lam (.bvar 0) (.bvar 1), .pi (.bvar 0) (.bvar 1),
    .letE (.bvar 0) (.bvar 1) (.bvar 2), .letE (.bvar 0) (.bvar 1) (.bvar 0), .lam (.sort .zero) (.lam (.sort .zero) (.bvar 0))]
  let all := termSamples ++ more
  for (e, i) in all.zip (List.range all.length) do
    let t := toT e
    if t.toExpr != e then fails := fails ++ [s!"toTm: sample {i} is not given back"]
    if t.loose != leastClosed e then fails := fails ++ [s!"loose: sample {i}: {t.loose}, want {leastClosed e}"]
    if t.noPar != e.lparamsIn [] then fails := fails ++ [s!"noPar: sample {i}"]
    for (e', j) in all.zip (List.range all.length) do
      let same := decide (t = toT e')
      if same != (i == j) then fails := fails ++ [s!"equality of samples {i} and {j}: {same}"]
  -- the tables: a question is answered only by an entry for the same question, whatever the hash
  let x := toT (.const "c" [])
  let y := toT (.const "d" [])
  let entry : ProvedCore.EqE Env.empty := ⟨.nil, x, x, fun _ => .refl⟩
  if (ProvedCore.findEq .nil x x [entry]).isNone then fails := fails ++ ["findEq: the entry's own question is not found"]
  if (ProvedCore.findEq .nil x y [entry]).isSome then fails := fails ++ ["findEq: another term's entry was used"]
  if (ProvedCore.findEq (.cons x .nil) x x [entry]).isSome then fails := fails ++ ["findEq: another context's entry was used"]
  let red : ProvedCore.RedE Env.empty := ⟨.nil, x, x, fun _ => .refl⟩
  if (ProvedCore.findRed .nil x [red]).isNone then fails := fails ++ ["findRed: the entry's own question is not found"]
  if (ProvedCore.findRed .nil y [red]).isSome then fails := fails ++ ["findRed: another term's entry was used"]
  -- (0.19.0) a failure is an answer for as much or less, but not for less where it passed over whether the two are proofs
  let failed (ask : Nat) (passed : Bool) (n : Nat) : Bool := (ProvedCore.findNeq .nil x y n [⟨.nil, x, y, ask, passed, none⟩]).isSome
  unless failed 2 false 2 && failed 2 false 1 && failed 1 false 0 && !failed 1 false 2 && failed 2 true 2 && !failed 2 true 1 && !failed 2 true 0 && !(ProvedCore.findNeq .nil y x 0 [⟨.nil, x, y, 2, false, none⟩]).isSome do
    fails := fails ++ ["findNeq: a kept failure is used for a question it does not answer, or not for one it does"]
  let inf : ProvedCore.InferE Env.empty := ⟨.nil, toT (.sort .zero), toT (.sort one), fun _ => .sort⟩
  if (ProvedCore.findInfer .nil (toT (.sort .zero)) [inf]).isNone then fails := fails ++ ["findInfer: the entry's own question is not found"]
  let su : ProvedCore.SubE := ⟨.cons x .nil, 0, toT (.bvar 0), x, rfl⟩
  if (ProvedCore.findSub (.cons x .nil) 0 (toT (.bvar 0)) [su]).isNone then fails := fails ++ ["findSub: its own question is not found"]
  if (ProvedCore.findSub (.cons y .nil) 0 (toT (.bvar 0)) [su]).isSome then fails := fails ++ ["findSub: other terms' entry was used"]
  if (ProvedCore.findSub (.cons x .nil) 1 (toT (.bvar 0)) [su]).isSome then fails := fails ++ ["findSub: another depth's entry was used"]
  if (ProvedCore.findInfer .nil (toT (.sort one)) [inf]).isSome then fails := fails ++ ["findInfer: another term's entry was used"]
  return fails

/-! ## Levels with shared parts (0.8.1; what is kept with a level, 0.8.2) -/

/-- `max l l`, `n` times over `l`: `n` objects, a tree of `2^n` leaves. -/
def levelTower : Nat → Level → Level
  | 0, l => l
  | n + 1, l => let t := levelTower n l; .max t t

def succs : Nat → Level → Level
  | 0, l => l
  | n + 1, l => .succ (succs n l)

/-- The core's level of one of con-leche's. -/
def toL (l : Level) : ProvedCore.Lev := (ProvedCore.Lev.ofLevel l).1

def treeSize : Level → Nat
  | .succ l => treeSize l + 1
  | .max a b => treeSize a + treeSize b + 1
  | .imax a b => treeSize a + treeSize b + 1
  | _ => 1

/-- The walks of `LevelShare.lean` give the plain functions' answers, on both sides of the sizes where they change method, and
end on 60-level towers; a comparison of such levels ends the run on its budget. -/
def levelShareFailures : List String := Id.run do
  let mut fails : List String := []
  let mut s := 4242
  let mut large := 0
  for i in List.range 300 do
    let (a0, s1) := genLevel (1 + i % 5) s
    let (b0, s2) := genLevel (1 + i % 5) s1
    s := s2
    -- every third pair large: over 1000 nodes as a tree
    let a := if i % 3 == 0 then .imax (.max b0 (levelTower 10 a0)) a0 else a0
    let b := if i % 3 == 0 then .imax (.max b0 (levelTower 10 (if i % 2 == 0 then a0 else .succ a0))) a0 else b0
    let a' := toL a
    if a'.l != a then fails := fails ++ [s!"ofLevel: level {i} is not given back"]
    if a'.size != treeSize a then fails := fails ++ [s!"size: level {i}: {a'.size}, want {treeSize a}"]
    if a'.noPar != a.paramsIn [] then fails := fails ++ [s!"noPar: level {i}"]
    if a'.size ≥ 1000 then large := large + 1
    for ps in [["u"], ["u", "v"], ["w", "u", "v"], [], (List.range 20).map (s!"x{·}") ++ ["u", "w"]] do
      if ProvedCore.Level.declared ps a != a.paramsIn ps then fails := fails ++ [s!"declared: level {i}"]
    for (ps, ls) in [(["u", "w"], [Level.max u one, .imax v w]),
        ((List.range 20).map (s!"x{·}") ++ ["u", "w", "u"], (List.range 20).map (fun _ => Level.zero) ++ [Level.max u one, .imax v w, .zero])] do
      let us := ls.map toL
      let got := (ProvedCore.Lev.instGo (ProvedCore.ParamMap.make ps us) a' (ProvedCore.LMem.none _)).1.1
      if got.l != a.subst ps ls then fails := fails ++ [s!"inst: level {i}, {ps.length} parameters"]
      if !decide (got = toL (a.subst ps ls)) then fails := fails ++ [s!"inst: level {i}: another hash or size than the same level's"]
    if (decide (a' = toL b)) != (a == b) then fails := fails ++ [s!"equality: levels {i} and the next"]
    if a != b && a'.size ≥ 8 && a'.code == (toL b).code then fails := fails ++ [s!"hash: levels {i} and the next differ and have one hash"]
    -- a copy that shares no object
    if !(decide (a' = toL (a.subst [] []))) then fails := fails ++ [s!"equality: level {i} and its copy"]
  if large < 100 then fails := fails ++ [s!"control: only {large} of the levels are large"]
  let t := levelTower 60 u
  let t' := levelTower 60 u
  if !decide (toL t = toL t') then fails := fails ++ ["two equal level towers compared different"]
  if decide (toL t = toL (levelTower 60 v)) then fails := fails ++ ["two different level towers compared equal"]
  if decide (toL t = toL (.max (levelTower 59 u) (.max (levelTower 58 u) v))) then
    fails := fails ++ ["a level tower and one changed at a side compared equal"]
  if !ProvedCore.Level.declared ["u"] t || ProvedCore.Level.declared ["v"] t then fails := fails ++ ["declared on a level tower"]
  if (toL t).size != ProvedCore.Lev.big then fails := fails ++ ["the size of a level tower"]
  let ti := (ProvedCore.Lev.instGo (ProvedCore.ParamMap.make ["u"] [toL v]) (toL t) (ProvedCore.LMem.none _)).1.1
  if !decide (ti = toL (levelTower 60 v)) then fails := fails ++ ["inst on a level tower"]
  if (toT (.sort t)).noPar || !decide (toT (.sort t) = toT (.sort t')) then fails := fails ++ ["a sort at a level tower"]
  -- (0.8.2) many large levels, many hashes: until 0.8.1 the first ten layers of a level of a thousand nodes were hashed
  let codes := (List.range 200).map fun i => (toT (.sort (succs (1010 + i) .zero))).hcode
  if codes.eraseDups.length != 200 then fails := fails ++ [s!"200 large levels have {codes.eraseDups.length} hashes"]
  match ProvedCore.runCM (E := Env.empty) 100000 (ProvedCore.chargeLevels t t') with
  | .error (.limit m) => if !m.startsWith "budget: " then fails := fails ++ [s!"charge for a level tower: {m}"]
  | _ => fails := fails ++ ["charge for a level tower: not ended"]
  if (ok (ProvedCore.chargeLevels (.imax u v) (.max one u))).isNone then fails := fails ++ ["charge for small levels"]
  return fails

/-! ## A budget that ran out is no answer (0.8.2) -/

/-- `n` ticks, then not known. -/
def burn (n : Nat) : ProvedCore.CM Env.empty (ProvedCore.R True) := do
  ProvedCore.spend n
  pure (.unk "burnt")

/-- `trying` answers for its own cap running out, never for a budget around it. -/
def tryingFailures : List String := Id.run do
  let mut fails : List String := []
  -- the outer try's rest runs out inside the inner one: the inner one gives no answer, the outer one does
  let inner (n : Nat) : ProvedCore.CM Env.empty (ProvedCore.R True) := do
    ProvedCore.spend 600
    match ← ProvedCore.trying 1000 (burn n) with
    | .unk w => pure (.unk ("inner: " ++ w))
    | r => pure r
  let run (left n : Nat) : String × Nat :=
    match ProvedCore.runCMLeft (E := Env.empty) left (ProvedCore.trying 1000 (inner n)) with
    | (.ok (.unk w), k) => (w, k)
    | (.ok _, k) => ("ok", k)
    | (.error e, k) => ("ended: " ++ e.msg, k)
  let budget := "budget: the work budget for this declaration ran out"
  for (left, n, want) in [(5000, 100, ("inner: burnt", 4300)), (5000, 700, (budget, 4000)), (900, 700, ("ended: " ++ budget, 0)),
      (1000, 700, ("ended: " ++ budget, 0)), (5000, 5000, (budget, 4000))] do
    let got := run left n
    if got != want then fails := fails ++ [s!"trying: budget {left}, burning {n}: {got}, want {want}"]
  -- an inner cap that ran out, with more left around it, is the inner one's answer
  match ProvedCore.runCMLeft (E := Env.empty) 5000 (ProvedCore.trying 3000 (inner 2000)) with
  | (.ok (.unk w), 3400) => unless w == "inner: " ++ budget do fails := fails ++ [s!"trying: the inner cap: {w}"]
  | (_, k) => fails := fails ++ [s!"trying: the inner cap: {k} left"]
  return fails

/-- (0.9.0) `capped`: an answer; its own cap or depth running out: none, and counted; a budget around it running out: raised. After one that
gave up the next has half the cap. -/
def cappedFailures : List String := Id.run do
  let mut fails : List String := []
  let run (left : Nat) (x : ProvedCore.CM Env.empty (Option Nat)) : String × Nat :=
    match ProvedCore.runCMLeft (E := Env.empty) left (do let r ← x; pure (r, (← get).lost)) with
    | (.ok (r, l), k) => (s!"{r}, {l} lost", k)
    | (.error e, k) => ("ended: " ++ e.msg, k)
  let use (n : Nat) : ProvedCore.CM Env.empty Nat := do ProvedCore.spend n; pure n
  let budget := "ended: budget: the work budget for this declaration ran out"
  for (what, got, want) in [
      ("an answer", run 5000 (ProvedCore.capped 1000 (use 900)), ("(some 900), 0 lost", 4100)),
      ("its own cap", run 5000 (ProvedCore.capped 1000 (use 1100)), ("none, 1 lost", 4000)),
      ("depth", run 5000 (ProvedCore.capped 1000 (do ProvedCore.spend 10; ProvedCore.outOfDepth)), ("none, 1 lost", 4990)),
      ("the budget around it", run 800 (ProvedCore.capped 1000 (use 900)), (budget, 0)),
      ("the second attempt", run 5000 (do let _ ← ProvedCore.capped 1000 (use 1100); ProvedCore.capped 1000 (use 600)), ("none, 2 lost", 3500)),
      ("a budget inside", run 5000 (ProvedCore.capped 1000 (do ProvedCore.spend 600; let _ ← ProvedCore.capped 1000 (use 500); pure 0)), ("none, 1 lost", 4000))] do
    if got != want then fails := fails ++ [s!"capped: {what}: {got}, want {want}"]
  return fails

/-! ## The scope decision on shared terms -/

/-- `fun _ _ => #0`, no constants. -/
def towerK : Expr := .lam (.sort .zero) (.lam (.sort .zero) (.bvar 0))
/-- A doubling tower `K t t`, `n` times over the base: as a tree `2^n`
copies of the base, as stored about `2n` nodes (each level's `t` is one
object, used twice). -/
def tower : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e => let t := tower n e; .app (.app towerK t) t

def scopedSome (ps : List Name) (k : Nat) (e : Expr) : Bool :=
  (ProvedCore.PEnv.empty.scoped? ps k e).isSome

/-- `PEnv.scoped?` gives the three walks' answer on small terms, and
finishes on 60-level towers (`2^60` copies as a tree): in scope, not
closed, an undeclared level parameter. -/
def scopeFailures : List String := Id.run do
  let mut fails : List String := []
  for (e, i) in termSamples.zip (List.range termSamples.length) do
    for k in [0, 1, 2] do
      let want := e.closedAt k && e.consts.isEmpty && e.lparamsIn ["u", "v"]
      if scopedSome ["u", "v"] k e != want then fails := fails ++ [s!"scoped? on term sample {i} at depth {k}: want {want}"]
  let cases : List (String × List Name × Nat × Expr × Bool) :=
    [("tower in scope", [], 0, tower 60 (.sort .zero), true),
     ("tower over #0 at depth 0", [], 0, tower 60 (.bvar 0), false),
     ("tower over #0 at depth 1", [], 1, tower 60 (.bvar 0), true),
     ("tower over Sort u, u undeclared", [], 0, tower 60 (.sort (.param "u")), false),
     ("tower over Sort u, u declared", ["u"], 0, tower 60 (.sort (.param "u")), true),
     ("tower over a constant not stored", [], 0, tower 60 (.const "c" []), false)]
  for (name, ps, k, e, want) in cases do
    if scopedSome ps k e != want then fails := fails ++ [s!"scoped?: {name}: want {want}"]
  -- (0.8.0) converting and comparing two separately built towers finishes: one pool gives them one object
  let two := ProvedCore.toTm2 (Squash.mk {}) (tower 60 (.sort .zero)) (tower 60 (.sort .zero))
  if two.1.1 != two.2.1 then fails := fails ++ ["two equal towers compared different"]
  -- (0.8.1) and on two pools, so that no part of one is a part of the other: the comparison ends
  if toT (tower 60 (.sort .zero)) != toT (tower 60 (.sort .zero)) then fails := fails ++ ["two equal towers of two pools compared different"]
  if toT (tower 60 (.sort .zero)) == toT (.app (.app towerK (tower 59 (.sort .zero))) (tower 59 (.sort one))) then
    fails := fails ++ ["two different towers of two pools compared equal"]
  let other := ProvedCore.toTm2 (Squash.mk {}) (tower 60 (.sort .zero)) (tower 60 (.sort one))
  if other.1.1 == other.2.1 then fails := fails ++ ["two different towers compared equal"]
  return fails

/-! ## Declarations -/

def fc (n : Name) (lps : List Name) (T : Expr) : Checker.Translate.FConst := ⟨n, lps, T⟩

def T0 : Checker.Translate.FDecl := .defn (fc "T0" [] (.sort (.succ .zero))) (.sort .zero)
def pidTy : Expr := .pi (.sort .zero) (.pi (.bvar 0) (.bvar 1))
def pid : Checker.Translate.FDecl := .thm (fc "pid" [] pidTy) (.lam (.sort .zero) (.lam (.bvar 0) (.bvar 0)))
def k : Checker.Translate.FDecl := .defn (fc "k" [] (.const "T0" [])) (.pi (.sort .zero) (.bvar 0))
/-- `B : Prop` with one constructor `B.mk : B` and a recursor that
eliminates into `Prop` only. 0.3.2 rejects it: a proposition
with one constructor and no fields is a subsingleton, so Lean's kernel
generates a recursor that eliminates into any sort (`B.rec.{u}`); the
file's says `Prop` only (`indOk`'s last test, 0.3.2 `Induct.lean`
396-399). Before 0.3.0 it was stored as holes (exit 2). -/
def blk : Checker.Translate.FDecl :=
  .induct [⟨fc "B" [] (.sort .zero), 0, 0, ["B.mk"]⟩] [{ c := fc "B.mk" [] (.const "B" []), induct := "B", numParams := 0, numFields := 0 }]
    [⟨fc "B.rec" [] (.pi (.pi (.const "B" []) (.sort .zero)) (.pi (.app (.bvar 0) (.const "B.mk" []))
      (.pi (.const "B" []) (.app (.bvar 2) (.bvar 0))))), 0, 1, 1, 0, false, []⟩]
def useB : Checker.Translate.FDecl := .thm (fc "useB" [] (.const "B" [])) (.const "B.mk" [])

/-- The same block as Lean generates it, its records built from the
fragment's own generated terms: `B : Prop`, `B.mk : B`, `B.rec.{u}`
eliminating into any sort, K-like. -/
def mkB : CtorSpec := ⟨"B.mk", [], []⟩
def specB : IndSpec :=
  { name := "B", lparams := [], params := [], indices := [], sort := .zero, ctors := [mkB],
    recName := "B.rec", large := true, elim := "u" }
def genRules : List Checker.Translate.FRule := specB.rules.map fun r => ⟨r.ctor, r.nfields, r.rhs⟩
def blkGen (rules : List Checker.Translate.FRule) : Checker.Translate.FDecl :=
  .induct [⟨fc "B" [] specB.indType, 0, 0, ["B.mk"]⟩]
    [{ c := fc "B.mk" [] (specB.ctorType mkB), induct := "B", numParams := 0, numFields := 0 }]
    [⟨fc "B.rec" ["u"] specB.recType, 0, 1, 1, 0, specB.isK, rules⟩]
/-- The generated block with its rule's right-hand side changed. -/
def blkBadRule : Checker.Translate.FDecl := blkGen (genRules.map fun r => { r with rhs := .sort .zero })

/-- A block with two type formers (a mutual block): declined, its members
stored as holes; its recursor `X.rec` is then an assumption, and a
theorem that mentions it is declined by the scan, unchecked. -/
def mutualBlk : Checker.Translate.FDecl :=
  .induct [⟨fc "X" [] (.sort .zero), 0, 0, []⟩, ⟨fc "Y" [] (.sort .zero), 0, 0, []⟩] []
    [⟨fc "X.rec" [] (.sort .zero), 0, 1, 0, 0, false, []⟩]
def useXrec : Checker.Translate.FDecl := .thm (fc "useXrec" [] (.const "X.rec" [])) (.const "X.rec" [])

/-- ι: `B.rec.{1} (fun _ => Prop) B major`, a type whose
value is `B` when `major` is the constructor. -/
def recAt (major : Expr) : Expr :=
  Expr.mkAppN (.const "B.rec" [one]) [.lam (.const "B" []) (.sort .zero), .const "B" [], major]
/-- A theorem whose proof type-checks only by ι on the generated block:
`(fun (y : B.rec.{1} (fun _ => Prop) B B.mk) => y) B.mk : B`; the
binder's type and the inferred type reduce to `B` by `B.rec`'s rule for
`B.mk`. `B` is in `Prop`, so the strict case does not hold and the step
is `Red.iotaSlot` with its certificate on `B.mk`'s (empty) telescope. -/
def iotaThm : Checker.Translate.FDecl :=
  .thm (fc "iotaThm" [] (.const "B" [])) (.app (.lam (recAt (.const "B.mk" [])) (.bvar 0)) (.const "B.mk" []))
/-- The same with the major a variable. Until proved-core 0.4.1 ι did not
fire and the theorem was declined (0.3.2's `stuck?` text). Since 0.5.0
`B` is K-like (`specB.isK`: a proposition with one constructor and no
field), so ι by K (`Red.iotaK`) reduces it and the theorem is accepted;
0.3.2 still declines it. -/
def iotaStuck : Checker.Translate.FDecl :=
  .thm (fc "iotaStuck" [] (.pi (.const "B" []) (.const "B" [])))
    (.lam (.const "B" []) (.app (.lam (recAt (.bvar 0)) (.bvar 0)) (.const "B.mk" [])))

/-- (0.5.0) The old point of `iotaStuck`, on a block that is not K-like:
`C : Prop` with one constructor `C.mk : B → C` (one field, a proof, so
`C.rec` eliminates into any sort, and `specC.isK` is false). -/
def mkC : CtorSpec := ⟨"C.mk", [.ordinary (.const "B" [])], []⟩
def specC : IndSpec :=
  { name := "C", lparams := [], params := [], indices := [], sort := .zero, ctors := [mkC],
    recName := "C.rec", large := true, elim := "u" }
def blkC : Checker.Translate.FDecl :=
  .induct [⟨fc "C" [] specC.indType, 0, 0, ["C.mk"]⟩]
    [{ c := fc "C.mk" [] (specC.ctorType mkC), induct := "C", numParams := 0, numFields := 1 }]
    [⟨fc "C.rec" ["u"] specC.recType, 0, 1, 1, 0, specC.isK, specC.rules.map fun r => ⟨r.ctor, r.nfields, r.rhs⟩⟩]
/-- `C.rec.{1} (fun _ => Prop) (fun _ => B) major`: `B` when `major` is
`C.mk x`. -/
def recCAt (major : Expr) : Expr :=
  Expr.mkAppN (.const "C.rec" [one]) [.lam (.const "C" []) (.sort .zero), .lam (.const "B" []) (.const "B" []), major]
/-- With the major a variable of the non-K block: ι does not fire, declined
with 0.3.2's `stuck?` text, as `iotaStuck` was until 0.4.1. -/
def iotaStuckNonK : Checker.Translate.FDecl :=
  .thm (fc "iotaStuckNonK" [] (.pi (.const "C" []) (.const "B" [])))
    (.lam (.const "C" []) (.app (.lam (recCAt (.bvar 0)) (.bvar 0)) (.const "B.mk" [])))

/-- (name, declarations, expected exit code of the summary) -/
def declCases : List (String × List Checker.Translate.FDecl × UInt32) := [
  ("accept-three", [T0, pid, k], 0),
  ("reject-duplicate-name", [T0, T0], 1),
  ("reject-theorem-not-a-proposition", [.thm (fc "np" [] (.sort .zero)) (.pi (.sort .zero) (.bvar 0))], 1),
  ("reject-value-of-wrong-type", [T0, .defn (fc "w" [] (.const "T0" [])) (.sort .zero)], 1),
  ("reject-undeclared-level-parameter", [.defn (fc "lp" [] (.sort (.succ (.param "u")))) (.sort (.param "u"))], 1),
  ("reject-use-before-declaration", [k, T0], 1),
  ("reject-unbound-variable", [.defn (fc "ub" [] (.sort (.succ .zero))) (.bvar 0)], 1),
  ("reject-block-elimination-level", [blk, useB], 1),
  ("block-accepted-then-theorem", [blkGen genRules, useB], 0),
  ("reject-block-rule-differs", [blkBadRule, useB], 1),
  ("mutual-block-assumed-then-scan", [mutualBlk, useXrec], 2),
  ("iota-fires-on-constructor", [blkGen genRules, iotaThm], 0),
  -- (0.5.0) was "iota-major-not-a-constructor", exit 2: proved-core 0.5.0 reduces by K (`B` is K-like)
  ("iota-k-fires-on-variable-major", [blkGen genRules, iotaStuck], 0),
  -- (0.5.0) the old point kept on a block that is not K-like: ι does not fire, declined
  ("iota-major-not-a-constructor-non-k", [blkGen genRules, blkC, iotaStuckNonK], 2)
]

def hasSub (s pat : String) : Bool := (s.splitOn pat).length > 1

def declFailures : List String := Id.run do
  let mut fails : List String := []
  for (name, ds, want) in declCases do
    let got := (ProvedCore.summarize (ProvedCore.run ds 1000000) false).code
    if got != want then fails := fails ++ [s!"{name}: exit {got}, want {want}"]
  -- the elimination-level reject is 0.3.2's
  let f1 := (ProvedCore.summarize (ProvedCore.run [blk, useB] 1000000) false).first
  unless hasSub f1 "REJECTED: inductive block B: B.rec eliminates into Prop only; Lean's kernel generates one that eliminates into any sort" do
    fails := fails ++ [s!"reject-block-elimination-level: first line {f1}"]
  -- an accepted block is one `Decl.ind`, and its members are ACCEPTED lines
  let st := ProvedCore.run [blkGen genRules, useB] 1000000
  match st.fragDecls with
  | [.ind _, .thm "useB" _ _] => pure ()
  | ds => fails := fails ++ [s!"block-accepted: {ds.length} fragment declarations, want [ind, thm]"]
  let s2 := ProvedCore.summarize st true
  for l in ["ACCEPTED inductive type B", "ACCEPTED constructor B.mk", "ACCEPTED recursor B.rec", "ACCEPTED theorem useB"] do
    unless s2.detail.contains l do fails := fails ++ [s!"block-accepted: no line {l}"]
  -- 0.3.2's first line counts every declaration, members included
  unless s2.first == "ACCEPTED: all 4 declarations (1 definitions and theorems, 3 members of 1 inductive blocks; theorems accepted: 1 of 1)" do
    fails := fails ++ [s!"block-accepted: first line {s2.first}"]
  -- a rule that is not the generated one rejects (0.3.2 `compareRecords`)
  let f3 := (ProvedCore.summarize (ProvedCore.run [blkBadRule, useB] 1000000) false).first
  unless hasSub f3 "REJECTED: inductive block B: the rule of B.rec for B.mk is not the generated one" do
    fails := fails ++ [s!"reject-block-rule-differs: first line {f3}"]
  -- the mutual block: three holes, the theorem declined by the scan (a hole)
  let st4 := ProvedCore.run [mutualBlk, useXrec] 1000000
  if st4.fragDecls.length != 4 then fails := fails ++ [s!"mutual-block: {st4.fragDecls.length} fragment declarations, want 4"]
  let s4 := ProvedCore.summarize st4 true
  unless s4.detail.any (hasSub · "ASSUMED recursor X.rec (a member of a declined block: a block with 2 type formers") do
    fails := fails ++ ["mutual-block: no ASSUMED line for X.rec with the block's reason"]
  unless s4.detail.any (hasSub · "DECLINED theorem useXrec: mentions the recursor of a block that was not accepted: X.rec") do
    fails := fails ++ ["mutual-block: useXrec not declined by the scan"]
  unless hasSub s4.first "members of 1 declined inductive blocks assumed" do
    fails := fails ++ [s!"mutual-block: first line {s4.first}"]
  -- ι: accepted when the major is the constructor; (0.5.0) accepted by K when it is a variable of the
  -- K-like block B (until 0.4.1: declined with 0.3.2's text); declined (0.3.2's text) when it is a
  -- variable of the non-K block C
  let s5 := ProvedCore.summarize (ProvedCore.run [blkGen genRules, iotaThm] 1000000) true
  unless s5.detail.contains "ACCEPTED theorem iotaThm" do fails := fails ++ ["iota-fires: no ACCEPTED line for iotaThm"]
  let s6 := ProvedCore.summarize (ProvedCore.run [blkGen genRules, iotaStuck] 1000000) true
  unless s6.detail.contains "ACCEPTED theorem iotaStuck" do
    fails := fails ++ [s!"iota-k-fires: no ACCEPTED line for iotaStuck; lines {s6.detail}"]
  let s7 := ProvedCore.summarize (ProvedCore.run [blkGen genRules, blkC, iotaStuckNonK] 1000000) true
  -- control: the non-K block itself is accepted, so the decline is ι's
  unless s7.detail.contains "ACCEPTED recursor C.rec" do
    fails := fails ++ [s!"iota-stuck-non-k: the block C is not accepted; lines {s7.detail}"]
  unless s7.detail.any (hasSub · "DECLINED theorem iotaStuckNonK: ι did not fire: C.rec applied to its whole telescope") do
    fails := fails ++ [s!"iota-stuck-non-k: no DECLINED line with ι's text; lines {s7.detail}"]
  return fails

/-- An empty inductive block between two accepted declarations: exit 2. -/
def emptyBlockFailures : List String :=
  let got := (ProvedCore.summarize (ProvedCore.run [T0, .induct [] [] [], pid] 1000000) false).code
  if got != 2 then [s!"empty-block: exit {got}, want 2"] else []

/-! ## (0.3.2) Rendering: one report line is one physical line -/

def hasBreak (s : String) : Bool := s.any fun c => c == '\n' || c == '\r'

def renderFailures : List String := Id.run do
  let mut fails : List String := []
  let nl : Checker.Translate.FDecl := .defn (fc "lemma\nhelper" [] (.sort (.succ .zero))) (.sort .zero)
  let cr : Checker.Translate.FDecl := .thm (fc "p\rq" [] pidTy) (.lam (.sort .zero) (.lam (.bvar 0) (.bvar 0)))
  let s := ProvedCore.summarize (ProvedCore.run [nl, cr] 1000000) true
  -- control: the summary's own lines carry the raw characters (so the test can fail)
  unless s.detail.any hasBreak do fails := fails ++ ["render control: no raw line break in the summary"]
  let ls := ProvedCore.renderLines s
  if ls.any hasBreak then fails := fails ++ [s!"render: a rendered line holds a line break: {ls}"]
  for l in ["ACCEPTED definition lemma\\nhelper", "ACCEPTED theorem p\\rq"] do
    unless ls.contains l do fails := fails ++ [s!"render: no line {l}"]
  -- the printed text has exactly one physical line per report line
  let out := "\n".intercalate ls
  unless (out.splitOn "\n").length == s.detail.length + 1 do
    fails := fails ++ [s!"render: {(out.splitOn "\n").length} physical lines for {s.detail.length + 1} report lines"]
  -- a rejected name with a line feed, in the first line
  let d2 : Checker.Translate.FDecl := .defn (fc "a\nb" [] (.sort (.succ .zero))) (.sort .zero)
  let s2 := ProvedCore.summarize (ProvedCore.run [d2, d2] 1000000) false
  let f2 := ProvedCore.escapeLine s2.first
  unless hasBreak s2.first && !hasBreak f2 && hasSub f2 "REJECTED: definition a\\nb: " do
    fails := fails ++ [s!"render: first line of the duplicate {f2}"]
  -- a line with no line break and no backslash prints unchanged
  for l in ["ACCEPTED theorem PM.Thm.x", "DECLINED theorem t: ι did not fire",
      "ACCEPTED: all 399 declarations (372 definitions and theorems, 27 members of 6 inductive blocks; theorems accepted: 195 of 195)"] do
    unless ProvedCore.escapeLine l == l do fails := fails ++ [s!"render: changed a line with no break: {l}"]
  -- (0.3.3) a backslash is escaped on a line with no break too
  unless ProvedCore.escapeLine "ACCEPTED definition a\\b" == "ACCEPTED definition a\\\\b" do
    fails := fails ++ [s!"render: a backslash on a line with no break: {ProvedCore.escapeLine "ACCEPTED definition a\\b"}"]
  -- (0.3.3) one-to-one: a theorem named a LF b and one named with the two characters backslash, n
  -- (between a and b) print differently, through the whole run and rendering, and unescaping
  -- each printed line gives back the line before rendering
  let tLF : Checker.Translate.FDecl := .thm (fc "a\nb" [] pidTy) (.lam (.sort .zero) (.lam (.bvar 0) (.bvar 0)))
  let tBS : Checker.Translate.FDecl := .thm (fc "a\\nb" [] pidTy) (.lam (.sort .zero) (.lam (.bvar 0) (.bvar 0)))
  let sLF := ProvedCore.summarize (ProvedCore.run [tLF] 1000000) true
  let sBS := ProvedCore.summarize (ProvedCore.run [tBS] 1000000) true
  let lLF := ProvedCore.renderLines sLF
  let lBS := ProvedCore.renderLines sBS
  -- controls: both are accepted, so a difference is in the name only
  unless sLF.code == 0 && sBS.code == 0 do fails := fails ++ [s!"render one-to-one: exit {sLF.code} and {sBS.code}, want 0 and 0"]
  unless lLF.contains "ACCEPTED theorem a\\nb" do fails := fails ++ [s!"render one-to-one: the LF name printed {lLF}"]
  unless lBS.contains "ACCEPTED theorem a\\\\nb" do fails := fails ++ [s!"render one-to-one: the backslash-n name printed {lBS}"]
  let aLF := lLF.filter (·.startsWith "ACCEPTED theorem ")
  let aBS := lBS.filter (·.startsWith "ACCEPTED theorem ")
  if aLF.isEmpty || aBS.isEmpty || aLF.any (aBS.contains ·) then
    fails := fails ++ [s!"render one-to-one: the LF name and the backslash-n name print the same ACCEPTED line, or none: {aLF} {aBS}"]
  unless lLF.map ProvedCore.unescapeLine == sLF.first :: sLF.detail do
    fails := fails ++ ["render one-to-one: unescaping the LF name's lines does not give them back"]
  unless lBS.map ProvedCore.unescapeLine == sBS.first :: sBS.detail do
    fails := fails ++ ["render one-to-one: unescaping the backslash-n name's lines does not give them back"]
  unless ProvedCore.unescapeLine "ACCEPTED theorem a\\nb" == "ACCEPTED theorem a\nb" &&
      ProvedCore.unescapeLine "ACCEPTED theorem a\\\\nb" == "ACCEPTED theorem a\\nb" do
    fails := fails ++ ["render one-to-one: unescapeLine is not left to right"]
  return fails

/-! ## (0.6.2) The escape of every control character, and the declarations before a stopped rewrite

The table and the cases are the same text as in checker's `Tests/CoreTests.lean`. -/

section Report

open ProvedCore (Summary escapeLine unescapeLine renderLines checkTranslated)

def named (n : String) (ok : Bool) : Checker.Translate.FDecl :=
  .thm (fc n [] pidTy) (if ok then .lam (.sort .zero) (.lam (.bvar 0) (.bvar 0)) else .sort .zero)
def reportOf (ds : Array Checker.Translate.FDecl) : Summary := ProvedCore.summarize (ProvedCore.run ds.toList 1000000) true

/-- What the escape must print (each kind of character it changes, the ones beside the ranges, which it must
not change, and the pairs a weaker escape would print alike). -/
def escapeTable : List (String × String) :=
  [("a\\b", "a\\\\b"), ("a\nb", "a\\nb"), ("a\\nb", "a\\\\nb"), ("a\rb", "a\\rb"), ("a\tb", "a\\u{9}b"),
   ("\x1b[2K", "\\u{1b}[2K"), ("\\u{1b}[2K", "\\\\u{1b}[2K"), ("\x00", "\\u{0}"), ("\x1f", "\\u{1f}"), ("\x7f", "\\u{7f}"),
   ("\u0080", "\\u{80}"), ("\u0085", "\\u{85}"), ("\u009b1G", "\\u{9b}1G"), ("\u009f", "\\u{9f}"),
   ("\u2028\u2029", "\\u{2028}\\u{2029}"), ("\u202a\u202e", "\\u{202a}\\u{202e}"), ("\u2066\u2069", "\\u{2066}\\u{2069}"),
   ("\u061c\u200b\u200e\u200f", "\\u{61c}\\u{200b}\\u{200e}\\u{200f}"), ("\u2060\u2065\u206a\u206f\ufeff", "\\u{2060}\\u{2065}\\u{206a}\\u{206f}\\u{feff}"),
   (" ~\u00a0\u061b\u061d\u200a\u2010\u2027\u202f\u205f\u2070\ufefe\uff00", " ~\u00a0\u061b\u061d\u200a\u2010\u2027\u202f\u205f\u2070\ufefe\uff00"),
   ("PM.«1x» ✱9 ⊢ ι", "PM.«1x» ✱9 ⊢ ι"), ("", "")]

/-- The code points the escape changes, written out here, not read from the program. -/
def escapedPoints : List Nat :=
  List.range 32 ++ [92] ++ (List.range 33).map (· + 127) ++ [0x061C, 0x200B, 0x200C, 0x200D, 0x200E, 0x200F, 0x2028, 0x2029,
    0x202A, 0x202B, 0x202C, 0x202D, 0x202E, 0x2060, 0x2061, 0x2062, 0x2063, 0x2064, 0x2065, 0x2066, 0x2067, 0x2068, 0x2069,
    0x206A, 0x206B, 0x206C, 0x206D, 0x206E, 0x206F, 0xFEFF]

/-- Does a printed line hold a character it must not hold raw? -/
def holdsRaw (s : String) : Bool := s.any fun c => c != '\\' && escapedPoints.contains c.toNat

/-- A name that holds line breaks, terminal sequences (cursor up, erase the line, conceal) and the text of an
accepting summary line. -/
def forgedSummary : String :=
  "ACCEPTED: all 6 declarations (1 definitions and theorems, 5 members of 2 inductive blocks; theorems accepted: 1 of 1)"
def forgingName : String :=
  "x\n" ++ forgedSummary ++ "\r\x1b[1A\x1b[2K" ++ forgedSummary ++ "\n\x7f\u0085\u202e\x1b[8m"

/-- The report's cases: (name, holds). `named n ok` is a theorem named `n`, true and proved when `ok`, else with a
value of another type; `reportOf` runs the core and summarizes with `--list`. -/
def reportCases : List (String × Bool) :=
  let one (n : Nat) : String := (Char.ofNat n).toString
  let points := List.range 0x3000 ++ [0xFEFE, 0xFEFF, 0xFF00, 0xE0001, 0x10FFFF]
  let back (s : String) : Bool := unescapeLine (escapeLine s) == s
  let forged := reportOf #[named forgingName false]
  let printed := renderLines forged
  let stopped (ds : Array Checker.Translate.FDecl) : Summary := checkTranslated (.error ⟨"why", none, ds⟩) true 1000000
  let declined (s : Summary) : Bool :=
    s.code == 2 && s.first == "DECLINED: a projection could not be rewritten: why" && s.detail.isEmpty
  [ ("escape: the table's lines", escapeTable.all fun (s, w) => escapeLine s == w),
    ("escape: of the characters below U+3000 and five above, exactly the listed ones change",
      points.all fun n => (escapeLine (one n) != one n) == escapedPoints.contains n),
    ("escape: undone exactly on each of those characters, alone and beside backslashes",
      (points.all fun n => back (one n) && back ("\\" ++ one n ++ "\\u{1b}\\")) && escapeTable.all fun (s, _) => back s),
    ("escape: the command line's one pass gives the same text",
      (points.all fun n => ProvedCore.escapeText (one n) == escapeLine (one n) && ProvedCore.escapeText ("a" ++ one n ++ "\\b") == escapeLine ("a" ++ one n ++ "\\b")) &&
        escapeTable.all fun (s, w) => ProvedCore.escapeText s == w),
    ("reasons counted in the order of the first time", ProvedCore.countEach ["b", "a", "b", "", "b", "a"] == [("b", 3), ("a", 2), ("", 1)] && ProvedCore.countEach [] == []),
    ("escape: no printed character is one it must not print raw", points.all fun n => !holdsRaw (escapeLine (one n))),
    ("forging name, control: unescaped, a physical line reads as an accepting summary",
      (("\n".intercalate (forged.first :: forged.detail)).splitOn "\n").any (·.startsWith forgedSummary) &&
        (forged.first :: forged.detail).any holdsRaw),
    ("forging name: rejected", forged.code == 1 && forged.first.startsWith "REJECTED: theorem "),
    ("forging name: one physical line per report line, none beginning ACCEPTED:, no raw character",
      (("\n".intercalate printed).splitOn "\n").length == forged.detail.length + 1 &&
        printed.all fun l => !l.startsWith "ACCEPTED: " && !holdsRaw l),
    ("forging name: the first printed line",
      (printed.headD "").startsWith ("REJECTED: theorem x\\n" ++ forgedSummary ++ "\\r\\u{1b}[1A\\u{1b}[2K" ++
        forgedSummary ++ "\\n\\u{7f}\\u{85}\\u{202e}\\u{1b}[8m: ")),
    ("stopped rewrite: a false theorem before the projection is rejected",
      (stopped #[named "bad" false]).code == 1 && (stopped #[named "bad" false]).first.startsWith "REJECTED: theorem bad: "),
    ("stopped rewrite: a false theorem after a true one is rejected, the true one listed",
      (stopped #[named "good" true, named "bad" false]).code == 1 &&
        (stopped #[named "good" true, named "bad" false]).detail.contains "ACCEPTED theorem good"),
    ("stopped rewrite: true theorems before it, or none: declined with the one line",
      declined (stopped #[named "good" true]) && declined (stopped #[])) ]

def reportFailures : List String := reportCases.filterMap fun (n, ok) => if ok then none else some n

end Report

/-! ## (0.3.2) ι in `Type`: `Red.iotaStrict` -/

/-- `T : Type` with one constructor `T.mk : T` and `T.rec.{u}`
eliminating into any sort, as the fragment generates them. -/
def mkT : CtorSpec := ⟨"T.mk", [], []⟩
def specT : IndSpec :=
  { name := "T", lparams := [], params := [], indices := [], sort := .succ .zero, ctors := [mkT],
    recName := "T.rec", large := true, elim := "u" }
def blkT : Checker.Translate.FDecl :=
  .induct [⟨fc "T" [] specT.indType, 0, 0, ["T.mk"]⟩]
    [{ c := fc "T.mk" [] (specT.ctorType mkT), induct := "T", numParams := 0, numFields := 0 }]
    [⟨fc "T.rec" ["u"] specT.recType, 0, 1, 1, 0, specT.isK, specT.rules.map fun r => ⟨r.ctor, r.nfields, r.rhs⟩⟩]
/-- `T.rec.{1} (fun _ => Prop) B major`: `B` when `major` is `T.mk`. -/
def recTAt (major : Expr) : Expr :=
  Expr.mkAppN (.const "T.rec" [one]) [.lam (.const "T" []) (.sort .zero), .const "B" [], major]
/-- A theorem that checks only by `T.rec`'s rule on `T.mk`; `T` is never
`Prop`, so the step is `Red.iotaStrict`. -/
def iotaStrictThm : Checker.Translate.FDecl :=
  .thm (fc "iotaStrictThm" [] (.const "B" [])) (.app (.lam (recTAt (.const "T.mk" [])) (.bvar 0)) (.const "B.mk" []))

def iotaRuleFailures : List String := Id.run do
  let mut fails : List String := []
  let st := ProvedCore.run [blkGen genRules, blkT] 1000000
  unless (ProvedCore.summarize st false).code == 0 do
    fails := fails ++ [s!"iota-rule: the two blocks are not accepted: {(ProvedCore.summarize st false).first}"]
  let rule (c : Name) (Γ : List Expr) (args : List Expr) : Option (Option Bool) :=
    match ProvedCore.runCM 1000000
      (ProvedCore.iotaRule st.env ProvedCore.fuel (ProvedCore.toCtx st.env.pool Γ).1 c [.succ .zero] (args.map toT)) with
    | .ok r => some r
    | .error _ => none
  let strict := rule "T.rec" [] [.lam (.const "T" []) (.sort .zero), .const "B" [], .const "T.mk" []]
  unless strict == some (some true) do fails := fails ++ [s!"iota-rule: T.rec on T.mk took {strict}, want Red.iotaStrict (some (some true))"]
  let slot := rule "B.rec" [] [.lam (.const "B" []) (.sort .zero), .const "B" [], .const "B.mk" []]
  unless slot == some (some false) do fails := fails ++ [s!"iota-rule: B.rec on B.mk took {slot}, want Red.iotaSlot (some (some false))"]
  -- control: a variable major, no step
  let none' := rule "T.rec" [.const "T" []] [.lam (.const "T" []) (.sort .zero), .const "B" [], .bvar 0]
  unless none' == some none do fails := fails ++ [s!"iota-rule: T.rec on a variable gave {none'}, want no step"]
  -- the theorem that needs Red.iotaStrict is accepted, as by 0.3.2
  let s := ProvedCore.summarize (ProvedCore.run [blkGen genRules, blkT, iotaStrictThm] 1000000) true
  unless s.code == 0 && s.detail.contains "ACCEPTED theorem iotaStrictThm" do
    fails := fails ++ [s!"iota-strict theorem: {s.code} {s.first}"]
  return fails

/-! ## Deep terms (0.8.0) -/

/-- `Prop → … → Prop` (`n` arrows), and `fun x₁ … xₙ => xₙ`, or the function applied `n` deep. -/
def deepLam (n : Nat) : Checker.Translate.FDecl :=
  let p : Expr := .sort .zero
  let ty := (List.range n).foldl (fun e _ => .pi p e) p
  let v := (List.range n).foldl (fun e _ => .lam p e) (.bvar 0)
  .defn (fc "deepLam" [] ty) v
def deepApp (n : Nat) : Checker.Translate.FDecl :=
  let p : Expr := .sort .zero
  let v := (List.range n).foldl (fun e _ => .app (.bvar 1) e) (.bvar 0)
  .defn (fc "deepApp" [] (.pi (.pi p p) (.pi p p))) (.lam (.pi p p) (.lam p v))

/-- `fun (f : Prop → … → Prop) (a : Prop) => f a … a (f a … a (…))`: `k` arguments, `n` deep in the last. -/
def deepArgs (k n : Nat) : Checker.Translate.FDecl :=
  let p : Expr := .sort .zero
  let f := (List.range k).foldl (fun e _ => .pi p e) p
  let v := (List.range n).foldl (fun e _ => .app ((List.range (k - 1)).foldl (fun g _ => .app g (.bvar 0)) (.bvar 1)) e) (.bvar 0)
  .defn (fc "deepArgs" [] (.pi f (.pi p p))) (.lam f (.lam p v))

/-- Terms 2900 deep are accepted, as in 0.7.0 (a term nested in the last of `k` arguments as one nested in the only one,
since 0.8.1), those past the bound on term walks (3000) declined for depth; neither overflows the stack. -/
def deepFailures : List String := Id.run do
  let mut fails : List String := []
  for (name, d) in [("1900 λs", deepLam 1900), ("application 2900 deep", deepApp 2900), ("1 argument, 2900 deep", deepArgs 1 2900),
      ("3 arguments, 2900 deep", deepArgs 3 2900), ("9 arguments, 2900 deep", deepArgs 9 2900),
      ("300 arguments, 2900 deep", deepArgs 300 2900)] do
    let s := ProvedCore.summarize (ProvedCore.run [d] 20000000) true
    unless s.code == 0 do fails := fails ++ [s!"{name}: {s.code} {s.first} {s.detail.map (·.take 300)}"]
  for (name, d) in [("3100 λs", deepLam 3100), ("application 3100 deep", deepApp 3100),
      ("9 arguments, 3100 deep", deepArgs 9 3100)] do
    let s := ProvedCore.summarize (ProvedCore.run [d] 20000000) true
    unless s.code == 2 && s.detail.any (hasSub · "depth: ") do
      fails := fails ++ [s!"{name}: {s.code} {s.first} {s.detail.map (·.take 300)}"]
  return fails

/-! ## The smallest context, and comparisons that failed (0.19.0) -/

/-- `K (K .. ) (K ..)`, `n` doublings of the variable `x`, each part one object. -/
def doubled (K x : Nat) : Nat → ProvedCore.Tm
  | 0 => .bvar x
  | n + 1 => let t := doubled K x n; .app (.app (.bvar K) t) t

/-- What `place` finds, and that the same term beside another variable, which it does not speak of, is not typed or compared again. -/
def contextFailures : List String := Id.run do
  let mut fails : List String := []
  let E : ProvedCore.PEnv := .empty
  let prop : ProvedCore.Tm := .sort (ProvedCore.Lev.ofLevel .zero).1
  let type : ProvedCore.Tm := .sort (ProvedCore.Lev.ofLevel one).1
  let k : ProvedCore.Tm := .pi prop (.pi prop prop)
  let ctx (ts : List ProvedCore.Tm) : ProvedCore.Ctx := ts.foldr (fun t G => .cons t G) .nil
  -- the first entry's type is the third variable; the second, the fourth and the fifth are not needed
  let Γ := ctx [.bvar 1, prop, prop, type, k]
  let asked (Γ : ProvedCore.Ctx) (a : ProvedCore.Tm) : Option (Nat × Fragment.Expr × Fragment.Expr) :=
    match ProvedCore.runCM (E := E.env) 100000 (do let P ← ProvedCore.place (E := E.env) E Γ a a; let y ← P.P.back P.a'; pure (y.map fun y => (P.P.G.len, P.a'.toExpr, y.1.toExpr))) with
    | .ok r => r
    | .error _ => none
  let many := ctx (List.replicate 80 prop)
  for (what, got, want) in [
      ("a variable and the one in its type", asked Γ (.bvar 0), some (2, Fragment.Expr.bvar 0, Fragment.Expr.bvar 0)),
      ("that one alone", asked Γ (.bvar 2), some (1, Fragment.Expr.bvar 0, Fragment.Expr.bvar 2)),
      ("two, under a binder", asked Γ (.lam prop (.app (.bvar 3) (.bvar 5))), some (2, .lam (.sort .zero) (.app (.bvar 1) (.bvar 2)), .lam (.sort .zero) (.app (.bvar 3) (.bvar 5)))),
      ("no variable", asked Γ prop, some (0, .sort .zero, .sort .zero)),
      ("the variable 62", asked many (.bvar 62), some (1, .bvar 0, .bvar 62)),
      ("the variable 63: the first entries, as before", asked many (.bvar 63), some (64, .bvar 63, .bvar 63))] do
    if got != want then fails := fails ++ [s!"place: {what}: another answer, {got.map (·.1)} entries"]
  -- a long context gone through is charged: `n` entries, each with the 62nd one further out for its type, and the innermost asked about
  let far (n : Nat) : Nat := let r := ProvedCore.runCMLeft (E := E.env) 100000 (do let P ← ProvedCore.place (E := E.env) E (ctx (List.replicate n (.bvar 61))) (.bvar 0) (.bvar 0); pure P.P.G.len); 100000 - r.2
  -- n / 512 to find what is needed, n / 64 to make the part, and what the n / 62 entries of it take
  if (far 620, far 6200) != (22, 210) then fails := fails ++ [s!"place: under 620 and 6,200 binders: {far 620} and {far 6200} steps, want 22 and 210"]
  -- 200 doublings typed and compared beside a variable of one type, then beside one of another, and with one more between
  let cost (first second : ProvedCore.CM E.env Bool) : Nat × Nat × Bool := match ProvedCore.runCMLeft (E := E.env) 1000000 (do
      let a ← first; let l ← modifyGet fun s => (s.left, s); let b ← second; pure (l, a && b)) with
    | (.ok (l, ok), l') => (1000000 - l, l - l', ok)
    | (.error _, _) => (0, 0, false)
  let typed (Γ : ProvedCore.Ctx) (e : ProvedCore.Tm) : ProvedCore.CM E.env Bool := do let ⟨T, _⟩ ← ProvedCore.infer E ProvedCore.fuel Γ e; pure (T.toExpr == .sort .zero)
  let same (Γ : ProvedCore.Ctx) (a b : ProvedCore.Tm) (want : Bool) : ProvedCore.CM E.env Bool := do
    match ← ProvedCore.defEq E ProvedCore.fuel Γ a b .all with | .yes _ => pure want | .no => pure (!want) | .unk _ => pure false
  let red (n : Nat) (i : Nat) : ProvedCore.Tm := .app (.lam prop (doubled (i + 2) 0 n)) (.bvar i)
  for (what, (a, b, ok), most) in [
      ("typed", cost (typed (ctx [prop, prop, k]) (doubled 2 1 200)) (typed (ctx [type, prop, k]) (doubled 2 1 200)), 20),
      ("typed, one variable more between", cost (typed (ctx [prop, prop, k]) (doubled 2 1 200)) (typed (ctx [prop, type, type, k]) (doubled 3 0 200)), 1200),
      ("compared, equal", cost (same (ctx [prop, prop, k]) (doubled 2 1 200) (red 200 1) true) (same (ctx [type, prop, k]) (doubled 2 1 200) (red 200 1) true), 40),
      ("compared, different: the failure is kept", cost (same (ctx [prop, prop, k]) (doubled 2 1 200) (red 199 1) false) (same (ctx [type, prop, k]) (doubled 2 1 200) (red 199 1) false), 40)] do
    unless ok && a ≥ 1000 && b ≤ most do fails := fails ++ [s!"the smallest context: {what}: {ok}, {a} steps, then {b}, want at least 1000 and at most {most}"]
  -- a comparison that failed for its cap is asked again when there is more
  let again := ProvedCore.runCM (E := E.env) 1000000 (do
    let r ← ProvedCore.trying 100 (do pure (match ← ProvedCore.defEq E ProvedCore.fuel (ctx [prop, prop, k]) (doubled 2 1 200) (red 200 1) .all with | .yes _ => ProvedCore.R.yes True.intro | _ => .no))
    let b ← same (ctx [prop, prop, k]) (doubled 2 1 200) (red 200 1) true
    pure ((match r with | .yes _ => false | _ => true), b))
  match again with
  | .ok (true, true) => pure ()
  | .ok (a, b) => fails := fails ++ [s!"a comparison after one cut short: cut {a}, then equal {b}, want true, true"]
  | .error _ => fails := fails ++ ["a comparison after one cut short: ended"]
  -- the same where only a part of it is cut short: `f x` and `g x`, `f : Prop → A`, `g : Prop → B`, proofs of one proposition written in two ways, which takes more than the quarter that is given to it. The comparison ends with a no, and not for want
  -- of ticks; that no may not be kept
  let Δ : ProvedCore.Ctx := .cons (.pi prop (red 200 3)) (.cons (.pi prop (doubled 3 2 200)) (ctx [prop, prop, k]))
  let ask : ProvedCore.CM E.env (Option Bool) := do match ← ProvedCore.defEq E ProvedCore.fuel Δ (.app (.bvar 0) (.bvar 2)) (.app (.bvar 1) (.bvar 2)) .yes with | .yes _ => pure (some true) | .no => pure (some false) | _ => pure none
  let parts := ProvedCore.runCM (E := E.env) 1000000 (do
    let first ← ProvedCore.trying 3000 (do pure (match ← ask with | some false => ProvedCore.R.no | _ => .unk "another answer"))
    let cuts := (← get).cuts
    pure (((match (first : ProvedCore.R True) with | .yes _ => false | .no => true | _ => false) : Bool), cuts, ← ask))
  match (parts : Except ProvedCore.Fail (Bool × Nat × Option Bool)) with
  | .ok (true, 1, some true) => pure ()
  | .ok (a, n, b) => fails := fails ++ [s!"a comparison of which a part was cut short: ended with a no: {a}, {n} tries cut short; asked again: {b}; want true, 1, true"]
  | .error m => fails := fails ++ [s!"a comparison of which a part was cut short: ended, {m.msg}"]
  -- what a comparison itself keeps of its failure: `f x` and `g x`, `f : Prop → A`, `g : Prop → B`, `A` and `B` variables, so that of neither it is known whether it is a proof. A full question passes that over and says so (`NeqE.passed`), and a
  -- question for a yes alone is then worked out again, and kept beside it
  let Θ := ctx [.pi prop (.bvar 3), .pi prop (.bvar 1), prop, prop, k]
  let x := doubled 4 2 3
  let kept : ProvedCore.CM E.env (List (Nat × Bool)) := do pure ((← get).neqs.toList.flatMap (·.2.map fun e => (e.ask, e.passed)))
  let two := ProvedCore.runCM (E := E.env) 1000000 (do
    let _ ← ProvedCore.defEq E ProvedCore.fuel Θ (.app (.bvar 1) x) (.app (.bvar 0) x) .all; let one ← kept
    let _ ← ProvedCore.defEq E ProvedCore.fuel Θ (.app (.bvar 1) x) (.app (.bvar 0) x) .yes; pure (one, ← kept))
  match two with
  | .ok ([(2, true)], both) => unless both.length == 2 && both.contains (1, false) do fails := fails ++ [s!"a failure that was kept: beside the full question's {both}, want one more, (1, false)"]
  | .ok (one, _) => fails := fails ++ [s!"a failure that was kept: by a full question {one}, want [(2, true)]"]
  | .error m => fails := fails ++ [s!"a failure that was kept: ended, {m.msg}"]
  -- what a guess goes through is charged, under a λ too: the variable at the head of the body has a type with `n` binders
  let pis (n : Nat) : ProvedCore.Tm := n.repeat (fun T => .pi prop T) prop
  let look (n : Nat) : Nat := let r := ProvedCore.runCMLeft (E := E.env) 100000 (ProvedCore.guessed E (ctx [pis n]) (.lam prop (.app (.bvar 1) (.bvar 0)))); 100000 - r.2
  if (look 80, look 800) != (10, 100) then fails := fails ++ [s!"a guess through 80 and 800 binders: {look 80} and {look 800} steps, want 10 and 100"]
  -- what a smaller context leaves out is one object for each of its ends, as it is made: here three
  let ends := ProvedCore.runCM (E := E.env) 100000 (do let _ ← ProvedCore.place (E := E.env) E Γ (.lam prop (.app (.bvar 3) (.bvar 5))) (.bvar 0); pure ((← get).gaps.toList.map (·.2.length)).sum)
  match ends with
  | .ok 3 => pure ()
  | .ok n => fails := fails ++ [s!"the ends of what a smaller context leaves out: {n} kept, want 3"]
  | .error m => fails := fails ++ [s!"the ends of what a smaller context leaves out: ended, {m.msg}"]
  -- work on a share of the budget: not begun without room, stopped where there is none, counted either way, and no failure of the run
  let share (spent cost : Nat) : Option (Option Nat × Nat) := match ProvedCore.runCM (E := E.env) 100000 (do
      ProvedCore.spend spent; modify fun s => { s with thinCost := cost }
      let r ← ProvedCore.thinning 100 200 (do ProvedCore.spend 150; pure (some 1)); pure (r, (← get).thinCost)) with
    | .ok r => some r
    | .error _ => none
  for (spent, cost, want) in [(0, 0, (some 1, 150)), (0, 25, (some 1, 175)), (0, 26, (none, 174)), (0, 50, (none, 50)), (1000, 549, (none, 651)), (1000, 550, (none, 550))] do
    if share spent cost != some want then fails := fails ++ [s!"a share of the budget: {spent} spent, {cost} of it on such work: {share spent cost}, want {want}"]
  return fails

/-! ## η (0.8.0) -/

/-- `∀ (q : (Prop → Prop) → Prop) (f : Prop → Prop), q f → q g`, proved by `fun q f h => h`; with `flip`,
`q g → q f`. `g` is written under `q`, `f` and `h`. -/
def etaThm (n : Name) (g : Expr) (flip : Bool := false) : Checker.Translate.FDecl :=
  let p : Expr := .sort .zero
  let pp : Expr := .pi p p
  let l : Expr := .app (.bvar 1) (.bvar 0)
  let r : Expr := .app (.bvar 2) g
  -- unflipped: `q f → q g`; flipped: `q g' → q f`, `g'` being `g` one binder up
  let ty := if flip then .pi (.app (.bvar 1) (g.inst (.const "unused" []) 0)) (.app (.bvar 2) (.bvar 1)) else .pi l r
  .thm (fc n [] (.pi (.pi pp p) (.pi pp ty)))
    (.lam (.pi pp p) (.lam pp (.lam (if flip then .app (.bvar 1) (g.inst (.const "unused" []) 0) else l) (.bvar 0))))

/-- η is used when the λ's body is the function applied to the variable, on either side; not when the body is the
function applied twice, applied to something else, or another function: those are declined, never accepted. -/
def etaFailures : List String := Id.run do
  let mut fails : List String := []
  let p : Expr := .sort .zero
  let good : Expr := .lam p (.app (.bvar 2) (.bvar 0))
  let bad : List (Name × Expr) := [("twice", .lam p (.app (.bvar 2) (.app (.bvar 2) (.bvar 0)))),
    ("constant-argument", .lam p (.app (.bvar 2) (.pi p (.bvar 0)))), ("identity", .lam p (.bvar 0))]
  for flip in [false, true] do
    let s := ProvedCore.summarize (ProvedCore.run [etaThm "eta" good flip] 1000000) true
    unless s.code == 0 do fails := fails ++ [s!"eta (flip {flip}): {s.code} {s.first} {s.detail}"]
    for (n, g) in bad do
      let s := ProvedCore.summarize (ProvedCore.run [etaThm n g flip] 1000000) true
      if s.code == 0 then fails := fails ++ [s!"eta: {n} (flip {flip}) accepted: {s.first}"]
      unless s.detail.any (hasSub · "η") || s.code == 1 do fails := fails ++ [s!"eta: {n} (flip {flip}): not for η: {s.detail}"]
  return fails

/-! ## The work budget -/

/-- `L (α : Type) : Type` with `L.nil : L α` and `L.cons : L α → α → L α`
(the recursive field first, so the later field's domain is tested
against it: 0.3.2's `noRecDep` walks it), as the fragment generates
them: a parameter, fields, a recursive field; its specification and
scope walks spend budget. -/
def nilL : CtorSpec := ⟨"L.nil", [], []⟩
def consL : CtorSpec := ⟨"L.cons", [.ordinary (.bvar 1), .reflexive [] []], []⟩
def specL : IndSpec :=
  { name := "L", lparams := [], params := [.sort (.succ .zero)], indices := [], sort := .succ .zero,
    ctors := [nilL, consL], recName := "L.rec", large := true, elim := "u" }
def blkL : Checker.Translate.FDecl :=
  .induct [⟨fc "L" [] specL.indType, 1, 0, ["L.nil", "L.cons"]⟩]
    [{ c := fc "L.nil" [] (specL.ctorType nilL), induct := "L", numParams := 1, numFields := 0 },
     { c := fc "L.cons" [] (specL.ctorType consL), induct := "L", numParams := 1, numFields := 2 }]
    [⟨fc "L.rec" ["u"] specL.recType, 1, 1, 2, 0, specL.isK, specL.rules.map fun r => ⟨r.ctor, r.nfields, r.rhs⟩⟩]

/-- `E (α : Type) (a : α) : α → Prop` with `E.refl : E α a a` (an index,
as `Eq`), as the fragment generates them. -/
def reflE : CtorSpec := ⟨"E.refl", [], [.bvar 0]⟩
def specE : IndSpec :=
  { name := "E", lparams := [], params := [.bvar 0, .sort (.succ .zero)], indices := [.bvar 1], sort := .zero,
    ctors := [reflE], recName := "E.rec", large := true, elim := "u" }
def blkE : Checker.Translate.FDecl :=
  .induct [⟨fc "E" [] specE.indType, 2, 1, ["E.refl"]⟩]
    [{ c := fc "E.refl" [] (specE.ctorType reflE), induct := "E", numParams := 2, numFields := 0 }]
    [⟨fc "E.rec" ["u"] specE.recType, 2, 1, 1, 1, specE.isK, specE.rules.map fun r => ⟨r.ctor, r.nfields, r.rhs⟩⟩]

/-- (name, declarations, the full verdict's exit code) -/
def budgetCases : List (String × List Checker.Translate.FDecl × UInt32) :=
  [("definitions", [T0, pid, k], 0), ("block then theorem", [blkGen genRules, useB], 0),
   ("block rule differs", [blkBadRule, useB], 1), ("iota slot", [blkGen genRules, iotaThm], 0),
   ("iota strict", [blkGen genRules, blkT, iotaStrictThm], 0),
   ("iota stuck (non-K, since 0.5.0)", [blkGen genRules, blkC, iotaStuckNonK], 2),
   ("mutual block", [mutualBlk, useXrec], 2), ("list block", [blkL], 0), ("indexed block", [blkE], 0),
   ("both blocks", [blkL, blkE], 0)]

/-- The sweep stops 50 budgets after the first full verdict, and fails a case that has not reached it by this. -/
def maxBudget : Nat := 50000

/-- (0.8.0) With a full budget the summary (exit code, first line, listed lines) is checker 0.3.2's. At every
budget from 0 until 50 past the first full verdict, the summary is the full one, or it is a decline and names the
budget: never an accept the full run does not give, never a reject it does not give, never another reason. Each
case but the mutual block declines for its budget on the way. (Until 0.7.0 the two were equal at every budget; the
cache and the values kept with each term spend less, so the budgets where a run is cut short now differ.) -/
def budgetFailures : List String := Id.run do
  let mut fails : List String := []
  for (name, ds, wantCode) in budgetCases do
    let ref := Checker.Check.summarize (Checker.Check.runDecls ds.toArray 1000000) true
    let full := ProvedCore.summarize (ProvedCore.run ds 1000000) true
    unless full.code == wantCode do
      fails := fails ++ [s!"budget case {name}: the full verdict is {full.code} {full.first}, want exit {wantCode}"]
    if full.code != ref.code || full.first != ref.first || full.detail != ref.detail then
      fails := fails ++ [s!"budget case {name}: full budget: proved {full.code} {full.first}; 0.3.2 {ref.code} {ref.first}"]
    let mut nBudget := 0
    let mut after := 0
    let mut b := 0
    let mut nBad := 0
    while after < 50 && b ≤ maxBudget do
      let ours := ProvedCore.summarize (ProvedCore.run ds b) true
      let isFull := ours.code == full.code && ours.first == full.first && ours.detail == full.detail
      let forBudget := ours.detail.any (hasSub · "budget: the work budget")
      if forBudget then nBudget := nBudget + 1
      unless isFull || (forBudget && ours.code == 2) do
        nBad := nBad + 1
        if nBad ≤ 5 then fails := fails ++ [s!"budget {b}, {name}: {ours.code} {ours.first}; full {full.code} {full.first}"]
      if isFull then after := after + 1 else after := 0
      b := b + 1
    if nBad > 5 then fails := fails ++ [s!"budget, {name}: {nBad} budgets in all"]
    if after < 50 then
      fails := fails ++ [s!"budget control, {name}: no full verdict by budget {maxBudget}"]
    if name != "mutual block" && nBudget == 0 then
      fails := fails ++ [s!"budget control, {name}: never declined for its budget on the way (to {b})"]
  return fails

/-! ## The level check of `verify` (0.8.2) -/

/-- Files for the level check: those of the budget cases that are accepted, and some with level parameters, large levels,
sorts at the bounds, shared parts. -/
def levelCheckFiles : List (String × List Checker.Translate.FDecl) :=
  let lc (n : Name) (lps : List Name) (T v : Expr) : Checker.Translate.FDecl := .defn (fc n lps T) v
  let ty1 : Expr := .sort one
  -- d.{u}: Type := Prop; and uses of it
  let d := lc "d" ["u"] ty1 (.sort .zero)
  let many := (List.range 12).map (s!"x{·}")
  [("definitions", [T0, pid, k]), ("block then theorem", [blkGen genRules, useB]), ("both blocks", [blkL, blkE]),
   ("sort 1", [lc "s" [] (.sort (succs 2 .zero)) (.sort one)]), ("sort 2", [lc "s" [] (.sort (succs 3 .zero)) (.sort (succs 2 .zero))]),
   ("sort 3", [lc "s" [] (.sort (succs 4 .zero)) (.sort (succs 3 .zero))]),
   ("two constants", [d, lc "e" ["v", "w"] ty1 (.pi (.const "d" [.succ (.param "v")]) (.const "d" [.imax (.param "w") (.param "v")]))]),
   ("a level that grows", [lc "g" ["u"] (.sort (succs 2 (.param "u"))) (.sort (.succ (.param "u"))),
     lc "h" [] (.sort (succs 3 .zero)) (.const "g" [one])]),
   ("twelve parameters", [lc "p" many ty1 (.sort .zero), lc "q" many ty1 (.const "p" (many.map fun x => .max (.param x) one)),
     lc "r" [] ty1 (.const "q" (many.map fun _ => one))]),
   ("a tower", [T0, .thm (fc "t" [] (.pi (.sort .zero) (.sort .zero))) (tower 60 (.sort .zero))]),
   ("a tower with levels", [d, lc "t" ["u"] ty1 (tower 40 (.const "d" [levelTower 40 (.param "u")]))])]

/-- `LevelSearch.below`, which the compiled program runs for `levelsBelow`, against `levelsBelow` as it is written (the plain census
of `bounded-fragment/`), where that one ends; the two searches; and the search on its budget. The census is asked at pairs that the
search found, at some fewer, at some more. (That the two functions are equal is `checkFile_eq`; this runs the compiled code.) -/
def levelCheckFailures : List String := Id.run do
  let mut fails : List String := []
  let mut yes := 0
  let mut no := 0
  for (name, decls) in levelCheckFiles do
    let ds := ProvedCore.fileDecls decls
    let xs := ProvedCore.LevelSearch.sums ds
    let start := (ds.flatMap BoundedFragment.declEntries).map fun e => (e.1, e.2.1.map fun _ => 0)
    let some A := ProvedCore.LevelSearch.search (.make ds xs) 100000 start [] {} | fails := fails ++ [s!"level search: {name}: not done"]
    if A.isEmpty then fails := fails ++ [s!"level search: {name}: nothing found"]
    if (ProvedCore.LevelSearch.search (.make ds xs) 1 start [] {}).isSome then fails := fails ++ [s!"level search: {name}: done in one step"]
    let big := hasSub name "a tower"
    unless big do
      let B := BoundedFragment.censusClosure 100000 ds
      unless A.length == B.length && A.all B.contains do fails := fails ++ [s!"level search: {name}: other pairs than the plain search: {A.length}, {B.length}"]
    for (what, A) in [("found", A), ("one fewer", A.drop 1), ("the last left out", A.dropLast), ("one more", ("d", [1]) :: A), ("none", [])] do
      for N in [0, 1, 2, 3, 4] do
        let got := ProvedCore.LevelSearch.below N (.make A) ds xs
        if got then yes := yes + 1 else no := no + 1
        if big then
          if got != (what != "none" && what != "one fewer" && what != "the last left out" && N ≥ 2) then fails := fails ++ [s!"level check: {name}, {what}, bound {N}: {got}"]
        else if got != ProvedCore.levelsBelow N A ds then fails := fails ++ [s!"level check: {name}, {what}, bound {N}: {got}, the census otherwise"]
  if yes < 20 || no < 20 then fails := fails ++ [s!"level check control: {yes} yes, {no} no"]
  return fails

end UnitTests

open UnitTests in
def main : IO UInt32 := do
  IO.println "proved-core-tests 0.19.0 (2026-12-26)"
  let groups := [("levels", levelFailures), ("capped levels", capFailures), ("terms", termFailures),
    ("own terms", ownTermFailures), ("shared levels", levelShareFailures), ("tries", tryingFailures), ("capped", cappedFailures), ("scope", scopeFailures), ("declarations", declFailures),
    ("empty-block", emptyBlockFailures), ("render", renderFailures), ("report", reportFailures), ("iota rules", iotaRuleFailures),
    ("deep terms", deepFailures), ("smallest context", contextFailures), ("eta", etaFailures), ("budget", budgetFailures), ("level check", levelCheckFailures)]
  let mut n : Nat := 0
  for (g, fs) in groups do
    IO.println s!"{g}: {fs.length} failures"
    for f in fs.take 10 do IO.println s!"  FAIL {f}"
    n := n + fs.length
  IO.println s!"unit tests: {if n == 0 then "PASS" else "FAIL"} ({n} failures)"
  -- an exit status keeps only the low 8 bits, so the failure count itself could read 0
  return (if n == 0 then 0 else 1)
