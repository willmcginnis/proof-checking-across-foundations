/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.9.0 (2026-12-23). Test tooling, not part of the core.
-/
import ProvedCore
import ProvedCore.Numbers.Strings

/-!
# `numbers-tests FILE.ndjson`: the number functions on a real environment

Reads FILE with proved-core's own reader, runs the core on it (every constant below is then one the core accepted),
asks `NumEnv.checkAll` which operations it knows, and tests each function on small and large numbers; since 0.9.0 the core's
own `whnf` and `defEq` too, which use them. One line `TEST name pass|FAIL` per group (`SKIP` where this file cannot show it;
the build script wants each shown by some file), `TIME` lines for the large cases, then one summary line. Exit 1 on any FAIL.
The core's `whnf` and `defEq` without its knowledge of numbers (`plain`) are the reference for small numbers;
Lean's arithmetic is the reference for large ones.
-/

open Fragment ProvedCore ProvedCore.Numbers

def lookOf (E : PEnv) : Look E.env := fun c => ⟨(E.lookup c).1.map Entry.info, (E.lookup c).2⟩

/-- The core without what it knows of numbers: its ordinary reduction, the reference for small numbers. -/
def plain (E : PEnv) : PEnv := { E with num := .none }

/-- The step the core passes to the number functions (`NumStep.lean`), in the empty context. -/
def coreStep (E : PEnv) : Step E.env (fun _ => Ctx.nil.toExprs) Tm (MemoSt E.env) Fail := numStep E .nil (whnfCore E fuel .nil)

def op2 (c : Name) (a b : Expr) : Expr := .app (.app (.const c []) a) b

def tm (E : PEnv) (e : Expr) : Tm := (toTm E.pool e).1

def runOk {E : Env} {α : Type} (x : CM E α) (budget : Nat := 5000000) : Option α := match runCM budget x with
  | .ok a => some a
  | .error _ => none

def boolOf (t : Tm) : Option Bool :=
  if t.toExpr = .const "Bool.true" [] then some true else if t.toExpr = .const "Bool.false" [] then some false else none

/-- `Nat.ble`/`Nat.beq` by `boolRed`: the answer it gives, as a truth value. -/
def fastBool (E : PEnv) (N : NumEnv E.env) (t : Expr) : Option Bool := do
  boolOf (← (← runOk (boolRed N (coreStep E) 200 (tm E t)))).1

/-- The same by the core's `whnf`: with its numbers, or `plain`. -/
def coreBool (E : PEnv) (t : Expr) (budget : Nat := 5000000) : Option Bool := do
  boolOf (← runOk (whnf E fuel .nil (tm E t)) budget).1

def slowBool (E : PEnv) (t : Expr) : Option Bool := coreBool (plain E) t

/-- The core's comparison: equal, not equal, or no answer. -/
def coreEq (E : PEnv) (a b : Expr) (budget : Nat := 5000000) : Option Bool := match runOk (defEq E fuel .nil (tm E a) (tm E b) .all) budget with
  | some (.yes _) => some true
  | some .no => some false
  | _ => none

def slowEq (E : PEnv) (a b : Expr) : Bool := coreEq (plain E) a b == some true

def isEq {env : Env} {a b : Expr} : NumCmp env a b → Option Bool
  | .eq _ => some true
  | .ne => some false
  | .unknown => none

def bools : List (Name × (Nat → Nat → Bool)) := [("Nat.ble", Nat.ble), ("Nat.beq", Nat.beq)]
def nums : List (Name × (Nat → Nat → Nat)) := [("Nat.add", (· + ·)), ("Nat.mul", (· * ·)), ("Nat.sub", (· - ·))]

/-- (0.19.0) The eight others, and whether a pair is one to try: a shift by a large number is not computed, or is the number zero. -/
def mores : List (Name × (Nat → Nat → Nat)) := [("Nat.div", (· / ·)), ("Nat.mod", (· % ·)), ("Nat.gcd", Nat.gcd), ("Nat.land", Nat.land), ("Nat.lor", Nat.lor), ("Nat.xor", Nat.xor),
  ("Nat.shiftLeft", Nat.shiftLeft), ("Nat.shiftRight", Nat.shiftRight)]
def fair (c : Name) (j : Nat) : Bool := !(c = "Nat.shiftLeft" || c = "Nat.shiftRight") || j ≤ 600

/-- (0.19.0) `Nat.succ t` as `t`. -/
def under : Tm → Option Tm
  | .app (.const "Nat.succ" []) t => some t
  | _ => none

/-- (0.19.0) The core's `whnf` in a context of one number, within a budget. The answer is a term of the core: what is left of a large number shares its parts, and written out it would not end. -/
def coreWhnf (E : PEnv) (t : Tm) (budget : Nat) : Option Tm := (runOk (whnf E fuel (.cons (tm E cNat) .nil) t) budget).map (·.1)

/-- (0.19.0) Head reduction again and again, `k` times: what is left of the number. -/
def takeOff (E : PEnv) : Nat → Tm → Option Tm
  | 0, t => some t
  | k + 1, t => do takeOff E k (← under (← coreWhnf E t 100000))

/-- (0.19.0) Both are there, and give the same con-leche term. -/
def sameTerm (a b : Option Tm) : Bool := a.isSome && a.map Tm.toExpr == b.map Tm.toExpr

/-- Numbers around every size at which the reading of a literal changes shape, and sizes that occur in characters. -/
def bigs : List Nat := [0, 1, 255, 256, 257, 258, 513, 514, 55295, 55296, 57343, 57344, 65536, 66048, 66049, 66050,
  1114111, 1114112, 4294967295, 4294967296, 18446744073709551615, 18446744073709551616, 10 ^ 40]

/-- The large numbers a file's own literals can stand for: above 256 a literal needs `Nat.mul`. -/
def bigsOf {env : Env} (N : NumEnv env) : List Nat := if N.mul.isSome then bigs else bigs.filter (· ≤ 256)

def fastChar (E : PEnv) (N : NumEnv E.env) (k : CharOk E.env) (t : Expr) : Option Expr :=
  ((runOk (E := E.env) (charRed N k numBudget (tm E t))).bind id).map (·.1.toExpr)

/-- What a run ended with: an answer, none, or its error's message; and the budget it left. -/
def ending {E : Env} {α : Type} (budget : Nat) (x : CM E (Option α)) : String × Nat := match runCMLeft budget x with
  | (.ok (some _), l) => ("answer", l)
  | (.ok none, l) => ("no answer", l)
  | (.error e, l) => (e.msg, l)

/-- The same of a comparison: an answer when the two are one number or two different ones. -/
def endingCmp {E env : Env} {Γ : List Expr} {a b : Expr} (budget : Nat) (x : CM E (NumAns env Γ a b)) : String × Nat :=
  ending budget do
    match ← x with
    | .unknown => pure none
    | _ => pure (some ())

def ansOf {env : Env} {Γ : List Expr} {a b : Expr} : NumAns env Γ a b → Option Bool
  | .eq _ => some true
  | .ne => some false
  | .unknown => none

/-- The nanoseconds this thread has had of a processor, which a crowded machine does not change (Linux; elsewhere, or when it cannot be read, those of the clock). -/
def nanosNow : IO Nat := do
  match (← (IO.FS.readFile "/proc/thread-self/schedstat").toBaseIO) with
  | .ok t => match (t.splitOn " ").head?.bind (·.toNat?) with
    | some n => pure n
    | none => IO.monoNanosNow
  | .error _ => IO.monoNanosNow

/-- Run `f`: how many microseconds it took, or none when it did not give `want` within `ms` milliseconds (then a line
says so). -/
def within (ms : Nat) (what : String) (want : List String) (f : Unit → String × Nat) : IO (Option Nat) := do
  let t0 ← nanosNow
  let (r, left) := f ()
  if r == "" then IO.print " "
  let t := ((← nanosNow) - t0) / 1000
  if t ≤ ms * 1000 && want.contains r then return some t
  IO.println s!"  NOT AS WANTED: {what}: {r}, {t} microseconds, budget left {left}"
  (← IO.getStdout).flush
  return none

/-- Which facts are known, by the fields of `NumEnv`: every one of them, in order. -/
def flags {env : Env} : NumEnv env → List (String × Bool)
  | ⟨cases, ofNat, add, mul, pred, sub, pow, ble, beq, more⟩ => [("cases", cases.isSome), ("ofNat", ofNat.isSome),
    ("add", add.isSome), ("mul", mul.isSome), ("pred", pred.isSome), ("sub", sub.isSome), ("pow", pow.isSome),
    ("ble", ble.isSome), ("beq", beq.isSome)] ++ mores.map fun (c, _) => (c, more.any (·.name = c))

/-- Store the constants one by one, as the core does (`PEnv.add`, which keeps `PEnv.num`); the first after which it knows
something else than a fresh check does. -/
def firstDifference (cs : List (Name × ConstInfo)) : Option Name × List (String × Bool) := Id.run do
  let mut E : PEnv := .empty
  for (c, ci) in cs do
    E := E.add c ci .defn
    if flags E.num != flags (NumEnv.checkAll (lookOf E)) then return (some c, flags E.num)
  return (none, flags E.num)

/-- Time `f`; true when its answer is right and came within 100 milliseconds (on an idle machine all take under 2). -/
def timeIt (what : String) (f : Unit → Bool) : IO Bool := do
  let t0 ← nanosNow
  let ok := f ()
  if ok then IO.print "" else IO.print " "
  let t1 ← nanosNow
  IO.println s!"TIME {what}: {(t1 - t0) / 1000} microseconds, {if ok then "right" else "NOT RIGHT"}"
  pure (ok && t1 - t0 ≤ 100000000)

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: numbers-tests FILE.ndjson"; return 64
  let .ok (_, _, .ok r) ← Reader.readFile path | IO.println "FAIL: the file could not be read"; return 1
  let st := run r.decls.toList 20000000
  let E := st.env
  IO.println s!"FILE {(path.splitOn "/").getLast!}: {st.items.length} declarations, {(st.items.filter fun i => match i.outcome with | .accepted => true | _ => false).length} accepted"
  let N := NumEnv.checkAll (lookOf E)
  IO.println s!"KNOWN {" ".intercalate ((flags N).map fun (k, b) => s!"{k}={b}")}"
  for i in st.items do
    match i.outcome with
    | .accepted => pure ()
    | _ => IO.println s!"  not accepted: {declaredNames i.src}"
  let bigs := bigsOf N
  if flags E.num != flags N then IO.println "FAIL: the core's own environment knows other operations"; return 1
  let mut bad := 0
  let mut n := 0
  let check := fun (name : String) (ok : Bool) => do
    IO.println s!"TEST {name} {if ok then "pass" else "FAIL"}"
    pure (if ok then 0 else 1)
  let small := List.range 7
  let pairs := small.flatMap fun i => small.map fun j => (i, j)
  for (c, f) in bools do
    if (numOp? N c).isSome || (boolOp? N c).isSome then
      let ok := pairs.all fun (i, j) =>
        let t := op2 c (natLitTerm i) (natLitTerm j)
        fastBool E N t == some (f i j) && slowBool E t == some (f i j)
      n := n + 1; bad := bad + (← check s!"{c} on 49 small pairs, as the core's own reduction says" ok)
      let ok := bigs.all fun i => bigs.all fun j => fastBool E N (op2 c (natLitTerm i) (natLitTerm j)) == some (f i j)
      n := n + 1; bad := bad + (← check s!"{c} on {bigs.length * bigs.length} large pairs" ok)
      let ok := bigs.all fun i => bigs.all fun j => coreBool E (op2 c (natLitTerm i) (natLitTerm j)) 100000 == some (f i j)
      n := n + 1; bad := bad + (← check s!"{c} on {bigs.length * bigs.length} large pairs, by the core's whnf with 100,000 ticks" ok)
      n := n + 1; bad := bad + (← check s!"{c} on something that is no number: no answer"
        (fastBool E N (op2 c (natLitTerm 3) (.const "Bool.true" [])) == none && fastBool E N (op2 c (.bvar 0) (natLitTerm 3)) == none))
  for (c, f) in nums do
    if (numOp? N c).isSome then
      let ok := pairs.all fun (i, j) =>
        let t := op2 c (natLitTerm i) (natLitTerm j)
        (numVal? N t).map (·.1) == some (f i j) && isEq (cmpNum N t (natLitTerm (f i j))) == some true &&
          slowEq E t (natLitTerm (f i j))
      n := n + 1; bad := bad + (← check s!"{c} on 49 small pairs, as the core's own comparison says" ok)
      let ok := pairs.all fun (i, j) =>
        let t := op2 c (natLitTerm i) (natLitTerm j)
        isEq (cmpNum N t (natLitTerm (f i j + 1))) == some false && !slowEq E t (natLitTerm (f i j + 1))
      n := n + 1; bad := bad + (← check s!"{c} against a wrong answer (one more): never equal, nor for the core" ok)
      let ok := bigs.all fun i => bigs.all fun j =>
        let t := op2 c (natLitTerm i) (natLitTerm j)
        (N.mul.isNone && f i j ≥ 256) || isEq (cmpNum N t (natLitTerm (f i j))) == some true && isEq (cmpNum N t (natLitTerm (f i j + 1))) == some false
      n := n + 1; bad := bad + (← check s!"{c} on {bigs.length * bigs.length} large pairs, right and wrong answers" ok)
      let ok := bigs.all fun i => bigs.all fun j =>
        let t := op2 c (natLitTerm i) (natLitTerm j)
        (N.mul.isNone && f i j ≥ 256) || coreEq E t (natLitTerm (f i j)) 100000 == some true && coreEq E t (natLitTerm (f i j + 1)) 100000 == some false &&
          coreEq E (natLitTerm (f i j + 1)) t 100000 == some false
      n := n + 1; bad := bad + (← check s!"{c} on {bigs.length * bigs.length} large pairs, by the core's defEq with 100,000 ticks: the right answer equal, a wrong one not" ok)
  -- (0.19.0) the other operations, in the core's own table
  for (c, f) in mores do
    if (numOp? N c).isSome then
      n := n + 1; bad := bad + (← check s!"{c} on 49 small pairs, right and wrong answers" (pairs.all fun (i, j) =>
        let t := op2 c (natLitTerm i) (natLitTerm j)
        (numVal? N t).map (·.1) == some (f i j) && isEq (cmpNum N t (natLitTerm (f i j + 1))) == some false))
      let ok := bigs.all fun i => (bigs.filter (fair c)).all fun j =>
        let t := op2 c (natLitTerm i) (natLitTerm j)
        coreEq E t (natLitTerm (f i j)) 100000 == some true && coreEq E t (natLitTerm (f i j + 1)) 100000 == some false && coreEq E (natLitTerm (f i j + 1)) t 100000 == some false
      n := n + 1; bad := bad + (← check s!"{c} on {bigs.length * (bigs.filter (fair c)).length} large pairs, by the core's defEq with 100,000 ticks: the right answer equal, a wrong one not" ok)
      n := n + 1; bad := bad + (← check s!"{c} on something that is no number: no answer" ((numVal? N (op2 c (natLitTerm 3) (.const "Bool.true" []))).isNone && (numVal? N (op2 c (.bvar 0) (natLitTerm 3))).isNone))
  if (numOp? N "Nat.shiftLeft").isSome then
    n := n + 1; bad := bad + (← check "a shift that would fill the memory is not computed: 1 <<< 10 ^ 40, 1 <<< 2 ^ 21" ([10 ^ 40, 2 ^ 21].all fun j => (numVal? N (op2 "Nat.shiftLeft" (natLitTerm 1) (natLitTerm j))).isNone))
  -- (0.19.0) head reduction of an operation: at small numbers the term that the ordinary rules leave, at large ones the right number within 200,000 ticks
  if N.sub.isSome && N.pow.isSome then
    for (c, f) in nums ++ [("Nat.pow", (· ^ ·))] do
      let t := fun (i j : Nat) => tm E (op2 c (natLitTerm i) (natLitTerm j))
      let tiny := pairs.filter fun (_, j) => c != "Nat.pow" || j ≤ 2
      let no := tiny.filter fun (i, j) => !sameTerm (coreWhnf E (t i j) 20000) (coreWhnf (plain E) (t i j) 5000000)
      unless no.isEmpty do IO.println s!"  another term at {no}"
      n := n + 1; bad := bad + (← check s!"{c} on {tiny.length} small pairs: the core's whnf gives the term that the ordinary rules give" no.isEmpty)
      let two := tiny.filter fun (i, j) => f i j ≥ 2
      let no := two.filter fun (i, j) => !sameTerm (takeOff E 2 (t i j)) (takeOff (plain E) 2 (t i j))
      unless no.isEmpty do IO.println s!"  another term after two at {no}"
      n := n + 1; bad := bad + (← check s!"{c}: the same after two are taken off, on {two.length} pairs" no.isEmpty)
      let large := if c = "Nat.pow" then [(0, 0), (0, 257), (1, 64), (2, 32), (2, 63), (2, 64), (7, 20), (257, 5), (10 ^ 40, 1)] else bigs.flatMap fun i => bigs.map fun j => (i, j)
      let no := large.filter fun (i, j) => match coreWhnf E (t i j) 200000 with
        | some r => if f i j = 0 then r.toExpr != cZ else (under r >>= fun u => (numVal? N u).map (·.1)) != some (f i j - 1)
        | none => true
      unless no.isEmpty do IO.println s!"  not so at {no.take 5}"
      n := n + 1; bad := bad + (← check s!"{c} on {large.length} large pairs: the core's whnf gives zero, or Nat.succ of the number one less, within 200,000 ticks" no.isEmpty)
    let open5 := tm E (op2 "Nat.add" (.bvar 0) (natLitTerm 5))
    n := n + 1; bad := bad + (← check "a variable and 5: the core's whnf gives the term that the ordinary rules give, five times; and x + 10 ^ 40 begins with Nat.succ"
      ((List.range 6).all (fun k => sameTerm (takeOff E k open5) (takeOff (plain E) k open5)) && (coreWhnf E (tm E (op2 "Nat.add" (.bvar 0) (natLitTerm (10 ^ 40)))) 20000 >>= under).isSome))
    let left := takeOff E 300 (tm E (op2 "Nat.sub" (op2 "Nat.pow" (natLitTerm 2) (natLitTerm 32)) (natLitTerm 97)))
    n := n + 1; bad := bad + (← check "2 ^ 32 - 97, three hundred taken off one by one: the number that is left"
      ((left >>= fun u => (numVal? N u).map (·.1)) == some (2 ^ 32 - 97 - 300)))
    let behind := fun (e : Expr) => Expr.app (.lam cNat (.bvar 0)) e
    let sum := op2 "Nat.add" (behind (natLitTerm 97)) (op2 "Nat.sub" (behind (op2 "Nat.pow" (natLitTerm 2) (natLitTerm 32))) (behind (natLitTerm 97)))
    n := n + 1; bad := bad + (← check "two sums whose sides are numbers only after head reduction: equal, and one more not"
      (coreEq E sum (op2 "Nat.mul" (behind (natLitTerm 65536)) (natLitTerm 65536)) 100000 == some true &&
        coreEq E (.app (.const "Nat.succ" []) sum) (op2 "Nat.mul" (behind (natLitTerm 65536)) (natLitTerm 65536)) 100000 == some false))
  n := n + 1; bad := bad + (← check "numLit is the reader's natLitTerm" (_root_.bigs.all fun i => numLit i == natLitTerm i))
  let on := fun (i j : Nat) => Expr.app (.app (.app (.const "OfNat.ofNat" [.zero]) cNat) (natLitTerm i)) (.app (.const "instOfNatNat" []) (natLitTerm j))
  if N.ofNat.isSome then
    n := n + 1; bad := bad + (← check "OfNat.ofNat Nat x (instOfNatNat x) is x; with two different numbers it is not computed"
      (bigs.all fun i => (numVal? N (on i i)).map (·.1) == some i && (numVal? N (on i (i + 1))).isNone))
  -- an operation met only after head reduction, behind a definition and a β step
  if N.mul.isSome then
    let hidden := Expr.app (.lam cNat (op2 "Nat.add" (.bvar 0) (op2 "Nat.mul" (natLitTerm 3000000) (.bvar 0)))) (natLitTerm 5000000)
    n := n + 1; bad := bad + (← check "a number behind a β step: 5000000 + 3000000 * 5000000"
      ((runOk (evalNum N (coreStep E) 64 (tm E hidden))).map (·.map (·.1)) == some (some 15000005000000) &&
        (runOk (evalCmp N (coreStep E) 64 (tm E hidden) (tm E (natLitTerm 15000005000000)))).map ansOf == some (some true) &&
        (runOk (evalCmp N (coreStep E) 64 (tm E hidden) (tm E (natLitTerm 15000005000001)))).map ansOf == some (some false) &&
        coreEq E hidden (natLitTerm 15000005000000) == some true && coreEq E hidden (natLitTerm 15000005000001) == some false))
    n := n + 1; bad := bad + (← check "the same number under 200 Nat.succ, with 64 steps: a Nat.succ takes none of them"
      ((runOk (evalNum N (coreStep E) 64 (tm E (Nat.repeat cS 200 hidden)))).map (·.map (·.1)) == some (some 15000005000200)))
  if N.pow.isSome then
    let pw := fun (i j : Nat) => op2 "Nat.pow" (natLitTerm i) (natLitTerm j)
    n := n + 1; bad := bad + (← check "Nat.pow on 49 small pairs, right and wrong answers" (pairs.all fun (i, j) =>
      isEq (cmpNum N (pw i j) (natLitTerm (i ^ j))) == some true && isEq (cmpNum N (pw i j) (natLitTerm (i ^ j + 1))) == some false))
    let tiny := pairs.filter fun (i, j) => i ^ j ≤ 9 && j ≤ 2
    let no := tiny.filter fun (i, j) => !(slowEq E (pw i j) (natLitTerm (i ^ j)) && !slowEq E (pw i j) (natLitTerm (i ^ j + 1)))
    unless no.isEmpty do IO.println s!"  the core's own comparison gives no answer at {no}"
    n := n + 1; bad := bad + (← check s!"Nat.pow on {tiny.length} small pairs, as the core's own comparison says" no.isEmpty)
    n := n + 1; bad := bad + (← check "Nat.pow on large results: 2 ^ 32, 2 ^ 64, 7 ^ 100" ([(2, 32), (2, 64), (7, 100)].all fun (i, j) =>
      isEq (cmpNum N (op2 "Nat.pow" (natLitTerm i) (natLitTerm j)) (natLitTerm (i ^ j))) == some true))
    let nine := natLitTerm 9
    n := n + 1; bad := bad + (← check "a result that would fill the memory is not computed: 9 ^ 9 ^ 9 ^ 9, 2 ^ (10 ^ 40)"
      ((numVal? N (op2 "Nat.pow" nine (op2 "Nat.pow" nine (op2 "Nat.pow" nine nine)))).isNone &&
        (numVal? N (op2 "Nat.pow" (natLitTerm 2) (natLitTerm (10 ^ 40)))).isNone))
  -- an attempt that ran out of depth leaves no reduct in the tables: asked again with depth enough, the answer is there
  if N.ble.isSome && N.mul.isSome then
    let far := (List.range 100).foldl (fun t _ => Expr.app (.lam cNat (.bvar 0)) t) (natLitTerm 3000000)
    let t := tm E (op2 "Nat.ble" far (natLitTerm 5000000))
    let twice : CM E.env (Option Bool × Option Bool) := do
      let a ← whnfCore E 40 .nil t
      let b ← whnfCore E fuel .nil t
      pure (boolOf a.1, boolOf b.1)
    n := n + 1; bad := bad + (← check "Nat.ble behind 100 β steps: not found at depth 40, then found at full depth in the same run"
      (runOk twice == some (none, some true)))
  -- a term that shares its parts: 2 ^ height nodes as a tree
  let one := natLitTerm 1
  let tower := fun (c : Name) (h : Nat) (leaf : Expr) => (List.range h).foldl (fun t _ => op2 c t t) leaf
  -- the number one, seen only after head reduction: a walk ends at once, so only the splitting can run away
  let redex := Expr.app (.lam cNat (.bvar 0)) one
  let step := coreStep E
  let budgetGone := match runCM 0 (tick : CM E.env Unit) with
    | .ok _ => "tick did not stop"
    | .error e => e.msg
  if N.add.isSome then
    n := n + 1; bad := bad + (← check "a doubling tower of height 60 is given up by numVal?, one of height 10 is 1024, one of height 10 over a β step too"
      ((numVal? N (tower "Nat.add" 60 one)).isNone && (numVal? N (tower "Nat.add" 10 one)).map (·.1) == some 1024 &&
        (runOk (evalNum N step 64 (tm E (tower "Nat.add" 10 redex)))).map (·.map (·.1)) == some (some 1024)))
  for c in (["Nat.add", "Nat.mul", "Nat.pow"] : List Name) do
    if (numOp? N c).isSome then
      let mut times : List (Option Nat) := []
      for h in [24, 60, 200] do
        for (leaf, kind) in [(one, "1"), (redex, "a β step to 1")] do
          let t := tm E (tower c h leaf)
          let one := tm E one
          let ble := tm E (op2 "Nat.ble" (tower c h leaf) (tower c h leaf))
          let beq := tm E (op2 "Nat.beq" (natLitTerm 1) (tower c h leaf))
          let runs : List (String × (Nat → String × Nat)) := [
            ("boolRed Nat.ble t t", fun w => ending w (boolRed N step 64 ble)),
            ("boolRed Nat.beq 1 t", fun w => ending w (boolRed N step 64 beq)),
            ("evalCmp t t", fun w => endingCmp w (evalCmp N step 64 t t)),
            ("evalCmp t 1", fun w => endingCmp w (evalCmp N step 64 t one)),
            ("evalCmp 1 t", fun w => endingCmp w (evalCmp N step 64 one t)),
            ("evalNum t", fun w => ending w (evalNum N step 64 t))]
          for (f, x) in runs do
            let what := s!"{f}, t of {c}, height {h} over {kind}"
            times := (← within 3000 what ["no answer"] fun _ => x 5000000) :: times
            -- `evalCmp t t` over the β step ends after two short walks: neither side is a number by its shape
            unless f == "evalCmp t t" && kind != "1" do
              times := (← within 3000 s!"{what}, budget 100" [budgetGone] fun _ => x 100) :: times
              unless (x 100).2 == 0 do times := none :: times
      let slowest := times.foldl (fun m t => max m (t.getD 0)) 0
      IO.println s!"  {times.length} runs, slowest {slowest} microseconds"
      n := n + 1; bad := bad + (← check s!"towers of {c}, heights 24, 60, 200, through boolRed, evalCmp, evalNum: given up, each within 3 seconds; with a budget of 100, the core's own budget error and nothing left" (times.all (·.isSome)))
  if N.pow.isSome then
    let two := natLitTerm 2
    let huge := op2 "Nat.pow" two (op2 "Nat.pow" two (natLitTerm 19))
    let mut times := [if (numVal? N huge).map (·.1) == some (2 ^ 524288) then some 0 else none]
    for c in (["Nat.add", "Nat.mul", "Nat.sub"] : List Name) do
      let many := tower "Nat.add" 60 (op2 c huge huge)
      times := (← within 3000 s!"evalNum of a sum of {c} of numbers of 524,289 bits" ["no answer"] fun _ => ending 5000000 (evalNum N step 64 (tm E many))) :: times
    -- 3 ^ (2 ^ 19) is a number of many bits: the powers cost extra (`weight`),
    -- though their differences are zero
    if N.sub.isSome then
      let three := op2 "Nat.pow" (natLitTerm 3) (op2 "Nat.pow" two (natLitTerm 19))
      let later := fun (e : Expr) => Expr.app (.lam cNat (.bvar 0)) e
      let three' := op2 "Nat.pow" (later (natLitTerm 3)) (later (op2 "Nat.pow" two (natLitTerm 19)))
      for (leaf, h, kind) in [(op2 "Nat.sub" three three, 17, "17 times over 3 ^ (2 ^ 19), in plain sight"),
          (op2 "Nat.sub" three' three', 8, "8 times over 3 ^ (2 ^ 19), both numbers behind a β step")] do
        let t := tm E (tower "Nat.sub" h leaf)
        times := (← within 3000 s!"evalNum of a difference doubled {kind}" ["no answer"] fun _ => ending 5000000 (evalNum N step 64 t)) :: times
        let (_, left) := ending 5000000 (evalNum N step 64 t)
        IO.println s!"  {5000000 - left} ticks for a difference doubled {kind}"
        times := (if 5000000 - left ≥ 100000 then some 0 else none) :: times
    IO.println s!"  slowest {times.foldl (fun m t => max m (t.getD 0)) 0} microseconds"
    n := n + 1; bad := bad + (← check "many operations on numbers near the size limit: given up within 3 seconds" (times.all (·.isSome)))
  match CharOk.check (lookOf E) N with
  | none => IO.println "KNOWN char=false"
  | some ⟨k⟩ =>
    IO.println "KNOWN char=true"
    let ch := fun (i : Nat) => Expr.app (.const "Char.ofNat" []) (natLitTerm i)
    let want := fun (i : Nat) => charE (natLitTerm i) (validProof (natLitTerm i) i)
    n := n + 1; bad := bad + (← check "Char.ofNat at the valid codes 0, 97, 55295, 57344, 65536, 1114111: the character of the theorem"
      ([0, 97, 55295, 57344, 65536, 1114111].all fun i => fastChar E N k (ch i) == some (want i)))
    n := n + 1; bad := bad + (← check "Char.ofNat at the invalid codes 55296, 57343, 1114112: no answer"
      ([55296, 57343, 1114112].all fun i => (fastChar E N k (ch i)).isNone))
    n := n + 1; bad := bad + (← check "Char.ofNat at 0, 1 and 10: the core's reduction, without its numbers, gives the same term"
      ([0, 1, 10].all fun i => (runOk (whnf (plain E) fuel .nil (tm E (ch i))) 50000000).map (·.1.toExpr) == some (want i)))
    n := n + 1; bad := bad + (← check "Char.ofNat at 0, 97, 55295, 57344, 1114111: the core's whnf with its numbers gives the same term, and 55296 and 1114112 give the character 0, not 65"
      (([0, 97, 55295, 57344, 1114111].all fun i => (runOk (whnf E fuel .nil (tm E (ch i))) 100000).map (·.1.toExpr) == some (want i)) &&
        [55296, 1114112].all fun i => coreEq E (ch i) (ch 65) 1000000 != some true && coreEq E (ch i) (ch 0) 1000000 == some true))
    let E' := match E.env.find? "Nat.isValidChar" with
      | some ci => E.add "Nat.isValidChar" { ci with kind := .defn (.sort .zero) } .defn
      | none => E
    n := n + 1; bad := bad + (← check "another Nat.isValidChar: Char.ofNat is no longer known" (CharOk.check (lookOf E') (NumEnv.checkAll (lookOf E'))).isNone)
    n := n + 1; bad := bad + (← check "Char.ofNat at a tower of height 60 with a budget of 1000: the core's own budget error, within 3 seconds"
      (← within 3000 "charRed" [budgetGone] fun _ => ending (E := E.env) 1000 (charRed N k numBudget (tm E (Expr.app (.const "Char.ofNat" []) (tower "Nat.add" 60 one))))).isSome)
    let _ ← timeIt "Char.ofNat 1114111" fun _ => fastChar E N k (ch 1114111) == some (want 1114111)
  if N.pred.isSome then
    n := n + 1; bad := bad + (← check "Nat.pred on large numbers"
      (bigs.all fun i => (numVal? N (Expr.app (.const "Nat.pred" []) (natLitTerm i))).map (·.1) == some (i - 1)))
  n := n + 1; bad := bad + (← check "with no operation known nothing is computed"
    ((fastBool E NumEnv.none (op2 "Nat.ble" (natLitTerm 1) (natLitTerm 2))).isNone &&
      (numVal? (NumEnv.none (env := E.env)) (op2 "Nat.add" (natLitTerm 1) (natLitTerm 2))).isNone))
  -- an environment where an operation, or something it is built from, is not Lean's: every field of `NumEnv` compared
  let everything := ["cases", "ofNat", "add", "mul", "pred", "sub", "pow", "ble", "beq"]
  let was := flags N
  -- (0.19.0) `Nat.div` asks for `Nat.add`, `Nat.sub` and `Nat.ble`, `Nat.mod` for the last two; the files here know no other of the eight
  let dm := (["Nat.div", "Nat.mod"] : List String).filter fun k => was.lookup k == some true
  for (c, v, gone) in ([("Nat.ble", some (.lam cNat (.lam cNat (.const "Bool.true" []))), ["ble"] ++ dm),
      ("Nat.ble._f", some (.lam cNat (.lam cNat (.lam cNat (.const "Bool.true" [])))), ["ble"] ++ dm),
      ("Nat.add", some (.lam cNat (.lam cNat (.bvar 0))), ["add", "mul", "pow"] ++ dm.filter (· == "Nat.div")),
      ("Nat.brecOn", some (.sort .zero), ["cases", "add", "mul", "pred", "sub", "pow", "ble", "beq"] ++ dm),
      ("OfNat.ofNat", some (.sort .zero), ["ofNat", "mul", "pred", "sub", "pow"] ++ dm),
      ("Nat.succ", none, everything.filter (· != "ofNat") ++ dm),
      ("Nat.ble", E.env.find? "Nat.ble" >>= ConstInfo.value?, [])] : List (Name × Option Expr × List String)) do
    let missing := gone.filter fun k => was.lookup k != some true
    let known := (was.filter (·.2)).map (·.1)
    match E.env.find? c with
    | none => IO.println s!"SKIP another {c}: this file has none"
    | some ci =>
      if !missing.isEmpty || known.isEmpty then IO.println s!"SKIP another {c}: {missing} not known in this file to begin with"
      else
        let ci' : ConstInfo := match v with
          | some v => { ci with kind := .defn v }
          | none => { ci with type := .sort .zero }
        let now := flags (NumEnv.checkAll (lookOf (E.add c ci' .defn)))
        let what := if gone.isEmpty then s!"the same {c} stored again: nothing is lost" else s!"another {c}: exactly {gone} are no longer known"
        n := n + 1; bad := bad + (← check what (now == was.map fun (k, before) => (k, before && !gone.contains k)))
  -- the facts kept while the constants are stored one by one, as the core keeps them
  let cs := st.env.env.consts.reverse
  let (diff, last) := firstDifference cs
  if let some c := diff then IO.println s!"  first difference after {c}"
  n := n + 1; bad := bad + (← check s!"{cs.length} constants stored one by one: after each, `PEnv.num` is what a fresh check finds" (diff.isNone && last == was))
  let late := cs.filter (·.1 != "OfNat.ofNat") ++ cs.filter (·.1 == "OfNat.ofNat")
  let (diff, last) := firstDifference late
  n := n + 1; bad := bad + (← check "the same with OfNat.ofNat stored last" (diff.isNone && last == was))
  let mut times := true
  if N.ble.isSome then
    for (i, j) in [(3, 5)] ++ if N.mul.isNone then [] else [(3000000, 5000000), (1114111, 55296), (10 ^ 40, 10 ^ 40 + 1)] do
      times := (← timeIt s!"Nat.ble {i} {j}" fun _ => fastBool E N (op2 "Nat.ble" (natLitTerm i) (natLitTerm j)) == some (Nat.ble i j)) && times
    -- for comparison only; NOT RIGHT here means that the core ran out of its budget of 5,000,000
    for (i, j) in [(50, 50), (100, 100), (200, 200)] do
      let _ ← timeIt s!"the core's own reduction of Nat.ble {i} {j} (no test)" fun _ => slowBool E (op2 "Nat.ble" (natLitTerm i) (natLitTerm j)) == some (Nat.ble i j)
  if N.beq.isSome && N.mul.isSome then
    times := (← timeIt "Nat.beq 5000000 5000000" fun _ => fastBool E N (op2 "Nat.beq" (natLitTerm 5000000) (natLitTerm 5000000)) == some true) && times
  if N.sub.isSome && N.mul.isSome then
    times := (← timeIt "Nat.sub 5000000 3000000 = 2000000" fun _ => isEq (cmpNum N (op2 "Nat.sub" (natLitTerm 5000000) (natLitTerm 3000000)) (natLitTerm 2000000)) == some true) && times
  if N.mul.isSome then
    times := (← timeIt "Nat.mul 5000000 3000000 = 15000000000000" fun _ => isEq (cmpNum N (op2 "Nat.mul" (natLitTerm 5000000) (natLitTerm 3000000)) (natLitTerm 15000000000000)) == some true) && times
  times := (← timeIt "NumEnv.checkAll" fun _ => (NumEnv.checkAll (lookOf (E.add "x" ⟨[], .sort .zero, .assumed⟩ .thm))).cases.isSome) && times
  n := n + 1; bad := bad + (← check "every timed answer is right and came within 100 milliseconds" times)
  IO.println s!"SUMMARY {n} tests, {bad} failed"
  return if bad == 0 then 0 else 1
