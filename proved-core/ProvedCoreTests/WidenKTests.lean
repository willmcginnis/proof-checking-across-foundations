/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.5.0 (2026-12-03). Test tooling, not part of the core.
The tests of ι by K.
-/
import Checker.Check
import ProvedCore

/-!
# ι by K (`Red.iotaK`): its controls

Blocks, built from the fragment's own generated terms (as `UnitTests.lean` builds `B` and `E`):

* `B : Prop`, `B.mk : B` (K-like; used as a target type and its proof);
* `E (α : Type) (a : α) : α → Prop`, `E.refl : E α a a` (K-like, `Eq`'s shape with an index);
* `Q.{v} (α : Sort v) (a : α) : α → Prop`, `Q.refl` (K-like, `Eq` itself up to names: a level parameter);
* `C : Prop`, `C.mk : B → C` (one field, a proof: `C.rec` eliminates into any sort, not K-like).

Declarations (`ProvedCore.run`), with checker 0.3.2's verdicts beside them where they matter:

1. **K fires on a variable major**: `kSame : ∀ α (a : α) (h : E α a a), B`, whose proof checks only if
   `E.rec.{1} α a (fun _ _ => Prop) B a h` reduces to `B` (h is a variable): accepted; checker 0.3.2
   declines it with its ι text (the must-fail control: the theorem needs K). The same for `Q.{v}`.
2. **K does not fire when the indices differ**: `kDistinct`, the same with `h : E α a b`, `a`, `b`
   distinct variables: declined with the ι text, never accepted.
3. **A non-K recursor on a variable major does not fire**: `cStuck` on `C.rec`: declined with 0.3.2's
   text, the summary identical to 0.3.2's; control: `cFires` with the major `C.mk B.mk` accepted.
4. **Under every work budget** the file of 1 gives the full verdict or a budget decline: never a reject,
   never an "ι did not fire" decline (a limit inside K's check ends the run, it is not "no step").

Functions of the core, called directly (`iotaRule`, `whnf`, `defEq`, in the environment the run of
`[B, E]` builds and a context holding `α`, `a`, `h`):

5. The K step's reduct is the minor (`whnf` gives `B`), its rule tag `some false` (on a variable major
   `Red.iotaSlot` cannot fire, so the step is `Red.iotaK`); with distinct indices `iotaRule` gives no step
   (`ok none`), the instrument's positive control for "no step".
6. **An ill-typed major gives no step, not a reject**: a major that is an unbound variable, and one
   that applies a proof to a proof. Controls: `infer` rejects each. Then `iotaRule` gives `ok none`;
   `whnf` passes, returning the term unchanged; `defEq` with `B` declines (`unk`, the ι text). Before
   the inner failures were caught (the diagnosis's scratch patch) each of these was a reject.
7. **A limit inside K's check propagates**: `iotaRule` on the good major at every work budget, and at
   every depth, gives the K step or a limit (budget, depth), never `ok none` and never a reject or
   decline. The last budget before the step is reached runs out inside K's check (nothing after it
   ticks), so a caught limit would show there as `ok none`.

Each case is `(name, passed)`; a failing case carries what it got in its name (the runner prints
names only).
-/

open Fragment

namespace WidenTests.K

def one : Level := .succ .zero

def fc (n : Name) (lps : List Name) (T : Expr) : Checker.Translate.FConst := ⟨n, lps, T⟩
def rulesOf (S : IndSpec) : List Checker.Translate.FRule := S.rules.map fun r => ⟨r.ctor, r.nfields, r.rhs⟩
def hasSub (s pat : String) : Bool := (s.splitOn pat).length > 1
/-- A case: its name, with what it got appended when it fails (kept to one line). -/
def check (name : String) (ok : Bool) (got : String) : String × Bool :=
  if ok then (name, true)
  else (s!"{name} (got: {(got.replace "\n" "\\n").replace "\r" "\\r"})", false)

/-- Is the result `ok e`? (`Except` has no `BEq` here: `Fail` derives none.) -/
def isOk (r : Except ProvedCore.Fail Expr) (e : Expr) : Bool :=
  match r with
  | .ok x => x == e
  | .error _ => false

/-! ## Blocks -/

def B : Expr := .const "B" []
def Bmk : Expr := .const "B.mk" []

def mkB : CtorSpec := ⟨"B.mk", [], []⟩
def specB : IndSpec :=
  { name := "B", lparams := [], params := [], indices := [], sort := .zero, ctors := [mkB],
    recName := "B.rec", large := true, elim := "u" }
def blkB : Checker.Translate.FDecl :=
  .induct [⟨fc "B" [] specB.indType, 0, 0, ["B.mk"]⟩]
    [{ c := fc "B.mk" [] (specB.ctorType mkB), induct := "B", numParams := 0, numFields := 0 }]
    [⟨fc "B.rec" ["u"] specB.recType, 0, 1, 1, 0, specB.isK, rulesOf specB⟩]

def reflE : CtorSpec := ⟨"E.refl", [], [.bvar 0]⟩
def specE : IndSpec :=
  { name := "E", lparams := [], params := [.bvar 0, .sort one], indices := [.bvar 1], sort := .zero,
    ctors := [reflE], recName := "E.rec", large := true, elim := "u" }
def blkE : Checker.Translate.FDecl :=
  .induct [⟨fc "E" [] specE.indType, 2, 1, ["E.refl"]⟩]
    [{ c := fc "E.refl" [] (specE.ctorType reflE), induct := "E", numParams := 2, numFields := 0 }]
    [⟨fc "E.rec" ["u"] specE.recType, 2, 1, 1, 1, specE.isK, rulesOf specE⟩]

def reflQ : CtorSpec := ⟨"Q.refl", [], [.bvar 0]⟩
def specQ : IndSpec :=
  { name := "Q", lparams := ["v"], params := [.bvar 0, .sort (.param "v")], indices := [.bvar 1], sort := .zero,
    ctors := [reflQ], recName := "Q.rec", large := true, elim := "u" }
def blkQ : Checker.Translate.FDecl :=
  .induct [⟨fc "Q" ["v"] specQ.indType, 2, 1, ["Q.refl"]⟩]
    [{ c := fc "Q.refl" ["v"] (specQ.ctorType reflQ), induct := "Q", numParams := 2, numFields := 0 }]
    [⟨fc "Q.rec" ["u", "v"] specQ.recType, 2, 1, 1, 1, specQ.isK, rulesOf specQ⟩]

def mkC : CtorSpec := ⟨"C.mk", [.ordinary (.const "B" [])], []⟩
def specC : IndSpec :=
  { name := "C", lparams := [], params := [], indices := [], sort := .zero, ctors := [mkC],
    recName := "C.rec", large := true, elim := "u" }
def blkC : Checker.Translate.FDecl :=
  .induct [⟨fc "C" [] specC.indType, 0, 0, ["C.mk"]⟩]
    [{ c := fc "C.mk" [] (specC.ctorType mkC), induct := "C", numParams := 0, numFields := 1 }]
    [⟨fc "C.rec" ["u"] specC.recType, 0, 1, 1, 0, specC.isK, rulesOf specC⟩]

/-! ## Terms -/

def eApp (x y z : Expr) : Expr := Expr.mkAppN (.const "E" []) [x, y, z]
def qApp (x y z : Expr) : Expr := Expr.mkAppN (.const "Q" [.param "v"]) [x, y, z]

/-- Under `[h, a, α]` (innermost first): `fun (b : α) (t : E α a b) => Prop`. -/
def motive1 : Expr := .lam (.bvar 2) (.lam (eApp (.bvar 3) (.bvar 2) (.bvar 0)) (.sort .zero))
/-- Under `[h, a, α]`: `E.rec.{1} α a motive B a major`, a type that is `B` once ι fires. -/
def R1 (major : Expr) : Expr :=
  Expr.mkAppN (.const "E.rec" [one]) [.bvar 2, .bvar 1, motive1, B, .bvar 1, major]
/-- The context `[h : E α a a, a : α, α : Type]`, each entry relative to the ones below it. -/
def Γ1 : List Expr := [eApp (.bvar 1) (.bvar 0) (.bvar 0), .bvar 0, .sort one]

/-- Under `[h, b, a, α]`: the motive, and `E.rec.{1} α a motive B b major`. -/
def motive2 : Expr := .lam (.bvar 3) (.lam (eApp (.bvar 4) (.bvar 3) (.bvar 0)) (.sort .zero))
def R2 (major : Expr) : Expr :=
  Expr.mkAppN (.const "E.rec" [one]) [.bvar 3, .bvar 2, motive2, B, .bvar 1, major]
/-- The context `[h : E α a b, b : α, a : α, α : Type]`. -/
def Γ2 : List Expr := [eApp (.bvar 2) (.bvar 1) (.bvar 0), .bvar 1, .bvar 0, .sort one]

/-- `kSame : ∀ (α : Type) (a : α) (h : E α a a), B := fun α a h => (fun (y : R1 h) => y) B.mk`:
`B.mk : B` must have type `R1 h`, which only ι by K (on the variable `h`) makes `B`. -/
def kSame : Checker.Translate.FDecl :=
  .thm (fc "kSame" [] (.pi (.sort one) (.pi (.bvar 0) (.pi (eApp (.bvar 1) (.bvar 0) (.bvar 0)) B))))
    (.lam (.sort one) (.lam (.bvar 0) (.lam (eApp (.bvar 1) (.bvar 0) (.bvar 0))
      (.app (.lam (R1 (.bvar 0)) (.bvar 0)) Bmk))))

/-- `kDistinct : ∀ (α : Type) (a b : α) (h : E α a b), B`, the same proof: K's type check
compares `E α a a` (the fabricated `E.refl α a`'s type) with `E α a b` and fails. -/
def kDistinct : Checker.Translate.FDecl :=
  .thm (fc "kDistinct" [] (.pi (.sort one) (.pi (.bvar 0) (.pi (.bvar 1) (.pi (eApp (.bvar 2) (.bvar 1) (.bvar 0)) B)))))
    (.lam (.sort one) (.lam (.bvar 0) (.lam (.bvar 1) (.lam (eApp (.bvar 2) (.bvar 1) (.bvar 0))
      (.app (.lam (R2 (.bvar 0)) (.bvar 0)) Bmk)))))

/-- `qSame.{v} : ∀ (α : Sort v) (a : α) (h : Q.{v} α a a), B`, as `kSame` on the level-polymorphic
family (K's fabricated constructor is `Q.refl.{v}`, at the major type's levels). -/
def motiveQ : Expr := .lam (.bvar 2) (.lam (qApp (.bvar 3) (.bvar 2) (.bvar 0)) (.sort .zero))
def RQ (major : Expr) : Expr :=
  Expr.mkAppN (.const "Q.rec" [one, .param "v"]) [.bvar 2, .bvar 1, motiveQ, B, .bvar 1, major]
def qSame : Checker.Translate.FDecl :=
  .thm (fc "qSame" ["v"] (.pi (.sort (.param "v")) (.pi (.bvar 0) (.pi (qApp (.bvar 1) (.bvar 0) (.bvar 0)) B))))
    (.lam (.sort (.param "v")) (.lam (.bvar 0) (.lam (qApp (.bvar 1) (.bvar 0) (.bvar 0))
      (.app (.lam (RQ (.bvar 0)) (.bvar 0)) Bmk))))

/-- `C.rec.{1} (fun _ => Prop) (fun _ => B) major`. -/
def recCAt (major : Expr) : Expr :=
  Expr.mkAppN (.const "C.rec" [one]) [.lam (.const "C" []) (.sort .zero), .lam B B, major]
/-- `cStuck : C → B := fun c => (fun (y : C.rec … c) => y) B.mk`: needs ι on the variable `c`. -/
def cStuck : Checker.Translate.FDecl :=
  .thm (fc "cStuck" [] (.pi (.const "C" []) B)) (.lam (.const "C" []) (.app (.lam (recCAt (.bvar 0)) (.bvar 0)) Bmk))
/-- `cFires : B`, the same with the major `C.mk B.mk` (control: `C.rec`'s ι works on a constructor). -/
def cFires : Checker.Translate.FDecl :=
  .thm (fc "cFires" [] B) (.app (.lam (recCAt (.app (.const "C.mk" []) Bmk)) (.bvar 0)) Bmk)

/-! ## Declarations through `run` -/

def ourSummary (ds : List Checker.Translate.FDecl) (budget : Nat := 1000000) : ProvedCore.Summary :=
  ProvedCore.summarize (ProvedCore.run ds budget) true
def refSummary (ds : List Checker.Translate.FDecl) (budget : Nat := 1000000) : Checker.Check.Summary :=
  Checker.Check.summarize (Checker.Check.runDecls ds.toArray budget) true

def iotaText (rec : String) : String := s!"ι did not fire: {rec} applied to its whole telescope"

def declCases : List (String × Bool) := Id.run do
  let mut cs : List (String × Bool) := []
  -- control: the four blocks are accepted
  let s0 := ourSummary [blkB, blkE, blkQ, blkC]
  cs := cs ++ [check "blocks-B-E-Q-C-accepted" (s0.code == 0) s!"{s0.code} {s0.first}"]
  -- 1. K fires on a variable major
  let s1 := ourSummary [blkB, blkE, kSame]
  cs := cs ++ [check "k-fires-on-variable-major-E" (s1.code == 0 && s1.detail.contains "ACCEPTED theorem kSame")
    s!"{s1.code} {s1.first} {s1.detail}"]
  let r1 := refSummary [blkB, blkE, kSame]
  cs := cs ++ [check "control-0.3.2-declines-kSame" (r1.code == 2 &&
      r1.detail.any (hasSub · s!"DECLINED theorem kSame: {iotaText "E.rec"}"))
    s!"{r1.code} {r1.first} {r1.detail}"]
  let sq := ourSummary [blkB, blkQ, qSame]
  cs := cs ++ [check "k-fires-on-variable-major-level-polymorphic-Q" (sq.code == 0 && sq.detail.contains "ACCEPTED theorem qSame")
    s!"{sq.code} {sq.first} {sq.detail}"]
  -- 2. K does not fire when the indices differ
  let s2 := ourSummary [blkB, blkE, kDistinct]
  cs := cs ++ [check "k-does-not-fire-on-distinct-indices" (s2.code == 2 &&
      !s2.detail.contains "ACCEPTED theorem kDistinct" &&
      s2.detail.any (hasSub · s!"DECLINED theorem kDistinct: {iotaText "E.rec"}"))
    s!"{s2.code} {s2.first} {s2.detail}"]
  -- 3. a non-K recursor on a variable major: declined with 0.3.2's text, the summary 0.3.2's
  let s3 := ourSummary [blkB, blkC, cStuck]
  let r3 := refSummary [blkB, blkC, cStuck]
  cs := cs ++ [check "non-k-variable-major-declined" (s3.code == 2 && s3.detail.contains "ACCEPTED recursor C.rec" &&
      s3.detail.any (hasSub · s!"DECLINED theorem cStuck: {iotaText "C.rec"}"))
    s!"{s3.code} {s3.first} {s3.detail}"]
  cs := cs ++ [check "non-k-variable-major-summary-is-0.3.2s" (s3.code == r3.code && s3.first == r3.first && s3.detail == r3.detail)
    s!"proved {s3.code} {s3.first}; 0.3.2 {r3.code} {r3.first}"]
  let s3c := ourSummary [blkB, blkC, cFires]
  cs := cs ++ [check "control-non-k-constructor-major-accepted" (s3c.code == 0 && s3c.detail.contains "ACCEPTED theorem cFires")
    s!"{s3c.code} {s3c.first} {s3c.detail}"]
  return cs

/-- 4. Every work budget from 0 until 50 past the first full verdict: the full verdict, or a summary
with a budget decline in it; never exit 1, never an "ι did not fire" line. -/
def budgetCase : String × Bool := Id.run do
  let ds := [blkB, blkE, kSame]
  let full := ourSummary ds
  let mut after := 0
  let mut b := 0
  let mut nBudget := 0
  let mut bad : List String := []
  while after < 50 && b ≤ 200000 do
    let s := ourSummary ds b
    let isFull := s.code == full.code && s.first == full.first && s.detail == full.detail
    let budgetLine := s.detail.any (hasSub · "budget: the work budget")
    if s.code == 1 || s.detail.any (hasSub · "ι did not fire") || !(isFull || budgetLine) then
      if bad.length < 3 then bad := bad ++ [s!"budget {b}: {s.code} {s.first}"]
    if budgetLine then nBudget := nBudget + 1
    if isFull then after := after + 1 else after := 0
    b := b + 1
  return check "k-theorem-every-budget-full-or-budget-decline"
    (full.code == 0 && bad.isEmpty && after ≥ 50 && nBudget > 0)
    s!"full {full.code} {full.first}; reached after {b} budgets; {nBudget} budget declines; {bad}"

/-! ## The core's functions, called directly -/

def tagOf : Except ProvedCore.Fail (Option Bool) → String
  | .ok none => "none"
  | .ok (some s) => s!"some {s}"
  | .error (.limit m) => s!"limit: {m}"
  | .error (.reject m) => s!"reject: {m}"
  | .error (.decline m) => s!"decline: {m}"

def errTag {α : Type} : Except ProvedCore.Fail α → String
  | .ok _ => "ok"
  | .error (.limit m) => s!"limit: {m}"
  | .error (.reject m) => s!"reject: {m}"
  | .error (.decline m) => s!"decline: {m}"

def isReject {α : Type} : Except ProvedCore.Fail α → Bool
  | .error (.reject _) => true
  | _ => false

def env1 : ProvedCore.PEnv := (ProvedCore.run [blkB, blkE] 1000000).env

def ruleAt (env : ProvedCore.PEnv) (budget depth : Nat) (Γ : List Expr) (c : Name) (args : List Expr) : String :=
  tagOf (ProvedCore.runCM budget
    (ProvedCore.iotaRule env depth (ProvedCore.toCtx env.pool Γ).1 c [.succ .zero] (ProvedCore.toTms env.pool args).1))

def args1 (major : Expr) : List Expr := [.bvar 2, .bvar 1, motive1, B, .bvar 1, major]
def args2 (major : Expr) : List Expr := [.bvar 3, .bvar 2, motive2, B, .bvar 1, major]

def whnfOf (env : ProvedCore.PEnv) (Γ : List Expr) (e : Expr) : Except ProvedCore.Fail Expr :=
  (ProvedCore.runCM 1000000 (ProvedCore.whnf env ProvedCore.fuel (ProvedCore.toCtx env.pool Γ).1
    (ProvedCore.toTm env.pool e).1)).map (·.1.toExpr)

def defEqTag (env : ProvedCore.PEnv) (Γ : List Expr) (a b : Expr) : String :=
  match ProvedCore.runCM 1000000 (ProvedCore.defEq env ProvedCore.fuel (ProvedCore.toCtx env.pool Γ).1
    (ProvedCore.toTm env.pool a).1 (ProvedCore.toTm env.pool b).1 .all) with
  | .ok (.yes _) => "yes"
  | .ok .no => "no"
  | .ok (.unk w) => s!"unk: {w}"
  | .error e => errTag (α := Unit) (.error e)

def functionCases : List (String × Bool) := Id.run do
  let mut cs : List (String × Bool) := []
  let fu := ProvedCore.fuel
  let big := 1000000
  -- control: the environment holds both blocks
  let st := ProvedCore.run [blkB, blkE] 1000000
  cs := cs ++ [check "control-env-B-E-accepted" ((ProvedCore.summarize st false).code == 0) (ProvedCore.summarize st false).first]
  -- 5. the K step: rule tag and reduct; no step with distinct indices
  let t1 := ruleAt env1 big fu Γ1 "E.rec" (args1 (.bvar 0))
  cs := cs ++ [check "k-step-taken-on-variable-major" (t1 == "some false") t1]
  let w1 := whnfOf env1 Γ1 (R1 (.bvar 0))
  cs := cs ++ [check "k-step-reduct-is-the-minor" (isOk w1 B) (match w1 with | .ok _ => "ok, another term" | e => errTag e)]
  let t2 := ruleAt env1 big fu Γ2 "E.rec" (args2 (.bvar 0))
  cs := cs ++ [check "k-no-step-on-distinct-indices" (t2 == "none") t2]
  let w2 := whnfOf env1 Γ2 (R2 (.bvar 0))
  cs := cs ++ [check "k-no-step-on-distinct-indices-whnf-unchanged" (isOk w2 (R2 (.bvar 0)))
    (match w2 with | .ok _ => "ok, another term" | e => errTag e)]
  -- 6. ill-typed majors: no step, not a reject
  for (nm, bad) in [("unbound-variable", Expr.bvar 7), ("proof-applied-to-proof", Expr.app Bmk Bmk)] do
    let inf := ProvedCore.runCM big (ProvedCore.inferE env1 fu Γ1 bad)
    cs := cs ++ [check s!"control-infer-rejects-{nm}" (isReject inf) (errTag inf)]
    let t := ruleAt env1 big fu Γ1 "E.rec" (args1 bad)
    cs := cs ++ [check s!"ill-typed-major-{nm}-no-step" (t == "none") t]
    let w := whnfOf env1 Γ1 (R1 bad)
    cs := cs ++ [check s!"ill-typed-major-{nm}-whnf-passes-unchanged" (isOk w (R1 bad))
      (match w with | .ok _ => "ok, another term" | e => errTag e)]
    let d := defEqTag env1 Γ1 B (R1 bad)
    cs := cs ++ [check s!"ill-typed-major-{nm}-defEq-declines-not-rejects" (d.startsWith "unk: " && hasSub d (iotaText "E.rec")) d]
  -- 7. limits propagate: every budget, every depth
  let mut tags : List (Nat × String) := []
  let mut b := 0
  let mut okRun := 0
  while okRun < 50 && b ≤ 100000 do
    let t := ruleAt env1 b fu Γ1 "E.rec" (args1 (.bvar 0))
    tags := tags ++ [(b, t)]
    if t == "some false" then okRun := okRun + 1 else okRun := 0
    b := b + 1
  let wrong := tags.filter fun (_, t) => !(t == "some false" || t.startsWith "limit: budget")
  let nLim := (tags.filter fun (_, t) => t.startsWith "limit: budget").length
  let firstOk := (tags.find? fun (_, t) => t == "some false").map (·.1)
  cs := cs ++ [check "k-limit-propagates-every-budget" (wrong.isEmpty && nLim > 0 && okRun ≥ 50)
    s!"{nLim} budget limits; first step at budget {firstOk}; other outcomes {wrong.take 3}"]
  let dtags := (List.range 80).map fun n => (n, ruleAt env1 big n Γ1 "E.rec" (args1 (.bvar 0)))
  let dwrong := dtags.filter fun (_, t) => !(t == "some false" || t.startsWith "limit: depth")
  let dLim := (dtags.filter fun (_, t) => t.startsWith "limit: depth").length
  let dOk := (dtags.filter fun (_, t) => t == "some false").length
  cs := cs ++ [check "k-limit-propagates-every-depth" (dwrong.isEmpty && dLim > 0 && dOk > 0)
    s!"{dLim} depth limits, {dOk} steps; other outcomes {dwrong.take 3}"]
  return cs

/-- (name, passed) for every test of this group; the runner fails an empty list. -/
def cases : List (String × Bool) := declCases ++ [budgetCase] ++ functionCases

end WidenTests.K
