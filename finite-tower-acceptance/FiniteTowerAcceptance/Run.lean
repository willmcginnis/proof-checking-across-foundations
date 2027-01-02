/-
SPDX-License-Identifier: MIT OR Apache-2.0
Adapted from the kernel-acceptance 0.4.0 driver.
-/
import FiniteTowerAcceptance.Produce

set_option autoImplicit false

namespace FiniteTowerAcceptance.Producer

open Lean Elab Command
open KernelAcceptance (nkey)

/-- The modulus of the names' keys: a prime, 2^61 - 1. -/
def keyModulus : Nat := 2305843009213693951

/-- A base that gives the names distinct keys. -/
def findKey (names : List String) (p : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | f + 1, b =>
    let ks := names.map (nkey b p)
    let s : Std.HashSet Nat := ks.foldl (·.insert ·) {}
    if s.size == names.length then some b else findKey names p f (b + 2)

unsafe def evalDecls (n : Lean.Name) : CoreM (List Checker.Translate.FDecl) := do
  match (← getEnv).evalConst (List Checker.Translate.FDecl) (← getOptions) n with
  | .ok v => return v
  | .error e => throwError e

@[implemented_by evalDecls] opaque evalDecls' (n : Lean.Name) : CoreM (List Checker.Translate.FDecl)

unsafe def evalSetting (n : Lean.Name) : CoreM Setting := do
  match (← getEnv).evalConst Setting (← getOptions) n with
  | .ok v => return v
  | .error e => throwError e

@[implemented_by evalSetting] opaque evalSetting' (n : Lean.Name) : CoreM Setting

/-- The elements of a list literal. -/
partial def listElems (e : LE) : List LE :=
  match e with
  | .letE _ _ v b _ => listElems (b.instantiate1 v)
  | .mdata _ e => listElems e
  | _ => if e.isAppOfArity ``List.cons 3 then e.getArg! 1 :: listElems (e.getArg! 2) else []

/-- Unfold a computed list only as far as its spine. Keep each record as written. -/
partial def declElems (e : LE) : MetaM (Array LE) := do
  let mut es := #[]
  let mut tail := e
  repeat
    if !tail.isAppOfArity ``List.cons 3 then tail ← Meta.whnf tail
    if tail.isAppOfArity ``List.nil 1 then return es
    unless tail.isAppOfArity ``List.cons 3 do throwError "cannot reduce the declaration list"
    es := es.push (tail.getArg! 1)
    tail := tail.getArg! 2
  return es

-- The export reader creates definitions without executable code. Decode the shared
-- constructor terms directly, using the reader from KernelAcceptance.RunFile.
structure Back where
  exprs : Std.HashMap USize (LE × FE) := {}
  deriving Inhabited

abbrev BM := StateRefT Back CoreM

partial def backLevel : LE → BM FL
  | .const ``Fragment.Level.zero _ => return .zero
  | .app (.const ``Fragment.Level.succ _) a => return .succ (← backLevel a)
  | .app (.app (.const ``Fragment.Level.max _) a) b => return .max (← backLevel a) (← backLevel b)
  | .app (.app (.const ``Fragment.Level.imax _) a) b => return .imax (← backLevel a) (← backLevel b)
  | .app (.const ``Fragment.Level.param _) (.lit (.strVal n)) => return .param n
  | e => throwError "not a level: {e}"

def backList {α : Type} (f : LE → BM α) (e : LE) : BM (List α) := (listElems e).mapM f
def backStr : LE → BM String
  | .lit (.strVal s) => return s
  | e => throwError "not a string: {e}"
partial def backNat : LE → BM Nat
  | .lit (.natVal n) => return n
  | e => if e.isAppOfArity ``OfNat.ofNat 3 then backNat (e.getArg! 1) else throwError "not a number: {e}"

instance : Inhabited FE := ⟨.bvar 0⟩

unsafe def backExprImpl (e : LE) : BM FE := do
  let p := ptrAddrUnsafe e
  if let some (_, r) := (← get).exprs[p]? then return r
  let r ← (do match e with
    | .const n _ => do
      let some (.defnInfo d) := (← getEnv).find? n | throwError "not a term: {n}"
      backExprImpl d.value
    | _ => match e.getAppFn, e.getAppArgs with
      | .const ``Fragment.Expr.bvar _, #[i] => return .bvar (← backNat i)
      | .const ``Fragment.Expr.sort _, #[u] => return .sort (← backLevel u)
      | .const ``Fragment.Expr.const _, #[c, ls] => return .const (← backStr c) (← backList backLevel ls)
      | .const ``Fragment.Expr.app _, #[f, a] => return .app (← backExprImpl f) (← backExprImpl a)
      | .const ``Fragment.Expr.lam _, #[f, a] => return .lam (← backExprImpl f) (← backExprImpl a)
      | .const ``Fragment.Expr.pi _, #[f, a] => return .pi (← backExprImpl f) (← backExprImpl a)
      | .const ``Fragment.Expr.letE _, #[t, v, b] => return .letE (← backExprImpl t) (← backExprImpl v) (← backExprImpl b)
      | f, _ => throwError "not a term: {f}" : BM FE)
  modify fun s => { s with exprs := s.exprs.insert p (e, r) }
  return r
@[implemented_by backExprImpl] opaque backExpr (e : LE) : BM FE

/-- The value of a constant, else the term itself. -/
def unfoldC (e : LE) : BM LE := do
  if let .const n _ := e then
    if let some (.defnInfo d) := (← getEnv).find? n then return d.value
  return e

open Checker.Translate in
def backConst (e : LE) : BM FConst := do
  let e ← unfoldC e
  unless e.isAppOfArity ``FConst.mk 3 do throwError "not a constant's record: {e.getAppFn}"
  return ⟨← backStr (e.getArg! 0), ← backList backStr (e.getArg! 1), ← backExpr (e.getArg! 2)⟩

open Checker.Translate in
def backDecl (e : LE) : BM FDecl := do
  let e ← unfoldC e
  let opt {α : Type} (f : LE → BM α) (e : LE) : BM (Option α) := do
    if e.isAppOfArity ``Option.some 2 then return some (← f (e.getArg! 1)) else return none
  let a := e.getAppArgs
  match e.getAppFn with
  | .const ``FDecl.defn _ => return .defn (← backConst a[0]!) (← backExpr a[1]!)
  | .const ``FDecl.thm _ => return .thm (← backConst a[0]!) (← backExpr a[1]!)
  | .const ``FDecl.induct _ =>
    let ts ← backList (fun t => return ⟨← backConst (t.getArg! 0), ← backNat (t.getArg! 1), ← backNat (t.getArg! 2), ← backList backStr (t.getArg! 3)⟩) a[0]!
    let cs ← backList (fun t => return ⟨← backConst (t.getArg! 0), ← backStr (t.getArg! 1), ← backNat (t.getArg! 2), ← backNat (t.getArg! 3),
      ← opt backNat (t.getArg! 4), ← opt backStr (t.getArg! 5)⟩) a[1]!
    let rs ← backList (fun t => return ⟨← backConst (t.getArg! 0), ← backNat (t.getArg! 1), ← backNat (t.getArg! 2), ← backNat (t.getArg! 3),
      ← backNat (t.getArg! 4),
      (t.getArg! 5).isConstOf ``true, ← backList (fun r =>
        return ⟨← backStr (r.getArg! 0), ← backNat (r.getArg! 1), ← backExpr (r.getArg! 2)⟩) (t.getArg! 6)⟩) a[2]!
    return .induct ts cs rs
  | f => throwError "not a declaration: {f}"

/-- Check all declarations unless selected by name or prefix length. A control discards
the declarations after checking that each selected record had the expected outcome. -/
syntax (name := towerAccept) "#tower_accept " ident &" setting " ident
  (&" only" str+)? (&" max" num)? (&" lie" ident)? (&" control" ident (str)?)? (&" limit" num)? (&" into" ident)? : command

@[command_elab towerAccept] def elabAccept : CommandElab := fun stx => do
  let id := stx[1]
  let only : Option (Array String) := if stx[4].isNone then none else some (stx[4][1].getArgs.map fun s => s.isStrLit?.getD "")
  let mx : Option Nat := if stx[5].isNone then none else stx[5][1].isNatLit?
  let lie : String := if stx[6].isNone then "" else stx[6][1].getId.toString
  let control : String := if stx[7].isNone then "" else stx[7][1].getId.toString
  let wantedText : String := if stx[7].isNone || stx[7][2].isNone then "" else stx[7][2][0].isStrLit?.getD ""
  let limit : Nat := if stx[8].isNone then 0 else stx[8][1].isNatLit?.getD 0
  unless ["", "arg", "inst", "k", "said", "height", "part", "adm"].contains lie do throwError "unknown lie {lie}"
  if stx[9].isNone && control == "" then throwError "expected into NAME"
  let ns := if stx[9].isNone then `FiniteTowerAcceptance.Control else stx[9][1].getId
  let say (s : String) : IO Unit := IO.println s
  -- A control must see a kernel error at submission, before it restores the environment.
  liftCoreM <| withOptions (fun o => o.setBool `Elab.async false) do
    let w ← resolveGlobalConstNoOverload stx[3]
    let some (.defnInfo wd) := (← getEnv).find? w | throwError "{w} is not a definition"
    unless ← (Meta.isDefEq wd.type (mkConst ``Setting)).run' do throwError "{w} must be a Setting"
    let _ns : Ns := ⟨ns, ← evalSetting' w, mkConst w⟩
    let env0 ← getEnv
    let declsName ← resolveGlobalConstNoOverload id
    let some (.defnInfo dv) := (← getEnv).find? declsName | throwError "the subject is not a definition"
    let dT := mkApp (mkConst ``List [0]) (mkConst ``Checker.Translate.FDecl)
    unless ← (Meta.isDefEq dv.type dT).run' do throwError "{declsName} must be a List FDecl"
    let dEs ← (declElems dv.value).run'
    let ds ← try evalDecls' declsName catch _ => do
      let (ds, _) ← (dEs.toList.mapM backDecl).run {}
      pure ds
    unless dEs.size == ds.length do throwError "inconsistent declaration count"
    let ds := match mx with | some n => ds.take n | none => ds
    let names := ds.flatMap fun d => match members d with | .ok l => l.map (·.1) | .error _ => []
    let p := keyModulus
    let some b := findKey names p 100 131 | throwError "no base found"
    say s!"SUBJECT {id.getId}: {ds.length} records, {names.length} constants, key base {b} modulus {p}"
    let go : M Unit := do
      startEnv b p names
      let mut i := 0
      let mut okN := 0
      let mut bad := 0
      let mut byKernel := 0
      let mut byLimit := 0
      let mut otherText := 0
      let mut pMs := 0
      let mut kMs := 0
      let mut pos : Array Nat := #[]
      for d in ds do
        let nm := match d with | .defn c _ => c.name | .thm c _ => c.name | .induct (t :: _) .. => t.c.name | _ => "?"
        let wanted := match only with | none => true | some l => l.contains nm
        let a := (← get).size
        pos := pos.push a
        let mut stored := false
        if wanted then
          let saved ← getEnv
          let tStart ← IO.monoMsNow
          fresh
          modify fun s => { s with deadline := if limit == 0 then 0 else tStart + limit }
          let savedS ← get
          try
            if (← get).cfg.lieSaid then throwError "(kernel) application type mismatch"
            let r ← match d with
              | .induct .. => checkBlock d dEs[i]!
              | _ => check d dEs[i]!
            stored := d matches .induct ..
            okN := okN + 1
            pMs := pMs + r.produceMs
            kMs := kMs + r.kernelMs
            say s!"OK {i} {r.name} thm={r.isThm} produce_ms={r.produceMs} aux_ms={r.auxMs} kernel_ms={r.kernelMs} link_ms={r.linkMs}"
          catch e =>
            bad := bad + 1
            let msg := (← e.toMessageData.toString).replace "\n" " "
            let has (t : String) : Bool := (msg.splitOn t).length > 1
            unless wantedText == "" || has wantedText do otherText := otherText + 1
            if e.toMessageData.hasTag (· == kernelMark) then
              if has "(kernel) application type mismatch" || has "(kernel) declaration type mismatch" || has "(kernel) function expected" then
                byKernel := byKernel + 1
              else byLimit := byLimit + 1
            else if has "out of time" || has "maximum recursion" || has "heartbeats" then byLimit := byLimit + 1
            say s!"FAIL {i} {nm} after {(← IO.monoMsNow) - tStart} ms: {msg.take 700}"
            setEnv saved
            let failed ← get
            set { savedS with highest := failed.highest, recUses := failed.recUses }
            if control == "" then throwError "{nm}: {msg.take 700}"
          (← IO.getStdout).flush
        unless stored do storeDecl d
        -- the environment the subject's own declaration leaves
        let step := mkApp2 (mkConst ``Fragment.applyAll) (mkApp2 (mkConst ``ProvedCore.toDecls) dEs[i]! (mkConst ``ProvedCore.Outcome.accepted)) (V a)
        let vb := V (← get).size
        addThm (thmName "env" i) (eqE envTy step vb) (reflE envTy vb)
        i := i + 1
      let t3 ← IO.monoMsNow
      if only.isNone && mx.isNone && bad == 0 && control == "" then
        assemble dEs (pos.push (← get).size)
        say s!"ASSEMBLED listOk0 in {(← IO.monoMsNow) - t3} ms"
      let state ← get
      say s!"TOTAL ok={okN} failed={bad} produce_ms={pMs} kernel_ms={kMs} aux_ms={state.auxMs} highest={state.highest}"
      say s!"CLOSED lemmas={state.lemN} kernel_ms={state.lemMs}"
      for (c, ks) in state.recUses.toList.mergeSort (fun a b => a.1 ≤ b.1) do
        say s!"RECURSOR {c} levels={ks}"
      let asked := match only with | some l => l.size == okN + bad | none => true
      let good := asked && match control with
        | "" => bad == 0
        | "accepted" => bad == 0 && okN > 0
        | "producer" => okN == 0 && bad > 0 && byKernel == 0 && byLimit == 0 && otherText == 0
        | "kernel" => okN == 0 && bad > 0 && byKernel == bad && otherText == 0
        | _ => false
      let result := s!"ok={okN} refused={bad} by_kernel={byKernel} by_limit={byLimit} with_another_text={otherText} all_names_found={asked}"
      say s!"CONTROL want={control} {result} as_wanted={good}"
      unless good do throwError "not as wanted: {result}"
    let cfg : Cfg := {
      lieArg := lie == "arg", lieInst := lie == "inst", lieK := lie == "k", lieSaid := lie == "said",
      lieHeight := lie == "height", liePart := lie == "part", lieAdm := lie == "adm" }
    let ((), _) ← go.run { cfg }
    -- a control keeps nothing
    if control != "" then setEnv env0

end FiniteTowerAcceptance.Producer
