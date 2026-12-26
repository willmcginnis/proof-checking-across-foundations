/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance. UNTRUSTED (it drives `Produce.lean`).
-/
import KernelAcceptance.Run
import KernelAcceptance.RulesFile

/-!
# A whole file, in as many modules as wanted

`recs : List ProvedCore.Rec` is the file. Four commands, the last three with the namespace its theorems go into:

* `#records_of decls into recs`: the file when it is a list of declarations alone;
* `#store_file recs into N`: the environment after each constant and the look-ups, nothing about types; what the theorems on numbers ask of the environment;
* `#check_records recs from a to b into N`: for the records `a ≤ i < b` the derivation and the other facts about each. Any number of modules, side by side, each with
  its own part: a derivation speaks of the environment of the records before it, not of the proofs about them;
* `#assemble_file recs into N`: `N.fileOk0 : FileOk false Env.empty recs`.

With the environment variable KA_PROGRESS set, a line for each record goes to that file at once. `limit ms`: give up on a record after that time. A record without a derivation
is said (`FAIL`), the others are still tried, and the command fails in the end. For the controls: `strict`: the first failure is the command's own error, as it came; `lie arg|inst|k|said`: a producer
that is wrong in that way (`Cfg`).
-/

set_option autoImplicit false

namespace KernelAcceptance.Producer

open Lean Elab Command Meta

instance : Inhabited ProvedCore.Rec := ⟨.quot []⟩

/-! ## A file read back from Lean's environment

Its records are constants there (`d17 : FDecl`), whose terms share their parts. They are read back part by part, not compiled and run, so a file of any size will do. -/

structure Back where
  exprs : Std.HashMap USize FE := {}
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
instance : Inhabited Fragment.ConstInfo := ⟨[], .bvar 0, .assumed⟩

unsafe def backExprImpl (e : LE) : BM FE := do
  let p := ptrAddrUnsafe e
  if let some r := (← get).exprs[p]? then return r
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
  modify fun s => { s with exprs := s.exprs.insert p r }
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
    let rs ← backList (fun t => return ⟨← backConst (t.getArg! 0), ← backNat (t.getArg! 1), ← backNat (t.getArg! 2), ← backNat (t.getArg! 3), ← backNat (t.getArg! 4),
      (t.getArg! 5).isConstOf ``true, ← backList (fun r => return ⟨← backStr (r.getArg! 0), ← backNat (r.getArg! 1), ← backExpr (r.getArg! 2)⟩) (t.getArg! 6)⟩) a[2]!
    return .induct ts cs rs
  | f => throwError "not a declaration: {f}"

def backRec (e : LE) : BM ProvedCore.Rec := do
  match e.getAppFn with
  | .const ``ProvedCore.Rec.decl _ => return .decl (← backDecl e.appArg!)
  | .const ``ProvedCore.Rec.ax _ => return .ax (← backConst e.appArg!)
  | .const ``ProvedCore.Rec.quot _ => return .quot (← backList backConst (← unfoldC e.appArg!))
  | f => throwError "not a record: {f}"

/-- The constants a record stores, in order. -/
def recMembers : ProvedCore.Rec → Except String (List (String × Fragment.ConstInfo))
  | .decl d => members d
  | .ax c => .ok [(c.name, ProvedCore.axInfo c)]
  | .quot _ => .ok Fragment.quotStores

/-- A file as the producer sees it. -/
structure File where
  recs : Array ProvedCore.Rec
  /-- Each as it stands in Lean's environment. -/
  exprs : Array LE
  /-- The constants, in order; and the place of each record's first one. -/
  consts : Array (String × Fragment.ConstInfo)
  pos : Array Nat
  base : Nat
  modulus : Nat

/-- The quotient constants are stored before the record `i`. -/
def File.quotBefore (f : File) (i : Nat) : Bool := (f.recs.extract 0 i).any ProvedCore.Rec.isQuot

def readFile (declsName : Lean.Name) : CoreM File := do
  let some (.defnInfo dv) := (← getEnv).find? declsName | throwError "the file is not a definition"
  let exprs := (listElems dv.value).toArray
  let (recs, _) ← (exprs.mapM backRec).run {}
  let mut consts := #[]
  let mut pos := #[]
  for r in recs do
    pos := pos.push consts.size
    match recMembers r with
    | .ok l => consts := consts ++ l.toArray
    | .error e => throwError "no specification: {e}"
  let names := (consts.map (·.1)).toList
  let some base := findKey names keyModulus 100 131 | throwError "no base found"
  return { recs, exprs, consts, pos := pos.push consts.size, base, modulus := keyModulus }

/-- With every constant known as stored. -/
def load [Ns] (f : File) : M Unit := do
  setNames f.base f.modulus (f.consts.map (·.1)).toList
  let mut src : Std.HashMap String (Nat × Fragment.ConstInfo) := {}
  let mut k := 0
  for (n, i) in f.consts do
    src := src.insert n (k, i)
    k := k + 1
  let mut nums : Std.HashMap Lean.Name (Nat × Lean.Name) := {}
  for (kind, _) in numKinds do
    let n := thmName s!"num_{kind.getString!}" 0
    if let some (.thmInfo ti) := (← getEnv).find? n then
      if let some (.str _ v) := (ti.type.getArg! 0).constName? then
        if let some at' := (v.drop 1).toNat? then nums := nums.insert kind (at', n)
  modify fun s => { s with loaded := true, shared := true, lemmas := true, src, nums, size := 0 }

/-! ## What the theorems on numbers ask -/

/-- The names of the constants a type `FooOk E` speaks of. -/
partial def asked (ty : LE) : MetaM (List String) := do
  let mut r := []
  for c in [``ProvedCore.Numbers.IsDef, ``ProvedCore.Numbers.IsConst, ``ProvedCore.Numbers.IsInd, ``ProvedCore.Numbers.IsRec] do
    if ty.isAppOf c then
      if let .lit (.strVal s) := ty.getArg! 1 then return [s]
  let .const n _ := ty.getAppFn | return []
  let some si := getStructureInfo? (← getEnv) n | return []
  let ctor := (← getConstInfoInduct si.structName).ctors.head!
  let mut t ← inferType (mkAppN (mkConst ctor) ty.getAppArgs)
  while t.isForall do
    r := r ++ (← asked t.bindingDomain!)
    t := t.bindingBody!
  return r

/-- A proof of `ty`, of the shape `FooOk E`, field by field from look-ups. -/
partial def proveOk [Ns] (look : String → M (CI × LE)) (ty : LE) : M LE := do
  let args := ty.getAppArgs
  let c0 := args[1]?.bind fun | .lit (.strVal s) => some s | _ => none
  match ty.getAppFn.constName? with
  | some ``ProvedCore.Numbers.IsDef => do
    let (i, h) ← look c0.get!
    applyRefl ``IsDef.of #[args[0]!, args[1]!, args[2]!, args[3]!, i.ci, h, none, none]
  | some ``ProvedCore.Numbers.IsConst => do
    let (i, h) ← look c0.get!
    applyRefl ``IsConst.of #[args[0]!, args[1]!, args[2]!, args[3]!, i.ci, h, none, none]
  | some ``ProvedCore.Numbers.IsInd => do
    let (i, h) ← look c0.get!
    let .induct _ _ cs _ := i.kind | throwError "not an inductive type"
    applyRefl ``IsInd.of #[args[0]!, args[1]!, args[2]!, args[3]!, args[4]!, i.ci, strsE cs, mkConst (thmName "spec" i.pos), h, none, none, none, none]
  | some ``ProvedCore.Numbers.IsRec => do
    let (i, h) ← look c0.get!
    let .recursor _ _ _ _ rules := i.kind | throwError "not a recursor"
    let rulesE := listE (mkConst ``Fragment.RecRule) (← rules.mapM ruleE)
    applyRefl ``IsRec.of (args.map some ++ #[some i.ci, some rulesE, some h, none, none, none, none, none])
  | some n => do
    let some si := getStructureInfo? (← getEnv) n | throwError "proveOk: {n}"
    let ctor := (← getConstInfoInduct si.structName).ctors.head!
    let mut e := mkAppN (mkConst ctor) args
    let mut t ← MetaM.run' (inferType e)
    while t.isForall do
      let a ← proveOk look t.bindingDomain!
      e := mkApp e a
      t := t.bindingBody!.instantiate1 a
    return e
  | none => throwError "proveOk"

/-- For each kind of fact: prove it where its last constant is stored. A file that lacks one, or has another constant under its name, goes without. -/
def proveNums [Ns] : M Unit := do
  let size := (← get).size
  for (kind, _) in numKinds do
    let names ← (asked (mkApp (mkConst kind) (V 0))).run'
    let s ← get
    let mut at' := 0
    let mut missing := names.isEmpty
    for n in names do
      match s.place[n]? with
      | some k => at' := max at' (k + 1)
      | none => missing := true
    if missing || at' > size then IO.println s!"NUMBERS {kind}: not in this file"; continue
    modify fun s => { s with size := at' }.clear
    let saved ← getEnv
    try
      let ty := mkApp (mkConst kind) (V at')
      let pf ← proveOk (fun c => do let i ← constOf c; return (i, ← look i)) ty
      let n := thmName s!"num_{kind.getString!}" 0
      addThm n ty pf
      modify fun s => { s with nums := s.nums.insert kind (at', n) }
      IO.println s!"NUMBERS {kind}: proved at {at'} of {size} constants"
    catch e =>
      setEnv saved
      IO.println s!"NUMBERS {kind}: not proved: {(← e.toMessageData.toString).take 300}"
  modify fun s => { s with size }.clear

/-! ## The commands -/

syntax (name := recordsOf) "#records_of " ident &" into " ident : command
/-- `#records_of decls into recs`: the list of declarations `decls` as a list of records, written out, and `recs_eq : recs = decls.map Rec.decl`. -/
@[command_elab recordsOf] def elabRecords : CommandElab := fun stx => liftCoreM do
  let ds ← resolveGlobalConstNoOverload stx[1]
  let n := (← getCurrNamespace) ++ stx[3].getId
  let ci ← getConstInfoDefn ds
  let rT := mkConst ``ProvedCore.Rec
  let lT := mkApp (mkConst ``List [0]) rT
  addDecl (.defnDecl { ci with name := n, all := [n], type := lT, value := listE rT ((listElems ci.value).map (mkApp (mkConst ``ProvedCore.Rec.decl))) })
  let rhs := mkApp4 (mkConst ``List.map [0, 0]) (mkConst ``Checker.Translate.FDecl) rT (mkConst ``ProvedCore.Rec.decl) (mkConst ds)
  addThm (n.appendAfter "_eq") (eqE lT (mkConst n) rhs) (reflE lT (mkConst n))

def recDeclsE (rE : LE) : LE := mkApp (mkConst ``ProvedCore.recDecls) rE

syntax (name := storeFile) "#store_file " ident &" into " ident : command
@[command_elab storeFile] def elabStore : CommandElab := fun stx => liftCoreM do
  let _ns : Ns := ⟨stx[3].getId⟩
  let f ← readFile (← resolveGlobalConstNoOverload stx[1])
  let t0 ← IO.monoMsNow
  let go : M Unit := do
    startEnv f.base f.modulus (f.consts.map (·.1)).toList
    modify fun s => { s with shared := true }
    for i in [0:f.recs.size] do
      let a := (← get).size
      -- the constants kept in `f`: their terms stay where they are, which `ofShared` needs
      for j in [f.pos[i]!:f.pos[i + 1]!] do
        let (n, c) := f.consts[j]!
        store n c
      -- the environment the record leaves
      let vb := V (← get).size
      addThm (thmName "env" i) (eqE envTy (mkApp2 (mkConst ``Fragment.applyAll) (recDeclsE f.exprs[i]!) (V a)) vb) (reflE envTy vb)
    let t1 ← IO.monoMsNow
    IO.println s!"STORED {stx[1].getId}: {f.recs.size} records, {f.consts.size} constants, key base {f.base}, {t1 - t0} ms, terms={(← get).nodes.size}"
    proveNums
    IO.println s!"NUMBERS done in {(← IO.monoMsNow) - t1} ms"
  let ((), _) ← go.run {}

/-- `keys b p = [k…]`, evaluated once, and the numbers. -/
def keysOf [Ns] (f : Lean.Name) (names : List String) : M (LE × LE) := do
  let s ← get
  let ks := listE (mkConst ``Nat) (names.map fun n => nat (nkey s.base s.modulus n))
  let lT := mkApp (mkConst ``List [0]) (mkConst ``Nat)
  return (ks, ← byEval (eqE lT (mkApp2 (mkConst f) (nat s.base) (nat s.modulus)) ks) (reflE lT ks))

/-- `annArity c = none` or `auxName c = false`, by the key of `c`. -/
def byKey [Ns] (lem f : Lean.Name) (names : List String) (c : String) : M LE := do
  if names.contains c then throwError "{c} is one of {names}"
  let s ← get
  let (ks, hk) ← keysOf f names
  let (n, h) ← keyOf c
  return mkAppN (mkConst lem) #[nat s.base, nat s.modulus, str c, nat n, ks, h, hk, reflTrue]
def annNames : List String := ["outParam", "semiOutParam", "optParam", "autoParam"]
def notAnn [Ns] (c : String) : M LE := byKey ``annNone ``annKeys annNames c
def notAux [Ns] (c : String) : M LE := byKey ``auxNo ``auxKeys BoundedFragment.auxNames c

/-- `Aux e`: a proof node by node, kept for the module. -/
partial def auxFreeP [Ns] (memo : IO.Ref (Std.HashMap Nat LE)) (e : Nat) : M LE := do
  if let some p := (← memo.get)[e]? then return p
  let p ← (do match ← nd e with
    | .bvar i => return mkApp (mkConst ``Aux.bvar) (nat i)
    | .sort u => return mkApp (mkConst ``Aux.sort) (← lv u)
    | .const c ls =>
      let h ← notAux c
      return mkApp3 (mkConst ``Aux.const) (str c) (← lvs ls) h
    | .app f a => return mkApp4 (mkConst ``Aux.app) (← L f) (← L a) (← auxFreeP memo f) (← auxFreeP memo a)
    | .lam f a => return mkApp4 (mkConst ``Aux.lam) (← L f) (← L a) (← auxFreeP memo f) (← auxFreeP memo a)
    | .pi f a => return mkApp4 (mkConst ``Aux.pi) (← L f) (← L a) (← auxFreeP memo f) (← auxFreeP memo a)
    | .letE t v b => return mkApp6 (mkConst ``Aux.letE) (← L t) (← L v) (← L b) (← auxFreeP memo t) (← auxFreeP memo v) (← auxFreeP memo b) : M LE)
  memo.modify (·.insert e p)
  return p

/-- The facts about the record `i` besides its derivation: `faith i`, `ann i` and, after the quotient constants, `aux i`. -/
def sideFacts [Ns] (memo : IO.Ref (Std.HashMap Nat LE)) (f : File) (i : Nat) (d : Checker.Translate.FDecl) (dE : LE) : M Unit := do
  let a := f.pos[i]!
  let vE := V a
  faith i a d dE
  let some (.defnInfo dv) := (← getEnv).find? (dE.constName?.getD .anonymous) | throwError "the file's declarations are not constants"
  let v := dv.value
  let ann ← match d with
    | .defn c _ =>
      if annNames.contains c.name then applyRefl ``DeclAnn.defn #[vE, v.getArg! 0, v.getArg! 1, none]
      else applyRefl ``DeclAnn.defnN #[vE, v.getArg! 0, v.getArg! 1, ← notAnn c.name]
    | .thm c _ => applyRefl ``DeclAnn.thmN #[vE, v.getArg! 0, v.getArg! 1, ← notAnn c.name]
    | .induct ts cs rs =>
      let ns := ProvedCore.blockNames ts cs rs
      let mut h := mkConst ``NoAnn.nil
      let mut tl : List String := []
      for n in ns.reverse do
        h := mkApp4 (mkConst ``NoAnn.cons) (str n) (strsE tl) (← notAnn n) h
        tl := n :: tl
      applyRefl ``DeclAnn.indN #[vE, v.getArg! 0, v.getArg! 1, v.getArg! 2, mkConst (thmName "spec" a), strsE ns, none, none, none, h]
  addThm (thmName "ann" i) (mkApp2 (mkConst ``DeclAnn) vE dE) ann
  if f.quotBefore i then
    let pf ← (match d with
      | .defn c w => two ``DeclAux.defn c w v
      | .thm c w => two ``DeclAux.thm c w v
      | .induct .. => applyRefl ``DeclAux.eval #[dE, none] : M LE)
    addThm (thmName "auxfree" i) (mkApp (mkConst ``DeclAux) dE) pf
where
  two (lem : Lean.Name) (c : Checker.Translate.FConst) (w : FE) (v : LE) : M LE := do
    let hT ← auxFreeP memo (← ofShared c.type)
    let hv ← auxFreeP memo (← ofShared w)
    applyRefl lem #[v.getArg! 0, v.getArg! 1, ← notAux c.name, hT, hv]

/-- What an axiom or the quotient constants need: they are Lean's, over Lean's. Evaluated (`givenB`). -/
def givenFact [Ns] (f : File) (i : Nat) (r : ProvedCore.Rec) (rE : LE) : M Unit := do
  let vE := V f.pos[i]!
  let q := if f.quotBefore i then mkConst ``true else mkConst ``false
  let gs ← match r with
    | .ax _ => pure (mkApp (mkConst ``ProvedCore.recDecls) rE)
    | _ => pure (mkConst ``BoundedFragment.quotBlock)
  let pf := mkApp4 (mkConst ``givenOf) q vE gs reflTrue
  addThm (thmName "given" i) (mkApp3 (mkConst ``BoundedFragment.Given) q vE gs) pf

syntax (name := checkRecords) "#check_records " ident &" from " num &" to " num (&" limit " num)? (&" only" str+)? (&" lie" ident)? (&" strict")? &" into " ident : command
@[command_elab checkRecords] def elabCheck : CommandElab := fun stx => liftCoreM do
  let _ns : Ns := ⟨stx[11].getId⟩
  let lo := stx[3].isNatLit?.getD 0
  let limit : Nat := if stx[6].isNone then 0 else stx[6][1].isNatLit?.getD 0
  let only : Option (Array String) := if stx[7].isNone then none else some (stx[7][1].getArgs.map fun s => s.isStrLit?.getD "")
  let lie : String := if stx[8].isNone then "" else stx[8][1].getId.toString
  let strict := !stx[9].isNone
  let progress ← IO.getEnv "KA_PROGRESS"
  let note (s : String) : IO Unit := do
    if let some p := progress then
      let h ← IO.FS.Handle.mk p .append
      h.putStrLn s
  let f ← readFile (← resolveGlobalConstNoOverload stx[1])
  let hi := min (stx[5].isNatLit?.getD 0) f.recs.size
  let t0 ← IO.monoMsNow
  let memo ← IO.mkRef {}
  let go : M Unit := do
    load f
    modify fun s => { s with auxTag := s!"aux{lo}_", cfg := { lieArg := lie == "arg", lieInst := lie == "inst", lieK := lie == "k", lieSaid := lie == "said" } }
    let mut okN : Nat := 0; let mut bad : Nat := 0
    let mut pMs : Nat := 0; let mut kMs : Nat := 0; let mut objs : Nat := 0; let mut sMs : Nat := 0
    for i in [lo:hi] do
      let r := f.recs[i]!
      let rE := f.exprs[i]!
      let nm := (f.consts[f.pos[i]!]?.map (·.1)).getD "?"
      if let some l := only then if !l.contains nm then continue
      let saved ← getEnv
      let tStart ← IO.monoMsNow
      modify fun s => { s with size := f.pos[i]!, deadline := if limit == 0 then 0 else tStart + limit }.clear
      let savedS ← get
      note s!"START {i} {nm}"
      try
        match r with
        | .decl d =>
          let dE := rE.appArg!
          let row ← match d with
            | .induct .. => some <$> checkBlock d dE
            | _ => check d dE
          let t2 ← IO.monoMsNow
          sideFacts memo f i d dE
          if (← IO.monoMsNow) - t2 > 50 then note s!"  side {(← IO.monoMsNow) - t2} ms"
          sMs := sMs + ((← IO.monoMsNow) - t2)
          if let some r := row then
            pMs := pMs + r.produceMs; kMs := kMs + r.kernelMs; objs := objs + r.objs
            note s!"OK {i} {r.name} thm={r.isThm} produce_ms={r.produceMs} aux_ms={r.auxMs} kernel_ms={r.kernelMs} link_ms={r.linkMs} objs={r.objs}"
            if (← IO.monoMsNow) - tStart > 1000 then note s!"  took {(← IO.monoMsNow) - tStart} ms: {← hot}"
        | _ => givenFact f i r rE; note s!"OK {i} {nm} given"
        okN := okN + 1
      catch e =>
        if strict then throw e
        bad := bad + 1
        note s!"  failed after {(← IO.monoMsNow) - tStart} ms: {← hot}"
        let msg := (← e.toMessageData.toString).replace "\n" " "
        let line := s!"FAIL {i} {nm}: {msg.take 700} [recursors met: {(← get).iotaMissed.toList.map (·.1)}]"
        IO.println line; note line
        setEnv saved
        set savedS
    let s ← get
    IO.println s!"CHECKED records {lo} to {hi}: ok={okN} failed={bad} wall_ms={(← IO.monoMsNow) - t0} produce_ms={pMs} kernel_ms={kMs} aux_ms={s.auxMs} side_ms={sMs} objs={objs} terms={s.nodes.size} lemmas={s.lemN} of them in the kernel: {s.lemMs} ms"
    unless bad == 0 do throwError "{bad} records without a derivation"
  let ((), _) ← go.run {}

syntax (name := assembleFile) "#assemble_file " ident &" into " ident : command
@[command_elab assembleFile] def elabAssemble : CommandElab := fun stx => liftCoreM do
  let _ns : Ns := ⟨stx[3].getId⟩
  let f ← readFile (← resolveGlobalConstNoOverload stx[1])
  let rT := mkConst ``ProvedCore.Rec
  let n := f.recs.size
  let lT := mkApp (mkConst ``List [0]) rT
  let boolE (b : Bool) : LE := if b then mkConst ``true else mkConst ``false
  let mut q := f.quotBefore n
  addDef (thmName "tl" n) lT (mkApp (mkConst ``List.nil [0]) rT)
  addThm (thmName "fileOk" n) (mkApp3 (mkConst ``ProvedCore.FileOk) (boolE q) (V f.pos[n]!) (mkConst (thmName "tl" n)))
    (mkApp2 (mkConst ``ProvedCore.FileOk.nil) (boolE q) (V f.pos[n]!))
  for j in [0:n] do
    let i := n - 1 - j
    let t := mkConst (thmName "tl" (i + 1))
    let a := V f.pos[i]!; let b := V f.pos[i + 1]!
    let rE := f.exprs[i]!
    addDef (thmName "tl" i) lT (mkApp3 (mkConst ``List.cons [0]) rT rE t)
    let env := mkConst (thmName "env" i)
    let rest := mkConst (thmName "fileOk" (i + 1))
    let g (s : String) : LE := mkConst (thmName s i)
    let pf ← match f.recs[i]! with
      | .decl _ =>
        let common := #[a, b, rE.appArg!, t, mkConst (thmName "acc" f.pos[i]!), g "faith", g "ann"]
        pure (if q then mkAppN (mkConst ``FileOk.declQ) (common ++ #[g "auxfree", env, rest]) else mkAppN (mkConst ``FileOk.decl) (common ++ #[env, rest]))
      | .ax _ => pure (mkAppN (mkConst ``FileOk.axm) #[boolE q, a, b, rE.appArg!, t, g "given", env, rest])
      | .quot _ =>
        q := f.quotBefore i
        (applyRefl ``FileOk.quot #[boolE q, a, b, rE.appArg!, t, none, g "given", env, rest]).run' {}
    addThm (thmName "fileOk" i) (mkApp3 (mkConst ``ProvedCore.FileOk) (boolE q) a (mkConst (thmName "tl" i))) pf
  IO.println s!"ASSEMBLED {stx[1].getId}: {n} records"

end KernelAcceptance.Producer
