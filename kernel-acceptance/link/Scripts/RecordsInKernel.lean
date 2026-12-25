/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link. A check beside the theorems; run it by hand with `lake env lean`, as the README says.
A second reading of the exports, with what it wants set down, and a control.
-/
import KernelAcceptance.RunFile
import BoundedFragmentLink.PStar2.Decls
import BoundedFragmentLink.PStar54.Decls
import KernelAcceptanceLinkTests.GoodPStar2

/-!
# The records as our reader wrote them, and Lean's kernel

It reads an export by a parser of its own and gives every record to Lean's kernel, on top of an environment that begins empty. So Lean's kernel accepts the export's own records, or this
stops. Of an inductive block the kernel makes the recursors itself; the export's have to be the same, term for term. Then it turns each record of the Lean list (`PStar2.decls`, `PStar54.decls`) back into Lean terms and asks the kernel whether each type, value, constructor, recursor and rule
is equal, by definitional equality, to the export's; and it gives the kernel each theorem, definition and
inductive block *as turned back*, under another name, on top of the export's records; the recursors of a block have to be those that the kernel makes of it.

Some of those the kernel refuses, and this says which: a projection is written there as the recursor, at a level like `imax (u+1) (imax (u+1) 1)`, where the kernel compares levels by
a normal form that does not take it for `u+1`. con-leche's rules compare levels by value. The names are set down below, and any other answer is an error.

Nothing here is trusted by a theorem, and the comparison is Lean's kernel's, not a proof.
-/

open Lean KernelAcceptance.Producer
namespace RecordsInKernel

/-- The recursors of a block as the export writes them, against those that the kernel made of its types and constructors: every field, the type, every rule. Returns the number of terms. -/
def sameRecs (env : Environment) (file : Array (Name × List Name × Expr × Array Nat × Bool × Array (Name × Nat × Expr))) : IO Nat := do
  let mut n := 0
  for (r, ps, ty, nums, k, rules) in file do
    let some (.recInfo ci) := env.find? r | throw (.userError s!"the kernel made no {r}")
    unless ci.levelParams == ps && #[ci.numParams, ci.numMotives, ci.numMinors, ci.numIndices] == nums && ci.k == k && ci.rules.length == rules.size do throw (.userError s!"{r}: the export's fields are not the kernel's")
    unless ci.type == ty do throw (.userError s!"{r}: the export's type is not the kernel's")
    n := n + 1
    for (a, c, m, e) in ci.rules.toArray.zip rules do
      unless a.ctor == c && a.nfields == m && a.rhs == e do throw (.userError s!"{r}: the export's rule for {c} is not the kernel's")
      n := n + 1
  return n

structure P where
  recTerms : Nat := 0
  names : Array Name := #[.anonymous]
  levels : Array Level := #[.zero]
  exprs : Array Expr := #[]
  env : Environment
  order : Array (Array Name) := #[]

def g! (j : Json) (k : String) : IO Json := match j.getObjVal? k with | .ok v => pure v | .error e => throw (.userError s!"{k}: {e} in {j.compress.take 200}")
def nat! (j : Json) : IO Nat := match j.getNat? with | .ok v => pure v | _ => match j.getStr? with
  | .ok s => (match s.toNat? with | some n => pure n | none => throw (.userError s!"nat {s}")) | _ => throw (.userError s!"nat {j.compress}")
def str! (j : Json) : IO String := match j.getStr? with | .ok v => pure v | _ => throw (.userError "str")
def arr! (j : Json) : IO (Array Json) := match j.getArr? with | .ok v => pure v | _ => throw (.userError "arr")

def add (p : P) (d : Declaration) : IO P := do
  match p.env.addDeclCore 0 0 d none with
  | .ok env => return { p with env }
  | .error e => throw (.userError s!"kernel refuses the export's {d.getNames}: {← (e.toMessageData {}).toString}")

def line (p : P) (s : String) : IO P := do
  let j ← match Json.parse s with | .ok j => pure j | .error e => throw (.userError e)
  let f (k : String) := (j.getObjVal? k).toOption
  let nm (j : Json) (k : String) : IO Name := do return p.names[← nat! (← g! j k)]!
  let ex (j : Json) (k : String) : IO Expr := do return p.exprs[← nat! (← g! j k)]!
  let nms (j : Json) (k : String) : IO (List Name) := do return (← (← arr! (← g! j k)).mapM fun x => return p.names[← nat! x]!).toList
  let lv (x : Json) : IO Level := do return p.levels[← nat! x]!
  if (f "in").isSome then
    if let some v := f "str" then return { p with names := p.names.push (.str (← nm v "pre") (← str! (← g! v "str"))) }
    let v ← g! j "num"; return { p with names := p.names.push (.num (← nm v "pre") (← nat! (← g! v "i"))) }
  if (f "il").isSome then
    let l ← if let some v := f "succ" then pure (.succ (← lv v)) else if let some v := f "param" then pure (.param p.names[← nat! v]!)
      else if let some v := f "max" then (do let a ← arr! v; pure (.max (← lv a[0]!) (← lv a[1]!))) else (do let a ← arr! (← g! j "imax"); pure (.imax (← lv a[0]!) (← lv a[1]!)))
    return { p with levels := p.levels.push l }
  if (f "ie").isSome then
    let bi (v : Json) : IO BinderInfo := do match ← str! (← g! v "binderInfo") with
      | "default" => pure .default | "implicit" => pure .implicit | "strictImplicit" => pure .strictImplicit | _ => pure .instImplicit
    let e ← if let some v := f "bvar" then pure (.bvar (← nat! v))
      else if let some v := f "sort" then pure (.sort (← lv v))
      else if let some v := f "const" then (do pure (.const (← nm v "name") (← (← arr! (← g! v "us")).mapM lv).toList))
      else if let some v := f "app" then (do pure (.app (← ex v "fn") (← ex v "arg")))
      else if let some v := f "lam" then (do pure (.lam (← nm v "name") (← ex v "type") (← ex v "body") (← bi v)))
      else if let some v := f "forallE" then (do pure (.forallE (← nm v "name") (← ex v "type") (← ex v "body") (← bi v)))
      else if let some v := f "letE" then (do pure (.letE (← nm v "name") (← ex v "type") (← ex v "value") (← ex v "body") false))
      else if let some v := f "proj" then (do pure (.proj (← nm v "typeName") (← nat! (← g! v "idx")) (← ex v "struct")))
      else if let some v := f "natVal" then (do pure (.lit (.natVal (← nat! v))))
      else if let some v := f "strVal" then (do pure (.lit (.strVal (← str! v))))
      else throw (.userError s!"expr {s.take 200}")
    return { p with exprs := p.exprs.push e }
  if (f "meta").isSome then return p
  if let some v := f "def" then
    let n ← nm v "name"
    let p ← add p (.defnDecl { name := n, levelParams := ← nms v "levelParams", type := ← ex v "type", value := ← ex v "value", hints := .regular 1, safety := .safe })
    return { p with order := p.order.push #[n] }
  if let some v := f "thm" then
    let n ← nm v "name"
    let p ← add p (.thmDecl { name := n, levelParams := ← nms v "levelParams", type := ← ex v "type", value := ← ex v "value" })
    return { p with order := p.order.push #[n] }
  if let some v := f "inductive" then
    let ts ← arr! (← g! v "types"); let cs ← arr! (← g! v "ctors"); let rs ← arr! (← g! v "recs")
    let types ← ts.mapM fun t => do
      let n ← nm t "name"
      let cts ← (← nms t "ctors").mapM fun c => do
        let some cj ← cs.findM? (fun c' => return (← nm c' "name") == c) | throw (.userError "ctor")
        return ({ name := c, type := ← ex cj "type" } : Constructor)
      return ({ name := n, type := ← ex t "type", ctors := cts } : InductiveType)
    let p' ← add p (.inductDecl (← nms ts[0]! "levelParams") (← nat! (← g! ts[0]! "numParams")) types.toList false)
    let bool! (j : Json) (k : String) : IO Bool := do match (← g! j k).getBool? with | .ok b => pure b | _ => throw (.userError k)
    let file ← rs.mapM fun r => do
      let rules ← (← arr! (← g! r "rules")).mapM fun u => return (← nm u "ctor", ← nat! (← g! u "nfields"), ← ex u "rhs")
      return (← nm r "name", ← nms r "levelParams", ← ex r "type", ← #["numParams", "numMotives", "numMinors", "numIndices"].mapM fun k => do nat! (← g! r k), ← bool! r "k", rules)
    let m ← sameRecs p'.env file
    return { p' with recTerms := p.recTerms + m, order := p.order.push ((← ts.mapM (nm · "name")) ++ (← cs.mapM (nm · "name")) ++ (← rs.mapM (nm · "name"))) }
  throw (.userError s!"record {s.take 200}")

/-! ## Back from `decls` -/
structure B where
  memo : Std.HashMap Name Expr := {}
abbrev BB := StateRefT B CoreM
variable (tbl : Std.HashMap String Name)

def nameOf (s : String) : BB Name := match tbl[s]? with | some n => pure n | none => throwError "no name {s}"
partial def lvl (e : Expr) : BB Level := do match e.getAppFn.constName?, e.getAppArgs with
  | some ``Fragment.Level.zero, _ => return .zero
  | some ``Fragment.Level.succ, #[a] => return .succ (← lvl a)
  | some ``Fragment.Level.max, #[a, b] => return .max (← lvl a) (← lvl b)
  | some ``Fragment.Level.imax, #[a, b] => return .imax (← lvl a) (← lvl b)
  | some ``Fragment.Level.param, #[.lit (.strVal s)] => return .param (← nameOf tbl s)
  | _, _ => throwError "level {e}"
/-- The name under which a record as our reader wrote it is given to the kernel: `X.rec` becomes `X.rw.rec`, the name the kernel gives the recursor of `X.rw`. -/
def other? : Name → Name
  | .str p "rec" => .str (p ++ `rw) "rec"
  | n => n ++ `rw
def st : Expr → BB String | .lit (.strVal s) => pure s | e => throwError "string {e}"
partial def nt : Expr → BB Nat | .lit (.natVal n) => pure n | e => if e.isAppOfArity ``OfNat.ofNat 3 then nt (e.getArg! 1) else throwError "nat {e}"
partial def conv (e : Expr) : BB Expr := do
  match e.getAppFn.constName?, e.getAppArgs with
  | some ``Fragment.Expr.bvar, #[i] => return .bvar (← nt i)
  | some ``Fragment.Expr.sort, #[u] => return .sort (← lvl tbl u)
  | some ``Fragment.Expr.const, #[c, ls] => return .const (← nameOf tbl (← st c)) (← (listElems ls).mapM (lvl tbl))
  | some ``Fragment.Expr.app, #[f, a] => return .app (← conv f) (← conv a)
  | some ``Fragment.Expr.lam, #[f, a] => return .lam `x (← conv f) (← conv a) .default
  | some ``Fragment.Expr.pi, #[f, a] => return .forallE `x (← conv f) (← conv a) .default
  | some ``Fragment.Expr.letE, #[t, v, b] => return .letE `x (← conv t) (← conv v) (← conv b) false
  | some n, #[] =>
    if let some r := (← get).memo[n]? then return r
    let some (.defnInfo d) := (← getEnv).find? n | throwError "term {n}"
    let r ← conv d.value; modify fun s => { s with memo := s.memo.insert n r }; return r
  | _, _ => throwError "term {e.getAppFn}"

def unf (e : Expr) : BB Expr := do if let .const n _ := e then if let some (.defnInfo d) := (← getEnv).find? n then return d.value
                                   return e

open Checker.Translate in
/-- `refused`: the records that the kernel refuses as turned back; `differ`: how many terms are not equal. -/
def go (file : String) (declsName : Name) (roots : String) (refused : List Name) (differ : Nat := 0) : CoreM Unit := do
  let mut p : P := { env := ← mkEmptyEnvironment }
  for l in (← IO.FS.lines file) do if l.length > 1 then p ← line p l
  IO.println s!"RECORDS {declsName}: {p.order.size} records added by the kernel to an empty environment; {p.recTerms} types and rules of the export's own recursors are those the kernel makes; axioms among the records: {(p.env.constants.fold (fun n _ c => if c matches .axiomInfo _ then n + 1 else n) 0)}"
  let env := p.env
  let mut tbl : Std.HashMap String Name := {}
  let mut clash := 0
  for n in p.names do
    let s := n.toString (escape := false)
    if let some m := tbl[s]? then if m != n then clash := clash + 1; IO.println s!"CLASH {s}"
    tbl := tbl.insert s n
  let some (.defnInfo dv) := (← getEnv).find? declsName | throwError "decls"
  let es := (listElems dv.value).toArray
  unless es.size == p.order.size do throwError "RECORDS number of records {es.size}"
  let mut same := 0; let mut deq := 0; let mut bad := 0; let mut added := 0; let mut recs := 0; let mut rules := 0
  let mut memo : B := {}
  let mut changed : Array Name := #[]
  let mut blocks := 0
  let mut no : Array Name := #[]
  let mut thms : Std.HashSet Name := {}
  for i in [0:es.size] do
    let act : BB (Name × Nat × Nat × Nat × Nat × Nat × Bool × Bool × Nat) := do
      let mut same := 0; let mut deq := 0; let mut bad := 0; let mut recs := 0; let mut rules := 0; let mut e2 := false; let mut isThm := false; let mut blocks := 0
      let d ← unf es[i]!
      let a := d.getAppArgs
      let c (e : Expr) : BB (Name × List Name × Expr) := do
        let e ← unf e; unless e.isAppOfArity ``FConst.mk 3 do throwError "const"
        return (← nameOf tbl (← st (e.getArg! 0)), ← (listElems (e.getArg! 1)).mapM (fun x => do nameOf tbl (← st x)), ← conv tbl (e.getArg! 2))
      let cmp (w : String) (x y : Expr) : BB Nat := do
        if x == y then return 0
        match Kernel.isDefEq env {} x y with
        | .ok true => return 1
        | .ok false => IO.println s!"RECORDS NOT EQUAL record {i} {w}"; return 2
        | .error e => IO.println s!"RECORDS ERROR record {i} {w} {← (e.toMessageData {}).toString}"; return 2
      let mut results : Array Nat := #[]
      let mut nm := Name.anonymous
      match d.getAppFn.constName? with
      | some ``FDecl.thm | some ``FDecl.defn =>
        isThm := d.getAppFn.constName? == some ``FDecl.thm
        let (n, ps, t) ← c a[0]!; let v ← conv tbl a[1]!; nm := n
        unless p.order[i]! == #[n] do throwError "record {i}: {n} is not {p.order[i]!}"
        let some ci := env.find? n | throwError "no {n}"
        unless ci.levelParams == ps && (ci matches .thmInfo _) == isThm do throwError "{n}: level parameters or kind"
        results := #[← cmp s!"{n} type" ci.type t, ← cmp s!"{n} value" (ci.value? (allowOpaque := true)).get! v]
        let n' := n ++ `rw
        let decl : Declaration := if isThm then .thmDecl { name := n', levelParams := ps, type := t, value := v } else .defnDecl { name := n', levelParams := ps, type := t, value := v, hints := .regular 1, safety := .safe }
        match env.addDeclCore 0 0 decl none with
        | .ok _ => e2 := true
        | .error e => IO.println s!"RECORDS REFUSED {n'}: {(← (e.toMessageData {}).toString).take 300}"
      | some ``FDecl.induct =>
        let mut got : Array Name := #[]
        for t in listElems (← unf a[0]!) do
          let t ← unf t
          let (n, ps, ty) ← c (t.getArg! 0); got := got.push n
          let some (.inductInfo ci) := env.find? n | throwError "no type {n}"
          unless ci.levelParams == ps && ci.numParams == (← nt (t.getArg! 1)) && ci.numIndices == (← nt (t.getArg! 2)) && ci.ctors == (← (listElems (t.getArg! 3)).mapM fun x => do nameOf tbl (← st x)) do throwError "{n}: fields"
          results := results.push (← cmp s!"{n}" ci.type ty)
        for t in listElems (← unf a[1]!) do
          let t ← unf t
          let (n, ps, ty) ← c (t.getArg! 0); got := got.push n
          let some (.ctorInfo ci) := env.find? n | throwError "no ctor {n}"
          unless ci.levelParams == ps && ci.induct == (← nameOf tbl (← st (t.getArg! 1))) && ci.numParams == (← nt (t.getArg! 2)) && ci.numFields == (← nt (t.getArg! 3)) do throwError "{n}: fields"
          results := results.push (← cmp s!"{n}" ci.type ty)
        for t in listElems (← unf a[2]!) do
          let t ← unf t
          let (n, ps, ty) ← c (t.getArg! 0); got := got.push n; recs := recs + 1
          let some (.recInfo ci) := env.find? n | throwError "no rec {n}"
          unless ci.levelParams == ps && ci.numParams == (← nt (t.getArg! 1)) && ci.numMotives == (← nt (t.getArg! 2)) && ci.numMinors == (← nt (t.getArg! 3)) && ci.numIndices == (← nt (t.getArg! 4)) && ci.k == (t.getArg! 5).isConstOf ``true do throwError "{n}: fields"
          results := results.push (← cmp s!"{n}" ci.type ty)
          let rl := listElems (t.getArg! 6)
          unless rl.length == ci.rules.length do throwError "{n}: number of rules"
          for (r, r') in rl.zip ci.rules do
            let r ← unf r; rules := rules + 1
            unless r'.ctor == (← nameOf tbl (← st (r.getArg! 0))) && r'.nfields == (← nt (r.getArg! 1)) do throwError "{n}: rule"
            results := results.push (← cmp s!"{n} rule {r'.ctor}" r'.rhs (← conv tbl (r.getArg! 2)))
        nm := got[0]!; blocks := blocks + 1
        unless p.order[i]! == got do throwError "record {i}: {got} is not {p.order[i]!}"
        -- the block as our reader wrote it, given to the kernel under other names; then its recursors against those the kernel makes of it
        let other (e : Expr) : Expr := e.replace fun x => match x with | .const n us => if got.contains n then some (.const (other? n) us) else none | _ => none
        let types ← (listElems (← unf a[0]!)).mapM fun t => do
          let t ← unf t
          let (n, _, ty) ← c (t.getArg! 0)
          let cts ← (listElems (← unf a[1]!)).filterMapM fun u => do
            let u ← unf u
            let (cn, _, cty) ← c (u.getArg! 0)
            return if (← nameOf tbl (← st (u.getArg! 1))) == n then some ({ name := other? cn, type := other cty } : Constructor) else none
          return ({ name := other? n, type := other ty, ctors := cts } : InductiveType)
        let t0 ← unf (listElems (← unf a[0]!)).head!
        let (_, ps, _) ← c (t0.getArg! 0)
        match env.addDeclCore 0 0 (.inductDecl ps (← nt (t0.getArg! 1)) types false) none with
        | .error e => IO.println s!"RECORDS REFUSED {other? nm} (block): {(← (e.toMessageData {}).toString).take 300}"
        | .ok env' =>
          e2 := true
          for t in listElems (← unf a[2]!) do
            let t ← unf t
            let (n, _, ty) ← c (t.getArg! 0)
            let some (.recInfo ci) := env'.find? (other? n) | throwError "the kernel made no {other? n}"
            let mut pairs := #[(ci.type, other ty)]
            for (r, r') in (listElems (t.getArg! 6)).zip ci.rules do pairs := pairs.push (r'.rhs, other (← conv tbl ((← unf r).getArg! 2)))
            for (x, y) in pairs do
              unless x == y do unless (match Kernel.isDefEq env' {} x y with | .ok true => true | _ => false) do
                e2 := false; IO.println s!"RECORDS NOT EQUAL {other? n}: not what the kernel makes of the block as our reader wrote it"
      | x => throwError "record {i}: {x}"
      for r in results do match r with | 0 => same := same + 1 | 1 => deq := deq + 1 | _ => bad := bad + 1
      return (nm, same, deq, bad, recs, rules, e2, isThm, blocks)
    let ((nm, s, q, b, r, u, e2, isThm, bl), m) ← act.run memo
    blocks := blocks + bl
    memo := m; same := same + s; deq := deq + q; bad := bad + b; recs := recs + r; rules := rules + u
    if q > 0 then changed := changed.push nm
    if e2 then added := added + 1 else no := no.push nm
    if isThm then thms := thms.insert nm
  let rs := (← IO.FS.lines roots).filter (·.length > 0)
  let found := rs.filter fun r => thms.contains (tbl.getD r .anonymous)
  IO.println s!"RECORDS {declsName}: {es.size} records, terms: {same} the same, {deq} equal for Lean's kernel only, {bad} NOT; recursors {recs}, rules {rules} against those the kernel makes; {added} records accepted as our reader wrote them, each given to the kernel, {blocks} blocks among them or refused; name clashes {clash}; roots that are theorems {found.size} of {rs.size}"
  let chg := rs.filter fun r => changed.contains (tbl.getD r .anonymous)
  IO.println s!"RECORDS rewritten records {changed.size}, roots among them {chg}"
  unless clash == 0 && bad == differ && no.toList == refused && es.size == added + refused.length do
    throwError "RECORDS FAIL {declsName}: refused {no}, wanted {refused}; not equal {bad}, wanted {differ}; name clashes {clash}"
  IO.println s!"RECORDS ok {declsName}: Lean's kernel accepts the export's {es.size} records, and all but these {refused.length} as our reader wrote them: {refused}; terms not equal: {bad}"

end RecordsInKernel
/-- A projection of a class with a universe parameter, written as the recursor. -/
def four : List Name := [`LT.lt, `Pow.pow, `NatPow.pow, `LE.le]

open Checker.Translate Fragment BoundedFragmentLink.PStar2 in
/-- `PUnit` with one term of its recursor's rule changed (`bvar 1` for `bvar 0`). -/
def badBlock : FDecl := .induct [{ c := { name := "PUnit", lparams := ["u"], type := (.sort (.param "u")) }, numParams := 0, numIndices := 0, ctors := ["PUnit.unit"] }]
    [{ c := { name := "PUnit.unit", lparams := ["u"], type := (.const "PUnit" [(.param "u")]) }, induct := "PUnit", numParams := 0, numFields := 0, cidx := (some 0), claimedInduct := (some "PUnit") }]
    [{ c := { name := "PUnit.rec", lparams := ["u_1", "u"], type := (.pi e451 (.pi e453 (.pi (.const "PUnit" [(.param "u")]) e68))) }, numParams := 0, numMotives := 1, numMinors := 1, numIndices := 0, k := false, rules := [{ ctor := "PUnit.unit", nfields := 0, rhs := (.lam e451 (.lam e453 (.bvar 1))) }] }]

run_cmd Lean.Elab.Command.liftCoreM do
  let some d ← IO.getEnv "EXPORTS" | throwError "EXPORTS: the folder of star2.ndjson and star54.ndjson"
  let roots := "../../subjects/principia-11.0.0-8d0f35b/"
  RecordsInKernel.go s!"{d}/star2.ndjson" ``BoundedFragmentLink.PStar2.decls (roots ++ "star2.roots") four
  RecordsInKernel.go s!"{d}/star54.ndjson" ``BoundedFragmentLink.PStar54.decls (roots ++ "star54.roots") (four ++ [`List.hasDecEq._f])
  -- a control: the list with a changed statement of ✱2·12 (`GoodPStar2.lean`): one term differs, and the kernel refuses that record as well
  RecordsInKernel.go s!"{d}/star2.ndjson" `withStatement (roots ++ "star2.roots") (four ++ [`PM.t2_12]) 1
  -- a control for the blocks: a changed rule of a recursor differs from the export's, and is not the one that the kernel makes of the block
  KernelAcceptanceLinkTests.alteredList `withBlock ``BoundedFragmentLink.PStar2.decls ``BoundedFragmentLink.PStar2.d18 ``badBlock
  RecordsInKernel.go s!"{d}/star2.ndjson" `withBlock (roots ++ "star2.roots") [`LT.lt, `Pow.pow, `NatPow.pow, `PUnit, `LE.le] 1
  -- a control for the export's own recursors: the first rule of `List.rec` gets the right side of the second
  let text ← IO.FS.readFile s!"{d}/star2.ndjson"
  let changed := text.replace "\"rules\":[{\"ctor\":4,\"nfields\":0,\"rhs\":39}," "\"rules\":[{\"ctor\":4,\"nfields\":0,\"rhs\":55},"
  if changed == text then throwError "RECORDS-CONTROL FAIL: the rule is not there"
  IO.FS.writeFile s!"{d}/star2-changed.ndjson" changed
  let said ← try RecordsInKernel.go s!"{d}/star2-changed.ndjson" ``BoundedFragmentLink.PStar2.decls (roots ++ "star2.roots") four; pure "nothing" catch e => e.toMessageData.toString
  unless said == "List.rec: the export's rule for List.nil is not the kernel's" do throwError "RECORDS-CONTROL FAIL: {said.take 300}"
  IO.println s!"RECORDS ok, the control: {said}"
