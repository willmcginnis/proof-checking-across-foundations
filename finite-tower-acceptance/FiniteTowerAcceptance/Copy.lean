/-
SPDX-License-Identifier: MIT OR Apache-2.0
The command writes proof terms. All definitions and theorems go through the kernel.
-/
import FiniteTowerAcceptance.CopyRules
import KernelAcceptance.RunFile

set_option autoImplicit false

namespace FiniteTowerAcceptance.CopyProducer

open Lean Elab Command Checker.Translate KernelAcceptance.Producer FiniteTower CopyRules

def listTy (ty : LE) := mkApp (mkConst ``List [0]) ty

def valsE (vs : List Nat) := listE (mkConst ``Nat) (vs.map nat)
def boolE (b : Bool) := mkConst (if b then ``true else ``false)

def copiedE (c : Copied) : LE :=
  mkApp4 (mkConst ``Copied.mk) (str c.new) (str c.old) (valsE c.vals) (boolE c.elim)

def decodeCopies (s : String) : Except String (List Copied) := do
  let rows ← (← Json.parse s).getObjValAs? (Array Json) "copies"
  rows.toList.mapM fun row => do
    let #[n, o, vs, e] ← row.getArr? | throw "expected [new, old, [numbers], elim]"
    return ⟨← fromJson? n, ← fromJson? o, ← fromJson? vs, ← fromJson? e⟩

syntax (name := readCopies) "#read_copies " str &" into " ident : command

@[command_elab readCopies] def elabReadCopies : CommandElab := fun stx => liftCoreM do
  let start ← IO.monoMsNow
  let path := stx[1].isStrLit?.getD ""
  let name := stx[3].getId
  let rows ← match decodeCopies (← IO.FS.readFile path) with
    | .ok rows => pure rows
    | .error msg => throwError "{path}: {msg}"
  let ty := mkConst ``Copied
  addAndCompile (.defnDecl {
    name, levelParams := [], type := listTy ty, value := listE ty (rows.map copiedE),
    hints := .abbrev, safety := .safe })
  IO.println s!"READ COPIES {path}: {rows.length} terms, {(← IO.monoMsNow) - start} ms"

-- The tree and the lookup facts are independent of the declaration using them.
partial def makeTree (a : Array (Nat × LE)) (lo hi : Nat) : LE :=
  if lo ≥ hi then mkConst ``Table.leaf
  else
    let m := (lo + hi) / 2
    mkApp4 (mkConst ``Table.node) (nat a[m]!.1) a[m]!.2 (makeTree a lo m) (makeTree a (m + 1) hi)

abbrev Entries := Std.HashMap String (Copied × LE)

-- Only these failures count towards a program control. Kernel failures
-- carry the separate tag set by Producer.submit.
def refusal : Name := `FiniteTowerAcceptance.notACopy

def reject {α : Type} (why : String) : CoreM α := do
  throw (.error (← getRef) (.tagged refusal m!"{why}"))

variable [Ns]

def K : LE := mkConst (Ns.ns ++ `K)

def install (cs : List Copied) : CoreM Entries := do
  let names := cs.map (·.new)
  unless (Std.HashSet.ofList names).size == names.length do reject "duplicate new name in the copies"
  let some b := findKey names keyModulus 100 131 | throwError "no distinct numeric keys"
  let pairs := cs.toArray.map fun c => (KernelAcceptance.nkey b keyModulus c.new, copiedE c)
  let a := pairs.qsort fun x y => x.1 < y.1
  let table := Ns.ns ++ `table
  addDef table (mkConst ``Table) (makeTree a 0 a.size)
  let t := mkConst table
  let base := nat b
  let p := nat keyModulus
  addDef (Ns.ns ++ `K) (mkConst ``Copies) (mkApp3 (mkConst ``witness) base p t)
  let mut entries : Entries := {}
  for c in cs, (k, v) in pairs, i in [:cs.length] do
    let n := thmName "entry" i
    let x := str c.old
    let y := str c.new
    let vs := valsE c.vals
    let e := boolE c.elim
    let hk := mkApp7 (mkConst ``KernelAcceptance.nkey_eq) base p y (toExpr c.new.toList) (nat k)
      (reflE (mkConst ``String) y) (lenRefl k)
    let pf := mkAppN (mkConst ``entry) #[base, p, t, x, y, vs, e, nat k, hk, reflE (mkConst ``Copied) v]
    addThm n (mkApp5 (mkConst ``Entry) K x y vs e) pf
    entries := entries.insert c.new (c, mkConst n)
  return entries

structure Config where
  entries : Entries
  lieSort : Bool
  lieUse : Bool

structure Scope extends Config where
  φ : String → Nat
  φE : LE
  vs : List Nat

structure Cache where
  proofs : Std.HashMap (LE × Nat × Nat) LE := {}

abbrev Build := StateRefT Cache M

def lookup (cfg : Config) (name : String) : CoreM (Copied × LE) := do
  let some r := cfg.entries[name]? | reject s!"no copy information for {name}"
  return r

def checkEntry (ctx : Scope) (c d : String) (elim : Bool) : CoreM LE := do
  let (x, h) ← lookup ctx.toConfig d
  unless x.old == c && x.vals == ctx.vs && x.elim == elim do
    reject s!"{d} does not copy {c} at {ctx.vs} with elim={elim}"
  return h

def levelProof (ctx : Scope) (u v : FL) (lie : Bool) : M LE := do
  let a ← lv u
  let b ← lv v
  let ty := mkApp3 (mkConst ``SameProp) ctx.φE a b
  if let some pf := (← get).aux[ty]? then return pf
  unless lie || sameProp ctx.φ u v do reject s!"Prop status changed from {repr u} to {repr v}"
  byEval ty (mkApp4 (mkConst ``sameProp_ok) ctx.φE a b reflTrue)

def useProof (ctx : Scope) (c d : String) (ls ms : List FL) : M LE := do
  let (x, h) ← lookup ctx.toConfig d
  unless x.old == c do reject s!"{d} copies {x.old} instead of {c}"
  let vs := valsE x.vals
  let hv := reflE (listTy (mkConst ``Nat)) vs
  let tail := if x.elim then ls.tail else ls
  unless ctx.lieUse || tail.map (Fragment.Level.eval ctx.φ) == x.vals do
    reject s!"{d} used at the wrong levels for {c}, expected {x.vals}"
  let args := #[K, ctx.φE, str c, str d, vs, ← lvs tail]
  match x.elim, ls, ms with
  | true, u :: _, [v] =>
    let hp ← levelProof ctx u v (ctx.lieUse || ctx.lieSort)
    return mkAppN (mkConst ``elimUse) (args ++ #[← lv u, ← lv v, h, hv, hp])
  | false, _, [] => return mkAppN (mkConst ``ordinaryUse) (args ++ #[h, hv])
  | _, _, _ =>
    unless ctx.lieUse do reject s!"wrong number of levels at {d}"
    return mkAppN (mkConst ``ordinaryUse) (args ++ #[h, hv])

-- The level valuation is the only context needed under a binder.
partial def exprProof (ctx : Scope) (a b : Nat) : Build LE := do
  let φ := ctx.φE
  let key := (φ, a, b)
  if let some pf := (← get).proofs[key]? then return pf
  let binary (rule : Name) (f g x y : Nat) : Build LE := do
    return mkAppN (mkConst rule) #[K, φ, ← L f, ← L g, ← L x, ← L y, ← exprProof ctx f g, ← exprProof ctx x y]
  let pf ← match ← nd a, ← nd b with
    | .bvar i, .bvar j => do
      unless i == j do reject s!"bound variable {i} changed to {j}"
      pure (mkApp3 (mkConst ``ExprCopy.bvar) K φ (nat i))
    | .sort u, .sort v => do
      pure (mkApp5 (mkConst ``ExprCopy.sort) K φ (← lv u) (← lv v) (← levelProof ctx u v ctx.lieSort))
    | .const c ls, .const d ms => useProof ctx c d ls ms
    | .app f x, .app g y => binary ``ExprCopy.app f g x y
    | .lam f x, .lam g y => binary ``ExprCopy.lam f g x y
    | .pi f x, .pi g y => binary ``ExprCopy.pi f g x y
    | .letE t x f, .letE u y g => do
      pure (mkAppN (mkConst ``ExprCopy.letE) #[K, φ, ← L t, ← L u, ← L x, ← L y, ← L f, ← L g,
        ← exprProof ctx t u, ← exprProof ctx x y, ← exprProof ctx f g])
    | _, _ => reject s!"expression shapes differ at terms {a} and {b}"
  modify fun s => { s with proofs := s.proofs.insert key pf }
  return pf

-- Quote the fields of a block through the same hash-consing table as
-- definition bodies. A recursive ToExpr on an entire block would lose sharing.
def termE (e : FE) : M LE := do L (← ofShared e)

def termsE (es : List FE) : M LE := do
  return listE (mkConst ``Fragment.Expr) (← es.mapM termE)

def fieldE : Fragment.Field → M LE
  | .ordinary a => return mkApp (mkConst ``Fragment.Field.ordinary) (← termE a)
  | .reflexive t es => return mkApp2 (mkConst ``Fragment.Field.reflexive) (← termsE t) (← termsE es)
  | .container => reject "nested field"

def ctorE (c : Fragment.CtorSpec) : M LE := do
  let fields := listE (mkConst ``Fragment.Field) (← c.fields.mapM fieldE)
  return mkApp3 (mkConst ``Fragment.CtorSpec.mk) (str c.name) fields (← termsE c.idx)

def specE (s : Fragment.IndSpec) : M LE := do
  unless s.nest.isNone do reject s!"nested block {s.name}"
  let cs := listE (mkConst ``Fragment.CtorSpec) (← s.ctors.mapM ctorE)
  let base := mkAppN (mkConst ``Fragment.IndBase.mk) #[str s.name, strsE s.lparams, ← termsE s.params,
    ← termsE s.indices, ← lv s.sort, cs, str s.recName, boolE s.large, str s.elim]
  return mkApp (mkConst ``Fragment.IndBase.spec) base

def consE (ty x xs : LE) := mkApp3 (mkConst ``List.cons [0]) ty x xs

def eachProof {α : Type} (ty rel : LE) (quoteItem : α → M LE) (prove : α → α → Build LE) (xs ys : List α) : Build LE := do
  unless xs.length == ys.length do reject "different lengths in an inductive block"
  let mut as := listE ty []
  let mut bs := listE ty []
  let mut pf := mkApp2 (mkConst ``eachNil) ty rel
  for x in xs.reverse, y in ys.reverse do
    let a ← quoteItem x
    let b ← quoteItem y
    pf := mkAppN (mkConst ``eachCons) #[ty, rel, a, b, as, bs, ← prove x y, pf]
    as := consE ty a as
    bs := consE ty b bs
  return pf

def termProof (ctx : Scope) (a b : FE) : Build LE := do
  exprProof ctx (← ofShared a) (← ofShared b)

def termsProof (ctx : Scope) : List FE → List FE → Build LE :=
  eachProof (mkConst ``Fragment.Expr) (mkApp2 (mkConst ``ExprCopy) K ctx.φE) termE (termProof ctx)

def fieldProof (ctx : Scope) : Fragment.Field → Fragment.Field → Build LE
  | .ordinary a, .ordinary b => termProof ctx a b
  | .reflexive t xs, .reflexive u ys => do
    return mkAppN (mkConst ``CopyRules.reflexive) #[K, ctx.φE, ← termsE t, ← termsE u, ← termsE xs, ← termsE ys,
      ← termsProof ctx t u, ← termsProof ctx xs ys]
  | _, _ => reject "different field kinds or a nested field"

def ctorProof (ctx : Scope) (a b : Fragment.CtorSpec) : Build LE := do
  let h ← checkEntry ctx a.name b.name false
  let rel := mkApp2 (mkConst ``FieldCopy) K ctx.φE
  let hf ← eachProof (mkConst ``Fragment.Field) rel fieldE (fieldProof ctx) a.fields b.fields
  return mkAppN (mkConst ``ctor) #[K, ctx.φE, valsE ctx.vs, ← ctorE a, ← ctorE b, h, hf, ← termsProof ctx a.idx b.idx]

def blockProof (ctx : Scope) (s t : Fragment.IndSpec) (h : LE) : Build LE := do
  unless s.large == t.large do reject s!"elimination changed at {s.name}"
  let hr ← checkEntry ctx s.recName t.recName s.large
  let hs ← levelProof ctx s.sort t.sort ctx.lieSort
  let hp ← termsProof ctx s.params t.params
  let hi ← termsProof ctx s.indices t.indices
  let rel := mkApp3 (mkConst ``CtorCopy) K ctx.φE (valsE ctx.vs)
  let hc ← eachProof (mkConst ``Fragment.CtorSpec) rel ctorE (ctorProof ctx) s.ctors t.ctors
  applyRefl ``block #[K, ← specE s, ← specE t, valsE ctx.vs, h, hr, none, none, none, none, none, hs, hp, hi, hc]

structure Record where
  name : String
  ps : List String
  decl : Fragment.Decl
  source : LE

instance : Inhabited Record := ⟨⟨"", [], .hole "" [] (.bvar 0), default⟩⟩

def record (f : FDecl) (e : LE) : CoreM Record := do
  let [d] := ProvedCore.toDecls f .accepted | reject "cannot read a single declaration from the block"
  match d with
  | .defn n ci | .thm n ci _ => return ⟨n, ci.lparams, d, e⟩
  | .ind s => return ⟨s.name, s.lparams, d, e⟩
  | .hole .. => reject "unexpected hole in an accepted file"

def declTerm : Fragment.Decl → M LE
  | .defn n ci => do
    let .defn v := ci.kind | reject "definition without a value"
    let k := mkApp (mkConst ``Fragment.ConstKind.defn) (← termE v)
    let c := mkApp3 (mkConst ``Fragment.ConstInfo.mk) (strsE ci.lparams) (← termE ci.type) k
    return mkApp2 (mkConst ``Fragment.Decl.defn) (str n) c
  | .thm n ci v => do
    let c := mkApp3 (mkConst ``Fragment.ConstInfo.mk) (strsE ci.lparams) (← termE ci.type) (mkConst ``Fragment.ConstKind.assumed)
    return mkApp3 (mkConst ``Fragment.Decl.thm) (str n) c (← termE v)
  | .ind s => return mkApp (mkConst ``Fragment.Decl.ind) (← specE s)
  | .hole .. => reject "unexpected hole in an accepted file"

def declProof (cfg : Config) (a b : Record) (hint : Copied) (h : LE) : Build LE := do
  unless !hint.elim && b.ps.isEmpty && hint.vals.length == a.ps.length do
    reject s!"invalid level parameters or elimination flag for {b.name}"
  let ps := strsE a.ps
  let vs := valsE hint.vals
  let ctx : Scope := ⟨cfg, Fragment.valOf a.ps hint.vals, mkApp2 (mkConst ``Fragment.valOf) ps vs, hint.vals⟩
  let simple (rule : Name) (A B x y : FE) : Build LE := do
    let ht ← termProof ctx A B
    let hv ← termProof ctx x y
    return mkAppN (mkConst rule) #[K, str a.name, str b.name, ps, vs, ← termE A, ← termE B,
      ← termE x, ← termE y, h, lenRefl a.ps.length, ht, hv]
  match a.decl, b.decl with
  | .defn _ ci, .defn _ cj =>
    let .defn x := ci.kind | reject "old definition without a value"
    let .defn y := cj.kind | reject "new definition without a value"
    simple ``definitionCopy ci.type cj.type x y
  | .thm _ ci x, .thm _ cj y => simple ``theoremCopy ci.type cj.type x y
  | .ind s, .ind t => blockProof ctx s t h
  | _, _ => reject s!"declaration kind changed at {b.name}"

def dTy := mkConst ``Fragment.Decl
def fTy := mkConst ``FDecl

structure Side where
  ds : Array Record
  terms : Array LE
  tails : Array LE
  members : Array LE
  link : LE

-- Use small names for the translated records. Each large comparison with
-- the source happens only in the corresponding translation equation.
def linkFile (tag : String) (file : LE) (ds : Array Record) : M Side := do
  let mut terms := #[]
  for d in ds, i in [:ds.size] do
    let n := thmName tag i
    addDef n dTy (← declTerm d.decl)
    let lhs := mkApp2 (mkConst ``ProvedCore.toDecls) d.source (mkConst ``ProvedCore.Outcome.accepted)
    let rhs := listE dTy [mkConst n]
    addThm (thmName (tag ++ "Eq") i) (eqE (listTy dTy) lhs rhs) (reflE (listTy dTy) rhs)
    terms := terms.push (mkConst n)
  let mut fs := listE fTy []
  let mut xs := listE dTy []
  let mut tails := #[xs]
  let mut link := mkConst ``fileNil
  for j in [:ds.size] do
    let i := ds.size - 1 - j
    let f := ds[i]!.source
    let d := terms[i]!
    let eq := mkConst (thmName (tag ++ "Eq") i)
    link := mkApp6 (mkConst ``fileCons) f fs d xs eq link
    fs := consE fTy f fs
    xs := consE dTy d xs
    tails := tails.push xs
  let n := Name.str Ns.ns (tag ++ "File")
  addThm n (eqE (listTy dTy) (mkApp (mkConst ``fileOf) file) xs) link
  tails := tails.reverse
  let mut inc := mkApp (mkConst ``insideSelf) xs
  let mut members := #[]
  for d in terms, i in [:terms.size] do
    let tail := tails[i+1]!
    members := members.push (mkApp4 (mkConst ``insideHead) d tail xs inc)
    inc := mkApp4 (mkConst ``insideTail) d tail xs inc
  return ⟨ds, terms, tails, members, mkConst n⟩

-- A witness for each source index is an index on the other side and the copy theorem.
def cover (r : LE) (a b : Side) (pairs : Array (Nat × LE)) : LE := Id.run do
  let ys := b.tails[0]!
  let mut pf := mkApp2 (mkConst ``coveredNil) r ys
  for j in [:a.ds.size] do
    let i := a.ds.size - 1 - j
    let (k, h) := pairs[i]!
    pf := mkAppN (mkConst ``coveredCons) #[r, a.terms[i]!, b.terms[k]!, a.tails[i+1]!, ys, b.members[k]!, h, pf]
  return pf

def produce (cfg : Config) (old new : LE) (as bs : Array Record) : Build Unit := do
  let a ← linkFile "old" old as
  let b ← if old == new then pure a else linkFile "new" new bs
  let mut origins : Std.HashMap String Nat := {}
  for d in as, i in [:as.size] do
    if origins.contains d.name then reject s!"duplicate old declaration {d.name}"
    origins := origins.insert d.name i
  let mut forward : Std.HashMap Nat (Nat × LE) := {}
  let mut back := #[]
  for y in bs, j in [:bs.size] do
    let (hint, h) ← lookup cfg y.name
    let some i := origins[hint.old]? | reject s!"no original declaration {hint.old} for {y.name}"
    let pf ← declProof cfg as[i]! y hint h
    let n := thmName "copy" j
    addThm n (mkApp3 (mkConst ``DeclCopy) K a.terms[i]! b.terms[j]!) pf
    back := back.push (i, mkConst n)
    forward := forward.insert i (j, mkConst n)
  let mut front := #[]
  for d in as, i in [:as.size] do
    let some p := forward[i]? | reject s!"no copy of {d.name}"
    front := front.push p
  let hb := cover (mkApp (mkConst ``backward) K) b a back
  let hf := cover (mkApp (mkConst ``DeclCopy) K) a b front
  let pf := mkAppN (mkConst ``finish) #[K, old, new, a.tails[0]!, b.tails[0]!, a.link, b.link, hb, hf]
  let ty := mkApp2 (mkConst ``Relabels) (mkApp (mkConst ``fileOf) old) (mkApp (mkConst ``fileOf) new)
  addThm (Ns.ns ++ `relabels) ty pf

-- Type-check the inputs before asking the interpreter for their values.
def input (n : Name) (ty : LE) : CoreM DefinitionVal := do
  let dv ← getConstInfoDefn n
  unless dv.levelParams.isEmpty && (← (Meta.isDefEq dv.type (listTy ty)).run') do
    throwError "{n} should have type List {ty}"
  return dv

unsafe def evalHintsImpl (n : Name) : CoreM (List Copied) := do
  let _ ← input n (mkConst ``Copied)
  match (← getEnv).evalConst (List Copied) (← getOptions) n with
  | .ok cs => return cs
  | .error e => throwError e

@[implemented_by evalHintsImpl] opaque evalHints (n : Name) : CoreM (List Copied)

-- Reduce only the list spine, leaving each source record intact.
def elements (value : LE) : MetaM (Array LE) := do
  let mut xs := #[]
  let mut tail := value
  repeat
    let e ← Meta.whnf tail
    if e.isAppOfArity ``List.nil 1 then break
    unless e.isAppOfArity ``List.cons 3 do throwError "cannot expose the declaration list"
    xs := xs.push (e.getArg! 1)
    tail := e.getArg! 2
  return xs

def readRecords (n : Name) : CoreM (Array Record) := do
  let dv ← input n fTy
  let es ← (elements dv.value).run'
  -- #read_file writes shared, uncompiled definitions. Handwritten files may
  -- instead compute records with arbitrary Lean functions.
  let ds ← match dv.hints with
    | .abbrev =>
      try pure (← (es.mapM backDecl).run {}).1
      catch _ => pure (← evalDecls' n).toArray
    | _ => pure (← evalDecls' n).toArray
  unless ds.size == es.size do throwError "inconsistent length for {n}"
  (ds.zip es).mapM fun (f, e) => record f e

def controlResult (want : String) (ex : Exception) : CoreM String := do
  let msg := ex.toMessageData
  if want == "program" && msg.hasTag (· == refusal) then
    return "program refused: " ++ (← msg.toString).replace "\n" " "
  if want == "kernel" && msg.hasTag (· == kernelMark) then
    let why ← msg.toString
    if why.contains "(kernel) application type mismatch" || why.contains "(kernel) declaration type mismatch" then
      return "kernel refused: " ++ ((why.splitOn "\n").headD "")
  throw ex

def runCopies (old new hints : Name) (lie control : String) : CoreM Unit := do
  let start ← IO.monoMsNow
  let cs ← evalHints hints
  let go : M String := do
    try
      let as ← readRecords old
      let bs ← if old == new then pure as else readRecords new
      let entries ← install cs
      let cfg : Config := ⟨entries, lie == "sort", lie == "use"⟩
      let _ ← (produce cfg (mkConst old) (mkConst new) as bs).run {}
      if control != "" then throwError "expected a refusal by the {control}, but the proof checked"
      return s!"proved {bs.size} records"
    catch e => controlResult control e
  let (result, s) ← go.run { shared := true }
  IO.println s!"COPIES {old} -> {new}: {s.nodes.size} terms, {(← IO.monoMsNow) - start} ms, {result}"

syntax (name := towerCopies) "#tower_copies " ident ident " by " ident
  (&" lie" ident)? (&" control" ident)? (&" into" ident)? : command

@[command_elab towerCopies] def elabTowerCopies : CommandElab := fun stx => liftCoreM do
  let old ← resolveGlobalConstNoOverload stx[1]
  let new ← resolveGlobalConstNoOverload stx[2]
  let hints ← resolveGlobalConstNoOverload stx[4]
  let lie := if stx[5].isNone then "" else stx[5][1].getId.toString
  let control := if stx[6].isNone then "" else stx[6][1].getId.toString
  unless ["", "sort", "use"].contains lie do throwError "expected lie sort or lie use"
  unless ["", "program", "kernel"].contains control do throwError "expected control program or control kernel"
  if stx[7].isNone && control == "" then throwError "expected into NAME"
  let _ns : Ns := ⟨if stx[7].isNone then `FiniteTowerAcceptance.CopyControl else stx[7][1].getId⟩
  let go := runCopies old new hints lie control
  -- A control must see a type error at addDecl, before discarding the environment.
  withOptions (fun o => o.setBool `Elab.async false) do
    if control == "" then go else withoutModifyingEnv go

end FiniteTowerAcceptance.CopyProducer
