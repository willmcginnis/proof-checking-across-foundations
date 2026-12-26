/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance.
-/
import KernelAcceptance.RunFile
import ProvedCore.AxiomReader
import KernelAcceptance.RulesCensus

/-!
# An export read into definitions

`#read_file "PATH" into N` reads a lean4export file with proved-core's reader, the function `proved-core verify` reads every file with (`ProvedCore.Reader.readFileA`), and defines
`N.r0`, `N.r1`, … (a declaration, or an axiom's constant, or the quotient constants) and `N.recs : List Rec`, the records in file order, with every shared part of a term shared; for a file
of declarations alone also `N.decls : List FDecl` and `N.recs_eq : N.recs = N.decls.map Rec.decl`. It is for
files whose declarations are too large to be written out as Lean source. **What the theorems say is about `N.recs`; that it is the reading of the file is the reader's doing, and
nothing here proves it.** The file's sha256 is for the caller to compare.
-/

set_option autoImplicit false

namespace KernelAcceptance.Producer

open Lean Elab Command Checker.Translate

def optE (ty : LE) (e : Option LE) : LE :=
  match e with
  | none => mkApp (mkConst ``Option.none [0]) ty
  | some e => mkApp2 (mkConst ``Option.some [0]) ty e
def bE (b : Bool) : LE := if b then mkConst ``true else mkConst ``false

def constE (c : FConst) : M LE := return mkApp3 (mkConst ``FConst.mk) (str c.name) (strsE c.lparams) (← L (← ofShared c.type))

def declE : FDecl → M LE
  | .defn c v => return mkApp2 (mkConst ``FDecl.defn) (← constE c) (← L (← ofShared v))
  | .thm c v => return mkApp2 (mkConst ``FDecl.thm) (← constE c) (← L (← ofShared v))
  | .induct ts cs rs => do
    let ts ← ts.mapM fun t => return mkApp4 (mkConst ``FIndType.mk) (← constE t.c) (nat t.numParams) (nat t.numIndices) (strsE t.ctors)
    let cs ← cs.mapM fun t => do
      let i := optE (mkConst ``Nat) (t.cidx.map nat)
      let c := optE (mkConst ``String) (t.claimedInduct.map str)
      return mkApp6 (mkConst ``FCtor.mk) (← constE t.c) (str t.induct) (nat t.numParams) (nat t.numFields) i c
    let rs ← rs.mapM fun t => do
      let rules ← t.rules.mapM fun r => return mkApp3 (mkConst ``FRule.mk) (str r.ctor) (nat r.nfields) (← L (← ofShared r.rhs))
      let rs := listE (mkConst ``FRule) rules
      return mkApp7 (mkConst ``FRec.mk) (← constE t.c) (nat t.numParams) (nat t.numMotives) (nat t.numMinors) (nat t.numIndices) (bE t.k) rs
    return mkApp3 (mkConst ``FDecl.induct) (listE (mkConst ``FIndType) ts) (listE (mkConst ``FCtor) cs) (listE (mkConst ``FRec) rs)

syntax (name := readFileCmd) "#read_file " str &" into " ident : command
@[command_elab readFileCmd] def elabRead : CommandElab := fun stx => liftCoreM do
  let ns := stx[3].getId
  let _ns : Ns := ⟨ns⟩
  let path := stx[1].isStrLit?.getD ""
  let t0 ← IO.monoMsNow
  let r ← match ← ProvedCore.Reader.readFileA path with
    | .ok r => pure r
    | .error o => throwError "{o.lines}"
  let tr ← match r.tr with
    | .ok t => pure t
    | .error f => throwError "the reader's rewrite failed: {f.msg}"
  let recs := ProvedCore.Reader.toRecs r.marks tr.decls.toList
  let t1 ← IO.monoMsNow
  let go : M Unit := do
    modify fun s => { s with shared := true }
    let rT := mkConst ``ProvedCore.Rec
    let mut out : Array LE := #[]
    let mut i := 0
    for r in recs do
      let n := thmName "r" i
      let (con, ty, v) ← match r with
        | .decl d => pure (``ProvedCore.Rec.decl, mkConst ``FDecl, ← declE d)
        | .ax c => pure (``ProvedCore.Rec.ax, mkConst ``FConst, ← constE c)
        | .quot cs => pure (``ProvedCore.Rec.quot, mkApp (mkConst ``List [0]) (mkConst ``FConst), listE (mkConst ``FConst) (← cs.mapM constE))
      addDef n ty v
      out := out.push (mkApp (mkConst con) (mkConst n))
      i := i + 1
    addDef (ns ++ `recs) (mkApp (mkConst ``List [0]) rT) (listE rT out.toList)
    -- a file of declarations alone: the same list as declarations, `N.decls`, and `N.recs_eq : N.recs = N.decls.map Rec.decl`
    if recs.all (fun | .decl _ => true | _ => false) then
      let dT := mkConst ``FDecl
      let ds := ns ++ `decls
      addDef ds (mkApp (mkConst ``List [0]) dT) (listE dT (out.toList.map (·.appArg!)))
      let lT := mkApp (mkConst ``List [0]) rT
      let rhs := mkApp4 (mkConst ``List.map [0, 0]) dT rT (mkConst ``ProvedCore.Rec.decl) (mkConst ds)
      addThm (ns ++ `recs_eq) (eqE lT (mkConst (ns ++ `recs)) rhs) (reflE lT (mkConst (ns ++ `recs)))
    IO.println s!"READ {path}: {recs.length} records ({(recs.filter fun | .ax _ => true | _ => false).length} axioms, {(recs.filter ProvedCore.Rec.isQuot).length} of quotient constants), {tr.rewritten} projections rewritten, {(← get).nodes.size} terms, reading {t1 - t0} ms, writing {(← IO.monoMsNow) - t1} ms"
  let ((), _) ← go.run {}

/-! ## The level check -/

deriving instance ToExpr for BoundedFragment.HashTrie

def pairT : LE := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``String) (mkApp (mkConst ``List [0]) (mkConst ``Nat))
def trieT : LE := mkApp (mkConst ``BoundedFragment.HashTrie) pairT

syntax (name := levelPairs) "#level_pairs " ident &" into " ident : command
/-- `#level_pairs recs into N`: `N.A`, the pairs of a constant and its level values that the file reaches from level values 0 (proved-core's search), `N.T`, their search tree, and
`N.trie : censusTrie N.A = N.T`. -/
@[command_elab levelPairs] def elabLevelPairs : CommandElab := fun stx => liftCoreM do
  let ns := stx[3].getId
  let _ns : Ns := ⟨ns⟩
  let f ← readFile (← resolveGlobalConstNoOverload stx[1])
  let t0 ← IO.monoMsNow
  let ds := ProvedCore.fileDeclsA f.recs.toList
  let A := ProvedCore.LevelSearch.pairs 2000000000 ds (ProvedCore.LevelSearch.sums ds)
  if A.isEmpty then throwError "the search for the level values did not end"
  let bound := (List.range 9).find? fun N => ProvedCore.firstBoundFast [N] ds 2000000000 == some N
  addDef (ns ++ `A) (mkApp (mkConst ``List [0]) pairT) (toExpr A)
  addDef (ns ++ `T) trieT (toExpr (BoundedFragment.censusTrie A))
  let t1 ← IO.monoMsNow
  IO.println s!"LEVELS {A.length} pairs, the smallest bound {bound}, {t1 - t0} ms"
  (← IO.getStdout).flush
  addThm (ns ++ `trie) (eqE trieT (mkApp (mkConst ``BoundedFragment.censusTrie) (mkConst (ns ++ `A))) (mkConst (ns ++ `T))) (reflE trieT (mkConst (ns ++ `T)))
  IO.println s!"LEVELS the tree in the kernel {(← IO.monoMsNow) - t1} ms"

/-- How many records one evaluation takes. -/
def levelStep : Nat := 25

/-- The records `i` to `i + levelStep` as a list. -/
def levelChunk (es : Array LE) (i : Nat) : LE := listE (mkConst ``ProvedCore.Rec) (es.extract i (i + levelStep)).toList

syntax (name := checkLevels) "#check_levels " ident &" bound " num &" from " num &" to " num &" into " ident : command
/-- `#check_levels recs bound N from a to b into NS`: `NS.level i` for each multiple `i` of 25 with `a ≤ i < b`: the level check of the 25 records from `i` on, evaluated by Lean's kernel. -/
@[command_elab checkLevels] def elabCheckLevels : CommandElab := fun stx => liftCoreM do
  let ns := stx[9].getId
  let _ns : Ns := ⟨ns⟩
  let some (.defnInfo dv) := (← getEnv).find? (← resolveGlobalConstNoOverload stx[1]) | throwError "not a definition"
  let es := (listElems dv.value).toArray
  let N := stx[3].isNatLit?.getD 0; let lo := stx[5].isNatLit?.getD 0; let hi := min (stx[7].isNatLit?.getD 0) es.size
  let t0 ← IO.monoMsNow
  let mut slow : Array (Nat × Nat) := #[]
  for i in [lo:hi] do
    if i % levelStep != 0 then continue
    let t ← IO.monoMsNow
    let dT := mkConst ``Fragment.Decl
    let p := mkApp2 (mkConst ``declLevels) (nat N) (mkConst (ns ++ `T))
    addThm (thmName "level" i) (isTrue' (mkApp3 (mkConst ``List.all [0]) dT (mkApp (mkConst ``ProvedCore.fileDeclsA) (levelChunk es i)) p)) reflTrue
    slow := slow.push ((← IO.monoMsNow) - t, i)
  let s := slow.qsort fun a b => a.1 > b.1
  IO.println s!"LEVELS checked records {lo} to {hi} at the bound {N}: {(← IO.monoMsNow) - t0} ms; slowest {s.toList.take 5}"

syntax (name := assembleLevels) "#assemble_levels " ident &" bound " num &" into " ident : command
/-- `NS.levels : Levels N NS.T recs`. -/
@[command_elab assembleLevels] def elabAssembleLevels : CommandElab := fun stx => liftCoreM do
  let ns := stx[5].getId
  let _ns : Ns := ⟨ns⟩
  let recs ← resolveGlobalConstNoOverload stx[1]
  let some (.defnInfo dv) := (← getEnv).find? recs | throwError "not a definition"
  let es := (listElems dv.value).toArray
  let N := nat (stx[3].isNatLit?.getD 0)
  let T := mkConst (ns ++ `T)
  let rT := mkConst ``ProvedCore.Rec
  let lT := mkApp (mkConst ``List [0]) rT
  let ty (l : LE) : LE := mkApp3 (mkConst ``Levels) N T l
  let chunks := (es.size + levelStep - 1) / levelStep
  addDef (thmName "ltl" chunks) lT (mkApp (mkConst ``List.nil [0]) rT)
  addThm (thmName "levelsFrom" chunks) (ty (mkConst (thmName "ltl" chunks))) (mkApp2 (mkConst ``Levels.nil) N T)
  for j in [0:chunks] do
    let c := chunks - 1 - j
    let i := c * levelStep
    let t := mkConst (thmName "ltl" (c + 1))
    addDef (thmName "ltl" c) lT ((es.extract i (i + levelStep)).foldr (fun e l => mkApp3 (mkConst ``List.cons [0]) rT e l) t)
    addThm (thmName "levelsFrom" c) (ty (mkConst (thmName "ltl" c)))
      (mkApp6 (mkConst ``Levels.front) N T (levelChunk es i) t (mkConst (thmName "level" i)) (mkConst (thmName "levelsFrom" (c + 1))))
  addThm (ns ++ `levels) (ty (mkConst recs)) (mkConst (thmName "levelsFrom" 0))

end KernelAcceptance.Producer
