/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the small checker: the trusted core.
-/
import Fragment.Decl
import Checker.Translate
import Checker.Typing

/-!
# Inductive blocks: the specification, `IndOk`, and the file's records

A block is checked the fragment's way (`Decl.lean`): its
**specification** (`IndSpec`, `Spec.lean`) is read off the file, the
types of the type former, the constructors and the recursor and the
recursor's rules are **generated** from it by the fragment's own
functions (`IndSpec.indType`, `ctorType`, `recType`, `ruleType`,
`rules`), and the block is accepted when `IndOk` holds: its conjuncts
are checked here in their order, each typing premise by `infer` on the
generated term. What is stored is what the fragment stores
(`IndSpec.install`): `indInfo`, `ctorInfo`, `recInfo`.

**The specification comes from the constructors' types, never from the
records' flags.** The parameter count is the declaration's own
(`numParams`, as Lean's `add_inductive` takes it); the indices are the
type former's syntactic Π binders after the parameters; each field is
classified from its own domain, by Lean's positivity walk
(`check_positivity`): a domain that does not mention the type former is
ordinary, one that ends in the family at the block's levels and
parameter variables is recursive. The type record's `numIndices`,
`isRec`, `isReflexive` and `numNested` are never read here (Lean's
kernel never reads them either); the front door declines on the last
two, which only ever adds declines.

**The file's records are then compared with the generated ones**, as
Lean's export checker compares them (`checkPostponedConstructors`,
`checkPostponedRecursors`) and con-leche does (`ExportC.lean`,
`validateIndF`): the constructor records' `cidx`, `induct`,
`numParams`, `numFields`; the recursor record's name (`I.rec`), level
parameters, counts, K flag, type and rules. A mismatch is a reject.
The elimination level is Lean's choice (`elim_only_at_universe_zero`),
which is the fragment's admissibility condition read as an equation:
large exactly when the sort is never `Prop`, or the block has no
constructor, or one whose every field is a proposition or an index of
its result.

**What is declined, not rejected**: a mutual block, a block with other
than one recursor record (a nested block has more), a type former whose
type is not a syntactic Π telescope ending in a sort, a constructor
parameter whose domain differs syntactically from the type former's, a
field where the type former occurs under a head that reduction or
nesting might change, a reflexive field (in the fragment, not in this
checker), an index mentioning the type former, a field depending on an
earlier recursive field (`IndSpec.fieldNoRecDep`), a specification
larger than the caps. Where both a decline and a reject are found in the
constructors, the reject wins.
-/

namespace Checker.Induct

open Fragment
open Checker.Core
open Checker.Reduce
open Checker.Typing
open Checker.Translate (FIndType FCtor FRec)

/-- The caps on a specification: constructors, fields of one
constructor, and nodes (as trees) of all its expressions. -/
def ctorCap : Nat := 1000
def fieldCap : Nat := 1000
def specNodeCap : Nat := 200000

/-- `le` on levels, for a check whose failure rejects. -/
def levelLe (a b : Level) : CM Bool := decided (Checker.Level.leD a b)

/-- `eq` on levels, for a check whose failure rejects. -/
def levelEq (a b : Level) : CM Bool := decided (Checker.Level.eqD a b)

/-- Run `x`, raising a reject at once and returning any other failure. -/
def soft {α : Type} (x : CM α) : CM (Except Fail α) := do
  match ← attempt x with
  | .error (.reject m) => throw (.reject m)
  | r => pure r

/-! ## Reading the specification -/

/-- The syntactic Π telescope of a term: its binder domains, outermost
first, and its body. -/
def piTeleGo : Nat → Expr → CM (List Expr × Expr)
  | 0, _ => outOfDepth
  | d + 1, .pi A B => do
    tick
    let (ds, b) ← piTeleGo d B
    pure (A :: ds, b)
  | _ + 1, e => pure ([], e)

def piTele (e : Expr) : CM (List Expr × Expr) := piTeleGo termDepth e

def sortOfBody : Expr → Option Level
  | .sort u => some u
  | _ => none

/-- At the head of a field's domain that mentions the type former `I`,
after the syntactic Π binders `tele` (innermost first) and with `k`
earlier fields: the family `I` at the block's levels `lvls`, applied to
the parameter variables and then to index expressions that do not
mention `I`, is a recursive field (`Field.reflexive tele es`; Lean's
`is_valid_ind_app`). `I` at other levels, other parameters or another
argument count, or a bound variable's head, is an occurrence Lean's
kernel rejects (`check_positivity`; a bound variable's application does
not reduce, and is not nested). Any other head (another constant, a λ,
a `let`) is one that reduction or nesting might make valid: a decline. -/
def posHead (I : Name) (lvls : List Level) (nP nI k : Nat) (tele : List Expr) :
    Expr → List Expr → CM Field
  | .const c ls, args => do
    unless c == I do
      decline s!"a constructor field where {I} occurs inside an application of {c} (a nested occurrence, or one only reduction could remove)"
    unless ls == lvls && args.length == nP + nI do
      reject s!"a constructor field has an occurrence of {I} at other levels or with another number of arguments"
    unless ← synEqList (args.take nP) (Expr.varsAt (k + tele.length) nP) do
      reject s!"a constructor field has an occurrence of {I} at other parameters"
    for e in args.drop nP do
      if ← mentions I e then decline s!"a constructor field has {I} inside an index of {I}"
    unless tele.isEmpty do
      decline s!"a reflexive field (a function into {I}): in the fragment, not supported by this checker"
    pure (.reflexive tele (args.drop nP))
  | .bvar _, _ => reject s!"a constructor field has an occurrence of {I} in the arguments of a bound variable"
  | _, _ => decline s!"a constructor field where {I} occurs under a head that reduction might change"

/-- A field's domain that mentions `I`, walked through its syntactic Π
binders (Lean's `check_positivity`): a binder domain mentioning `I` is a
non-positive occurrence, which Lean's kernel rejects. -/
def posWalk (I : Name) (lvls : List Level) (nP nI k : Nat) : Nat → List Expr → Expr → CM Field
  | 0, _, _ => outOfDepth
  | d + 1, tele, .pi A B => do
    tick
    if ← mentions I A then reject s!"a constructor field has a non-positive occurrence of {I}"
    posWalk I lvls nP nI k d (A :: tele) B
  | _ + 1, tele, e => posHead I lvls nP nI k tele (spine e).1 (spine e).2

/-- A field's domain, with `k` earlier fields, as a field of the
fragment: ordinary when it does not mention `I`. -/
def classify (I : Name) (lvls : List Level) (nP nI k : Nat) (D : Expr) : CM Field := do
  if ← mentions I D then posWalk I lvls nP nI k termDepth [] D else pure (.ordinary D)

/-- A constructor's result, after all its syntactic Π binders
(`nF` fields after the parameters): `I` at the block's levels, applied
to the parameter variables and then to its index expressions (Lean's
`is_valid_ind_app`, on the unreduced body). -/
def resultIdx (I : Name) (lvls : List Level) (nP nI nF : Nat) : Expr → List Expr → CM (List Expr)
  | .const c ls, args => do
    unless c == I && ls == lvls && args.length == nP + nI do
      reject s!"a constructor's result is not {I} at its own levels with {nP + nI} arguments"
    unless ← synEqList (args.take nP) (Expr.varsAt nF nP) do
      reject s!"a constructor's result is not {I} at the block's parameters"
    for e in args.drop nP do
      if ← mentions I e then decline s!"a constructor's result has {I} inside an index"
    pure (args.drop nP)
  | _, _ => reject s!"a constructor's result is not {I} applied to arguments"

/-- A constructor record, read into the fragment's `CtorSpec`: its own
counts and claims checked against its type and its place in the block
(the record checks of Lean's export checker and con-leche), its
parameter domains the type former's, its result `I params idx`, its
fields classified. A reject found anywhere wins over a decline. -/
def ctorSpec (I : Name) (lvls : List Level) (formerParams : List Expr) (nP nI j : Nat)
    (cr : FCtor) : CM CtorSpec := do
  let cn := cr.c.name
  let (doms, body) ← piTele cr.c.type
  unless cr.numFields + nP == doms.length do
    reject s!"constructor {cn} declares {cr.numFields} fields at {nP} parameters; its type has {doms.length} binders"
  unless cr.numParams == nP do
    reject s!"constructor {cn} declares {cr.numParams} parameters; the block declares {nP}"
  if let some k := cr.cidx then
    unless k == j do reject s!"constructor {cn} declares cidx {k}; it is constructor {j} of {I}"
  if let some t := cr.claimedInduct then
    unless t == I do reject s!"constructor {cn} declares induct {t}; it is a constructor of {I}"
  let nF := doms.length - nP
  let mut pend : Option Fail := none
  match ← soft (synEqList (doms.take nP) formerParams) with
  | .ok true => pure ()
  | .ok false =>
    pend := some (.decline s!"constructor {cn}: a parameter's domain differs syntactically from {I}'s (Lean compares them by definitional equality; the fragment generates the constructor's type from the type former's)")
  | .error f => pend := some f
  let mut idx : List Expr := []
  match ← soft (resultIdx I lvls nP nI nF (spine body).1 (spine body).2) with
  | .ok i => idx := i
  | .error f => pend := pend <|> some f
  let mut fields : List Field := []
  for (D, k) in (doms.drop nP).zip (List.range nF) do
    match ← soft (classify I lvls nP nI k D) with
    | .ok f => fields := f :: fields
    | .error f =>
      pend := pend <|> some f
      fields := .ordinary D :: fields
  if let some f := pend then throw f
  pure ⟨cn, fields, idx⟩

/-- The recursor record's level parameters against the block's: the
block's own (elimination into `Prop` only), or one more in front, the
fresh elimination level (large elimination). -/
def elimOf (I : Name) (ps : List Name) (rps : List Name) : CM (Bool × Name) :=
  if rps == ps then pure (false, "")
  else match rps with
    | e :: rest => if rest == ps then pure (true, e)
      else reject s!"the recursor of {I} has level parameters that are neither {I}'s nor one more in front"
    | [] => reject s!"the recursor of {I} has level parameters that are neither {I}'s nor one more in front"

/-- **The block's specification** (`IndSpec`), read off its records: the
type former, its constructors in the type record's order, the
recursor's name and elimination level. The record counts the recursor
carries are checked against the block here (they are not part of the
specification). -/
def blockSpec (t : FIndType) (cs : List FCtor) (r : FRec) : CM IndSpec := do
  let I := t.c.name
  let ps := t.c.lparams
  let lvls : List Level := ps.map .param
  let nP := t.numParams
  let (doms, body) ← piTele t.c.type
  let some u := sortOfBody body |
    decline s!"{I}'s type is not a syntactic Π telescope ending in a sort (Lean's kernel would reduce it)"
  unless nP ≤ doms.length do
    reject s!"{I} declares {nP} parameters; its type has {doms.length} binders"
  let nI := doms.length - nP
  unless distinct t.ctors do reject s!"{I} lists a constructor twice"
  unless t.ctors.length == cs.length do
    reject s!"{I} lists {t.ctors.length} constructors and the block carries {cs.length} constructor records"
  unless t.ctors.length ≤ ctorCap do decline s!"{I} has more constructors than the checker's cap"
  unless r.numParams == nP do
    reject s!"recursor {r.c.name} declares {r.numParams} parameters; the block declares {nP}"
  unless r.numMotives == 1 do
    reject s!"recursor {r.c.name} declares {r.numMotives} motives; the block has one inductive type"
  unless r.numMinors == t.ctors.length do
    reject s!"recursor {r.c.name} declares {r.numMinors} minor premises; the block has {t.ctors.length} constructors"
  unless r.numIndices == nI do
    reject s!"recursor {r.c.name} declares {r.numIndices} indices; {I} has {nI} at {nP} parameters"
  let (large, elim) ← elimOf I ps r.c.lparams
  let mut pend : Option Fail := none
  let mut specs : Array CtorSpec := #[]
  for (cn, j) in t.ctors.zip (List.range t.ctors.length) do
    let some cr := cs.find? (·.c.name == cn) | reject s!"No such constructor {cn}"
    unless cr.c.lparams == ps do reject s!"constructor {cn}'s level parameters are not {I}'s"
    unless cr.numFields ≤ fieldCap do decline s!"constructor {cn} has more fields than the checker's cap"
    match ← soft (ctorSpec I lvls (doms.take nP) nP nI j cr) with
    | .ok s => specs := specs.push s
    | .error f => pend := pend <|> some f
  if let some f := pend then throw f
  pure { name := I, lparams := ps, params := (doms.take nP).reverse,
         indices := (doms.drop nP).reverse, sort := u, ctors := specs.toList,
         recName := r.c.name, large := large, elim := elim }

/-! ## `IndOk` -/

/-- `Expr.Scoped env ps k e` (`Decl.lean`): closed at `k`, every constant
stored, every level parameter declared. Each failure is one Lean's
kernel rejects when it types the declaration (a loose variable, an
unknown constant, an undeclared universe parameter). -/
def scopedOr (env : CEnv) (ps : List Name) (k : Nat) (e : Expr) (what : String) : CM Unit := do
  unless ← closedAt k e do reject s!"{what} has a bound variable with no binder"
  unless ← constsStored env e do reject s!"{what} mentions a constant not declared before the block"
  unless ← lparamsIn ps e do reject s!"{what} uses an undeclared universe parameter"

/-- `IndSpec.fieldScoped env k f` (`Decl.lean`). -/
def fieldScoped (env : CEnv) (S : IndSpec) (k : Nat) (cn : Name) : Field → CM Unit
  | .ordinary A => scopedOr env S.lparams (S.nP + k) A s!"a field of constructor {cn}"
  | .reflexive tele es => do
    for (T, t) in tele.zip (List.range tele.length) do
      scopedOr env S.lparams (S.nP + k + (tele.length - 1 - t)) T s!"a field of constructor {cn}"
    unless es.length == S.nI do reject s!"a recursive field of constructor {cn} has another index count"
    for e in es do
      scopedOr env S.lparams (S.nP + k + tele.length) e s!"a recursive field of constructor {cn}"
  | .container => decline "internal: a container field in a block with no class"

/-- `IndSpec.fieldNoRecDep earlier f` (`Decl.lean`): the field reads no
earlier recursive field (`earlier` innermost first). -/
def noRecDep (earlier : List Field) : Field → CM Bool
  | .ordinary A => do
    for (f, i) in earlier.zip (List.range earlier.length) do
      if f.isRec then
        if ← usesVar i A then return false
    pure true
  | .reflexive tele es => do
    for (f, i) in earlier.zip (List.range earlier.length) do
      if f.isRec then
        for (T, t) in tele.zip (List.range tele.length) do
          if ← usesVar (tele.length - 1 - t + i) T then return false
        for e in es do
          if ← usesVar (tele.length + i) e then return false
    pure true
  | .container => pure true

/-- `IndSpec.FieldBound v` (`Decl.lean`): the family is a proposition,
or the field's sort `v` is at most the family's (Lean's "universe level
of type_of(arg) is too big" check). -/
def fieldBound (S : IndSpec) (v : Level) (cn : Name) : CM Unit := do
  if ← levelEq S.sort .zero then return
  unless ← levelLe v S.sort do
    reject s!"the universe level of a field of constructor {cn} is too big for {S.name}"

/-- The number of nodes of `e` as a tree, when at most `cap`: the rest
of `cap`. -/
def sizeLe : Nat → Expr → Option Nat
  | 0, _ => none
  | k + 1, .bvar _ => some k
  | k + 1, .sort _ => some k
  | k + 1, .const _ _ => some k
  | k + 1, .app f a => do sizeLe (← sizeLe k f) a
  | k + 1, .lam A b => do sizeLe (← sizeLe k A) b
  | k + 1, .pi A B => do sizeLe (← sizeLe k A) B
  | k + 1, .letE T v b => do sizeLe (← sizeLe (← sizeLe k T) v) b

def fieldPieces : Field → List Expr
  | .ordinary A => [A]
  | .reflexive tele es => tele ++ es
  | .container => []

/-- Every expression of the specification. -/
def specPieces (S : IndSpec) : List Expr :=
  S.params ++ S.indices ++ S.ctors.foldr (fun c acc => c.fields.foldr (fieldPieces · ++ ·) c.idx ++ acc) []

/-- Are all the specification's expressions together at most
`specNodeCap` nodes as trees? Called after `Expr.Scoped` has walked each
of them, so each is within the depth bound. -/
def specSizeOk (S : IndSpec) : Bool := Id.run do
  let mut k := specNodeCap
  for e in specPieces S do
    match sizeLe k e with
    | some k' => k := k'
    | none => return false
  return true

/-- A reflexive field's telescope binders each have a sort within the
bound (`IndSpec.Ok`, the third conjunct for each constructor). -/
def teleBounds (envI : CEnv) (S : IndSpec) (ctx : List Expr) (i : Nat) (cn : Name) : Field → CM Unit
  | .reflexive tele _ => do
    for (T, t) in tele.zip (List.range tele.length) do
      let w ← sortOf envI fuel (tele.drop (t + 1) ++ ctx.drop (i + 1) ++ S.params) T
      fieldBound S w cn
  | _ => pure ()

/-- **`IndOk env S`** for a plain block (`IndSpec.Ok`, `Decl.lean`), its
conjuncts in order, and then Lean's choice of the elimination level. -/
def indOk (env : CEnv) (S : IndSpec) : CM Unit := do
  -- the block's names are distinct and fresh
  let names := S.name :: S.recName :: S.ctors.map (·.name)
  unless distinct names do reject s!"the block {S.name} names one constant twice"
  for m in names do
    if (env.find? m).isSome then reject s!"{m} is declared twice"
  -- `IndSpec.Scoped env`
  for (A, i) in S.params.zip (List.range S.nP) do
    scopedOr env S.lparams (S.nP - 1 - i) A s!"a parameter of {S.name}"
  for (T, t) in S.indices.zip (List.range S.nI) do
    scopedOr env S.lparams (S.nP + (S.nI - 1 - t)) T s!"an index of {S.name}"
  unless S.sort.paramsIn S.lparams do reject s!"{S.name}'s sort uses an undeclared universe parameter"
  for c in S.ctors do
    for (f, i) in c.fields.zip (List.range c.fields.length) do
      fieldScoped env S (c.fields.length - 1 - i) c.name f
    for (f, i) in c.fields.zip (List.range c.fields.length) do
      unless ← noRecDep (c.fields.drop (i + 1)) f do
        decline s!"constructor {c.name}: a field depends on an earlier recursive field (IndSpec.fieldNoRecDep)"
    unless c.idx.length == S.nI do reject s!"constructor {c.name}'s result has another index count"
    for e in c.idx do
      scopedOr env S.lparams (S.nP + c.fields.length) e s!"an index of constructor {c.name}'s result"
  if S.large && S.lparams.contains S.elim then
    reject s!"the recursor of {S.name} names its elimination level as one of {S.name}'s level parameters"
  unless distinct S.lparams do reject "a universe parameter is named twice"
  unless specSizeOk S do decline s!"the specification of {S.name} is larger than the checker's cap"
  -- the generated type former's type has a type, in the environment as it stands
  let _ ← infer env fuel [] S.indType
  let envI := env.add S.name S.indInfo .block
  let envC := S.ctors.foldl (fun e c => e.add c.name (S.ctorInfo c) .block) envI
  let neverProp ← levelLe (.succ .zero) S.sort
  let mut subsingleton := true
  for c in S.ctors do
    -- the generated constructor's type has a sort, in the environment holding the former
    let _ ← sortOf envI fuel [] (S.ctorType c)
    -- every field's domain has a sort within the bound, and, where a large
    -- eliminator asks it, the subsingleton criterion
    let ctx := S.fieldCtx c.fields
    for (A, i) in ctx.zip (List.range ctx.length) do
      let v ← sortOf envI fuel (ctx.drop (i + 1) ++ S.params) A
      fieldBound S v c.name
      let sub ← if c.idx.contains (.bvar i) then pure true else levelEq v .zero
      unless sub do subsingleton := false
      if S.large && !neverProp && !sub then
        reject s!"{S.recName} eliminates into any sort, but a field of constructor {c.name} is neither a proposition nor an index of its result"
    -- every binder of a reflexive field's telescope has a sort within the bound
    for (f, i) in c.fields.zip (List.range c.fields.length) do
      teleBounds envI S ctx i c.name f
    -- the rule's type has a type, in the environment holding the former and the constructors
    let _ ← infer envC fuel [] (S.ruleType c)
  -- a large eliminator on a block whose sort may be `Prop` has at most one constructor
  if S.large && !neverProp && S.ctors.length > 1 then
    reject s!"{S.recName} eliminates into any sort, but {S.name} may be a proposition and has {S.ctors.length} constructors"
  -- the generated recursor's type has a type, in the environment holding the former and the constructors
  let _ ← infer envC fuel [] S.recType
  -- Lean's choice of the elimination level (`elim_only_at_universe_zero`)
  let leanLarge := neverProp || S.ctors.isEmpty || (S.ctors.length == 1 && subsingleton)
  unless S.large == leanLarge do
    reject s!"{S.recName} eliminates into {if S.large then "any sort" else "Prop only"}; Lean's kernel generates one that eliminates into {if leanLarge then "any sort" else "Prop only"}"

/-! ## The file's records against the generated ones -/

/-- The type former's and the constructors' records are the generated
types by construction (the specification was read off them); that is
checked, and a difference is an internal failure, a decline. The
recursor's record is compared with the generated recursor: its type, its
K flag and its rules (constructor, field count, right-hand side). -/
def compareRecords (S : IndSpec) (t : FIndType) (cs : List FCtor) (r : FRec) : CM Unit := do
  unless ← synEq t.c.type S.indType do
    decline s!"internal: {S.name}'s type is not the one generated from its specification"
  for c in S.ctors do
    let some cr := cs.find? (·.c.name == c.name) | decline s!"internal: no record for {c.name}"
    unless ← synEq cr.c.type (S.ctorType c) do
      decline s!"internal: constructor {c.name}'s type is not the one generated from its specification"
  unless ← synEq r.c.type S.recType do
    reject s!"{r.c.name}'s type is not the recursor generated from the block"
  unless r.k == S.isK do
    reject s!"{r.c.name} declares the K flag {r.k}; the generated recursor's is {S.isK}"
  unless r.rules.length == S.ctors.length do
    reject s!"{r.c.name} has {r.rules.length} rules; the block has {S.ctors.length} constructors"
  for (rl, gl) in r.rules.zip S.rules do
    unless rl.ctor == gl.ctor && rl.nfields == gl.nfields do
      reject s!"a rule of {r.c.name} is not for constructor {gl.ctor} with {gl.nfields} fields"
    unless ← synEq rl.rhs gl.rhs do
      reject s!"the rule of {r.c.name} for {gl.ctor} is not the generated one"

/-- **Check an inductive block** on top of `env`: its specification,
`IndOk`, and its records against the generated ones. -/
def checkBlock (env : CEnv) (types : List FIndType) (ctors : List FCtor) (recs : List FRec) :
    CM IndSpec := do
  let [t] := types | decline s!"a block with {types.length} type formers (one is supported; more is a mutual block)"
  let [r] := recs | decline s!"a block with {recs.length} recursor records (one is supported; a nested block has more)"
  unless r.c.name == t.c.name ++ ".rec" do
    reject s!"the recursor of {t.c.name} is named {r.c.name}, not {t.c.name}.rec"
  let S ← blockSpec t ctors r
  indOk env S
  compareRecords S t ctors r
  pure S

/-- What the fragment stores for an accepted block (`IndSpec.install`,
`Decl.lean`): the type former, the constructors in order, the recursor
with its generated rules. -/
def install (env : CEnv) (S : IndSpec) : CEnv :=
  let envC := S.ctors.foldl (fun e c => e.add c.name (S.ctorInfo c) .block)
    (env.add S.name S.indInfo .block)
  envC.add S.recName S.recInfo .block

end Checker.Induct
