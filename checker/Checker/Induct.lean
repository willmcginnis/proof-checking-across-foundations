/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: `annWitness`, `annIdentVal` and `annIdentB` below are con-leche's `annWitness`, `annIdentVal` and
`annIdent`, ConLeche/Kernel/Inductives/IotaRead.lean at con-leche 4d39834, Apache-2.0, modified: written for the fragment's
terms.)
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
kernel never reads them either); the front door declines on
`numNested` (and, before 0.5.0, on `isReflexive`), which only ever adds
declines.

**The file's records are then compared with the generated ones**, as
Lean's export checker compares them (`checkPostponedConstructors`,
`checkPostponedRecursors`) and con-leche does (`ExportC.lean`,
`validateIndF`): the constructor records' `cidx`, `induct`,
`numParams`, `numFields`; the recursor record's name (`I.rec`), level
parameters, counts, K flag, type and rules. A mismatch is a reject.
From 0.4.0 the recursor's type and rules are compared up to the type
annotations Lean's kernel consumes (`consumeRecAnn`), each consumed
annotation required to be stored as the identity (`annIdentB`): the
file's recursor agrees with the generated one only after those
annotations are removed from the generated one, and what is stored is
the generated one, unchanged.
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
nesting might change, an index mentioning the type former, a field depending on an
earlier recursive field (`IndSpec.fieldNoRecDep`), a specification
larger than the caps. Where both a decline and a reject are found in the
constructors' types (`ctorSpec`), the reject wins; the cap on the fields
of one constructor declines at once. (Until 0.4.0 a reflexive field was declined
too, for parity only; from 0.5.0 it is
checked.)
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
a `let`) is one that reduction or nesting might make valid: a decline.
From 0.5.0 a non-empty `tele` (a reflexive field, a function into `I`)
is no longer declined: `IndOk`'s telescope bound (`teleBounds`), the
generated recursor and ι cover it. -/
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

/-! ## Lean's consumed type annotations (0.4.0)

Lean's kernel builds every local of an inductive declaration with
`mk_local_decl_for`, which applies `consume_type_annotations`:
`outParam α`, `semiOutParam α`, `optParam α d`, `autoParam α s` become
`α`, repeatedly, at the head of the local's domain. The stored recursor
and its rules are built from those locals; the type former and the
constructors keep the annotations. The generated recursor (`recType`,
`rules`) is built from the former's parameter domains, so before the
comparison its annotations are consumed where Lean's kernel consumes them,
with one exception below, on
`∀ params (motive) minors indices (major), body` and on a rule's
`fun params motive minors fields => body`:

1. the head of every outer binder domain;
2. in the motive's domain and each minor's domain (outer positions `nP`
   to `nP + n`), the head of every binder domain of that domain's own Π
   telescope;
3. nothing else.

The exception: Lean also consumes in the binders of a reflexive field's
inductive hypothesis, in the minor premise and in the rule's hypothesis
value (Lean 4.34.1, `inductive.cpp` 696 and 775, `mk_local_decl_for`), and
these rules do not. So a block with a field `(outParam Nat → W2) → W2`, as
Lean writes it, is rejected here (a false reject), and the same block with
the annotation kept in the hypothesis, which Lean never writes, is
accepted. That accept agrees with Lean only because, in a file with every
declaration accepted, a constant with one of the four names is the
identity on its type argument (0.6.0, `annNameWhy` below: anything else is
declined where it is declared). Beside the identity the kept form is
definitionally equal to Lean's, and official Lean 4.36.0 accepts such files
(measured on two crafted files, not published).
Beside a constant of that name that is not the identity it is not: Lean's
kernel removes the annotation by name, the types no longer fit, and Lean
rejects the block, which 0.5.3 accepted (two more crafted
files). Both forms are pinned
in `Tests/CoreTests.lean`.

Each consumed name must be stored, in the environment the block is
checked in, as the identity on its type argument (con-leche's `annIdent`,
`ConLeche/Kernel/Inductives/IotaRead.lean` at 4d39834): a definition at
one level parameter `p` whose value is `fun (α : Sort p) => α` (`outParam`,
`semiOutParam`), or `fun (α : Sort p) (_ : D) => α` (`optParam`,
`autoParam`) with `D` either `α` or a constant `m` at no levels such that
`m.missing` is stored at no levels with type `m`. What is stored for the
block is still the generated recursor (`install`). -/

/-- The annotations' argument counts: `outParam`, `semiOutParam` 1;
`optParam`, `autoParam` 2; any other name none.

Where Lean has the list (line numbers at 4.34.1 / 4.36.0): `src/Lean/Expr.lean`, `isOutParam` 1709-1710 / 1708-1709,
`isSemiOutParam` 1713-1714 / 1712-1713, `isOptParam` 1717-1718 / 1716-1717, `isAutoParam` 1721-1722 / 1720-1721, each
an `isAppOfArity` (1147 / 1146: the name and the exact argument count, the levels ignored), read by
`consumeTypeAnnotations` (1738-1745 / 1737-1744), exported as `lean_expr_consume_type_annotations`; in the kernel's
`src/kernel/inductive.cpp` it is called at 222 and 227 / 210 and 215 (`mk_local_decl`, `mk_local_decl_for`). -/
def annArity : Name → Option Nat
  | "outParam" => some 1
  | "semiOutParam" => some 1
  | "optParam" => some 2
  | "autoParam" => some 2
  | _ => none

/-- Lean's `consume_type_annotations` at the head of one binder domain,
with the names consumed, outermost first: `outParam.{l} a`,
`semiOutParam.{l} a` (exactly one level) become `a`, and
`optParam.{l} a d`, `autoParam.{l} a d` become `a`, repeatedly. Lean's own
function goes by the name and the number of arguments and ignores the
levels. Asking for exactly one is safe because a constant with one of the
four names and another number of level parameters is declined where it is
declared (0.6.0, `annNameWhy`), so in a file with every declaration
accepted no well-typed term has such a head at another number of levels. -/
def consumeHeadAnn : Expr → Expr × List Name
  | .app (.const n [l]) a =>
    if annArity n == some 1 then
      let r := consumeHeadAnn a
      (r.1, n :: r.2)
    else (.app (.const n [l]) a, [])
  | .app (.app (.const n [l]) a) d =>
    if annArity n == some 2 then
      let r := consumeHeadAnn a
      (r.1, n :: r.2)
    else (.app (.app (.const n [l]) a) d, [])
  | e => (e, [])

/-- Rule 2: the head of every binder domain of a Π telescope consumed, no
deeper, with the names, outermost first. -/
def consumeTeleAnn : Expr → Expr × List Name
  | .pi A B =>
    let a := consumeHeadAnn A
    let b := consumeTeleAnn B
    (.pi a.1 b.1, a.2 ++ b.2)
  | e => (e, [])

/-- Rules 1 and 2 along the outer binders (Π or λ), `i` the position of
the next one: the head of each domain consumed, and at the motive's and
the minors' positions (`nP` to `nP + n`) that domain's own telescope too. -/
def consumeOuterAnn (nP n : Nat) : Nat → Expr → Expr × List Name
  | i, .pi A B =>
    let a := consumeHeadAnn A
    let a' := if nP ≤ i && i ≤ nP + n then consumeTeleAnn a.1 else (a.1, [])
    let b := consumeOuterAnn nP n (i + 1) B
    (.pi a'.1 b.1, a.2 ++ a'.2 ++ b.2)
  | i, .lam A body =>
    let a := consumeHeadAnn A
    let a' := if nP ≤ i && i ≤ nP + n then consumeTeleAnn a.1 else (a.1, [])
    let b := consumeOuterAnn nP n (i + 1) body
    (.lam a'.1 b.1, a.2 ++ a'.2 ++ b.2)
  | _, e => (e, [])

/-- The generated recursor's type, or one of its rules' right-hand sides,
with annotations consumed where Lean's kernel consumes them (rules 1 to 3
above, with the exception stated there), and the names consumed, in order.
What the exception leaves differs from Lean's only by definitional
unfolding because, in a file with every declaration accepted, a constant
with one of the four names is the identity (`annNameWhy`). -/
def consumeRecAnnW (S : IndSpec) (e : Expr) : Expr × List Name := consumeOuterAnn S.nP S.n 0 e

def consumeRecAnn (S : IndSpec) (e : Expr) : Expr := (consumeRecAnnW S e).1

/-- Every annotation name the comparison consumes from the generated
recursor's type and then from its rules, in order. -/
def annConsumedRec (S : IndSpec) : List Name :=
  (consumeRecAnnW S S.recType).2 ++ S.rules.flatMap fun x => (consumeRecAnnW S x.rhs).2

/-- con-leche's `annWitness`: `D` is a constant `m` at no levels and
`m.missing` is stored at no levels with type `D`. -/
def annWitness (find? : Name → Option ConstInfo) : Expr → Bool
  | .const m [] =>
    match find? (m ++ ".missing") with
    | some ci => ci.type == .const m [] && ci.lparams.isEmpty
    | none => false
  | _ => false

/-- con-leche's `annIdentVal`: the definition's level parameters and value. -/
def annIdentVal (find? : Name → Option ConstInfo) : List Name → Nat → Expr → Bool
  | [p], 1, .lam (.sort (.param p')) (.bvar 0) => p == p'
  | [p], 2, .lam (.sort (.param p')) (.lam D (.bvar 1)) =>
    p == p' && (D == .bvar 0 || annWitness find? D)
  | _, _, _ => false

/-- con-leche's `annIdent`, our syntax: `n` is an annotation stored as a
definition that is the identity on its type argument. `compareRecords`
asks it of every annotation it consumes. Since 0.6.0 a declaration of one
of the four names whose value fails the same value test (`annIdentVal`) is
itself declined, used or not (`annNameWhy`). -/
def annIdentB (find? : Name → Option ConstInfo) (n : Name) : Bool :=
  match annArity n, find? n with
  | some k, some ⟨lps, _, .defn v⟩ => annIdentVal find? lps k v
  | _, _ => false

/-! ### The four names, judged where they are declared (0.6.0)

Lean's kernel removes the four annotations by name and argument count
wherever it makes a local while it checks an inductive block: at the places
`consumeRecAnn` treats, in a hypothesis's own binders, and while it walks
every field's telescope to see whether the field is recursive
(`is_rec_argument`), there even behind a definition that the block's text
only names. It never asks what the constant is. If the file's constant of
that name is not the identity on its type argument, the removal changes the
type, and Lean rejects blocks that the fragment's rules accept. No test on
the block's text can find every such place, so the constant itself is
judged, where it is declared and whether or not anything uses it: a
declaration of one of the four names is declined unless it is a definition
with the identity's value (`annIdentVal`). A theorem, a type former, a
constructor or a recursor of such a name is never that. The decline comes
after the declaration's own check has succeeded, so an ill-typed
declaration is still rejected. -/

/-- Why a declaration of the name `n` is declined (0.6.0). -/
def annNotIdentWhy (n : Name) : String :=
  s!"{n} is a name Lean's kernel removes from binder types, and it is not declared as the identity on its type argument"

/-- **The reason to decline a declaration of the constant `n`**, if there is one: `n` is one of the four annotation
names (`annArity`), and `v`, its value when it is a definition (`none` for a theorem, a type former, a constructor or a
recursor), is not the identity `annIdentVal` admits at the level parameters `lps`, with `find?` the constants stored
before the declaration. It spends no work budget. -/
def annNameWhy (find? : Name → Option ConstInfo) (n : Name) (lps : List Name) (v : Option Expr) : Option String :=
  match annArity n with
  | none => none
  | some k =>
    match v with
    | some v => if annIdentVal find? lps k v then none else some (annNotIdentWhy n)
    | none => some (annNotIdentWhy n)

/-- The constants stored in `env`, as `annIdentB` and `annNameWhy` read them. -/
def storedInfo (env : CEnv) : Name → Option ConstInfo := fun n => (env.find? n).map (·.info)

/-! ## The file's records against the generated ones -/

/-- The type former's and the constructors' records are the generated
types by construction (the specification was read off them); that is
checked, and a difference is an internal failure, a decline. The
recursor's record is compared with the generated recursor, its
annotations consumed as Lean's kernel consumes them (0.4.0), each
consumed annotation first required to be stored, in `env` (the
environment the block is checked in), as the identity: its type, its K
flag and its rules (constructor, field count, right-hand side). -/
def compareRecords (env : CEnv) (S : IndSpec) (t : FIndType) (cs : List FCtor) (r : FRec) : CM Unit := do
  unless ← synEq t.c.type S.indType do
    decline s!"internal: {S.name}'s type is not the one generated from its specification"
  for c in S.ctors do
    let some cr := cs.find? (·.c.name == c.name) | decline s!"internal: no record for {c.name}"
    unless ← synEq cr.c.type (S.ctorType c) do
      decline s!"internal: constructor {c.name}'s type is not the one generated from its specification"
  for n in annConsumedRec S do
    unless annIdentB (storedInfo env) n do
      reject s!"{r.c.name}'s type is not the recursor generated from the block: it consumes the annotation {n}, which is not stored as the identity on its type argument"
  unless ← synEq r.c.type (consumeRecAnn S S.recType) do
    reject s!"{r.c.name}'s type is not the recursor generated from the block"
  unless r.k == S.isK do
    reject s!"{r.c.name} declares the K flag {r.k}; the generated recursor's is {S.isK}"
  unless r.rules.length == S.ctors.length do
    reject s!"{r.c.name} has {r.rules.length} rules; the block has {S.ctors.length} constructors"
  for (rl, gl) in r.rules.zip S.rules do
    unless rl.ctor == gl.ctor && rl.nfields == gl.nfields do
      reject s!"a rule of {r.c.name} is not for constructor {gl.ctor} with {gl.nfields} fields"
    unless ← synEq rl.rhs (consumeRecAnn S gl.rhs) do
      reject s!"the rule of {r.c.name} for {gl.ctor} is not the generated one"

/-- **Check an inductive block** on top of `env`: its specification,
`IndOk`, and its records against the generated ones, the recursor up to
the consumed annotations. Last (0.6.0), once all that has succeeded, a
block that declares one of Lean's four annotation names (its type former, a
constructor or its recursor) is declined (`annNameWhy`). -/
def checkBlock (env : CEnv) (types : List FIndType) (ctors : List FCtor) (recs : List FRec) :
    CM IndSpec := do
  let [t] := types | decline s!"a block with {types.length} type formers (one is supported; more is a mutual block)"
  let [r] := recs | decline s!"a block with {recs.length} recursor records (one is supported; a nested block has more)"
  unless r.c.name == t.c.name ++ ".rec" do
    reject s!"the recursor of {t.c.name} is named {r.c.name}, not {t.c.name}.rec"
  let S ← blockSpec t ctors r
  indOk env S
  compareRecords env S t ctors r
  for n in t.c.name :: ctors.map (·.c.name) ++ [r.c.name] do
    if let some why := annNameWhy (storedInfo env) n [] none then decline why
  pure S

/-- What the fragment stores for an accepted block (`IndSpec.install`,
`Decl.lean`): the type former, the constructors in order, the recursor
with its generated rules. -/
def install (env : CEnv) (S : IndSpec) : CEnv :=
  let envC := S.ctors.foldl (fun e c => e.add c.name (S.ctorInfo c) .block)
    (env.add S.name S.indInfo .block)
  envC.add S.recName S.recInfo .block

end Checker.Induct
