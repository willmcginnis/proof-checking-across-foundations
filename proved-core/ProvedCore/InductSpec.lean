/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: `annWitnessB`, `annIdentValB` and `annIdentB` below are con-leche's `annWitness`, `annIdentVal`
and `annIdent`, ConLeche/Kernel/Inductives/IotaRead.lean at con-leche 4d39834, Apache-2.0, modified: written for the
fragment's terms.)
Part of proved-core (2026-11-30): a block's specification read
off its records, and the records compared with the generated ones.
Adapted from the small checker's `checker/Checker/Induct.lean` at 0.3.2
(65a990d): `checkBlock`'s shape tests (429-434), `blockSpec` (213-250),
`ctorSpec` (165-199), `elimOf` (201-211), `compareRecords` (408-425).
0.5.0
(2026-12-03): the recursor compared up to Lean's consumed binder annotations,
each consumed annotation required to be stored as the identity.
0.6.0 (2026-12-03): a reflexive field is
no longer declined (the parity decline in `posHead` removed).
0.6.1 (2026-12-21): docstrings only (where Lean consumes annotations and this comparison does not).
0.7.0 (2026-12-21): `annNameWhy`, the reason to decline a declaration of one of Lean's
four annotation names that is not the identity.
-/
import Checker.Translate
import Fragment.Decl
import ProvedCore.Basics
import ProvedCore.Env
import ProvedCore.Term
import ProvedCore.Lists

/-!
# The specification of a block, and its records against the generated ones

What is stored is the generated block; a file's records agree with it, the
recursor's type and rules only after the consumed annotations are removed
from the generated ones (0.5.0).

**Reading the specification** is a port of 0.3.2's `blockSpec` with
`checkBlock`'s shape tests: the same tests in the same order, the same
messages, the same rejects and declines, except (0.6.0) 0.3.2's decline
of a reflexive field, which is removed (`posHead`). A reject stops at once; a
decline or a limit met while a constructor's type is read (`ctorSpec`,
under `soft`) is kept and raised after the remaining constructors have
been read, so a reject found later wins, as in 0.3.2; a decline outside
`soft`, such as the field cap's, stops at once. The depth bound of every
term walk is 0.3.2's
(`termDepth`). The functions are written once, over any monad with
`Fail` exceptions and a `tick` action, ticking where 0.3.2 ticks (one
per node of `synEq` and `mentions`, one per Π binder of a telescope
walk), and are run twice (since 0.3.2 of proved-core):

* **`specOfE`**, at `Except Fail` with a tick that does nothing: pure
  and total, no work budget. This is the specification the theorems
  name and the run stores.
* **`specTicked`**, in the core's monad with its `tick`: 0.3.2's
  `blockSpec` exactly, budget included. The run (`judge`, `Check.lean`)
  runs it first, on the declaration's budget, and goes on only when it
  succeeds, with the budget it leaves for `IndOk` and the records, as
  0.3.2's one `runCM budget (checkBlock …)` does; a failure there
  (a budget decline, or any other) is the block's outcome. Its result
  is not used and no theorem reads it: it can only end the block's
  check, never accept one. (Before 0.3.2, proved-core read the
  specification with no budget, so it could accept a block 0.3.2
  declines only for its budget.)

The specification is not trusted: what is stored is the fragment's
generated `IndSpec.install`, and `IndOk` is checked on it. Reading it
carries no proof; `specOfE_nest` (no nested class) is its one fact.

**Comparing** (`compareRecords`) is 0.3.2's `compareRecords`, in the
core's monad with the core's syntactic equality, which returns its
equation. `BlockMatches` (below) says exactly which fields of the
records an accepted block's records agree on with the constants the
fragment generates: the type record's name, level parameters, type and
constructor list; each constructor record's level parameters and type;
the recursor record's name, level parameters, type, K flag and rules.
It is not every field: the records' counts (`numParams`,
`numIndices`, `numFields`, `numMotives`, `numMinors`) and the
constructors' `cidx`/`induct` claims are read or checked while the
specification is read (`blockSpec`, `ctorSpec`), not restated there;
and the type record's own `numIndices`, like the export's `isRec`
(which the reader does not keep), is compared with nothing by the core, as in
0.3.2 and in Lean's kernel, which never reads them: the index count is
taken from the type's binders, and the recursor's count is checked
against that (0.3.2's mutant `flags-type-ignored`, a type record
declaring 0 indices and `isRec` false, is accepted by both cores).
After 0.3.2's checks `compareRecords` checks the facts that hold by
construction of the specification (names, level parameters, the record
list's shape); each failure there is a decline marked "internal" and
cannot happen after `specOfE`. (0.5.0) The recursor's type and its rules
are compared up to the binder annotations Lean's kernel consumes
(`consumeRecAnn`, section "Lean's consumed binder annotations"), each
consumed annotation required to be stored as the identity (`annIdentB`);
0.4.1's exact comparison is kept as `BlockMatchesExact`.

**The constructor records are found by name**, as 0.3.2 finds them
(`List.find?`): the reader keeps them in the export record's order
(`Translate.lean` 592-599), which need not be the type record's order,
and 0.3.2 checks a record's `cidx` claim only where it makes one.
-/

namespace ProvedCore

open Fragment
open Checker.Translate (FIndType FCtor FRec FRule)

variable {E : Env}

namespace InductSpec

/-- The pure counterpart of the core's monad, with no work budget. -/
abbrev EF := Except Fail

section
/- Every function below runs in any monad `m` with `Fail` exceptions; `tk`
is its tick (nothing in `EF`, the core's `tick` in `CM`). -/
variable {m : Type → Type} [Monad m] [MonadExceptOf Fail m]

def eReject {α : Type} (msg : String) : m α := throwThe Fail (.reject msg)
def eDecline {α : Type} (msg : String) : m α := throwThe Fail (.decline msg)
def eDepth {α : Type} : m α :=
  throwThe Fail (.limit "depth: a term or a derivation is deeper than the checker's bound")

/-- 0.3.2's `soft`: a reject is raised at once, any other failure is
returned (the budget it used stays used, as in 0.3.2's `attempt`). -/
def soft {α : Type} (x : m α) : m (Except Fail α) :=
  tryCatchThe Fail (do let a ← x; pure (.ok a)) fun f =>
    match f with
    | .reject msg => throwThe Fail (.reject msg)
    | f => pure (.error f)

/-- The caps on a specification (0.3.2 `Induct.lean` 68-69). -/
def ctorCap : Nat := 1000
def fieldCap : Nat := 1000

/-! ## Term walks (0.3.2 `Core.lean`), with the depth bound and 0.3.2's ticks -/

/-- (0.15.0) Are two levels equal, by syntax? A small one is walked, a level of 1,000 nodes or more with a memory of its stored parts (`levelFar`): the names test (KernelNames.lean) reads the specification of every block of a file, with no budget, and
a level can be small as stored and huge as a tree. -/
def sameLevel (u v : Level) : Bool := @decide (u = v) (if ProvedCore.Level.room u 1000 = 0 then levelFar u v else levelWalk u v)

/-- `decide (a = b)` with 0.3.2's depth bound and a tick per node (`synEqGo`). -/
def synEqGo (tk : m Unit) : Nat → Expr → Expr → m Bool
  | 0, _, _ => eDepth
  | d + 1, a, b => do
    tk
    match a, b with
    | .bvar i, .bvar j => pure (i == j)
    | .sort u, .sort v => pure (sameLevel u v)
    | .const c ls, .const c' ls' => pure (c == c' && ls == ls')
    | .app f x, .app g y => if ← synEqGo tk d f g then synEqGo tk d x y else pure false
    | .lam A x, .lam B y => if ← synEqGo tk d A B then synEqGo tk d x y else pure false
    | .pi A x, .pi B y => if ← synEqGo tk d A B then synEqGo tk d x y else pure false
    | .letE T v x, .letE T' v' y =>
      if ← synEqGo tk d T T' then (if ← synEqGo tk d v v' then synEqGo tk d x y else pure false)
      else pure false
    | _, _ => pure false

def synEq (tk : m Unit) (a b : Expr) : m Bool := synEqGo tk termDepth a b

/-- Pairwise `synEq` of two lists, `false` at unequal lengths. -/
def synEqList (tk : m Unit) : List Expr → List Expr → m Bool
  | [], [] => pure true
  | a :: as, b :: bs => do if ← synEq tk a b then synEqList tk as bs else pure false
  | _, _ => pure false

/-- Does `c` occur in `e`? Both sides of a node are walked, a tick per
node, as in 0.3.2. -/
def mentionsGo (tk : m Unit) (c : Name) : Nat → Expr → m Bool
  | 0, _ => eDepth
  | _ + 1, .bvar _ => do tk; pure false
  | _ + 1, .sort _ => do tk; pure false
  | _ + 1, .const c' _ => do tk; pure (c' == c)
  | d + 1, .app f a => do tk; pure ((← mentionsGo tk c d f) || (← mentionsGo tk c d a))
  | d + 1, .lam A b => do tk; pure ((← mentionsGo tk c d A) || (← mentionsGo tk c d b))
  | d + 1, .pi A B => do tk; pure ((← mentionsGo tk c d A) || (← mentionsGo tk c d B))
  | d + 1, .letE T v b => do
    tk
    pure ((← mentionsGo tk c d T) || (← mentionsGo tk c d v) || (← mentionsGo tk c d b))

def mentions (tk : m Unit) (c : Name) (e : Expr) : m Bool := mentionsGo tk c termDepth e

/-! ## Reading the specification (0.3.2 `Induct.lean` 86-250) -/

/-- The syntactic Π telescope of a term: its binder domains, outermost
first, and its body; a tick per binder. -/
def piTeleGo (tk : m Unit) : Nat → Expr → m (List Expr × Expr)
  | 0, _ => eDepth
  | d + 1, .pi A B => do
    tk
    let (ds, b) ← piTeleGo tk d B
    pure (A :: ds, b)
  | _ + 1, e => pure ([], e)

def piTele (tk : m Unit) (e : Expr) : m (List Expr × Expr) := piTeleGo tk termDepth e

def sortOfBody : Expr → Option Level
  | .sort u => some u
  | _ => none

/-- 0.3.2's `posHead`: the head of a field's domain that mentions `I`,
after its syntactic Π binders `tele` (innermost first), with `k`
earlier fields. (0.6.0) A non-empty `tele` (a reflexive field, a function
into `I`) is no longer declined: 0.3.2 declined it only for parity, and the
fragment's `Field.reflexive`, `IndOk` (the telescope's sorts within the
bound, `Induct.lean`'s `teleBoundsP`), the generated recursor and ι
already cover it. -/
def posHead (tk : m Unit) (I : Name) (lvls : List Level) (nP nI k : Nat) (tele : List Expr) :
    Expr → List Expr → m Field
  | .const c ls, args => do
    unless c == I do
      eDecline s!"a constructor field where {I} occurs inside an application of {c} (a nested occurrence, or one only reduction could remove)"
    unless ls == lvls && args.length == nP + nI do
      eReject s!"a constructor field has an occurrence of {I} at other levels or with another number of arguments"
    unless ← synEqList tk (args.take nP) (Expr.varsAt (k + tele.length) nP) do
      eReject s!"a constructor field has an occurrence of {I} at other parameters"
    for e in args.drop nP do
      if ← mentions tk I e then eDecline s!"a constructor field has {I} inside an index of {I}"
    pure (.reflexive tele (args.drop nP))
  | .bvar _, _ => eReject s!"a constructor field has an occurrence of {I} in the arguments of a bound variable"
  | _, _ => eDecline s!"a constructor field where {I} occurs under a head that reduction might change"

/-- 0.3.2's `posWalk`: a field's domain mentioning `I`, through its
syntactic Π binders, a tick per binder. -/
def posWalk (tk : m Unit) (I : Name) (lvls : List Level) (nP nI k : Nat) :
    Nat → List Expr → Expr → m Field
  | 0, _, _ => eDepth
  | d + 1, tele, .pi A B => do
    tk
    if ← mentions tk I A then eReject s!"a constructor field has a non-positive occurrence of {I}"
    posWalk tk I lvls nP nI k d (A :: tele) B
  | _ + 1, tele, e => posHead tk I lvls nP nI k tele (spine e).1 (spine e).2

/-- 0.3.2's `classify`: ordinary when the domain does not mention `I`. -/
def classify (tk : m Unit) (I : Name) (lvls : List Level) (nP nI k : Nat) (D : Expr) : m Field := do
  if ← mentions tk I D then posWalk tk I lvls nP nI k termDepth [] D else pure (.ordinary D)

/-- 0.3.2's `resultIdx`: a constructor's result is `I` at the block's
levels, applied to the parameter variables and then its indices. -/
def resultIdx (tk : m Unit) (I : Name) (lvls : List Level) (nP nI nF : Nat) :
    Expr → List Expr → m (List Expr)
  | .const c ls, args => do
    unless c == I && ls == lvls && args.length == nP + nI do
      eReject s!"a constructor's result is not {I} at its own levels with {nP + nI} arguments"
    unless ← synEqList tk (args.take nP) (Expr.varsAt nF nP) do
      eReject s!"a constructor's result is not {I} at the block's parameters"
    for e in args.drop nP do
      if ← mentions tk I e then eDecline s!"a constructor's result has {I} inside an index"
    pure (args.drop nP)
  | _, _ => eReject s!"a constructor's result is not {I} applied to arguments"

/-- 0.3.2's loop over a constructor's fields (`ctorSpec` 189-194): the
fields read so far (innermost first) and the first pending failure. -/
def fieldsLoop (tk : m Unit) (I : Name) (lvls : List Level) (nP nI : Nat) :
    Nat → List Expr → List Field → Option Fail → m (List Field × Option Fail)
  | _, [], acc, pend => pure (acc, pend)
  | k, D :: Ds, acc, pend => do
    match ← soft (classify tk I lvls nP nI k D) with
    | .ok f => fieldsLoop tk I lvls nP nI (k + 1) Ds (f :: acc) pend
    | .error f => fieldsLoop tk I lvls nP nI (k + 1) Ds (.ordinary D :: acc) (pend <|> some f)

/-- 0.3.2's `ctorSpec`: a constructor record read into the fragment's
`CtorSpec`. A reject found anywhere wins over a decline. -/
def ctorSpec (tk : m Unit) (I : Name) (lvls : List Level) (formerParams : List Expr) (nP nI j : Nat)
    (cr : FCtor) : m CtorSpec := do
  let cn := cr.c.name
  let (doms, body) ← piTele tk cr.c.type
  unless cr.numFields + nP == doms.length do
    eReject s!"constructor {cn} declares {cr.numFields} fields at {nP} parameters; its type has {doms.length} binders"
  unless cr.numParams == nP do
    eReject s!"constructor {cn} declares {cr.numParams} parameters; the block declares {nP}"
  if let some k := cr.cidx then
    unless k == j do eReject s!"constructor {cn} declares cidx {k}; it is constructor {j} of {I}"
  if let some t := cr.claimedInduct then
    unless t == I do eReject s!"constructor {cn} declares induct {t}; it is a constructor of {I}"
  let nF := doms.length - nP
  let pend₁ : Option Fail ← match ← soft (synEqList tk (doms.take nP) formerParams) with
    | .ok true => pure none
    | .ok false =>
      pure (some (.decline s!"constructor {cn}: a parameter's domain differs syntactically from {I}'s (Lean compares them by definitional equality; the fragment generates the constructor's type from the type former's)"))
    | .error f => pure (some f)
  let (idx, pend₂) ← match ← soft (resultIdx tk I lvls nP nI nF (spine body).1 (spine body).2) with
    | .ok i => pure (i, pend₁)
    | .error f => pure ([], pend₁ <|> some f)
  let (fields, pend₃) ← fieldsLoop tk I lvls nP nI 0 (doms.drop nP) [] pend₂
  match pend₃ with
  | some f => throwThe Fail f
  | none => pure ⟨cn, fields, idx⟩

/-- 0.3.2's `elimOf`: the recursor's level parameters are the block's
(elimination into `Prop` only) or one more in front (large elimination). -/
def elimOf (I : Name) (ps : List Name) (rps : List Name) : m (Bool × Name) :=
  if rps == ps then pure (false, "")
  else match rps with
    | e :: rest => if rest == ps then pure (true, e)
      else eReject s!"the recursor of {I} has level parameters that are neither {I}'s nor one more in front"
    | [] => eReject s!"the recursor of {I} has level parameters that are neither {I}'s nor one more in front"

/-- 0.3.2's loop over the type record's constructors (`blockSpec`
239-245): a missing record, other level parameters and the field cap
stop at once; a constructor's decline is kept, the first one winning. -/
def ctorLoop (tk : m Unit) (I : Name) (ps : List Name) (lvls : List Level) (formerParams : List Expr)
    (nP nI : Nat) (cs : List FCtor) :
    List (Name × Nat) → List CtorSpec → Option Fail → m (List CtorSpec × Option Fail)
  | [], acc, pend => pure (acc, pend)
  | (cn, j) :: rest, acc, pend => do
    let some cr := cs.find? (·.c.name == cn) | eReject s!"No such constructor {cn}"
    unless cr.c.lparams == ps do eReject s!"constructor {cn}'s level parameters are not {I}'s"
    unless cr.numFields ≤ fieldCap do eDecline s!"constructor {cn} has more fields than the checker's cap"
    match ← soft (ctorSpec tk I lvls formerParams nP nI j cr) with
    | .ok s => ctorLoop tk I ps lvls formerParams nP nI cs rest (acc ++ [s]) pend
    | .error f => ctorLoop tk I ps lvls formerParams nP nI cs rest acc (pend <|> some f)

/-- 0.3.2's `blockSpec`: the block's data read off its records, the
recursor's counts checked against the block. -/
def blockSpec (tk : m Unit) (t : FIndType) (cs : List FCtor) (r : FRec) : m IndBase := do
  let I := t.c.name
  let ps := t.c.lparams
  let lvls : List Level := ps.map .param
  let nP := t.numParams
  let (doms, body) ← piTele tk t.c.type
  let some u := sortOfBody body |
    eDecline s!"{I}'s type is not a syntactic Π telescope ending in a sort (Lean's kernel would reduce it)"
  unless nP ≤ doms.length do
    eReject s!"{I} declares {nP} parameters; its type has {doms.length} binders"
  let nI := doms.length - nP
  unless distinct t.ctors do eReject s!"{I} lists a constructor twice"
  unless t.ctors.length == cs.length do
    eReject s!"{I} lists {t.ctors.length} constructors and the block carries {cs.length} constructor records"
  unless t.ctors.length ≤ ctorCap do eDecline s!"{I} has more constructors than the checker's cap"
  unless r.numParams == nP do
    eReject s!"recursor {r.c.name} declares {r.numParams} parameters; the block declares {nP}"
  unless r.numMotives == 1 do
    eReject s!"recursor {r.c.name} declares {r.numMotives} motives; the block has one inductive type"
  unless r.numMinors == t.ctors.length do
    eReject s!"recursor {r.c.name} declares {r.numMinors} minor premises; the block has {t.ctors.length} constructors"
  unless r.numIndices == nI do
    eReject s!"recursor {r.c.name} declares {r.numIndices} indices; {I} has {nI} at {nP} parameters"
  let (large, elim) ← elimOf I ps r.c.lparams
  let (specs, pend) ←
    ctorLoop tk I ps lvls (doms.take nP) nP nI cs (t.ctors.zip (List.range t.ctors.length)) [] none
  match pend with
  | some f => throwThe Fail f
  | none =>
    pure { name := I, lparams := ps, params := (doms.take nP).reverse,
           indices := (doms.drop nP).reverse, sort := u, ctors := specs,
           recName := r.c.name, large := large, elim := elim }

/-- `checkBlock`'s shape tests (0.3.2 `Induct.lean` 431-434), then `blockSpec`. -/
def specBase (tk : m Unit) (types : List FIndType) (ctors : List FCtor) (recs : List FRec) : m IndBase :=
  match types with
  | [t] =>
    match recs with
    | [r] =>
      if r.c.name == t.c.name ++ ".rec" then blockSpec tk t ctors r
      else eReject s!"the recursor of {t.c.name} is named {r.c.name}, not {t.c.name}.rec"
    | _ => eDecline s!"a block with {recs.length} recursor records (one is supported; a nested block has more)"
  | _ => eDecline s!"a block with {types.length} type formers (one is supported; more is a mutual block)"

end

end InductSpec

/-- **The block's specification, read off its records**: 0.3.2's
`checkBlock` shape tests and `blockSpec`, pure and total, with no work
budget; a reject or a decline (or a depth limit) as data. The
specification never has a nested class. -/
def specOfE (types : List Checker.Translate.FIndType) (ctors : List Checker.Translate.FCtor)
    (recs : List Checker.Translate.FRec) : Except Fail IndSpec :=
  (InductSpec.specBase (m := Except Fail) (pure ()) types ctors recs).map
    fun b => ({ toIndBase := b } : IndSpec)

/-- **The same reading, budgeted as 0.3.2's**: `InductSpec.specBase` in
the core's monad, with its `tick` where 0.3.2's `blockSpec` ticks. The
run uses it only to fail where 0.3.2 fails (a budget decline above
all) and to leave 0.3.2's remaining budget for the rest of the block's
check; its result is discarded and no theorem reads it. -/
def specTicked (types : List Checker.Translate.FIndType) (ctors : List Checker.Translate.FCtor)
    (recs : List Checker.Translate.FRec) : CM E IndBase :=
  InductSpec.specBase (m := CM E) tick types ctors recs

theorem specOfE_nest {types : List Checker.Translate.FIndType}
    {ctors : List Checker.Translate.FCtor} {recs : List Checker.Translate.FRec} {S : IndSpec}
    (h : specOfE types ctors recs = .ok S) : S.nest = none := by
  unfold specOfE at h
  cases hb : InductSpec.specBase (m := Except Fail) (pure ()) types ctors recs with
  | error e => rw [hb] at h; simp [Except.map] at h
  | ok b =>
    rw [hb] at h
    simp only [Except.map, Except.ok.injEq] at h
    subst h
    rfl

/-! ## Lean's consumed binder annotations (0.5.0)

Lean's kernel builds every local of an inductive declaration with
`mk_local_decl_for`, which applies `consume_type_annotations`:
`outParam α`, `semiOutParam α`, `optParam α d`, `autoParam α s` become
`α`, repeatedly, at the head of the local's type. The stored recursor
and its rules are built from those locals, while the type former and the
constructors keep the annotations. The fragment generates the recursor
from the former's parameter domains (`IndSpec.recType`, `IndSpec.ruleRhs`),
so the comparison (`compareRecords`) first consumes, from the generated
recursor's type and rules, the annotations Lean's kernel consumes, and
where it consumes them, with one exception
below:

1. the head of every **outer** binder domain (the type's Π telescope:
   parameters, motive, minors, indices, major; a rule's λ telescope:
   parameters, motive, minors, fields);
2. in the **motive's** domain and in each **minor's** domain (outer
   positions `S.nP` to `S.nP + S.n`), the head of every binder domain of
   that domain's own Π telescope;
3. nothing else.

**The exception: a reflexive field whose own binders are annotated.**
Lean also consumes in the binders of that field's inductive hypothesis, in
the minor premise and in the rule's hypothesis value (Lean 4.34.1,
`inductive.cpp` 696 and 775, `mk_local_decl_for`); rules 1 to 3 do not. So
such a block as Lean writes it, for example with a field
`(outParam Nat → W2) → W2`, is declined here (`eqOrAnn`; until 0.9.1 it was rejected, wrongly), and the same
block with the annotation kept in the hypothesis, which Lean never writes,
is accepted. That accept agrees with Lean only because, in a file with
every declaration accepted, a constant with one of the four names is the
identity on its type argument (0.7.0, `annNameWhy` below: anything else is
declined where it is declared). Beside the identity the kept form is
definitionally equal to Lean's, and official Lean 4.36.0 accepts such files
(measured on two crafted files, not published).
Beside a constant of that name that is not the identity it is not: Lean's
kernel removes the annotation by name, the types no longer fit, and Lean
rejects the block, which 0.6.3 accepted (two more crafted
files). Both forms are pinned
in `ProvedCoreTests/WidenReflTests.lean`.
(0.18.0) Since a file may declare such a constant `opaque`, with the identity's value, the accept no longer always agrees with Lean: to Lean
`semiOutParam D` and `D` are two types then, and it refuses the kept form, which is accepted here (tools/verify-bytes/opaque_files.py,
`semiOutParam-on-a-hypothesis-opaque`). `outParam` cannot be opaque in a file with a yes (`LibraryShown`).

The outer walk follows Π and λ binders alike: the generated type is all
Π, a generated rule all λ, and neither body is a binder (an application
of a bound variable), so on every term the comparison consumes from, the
walk is exactly rules 1 and 2. A consumed annotation must be stored as
the identity on its type argument (`annIdentB`, con-leche's `annIdent`);
`compareRecords` checks that, in the environment the block is checked
in, before it compares the recursor's type. What is stored is still the
generated block (`IndSpec.install`), so nothing the soundness proofs read
changes. The consumption and the identity checks spend no work budget
(0.3.2 has neither, and on a block with no annotation the comparison
ticks exactly as 0.3.2's). -/

/-- Lean's `consume_type_annotations` at the head of one binder domain, with the names consumed.
Lean's own function goes by the name and the exact number of arguments and ignores the levels; this one asks for
exactly one level (`[l]`), as con-leche's `annEq` does. That is safe because a constant with one of the four names and
another number of level parameters is declined where it is declared (0.7.0, `annNameWhy`), so in a file with every
declaration accepted no well-typed term has such a head at another number of levels. -/
def Expr.consumeHeadAnn : Expr → Expr × List Name
  | .app (.const n [l]) a =>
    bif n == "outParam" || n == "semiOutParam" then
      ((Expr.consumeHeadAnn a).1, n :: (Expr.consumeHeadAnn a).2)
    else (.app (.const n [l]) a, [])
  | .app (.app (.const n [l]) a) d =>
    bif n == "optParam" || n == "autoParam" then
      ((Expr.consumeHeadAnn a).1, n :: (Expr.consumeHeadAnn a).2)
    else (.app (.app (.const n [l]) a) d, [])
  | e => (e, [])

/-- Head consumption at every binder domain of a term's own Π telescope
(its leading Π binders; the body and the domains' own telescopes are left
alone), with the names consumed, outermost first. -/
def consumePiDomsAnn : Expr → Expr × List Name
  | .pi A B =>
    let a := Expr.consumeHeadAnn A
    let b := consumePiDomsAnn B
    (.pi a.1 b.1, a.2 ++ b.2)
  | e => (e, [])

/-- One outer binder domain, at outer position `i`: its head consumed;
at the positions `lo` to `hi` (the motive and the minors), the heads of
its own Π telescope's binder domains as well. -/
def consumeDomAnn (lo hi i : Nat) (A : Expr) : Expr × List Name :=
  if lo ≤ i ∧ i ≤ hi then
    ((consumePiDomsAnn (Expr.consumeHeadAnn A).1).1,
      (Expr.consumeHeadAnn A).2 ++ (consumePiDomsAnn (Expr.consumeHeadAnn A).1).2)
  else Expr.consumeHeadAnn A

/-- The outer telescope (leading Π or λ binders), from outer position `i`. -/
def consumeTeleAnn (lo hi : Nat) : Nat → Expr → Expr × List Name
  | i, .pi A B =>
    let a := consumeDomAnn lo hi i A
    let b := consumeTeleAnn lo hi (i + 1) B
    (.pi a.1 b.1, a.2 ++ b.2)
  | i, .lam A B =>
    let a := consumeDomAnn lo hi i A
    let b := consumeTeleAnn lo hi (i + 1) B
    (.lam a.1 b.1, a.2 ++ b.2)
  | _, e => (e, [])

/-- The generated recursor's type or one of its rules' right-hand sides with annotations consumed where
Lean's kernel consumes them (rules 1 to 3 above, with the exception stated there), with the names
consumed, in order. `nP`, `n` from `S`. -/
def consumeRecAnnW (S : IndSpec) (e : Expr) : Expr × List Name := consumeTeleAnn S.nP (S.nP + S.n) 0 e

/-- The generated recursor's type or rule, annotations consumed (`consumeRecAnnW`). This consumes less than Lean's
kernel removes (the exception above); what is left differs from Lean's only by definitional unfolding because, in a
file with every declaration accepted, a constant with one of the four names is the identity (`annNameWhy`). -/
def consumeRecAnn (S : IndSpec) (e : Expr) : Expr := (consumeRecAnnW S e).1

/-- Every annotation name the comparison consumes from `S`'s generated recursor and rules. -/
def annConsumedRec (S : IndSpec) : List Name :=
  (consumeRecAnnW S S.recType).2 ++ S.rules.flatMap fun x => (consumeRecAnnW S x.rhs).2

theorem nil_of_append_eq_nil {α : Type} {xs ys : List α} (h : xs ++ ys = []) : xs = [] ∧ ys = [] := by
  cases xs with
  | nil => exact ⟨rfl, h⟩
  | cons _ _ => exact absurd h (List.cons_ne_nil _ _)

theorem flatMap_eq_nil_mem {α β : Type} (f : α → List β) :
    ∀ (xs : List α), xs.flatMap f = [] → ∀ x ∈ xs, f x = []
  | [], _, x, hx => by simp at hx
  | y :: ys, h, x, hx => by
    rw [List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := nil_of_append_eq_nil h
    rcases List.mem_cons.mp hx with hx | hx
    · rw [hx]; exact h1
    · exact flatMap_eq_nil_mem f ys h2 x hx

theorem map_congr_mem {α β : Type} {f g : α → β} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.map f = xs.map g
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.map_cons, List.map_cons, h x (List.mem_cons_self ..),
      map_congr_mem (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- Nothing consumed at the head: the domain is unchanged. -/
theorem Expr.consumeHeadAnn_nil (e : Expr) (h : (Expr.consumeHeadAnn e).2 = []) :
    (Expr.consumeHeadAnn e).1 = e := by
  rcases e with _ | _ | _ | ⟨f, a⟩ | _ | _ | _ <;> try rfl
  rcases f with _ | _ | ⟨n, ls⟩ | ⟨g, b⟩ | _ | _ | _ <;> try rfl
  · rcases ls with _ | ⟨l, _ | ⟨l', ls⟩⟩ <;> try rfl
    cases hc : (n == "outParam" || n == "semiOutParam")
    · simp only [Expr.consumeHeadAnn, hc, Bool.cond_false]
    · simp only [Expr.consumeHeadAnn, hc, Bool.cond_true] at h <;> exact absurd h (List.cons_ne_nil _ _)
  · rcases g with _ | _ | ⟨n, ls⟩ | _ | _ | _ | _ <;> try rfl
    rcases ls with _ | ⟨l, _ | ⟨l', ls⟩⟩ <;> try rfl
    cases hc : (n == "optParam" || n == "autoParam")
    · simp only [Expr.consumeHeadAnn, hc, Bool.cond_false]
    · simp only [Expr.consumeHeadAnn, hc, Bool.cond_true] at h <;> exact absurd h (List.cons_ne_nil _ _)

theorem consumePiDomsAnn_nil : ∀ (e : Expr), (consumePiDomsAnn e).2 = [] → (consumePiDomsAnn e).1 = e
  | .pi A B, h => by
    simp only [consumePiDomsAnn] at h ⊢
    obtain ⟨h1, h2⟩ := nil_of_append_eq_nil h
    rw [Expr.consumeHeadAnn_nil A h1, consumePiDomsAnn_nil B h2]
  | .bvar _, _ => rfl
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .app _ _, _ => rfl
  | .lam _ _, _ => rfl
  | .letE _ _ _, _ => rfl

theorem consumeDomAnn_nil (lo hi i : Nat) (A : Expr) (h : (consumeDomAnn lo hi i A).2 = []) :
    (consumeDomAnn lo hi i A).1 = A := by
  by_cases hc : lo ≤ i ∧ i ≤ hi
  · have h' := h
    simp only [consumeDomAnn, ite_eq_left hc] at h' ⊢
    obtain ⟨h1, h2⟩ := nil_of_append_eq_nil h'
    rw [consumePiDomsAnn_nil _ h2, Expr.consumeHeadAnn_nil A h1]
  · have h' := h
    simp only [consumeDomAnn, ite_eq_right hc] at h' ⊢
    exact Expr.consumeHeadAnn_nil A h'

theorem consumeTeleAnn_nil (lo hi : Nat) :
    ∀ (i : Nat) (e : Expr), (consumeTeleAnn lo hi i e).2 = [] → (consumeTeleAnn lo hi i e).1 = e
  | i, .pi A B, h => by
    simp only [consumeTeleAnn] at h ⊢
    obtain ⟨h1, h2⟩ := nil_of_append_eq_nil h
    rw [consumeDomAnn_nil lo hi i A h1, consumeTeleAnn_nil lo hi (i + 1) B h2]
  | i, .lam A B, h => by
    simp only [consumeTeleAnn] at h ⊢
    obtain ⟨h1, h2⟩ := nil_of_append_eq_nil h
    rw [consumeDomAnn_nil lo hi i A h1, consumeTeleAnn_nil lo hi (i + 1) B h2]
  | _, .bvar _, _ => rfl
  | _, .sort _, _ => rfl
  | _, .const _ _, _ => rfl
  | _, .app _ _, _ => rfl
  | _, .letE _ _ _, _ => rfl

theorem consumeRecAnn_eq_self (S : IndSpec) (e : Expr) : (consumeRecAnnW S e).2 = [] → consumeRecAnn S e = e :=
  consumeTeleAnn_nil S.nP (S.nP + S.n) 0 e

/-! ### The identity requirement (con-leche's `annIdent`, in the fragment's syntax) -/

/-- The arity of Lean's four type annotations: `outParam`, `semiOutParam` ↦ 1; `optParam`,
`autoParam` ↦ 2; any other name is not an annotation.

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

/-- con-leche's `annWitness`: `D` is a constant `m` at no levels, and the constant `m ++ ".missing"`
is stored at no level parameters with type `D` (the prelude's `Lean.Syntax.missing`). -/
def annWitnessB (find? : Name → Option ConstInfo) : Expr → Bool
  | .const m [] =>
    match find? (m ++ ".missing") with
    | some ci => ci.type == Expr.const m [] && ci.lparams.isEmpty
    | none => false
  | _ => false

/-- con-leche's `annIdentVal`: one level parameter `p`; at arity 1 the value `fun (α : Sort p) => α`;
at arity 2 `fun (α : Sort p) (_ : D) => α` with `D` the bound `α` or a type `annWitnessB` admits. -/
def annIdentValB (find? : Name → Option ConstInfo) : List Name → Nat → Expr → Bool
  | [p], 1, .lam (.sort (.param p')) (.bvar 0) => p == p'
  | [p], 2, .lam (.sort (.param p')) (.lam D (.bvar 1)) =>
    p == p' && (D == Expr.bvar 0 || annWitnessB find? D)
  | _, _, _ => false

/-- **An annotation stored as the identity on its type argument** (con-leche's `annIdent`, our
syntax): `n` is one of Lean's four annotations (`annArity`), stored by `find?` as a definition with
exactly one level parameter `p` whose value is `fun (α : Sort p) => α` (`outParam`, `semiOutParam`)
or `fun (α : Sort p) (_ : D) => α` (`optParam`, `autoParam`) with `D` either `α` or a constant `m`
such that `m ++ ".missing"` is stored at no level parameters with type `D`. `compareRecords` asks it of every
annotation it consumes. Since 0.7.0 a declaration of one of the four names whose value fails the same value test
(`annIdentValB`) is itself declined, used or not (`annNameWhy`). -/
def annIdentB (find? : Name → Option ConstInfo) (n : Name) : Bool :=
  match annArity n, find? n with
  | some a, some ci =>
    match ci.kind with
    | .defn v => annIdentValB find? ci.lparams a v
    | _ => false
  | _, _ => false

/-! ### The four names, judged where they are declared (0.7.0)

Lean's kernel removes the four annotations by name and argument count wherever it makes a local while it checks an
inductive block: at the places `consumeRecAnn` treats, in a hypothesis's own binders, and while it walks every field's
telescope to see whether the field is recursive (`is_rec_argument`), there even behind a definition that the block's
text only names. It never asks what the constant is. If the file's constant of that name is not the identity on its
type argument, the removal changes the type, and Lean rejects blocks that the fragment's rules accept. No test on the
block's text can find every such place, so the constant itself is judged, where it is declared and whether or not
anything uses it: a declaration of one of the four names is declined unless it is a definition with the identity's
value (`annIdentValB`). A theorem, a type former, a constructor or a recursor of such a name is never that. The
decline comes after the declaration's own check has succeeded, so an ill-typed declaration is still rejected. -/

/-- Why a declaration of the name `n` is declined (0.7.0). -/
def annNotIdentWhy (n : Name) : String :=
  s!"{n} is a name Lean's kernel removes from binder types, and it is not declared as the identity on its type argument"

/-- **The reason to decline a declaration of the constant `n`**, if there is one: `n` is one of the four annotation
names (`annArity`), and `v`, its value when it is a definition (`none` for a theorem, a type former, a constructor or a
recursor), is not the identity `annIdentValB` admits at the level parameters `lps`, with `find?` the constants stored
before the declaration. It spends no work budget. -/
def annNameWhy (find? : Name → Option ConstInfo) (n : Name) (lps : List Name) (v : Option Expr) : Option String :=
  match annArity n with
  | none => none
  | some a =>
    match v with
    | some v => if annIdentValB find? lps a v = true then none else some (annNotIdentWhy n)
    | none => some (annNotIdentWhy n)

/-- A definition of one of the four names that is not declined has the identity's value. -/
theorem annNameWhy_defn {find? : Name → Option ConstInfo} {n : Name} {lps : List Name} {v : Expr} {a : Nat}
    (ha : annArity n = some a) (h : annNameWhy find? n lps (some v) = none) : annIdentValB find? lps a v = true := by
  by_cases hv : annIdentValB find? lps a v = true
  · exact hv
  · simp [annNameWhy, ha, hv] at h

/-- Anything else of one of the four names is declined. -/
theorem annNameWhy_other {find? : Name → Option ConstInfo} {n : Name} {lps : List Name} {a : Nat}
    (ha : annArity n = some a) : annNameWhy find? n lps none ≠ none := by
  simp [annNameWhy, ha]

/-! ## The file's records against the generated ones -/

/-- **The file's records agree with the block the fragment generates
from `S`, the recursor up to Lean's consumed binder annotations, on these
fields and no others**: one type record and one recursor record; the
type record's name (`c.name`), level parameters (`c.lparams`), type
(`c.type`) and constructor list (`ctors`); as many constructor records
as constructors, and for each constructor the record 0.3.2 reads (found
by name), its level parameters and its type; the recursor record's name,
level parameters, type and K flag (`k`); its rules' constructors, field
counts and right-hand sides. (0.5.0) The recursor's type and the rules'
right-hand sides are compared with the generated ones after the
annotations Lean's kernel consumes are consumed from them
(`consumeRecAnn`); everything else is compared exactly. For a block from
which nothing is consumed (`annConsumedRec S = []`) this is exactly
0.4.1's `BlockMatches`, kept as `BlockMatchesExact`
(`BlockMatches_iff_exact`); that each consumed annotation is stored as
the identity is a separate fact of an accepted block
(`accepted_block_annotations`, `run_blocks_annotations`), not part of this
definition. For a reflexive field whose own binders are annotated the
consumption is less than Lean's (section "Lean's consumed binder
annotations", the exception).

Not compared here: the type record's `numParams` (it fixes how `S` is
read), the constructor records' `numParams`, `numFields`, `cidx` and
`induct` claims, and the recursor's `numParams`, `numMotives`,
`numMinors` and `numIndices`, each checked while the specification is
read (`blockSpec`, `ctorSpec`); and the type record's `numIndices`,
compared with nothing by the core (like the export's `isRec`, which the reader
drops), as in 0.3.2 and in Lean's kernel, which never reads it. The projection
reader requires zero indices, and `verify`'s comparison with Lean's library
(`KernelNames.lean`) checks the type record's count too. -/
def BlockMatches (types : List Checker.Translate.FIndType) (ctors : List Checker.Translate.FCtor)
    (recs : List Checker.Translate.FRec) (S : IndSpec) : Prop :=
  ∃ t r, types = [t] ∧ recs = [r] ∧ S.nest = none ∧
    t.c.name = S.name ∧ t.c.lparams = S.lparams ∧ t.c.type = S.indType ∧
    t.ctors = S.ctors.map (·.name) ∧ ctors.length = S.ctors.length ∧
    (∀ c ∈ S.ctors, ∃ cr, ctors.find? (·.c.name == c.name) = some cr ∧
      cr.c.lparams = S.lparams ∧ cr.c.type = S.ctorType c) ∧
    r.c.name = S.recName ∧ r.c.lparams = S.recLparams ∧ r.c.type = consumeRecAnn S S.recType ∧ r.k = S.isK ∧
    r.rules.map (fun x => (x.ctor, x.nfields, x.rhs)) =
      S.rules.map (fun x => (x.ctor, x.nfields, consumeRecAnn S x.rhs))

/-- **0.4.1's `BlockMatches`, verbatim, renamed** (proved-core 0.5.0): the file's
records agree with the block the fragment generates from `S` on the fields `BlockMatches` names,
the recursor's type and the rules' right-hand sides exactly (no annotation consumed). It agrees
with `BlockMatches` on every block from which nothing is consumed (`BlockMatches_iff_exact`). -/
def BlockMatchesExact (types : List Checker.Translate.FIndType) (ctors : List Checker.Translate.FCtor)
    (recs : List Checker.Translate.FRec) (S : IndSpec) : Prop :=
  ∃ t r, types = [t] ∧ recs = [r] ∧ S.nest = none ∧
    t.c.name = S.name ∧ t.c.lparams = S.lparams ∧ t.c.type = S.indType ∧
    t.ctors = S.ctors.map (·.name) ∧ ctors.length = S.ctors.length ∧
    (∀ c ∈ S.ctors, ∃ cr, ctors.find? (·.c.name == c.name) = some cr ∧
      cr.c.lparams = S.lparams ∧ cr.c.type = S.ctorType c) ∧
    r.c.name = S.recName ∧ r.c.lparams = S.recLparams ∧ r.c.type = S.recType ∧ r.k = S.isK ∧
    r.rules.map (fun x => (x.ctor, x.nfields, x.rhs)) =
      S.rules.map (fun x => (x.ctor, x.nfields, x.rhs))

/-- With nothing consumed, `BlockMatches` is 0.4.1's (`BlockMatchesExact`). -/
theorem BlockMatches_iff_exact {types : List Checker.Translate.FIndType} {ctors : List Checker.Translate.FCtor}
    {recs : List Checker.Translate.FRec} {S : IndSpec} (h : annConsumedRec S = []) :
    BlockMatches types ctors recs S ↔ BlockMatchesExact types ctors recs S := by
  obtain ⟨h1, h2⟩ := nil_of_append_eq_nil h
  have hT : consumeRecAnn S S.recType = S.recType := consumeRecAnn_eq_self S S.recType h1
  have hR : S.rules.map (fun x => (x.ctor, x.nfields, consumeRecAnn S x.rhs)) =
      S.rules.map (fun x => (x.ctor, x.nfields, x.rhs)) :=
    map_congr_mem fun x hx => by
      simp only [consumeRecAnn_eq_self S x.rhs (flatMap_eq_nil_mem _ S.rules h2 x hx)]
  unfold BlockMatches BlockMatchesExact
  rw [hT, hR]

namespace InductSpec

/-- Are two of con-leche's terms equal? (0.8.0) Both converted with `p`, in one conversion, then `synEq`. (0.9.2) The conversion is
charged: a block's check makes one for each constructor and each rule. -/
def exprEq (p : SPool) (a b : Expr) : CM E {r : Bool // r = true → a = b} := do
  chargeNodes [a, b]
  let t := toTm2 p a b
  let ⟨r, h⟩ ← ProvedCore.synEq t.1.1 t.2.1
  pure ⟨r, fun hr => t.1.2.symm.trans ((congrArg Tm.toExpr (h hr)).trans t.2.2)⟩

/-- The annotations off the head of a binder's domain by name and number of arguments alone, as Lean's own function goes: at any number of levels, where
`Expr.consumeHeadAnn` asks for one. -/
def consumeHeadAnyLevels : Expr → Expr
  | .app (.const n ls) a => if n == "outParam" || n == "semiOutParam" then consumeHeadAnyLevels a else .app (.const n ls) a
  | .app (.app (.const n ls) a) d => if n == "optParam" || n == "autoParam" then consumeHeadAnyLevels a else .app (.app (.const n ls) a) d
  | e => e

/-- `f` at the domains of a term's leading Πs, but for the first `k`. -/
def mapDomsFrom (f : Expr → Expr) : Nat → Expr → Expr
  | 0, .pi A B => .pi (f A) (mapDomsFrom f 0 B)
  | k + 1, .pi A B => .pi A (mapDomsFrom f k B)
  | _, e => e

def mapLamDoms (f : Expr → Expr) : Expr → Expr
  | .lam A b => .lam (f A) (mapLamDoms f b)
  | e => e

def mapArgs (f : Expr → Expr) : Expr → Expr
  | .app g a => .app (mapArgs f g) (f a)
  | e => e

/-- (0.9.2) The generated recursor's type or rule as Lean writes it: the annotations consumed at the three kinds of places that the section above names, and where
`consumeRecAnn` leaves them: in the binders of each induction hypothesis (in the minor premises after the constructor's fields, and in a rule's values of the
hypotheses, which are its body's only arguments that are λs), and at any number of levels. `i` is the outer position. Read by no proof: it tells apart two
reasons why there is no equation. -/
def leanRecAnn (S : IndSpec) : (i : Nat) → Expr → Expr
  | i, .pi A B => .pi (dom i A) (leanRecAnn S (i + 1) B)
  | i, .lam A b => .lam (dom i A) (leanRecAnn S (i + 1) b)
  | _, e => mapArgs (mapLamDoms consumeHeadAnyLevels) e
where
  dom (i : Nat) (A : Expr) : Expr :=
    let A := consumeHeadAnyLevels A
    if S.nP ≤ i ∧ i ≤ S.nP + S.n then
      let A := mapDomsFrom consumeHeadAnyLevels 0 A
      match i - S.nP with
      | 0 => A
      | j + 1 => match S.ctors[j]? with
        | some c => mapDomsFrom (mapDomsFrom consumeHeadAnyLevels 0) c.fields.length A
        | none => A
    else A

/-- Syntactic equality of a recursor's type or rule with the generated one. A difference rejects; but (0.9.2) a term that is exactly what Lean writes
(`leanRecAnn`) declines: it is right, and there is no proof here that it may stand for the generated one. (Until 0.9.1 it was rejected.) -/
def eqOrAnn (p : SPool) (S : IndSpec) (a b : Expr) (msg : String) : CM E (PLift (a = b)) := do
  let ⟨r, h⟩ ← exprEq p a b
  if hr : r = true then return ⟨h hr⟩
  if (← exprEq p a (leanRecAnn S 0 b)).1 then
    decline s!"{msg}: Lean takes an annotation (outParam, optParam and the like) off a binder where this comparison leaves it (in an induction hypothesis, or at another number of levels than one)"
  reject msg

/-- Syntactic equality, a difference declining. -/
def eqOrDecline (p : SPool) (a b : Expr) (msg : String) : CM E (PLift (a = b)) := do
  let ⟨r, h⟩ ← exprEq p a b
  if hr : r = true then pure ⟨h hr⟩ else decline msg

/-- A fact that holds by construction of the specification: its failure
is an internal decline. -/
def needEq {α : Type} [DecidableEq α] (a b : α) (msg : String) : CM E (PLift (a = b)) :=
  if h : a = b then pure ⟨h⟩ else decline msg

/-- 0.3.2's loop over the rules (`compareRecords` 421-425), along the zip;
(0.5.0) each generated right-hand side with Lean's annotations consumed
(`consumeRecAnn S`). -/
def rulesMatch (p : SPool) (S : IndSpec) (rn : Name) : (rs : List FRule) → (gs : List RecRule) →
    CM E (PLift (∀ p ∈ rs.zip gs, p.1.ctor = p.2.ctor ∧ p.1.nfields = p.2.nfields ∧
      p.1.rhs = consumeRecAnn S p.2.rhs))
  | [], _ => pure ⟨fun p hp => by simp at hp⟩
  | _ :: _, [] => pure ⟨fun p hp => by simp at hp⟩
  | rl :: rs, gl :: gs => do
    let ⟨hcn⟩ ← if h : rl.ctor = gl.ctor ∧ rl.nfields = gl.nfields then pure (PLift.up h)
      else reject s!"a rule of {rn} is not for constructor {gl.ctor} with {gl.nfields} fields"
    let ⟨hrhs⟩ ← eqOrAnn p S rl.rhs (consumeRecAnn S gl.rhs)
      s!"the rule of {rn} for {gl.ctor} is not the generated one"
    let ⟨hs⟩ ← rulesMatch p S rn rs gs
    pure ⟨fun p hp => by
      rcases (by simpa using hp : p = (rl, gl) ∨ p ∈ rs.zip gs) with h | h
      · subst h; exact ⟨hcn.1, hcn.2, hrhs⟩
      · exact hs p h⟩

theorem map_eq_of_zip {α β γ : Type} {f : α → γ} {g : β → γ} :
    ∀ {as : List α} {bs : List β}, as.length = bs.length →
      (∀ p ∈ as.zip bs, f p.1 = g p.2) → as.map f = bs.map g
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | a :: as, b :: bs, hl, h => by
    have h1 : f a = g b := h (a, b) (by simp)
    have h2 : as.map f = bs.map g :=
      map_eq_of_zip (by simpa using hl) (fun p hp => h p (by simp [hp]))
    simp [h1, h2]

theorem rules_length (S : IndSpec) : S.rules.length = S.ctors.length := by
  simp [IndSpec.rules, IndSpec.n]

end InductSpec

open InductSpec in
/-- **0.3.2's `compareRecords`**, returning the equations: the former's
type and each constructor's type against the generated ones (a
difference is an internal decline), then the recursor's type, its K
flag, its rule count and each rule (a difference rejects), in 0.3.2's
order and with its messages; then the facts that hold by construction
of `S` (internal declines). (0.5.0) The recursor's type and the rules
are compared with the generated ones after Lean's annotations are
consumed (`consumeRecAnn`), and before the recursor's type every name
the comparison consumes (`annConsumedRec S`, in order) must be stored
in `env` as the identity on its type argument (`annIdentB`): the first
that is not declines (0.9.2; until 0.9.1 it rejected, also where the name is the block's own: Lean goes by the name alone, and such a
file, whose declaration of the name is declined anyway, may be valid). Neither step spends work budget. (0.7.0) In a run
a constant with one of those names that is not the identity was declined
where it was declared and is stored as an assumption, so the file is not
accepted whatever this comparison says. -/
def compareRecords (env : PEnv) (S : IndSpec) (types : List Checker.Translate.FIndType)
    (ctors : List Checker.Translate.FCtor) (recs : List Checker.Translate.FRec)
    (hS : specOfE types ctors recs = .ok S) :
    CM E (PLift (BlockMatches types ctors recs S ∧
      ∀ n ∈ annConsumedRec S, annIdentB env.env.find? n = true)) :=
  have hnest : S.nest = none := specOfE_nest hS
  match types, recs with
  | [t], [r] => do
    let ⟨hT⟩ ← eqOrDecline env.pool t.c.type S.indType
      s!"internal: {S.name}'s type is not the one generated from its specification"
    let ⟨hC⟩ ← allMem (P := fun c => ∃ cr, ctors.find? (·.c.name == c.name) = some cr ∧
        cr.c.lparams = S.lparams ∧ cr.c.type = S.ctorType c) S.ctors (fun c _ => do
      match hf : ctors.find? (·.c.name == c.name) with
      | none => decline s!"internal: no record for {c.name}"
      | some cr =>
        let ⟨hct⟩ ← eqOrDecline env.pool cr.c.type (S.ctorType c)
          s!"internal: constructor {c.name}'s type is not the one generated from its specification"
        let ⟨hcl⟩ ← needEq cr.c.lparams S.lparams
          s!"internal: constructor {c.name}'s level parameters are not {S.name}'s"
        pure ⟨⟨cr, hf, hcl, hct⟩⟩)
    let ⟨hA⟩ ← allMem (P := fun n => annIdentB env.env.find? n = true) (annConsumedRec S) (fun n _ =>
      if h : annIdentB env.env.find? n = true then pure ⟨h⟩
      else decline s!"the recursor generated for {S.name} consumes the annotation {n}, which is not stored as the identity on its type argument")
    let ⟨hR⟩ ← eqOrAnn env.pool S r.c.type (consumeRecAnn S S.recType)
      s!"{r.c.name}'s type is not the recursor generated from the block"
    let ⟨hK⟩ ← if h : r.k = S.isK then pure (PLift.up h)
      else reject s!"{r.c.name} declares the K flag {r.k}; the generated recursor's is {S.isK}"
    let ⟨hN⟩ ← if h : r.rules.length = S.ctors.length then pure (PLift.up h)
      else reject s!"{r.c.name} has {r.rules.length} rules; the block has {S.ctors.length} constructors"
    let ⟨hRl⟩ ← rulesMatch env.pool S r.c.name r.rules S.rules
    let ⟨h1⟩ ← needEq t.c.name S.name s!"internal: {S.name}'s record has another name"
    let ⟨h2⟩ ← needEq t.c.lparams S.lparams
      s!"internal: {S.name}'s record has other level parameters"
    let ⟨h3⟩ ← needEq t.ctors (S.ctors.map (·.name))
      s!"internal: {S.name}'s record lists other constructors"
    let ⟨h4⟩ ← needEq ctors.length S.ctors.length
      s!"internal: the block {S.name} carries another number of constructor records"
    let ⟨h5⟩ ← needEq r.c.name S.recName s!"internal: {S.name}'s recursor record has another name"
    let ⟨h6⟩ ← needEq r.c.lparams S.recLparams
      s!"internal: {r.c.name}'s level parameters are not the generated recursor's"
    pure ⟨⟨by
      unfold BlockMatches
      exact ⟨t, r, rfl, rfl, hnest, h1, h2, hT, h3, h4, hC, h5, h6, hR, hK,
        map_eq_of_zip (by rw [hN, rules_length]) (fun p hp => by
          obtain ⟨a, b, c⟩ := hRl p hp
          simp only [a, b, c])⟩, hA⟩⟩
  | _, _ => decline "internal: the block is not one type record and one recursor record"

end ProvedCore
