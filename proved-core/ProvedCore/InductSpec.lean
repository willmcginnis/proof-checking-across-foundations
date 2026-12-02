/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core (2026-11-30): a block's specification read
off its records, and the records compared with the generated ones.
Adapted from the small checker's `checker/Checker/Induct.lean` at 0.3.2
(65a990d): `checkBlock`'s shape tests (429-434), `blockSpec` (213-250),
`ctorSpec` (165-199), `elimOf` (201-211), `compareRecords` (408-425).
-/
import Checker.Translate
import Fragment.Decl
import ProvedCore.Basics
import ProvedCore.Env
import ProvedCore.Term
import ProvedCore.Lists

/-!
# The specification of a block, and its records against the generated ones

**Reading the specification** is a port of 0.3.2's `blockSpec` with
`checkBlock`'s shape tests: the same tests in the same order, the same
messages, the same rejects and declines. A reject stops at once; a
decline or a limit met in a constructor is kept and raised after the
remaining constructors have been read, so a reject found later wins, as
in 0.3.2 (`soft`). The depth bound of every term walk is 0.3.2's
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
(which the reader does not keep), is never compared at all, as in
0.3.2 and in Lean's kernel, which never reads them: the index count is
taken from the type's binders, and the recursor's count is checked
against that (0.3.2's mutant `flags-type-ignored`, a type record
declaring 0 indices and `isRec` false, is accepted by both cores).
After 0.3.2's checks `compareRecords` checks the facts that hold by
construction of the specification (names, level parameters, the record
list's shape); each failure there is a decline marked "internal" and
cannot happen after `specOfE`.

**The constructor records are found by name**, as 0.3.2 finds them
(`List.find?`): the reader keeps them in the export record's order
(`Translate.lean` 592-599), which need not be the type record's order,
and 0.3.2 checks a record's `cidx` claim only where it makes one.
-/

namespace ProvedCore

open Fragment
open Checker.Translate (FIndType FCtor FRec FRule)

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

/-- `decide (a = b)` with 0.3.2's depth bound and a tick per node (`synEqGo`). -/
def synEqGo (tk : m Unit) : Nat → Expr → Expr → m Bool
  | 0, _, _ => eDepth
  | d + 1, a, b => do
    tk
    match a, b with
    | .bvar i, .bvar j => pure (i == j)
    | .sort u, .sort v => pure (u == v)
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
earlier fields. -/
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
    unless tele.isEmpty do
      eDecline s!"a reflexive field (a function into {I}): in the fragment, not supported by this checker"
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
    (recs : List Checker.Translate.FRec) : CM IndBase :=
  InductSpec.specBase (m := CM) tick types ctors recs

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

/-! ## The file's records against the generated ones -/

/-- **The file's records agree with the block the fragment generates
from `S`, on these fields and no others**: one type record and one
recursor record; the type record's name (`c.name`), level parameters
(`c.lparams`), type (`c.type`) and constructor list (`ctors`); as many
constructor records as constructors, and for each constructor the record
0.3.2 reads (found by name), its level parameters and its type; the
recursor record's name, level parameters, type and K flag (`k`); its
rules' constructors, field counts and right-hand sides.

Not compared here: the type record's `numParams` (it fixes how `S` is
read), the constructor records' `numParams`, `numFields`, `cidx` and
`induct` claims, and the recursor's `numParams`, `numMotives`,
`numMinors` and `numIndices`, each checked while the specification is
read (`blockSpec`, `ctorSpec`); and the type record's `numIndices`,
never compared anywhere (like the export's `isRec`, which the reader
drops), as in 0.3.2 and in Lean's kernel, which never reads it. -/
def BlockMatches (types : List Checker.Translate.FIndType) (ctors : List Checker.Translate.FCtor)
    (recs : List Checker.Translate.FRec) (S : IndSpec) : Prop :=
  ∃ t r, types = [t] ∧ recs = [r] ∧ S.nest = none ∧
    t.c.name = S.name ∧ t.c.lparams = S.lparams ∧ t.c.type = S.indType ∧
    t.ctors = S.ctors.map (·.name) ∧ ctors.length = S.ctors.length ∧
    (∀ c ∈ S.ctors, ∃ cr, ctors.find? (·.c.name == c.name) = some cr ∧
      cr.c.lparams = S.lparams ∧ cr.c.type = S.ctorType c) ∧
    r.c.name = S.recName ∧ r.c.lparams = S.recLparams ∧ r.c.type = S.recType ∧ r.k = S.isK ∧
    r.rules.map (fun x => (x.ctor, x.nfields, x.rhs)) =
      S.rules.map (fun x => (x.ctor, x.nfields, x.rhs))

namespace InductSpec

/-- Syntactic equality, a difference rejecting. -/
def eqOrReject (a b : Expr) (msg : String) : CM (PLift (a = b)) := do
  let ⟨r, h⟩ ← ProvedCore.synEq a b
  if hr : r = true then pure ⟨h hr⟩ else reject msg

/-- Syntactic equality, a difference declining. -/
def eqOrDecline (a b : Expr) (msg : String) : CM (PLift (a = b)) := do
  let ⟨r, h⟩ ← ProvedCore.synEq a b
  if hr : r = true then pure ⟨h hr⟩ else decline msg

/-- A fact that holds by construction of the specification: its failure
is an internal decline. -/
def needEq {α : Type} [DecidableEq α] (a b : α) (msg : String) : CM (PLift (a = b)) :=
  if h : a = b then pure ⟨h⟩ else decline msg

/-- 0.3.2's loop over the rules (`compareRecords` 421-425), along the zip. -/
def rulesMatch (rn : Name) : (rs : List FRule) → (gs : List RecRule) →
    CM (PLift (∀ p ∈ rs.zip gs, p.1.ctor = p.2.ctor ∧ p.1.nfields = p.2.nfields ∧ p.1.rhs = p.2.rhs))
  | [], _ => pure ⟨fun p hp => by simp at hp⟩
  | _ :: _, [] => pure ⟨fun p hp => by simp at hp⟩
  | rl :: rs, gl :: gs => do
    let ⟨hcn⟩ ← if h : rl.ctor = gl.ctor ∧ rl.nfields = gl.nfields then pure (PLift.up h)
      else reject s!"a rule of {rn} is not for constructor {gl.ctor} with {gl.nfields} fields"
    let ⟨hrhs⟩ ← eqOrReject rl.rhs gl.rhs s!"the rule of {rn} for {gl.ctor} is not the generated one"
    let ⟨hs⟩ ← rulesMatch rn rs gs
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
of `S` (internal declines). -/
def compareRecords (S : IndSpec) (types : List Checker.Translate.FIndType)
    (ctors : List Checker.Translate.FCtor) (recs : List Checker.Translate.FRec)
    (hS : specOfE types ctors recs = .ok S) : CM (PLift (BlockMatches types ctors recs S)) :=
  have hnest : S.nest = none := specOfE_nest hS
  match types, recs with
  | [t], [r] => do
    let ⟨hT⟩ ← eqOrDecline t.c.type S.indType
      s!"internal: {S.name}'s type is not the one generated from its specification"
    let ⟨hC⟩ ← allMem (P := fun c => ∃ cr, ctors.find? (·.c.name == c.name) = some cr ∧
        cr.c.lparams = S.lparams ∧ cr.c.type = S.ctorType c) S.ctors (fun c _ => do
      match hf : ctors.find? (·.c.name == c.name) with
      | none => decline s!"internal: no record for {c.name}"
      | some cr =>
        let ⟨hct⟩ ← eqOrDecline cr.c.type (S.ctorType c)
          s!"internal: constructor {c.name}'s type is not the one generated from its specification"
        let ⟨hcl⟩ ← needEq cr.c.lparams S.lparams
          s!"internal: constructor {c.name}'s level parameters are not {S.name}'s"
        pure ⟨⟨cr, hf, hcl, hct⟩⟩)
    let ⟨hR⟩ ← eqOrReject r.c.type S.recType
      s!"{r.c.name}'s type is not the recursor generated from the block"
    let ⟨hK⟩ ← if h : r.k = S.isK then pure (PLift.up h)
      else reject s!"{r.c.name} declares the K flag {r.k}; the generated recursor's is {S.isK}"
    let ⟨hN⟩ ← if h : r.rules.length = S.ctors.length then pure (PLift.up h)
      else reject s!"{r.c.name} has {r.rules.length} rules; the block has {S.ctors.length} constructors"
    let ⟨hRl⟩ ← rulesMatch r.c.name r.rules S.rules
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
    pure ⟨by
      unfold BlockMatches
      exact ⟨t, r, rfl, rfl, hnest, h1, h2, hT, h3, h4, hC, h5, h6, hR, hK,
        map_eq_of_zip (by rw [hN, rules_length]) (fun p hp => by
          obtain ⟨a, b, c⟩ := hRl p hp
          simp only [a, b, c])⟩⟩
  | _, _ => decline "internal: the block is not one type record and one recursor record"

end ProvedCore
