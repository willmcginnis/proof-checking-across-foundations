/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.12.0 (2026-12-23; the clause for projections 0.12.1, the same day; words 0.13.0). New: the format of an export file and the meaning of its records, as definitions.
-/
import ProvedCore.AxiomFile
import ProvedCore.StrLit

/-!
# An export file: how it is written, and what it says

**This file is a specification.** The theorem about the bytes of a file (`verifyBytes_yes`, in bounded-fragment/link/) speaks of an export file by these
definitions and no others. Nothing can prove them right: they have to be read. Part 1 is to be compared with the exporter's own source, `Export.lean` of
https://github.com/leanprover/lean4export at commit cd26dd8, built with a Lean before 4.38 (then it writes format 3.1.0, the only one described here; with a later Lean it writes 3.2.0, which gets no yes; its
document is `format_ndjson.md`), part 2 with what Lean means by a constant's name, its statement and its proof.

* **Part 1, the writer.** A file is a header and a list of records (`File`). `File.text` is the text the exporter writes for them: one JSON object on a line, no
  spaces, the keys of every object in alphabetical order.
* **Part 2, the meaning.** `File.Says recs`: the file's records say the declarations `recs`, which are what the check judges. Four things are
  written there otherwise than in the file, each named where it is done: a name is its text, a number and a string are terms, and so is a projection. The check judges what is written: that a proof is accepted there is not
  that Lean's kernel would accept it with the projections and numbers as they stand in the file.
-/

namespace ProvedCore.ExportFile

open Fragment (Level Expr Name)
open Checker.Translate (FConst FRule FIndType FCtor FRec)

/-! ## Part 1: the records and the writer

Names, levels and terms are numbered in the order in which they stand in the file, each kind by itself: names and levels from 1, since the name with no part and the level 0
are number 0 and are not written; terms from 0. Everywhere below, a `Nat` that stands for a name, a level or a term is such a number. -/

/-- A name: a shorter one with a part added, a string or a number. -/
inductive NameRec where
  | str (pre : Nat) (s : String)
  | num (pre : Nat) (n : Nat)
  deriving DecidableEq, Inhabited

/-- A universe level. -/
inductive LevelRec where
  | succ (u : Nat)
  | max (a b : Nat)
  | imax (a b : Nat)
  | param (name : Nat)
  deriving DecidableEq, Inhabited

/-- How a binder is written in Lean: `(x : A)`, `{x : A}`, `⦃x : A⦄`, `[x : A]`. -/
inductive Binder where
  | default | implicit | strictImplicit | instImplicit
  deriving DecidableEq, Inhabited

/-- A term. A variable is the number of binders between it and its own. -/
inductive TermRec where
  | bvar (k : Nat)
  | sort (u : Nat)
  | const (name : Nat) (us : List Nat)
  | app (f a : Nat)
  | lam (name : Nat) (bi : Binder) (type body : Nat)
  | forallE (name : Nat) (bi : Binder) (type body : Nat)
  | letE (name : Nat) (nondep : Bool) (type value body : Nat)
  | proj (typeName idx struct : Nat)
  | natVal (n : Nat)
  | strVal (s : String)
  deriving DecidableEq, Inhabited

/-- What every constant has: its name, the names of its level parameters, its type. -/
structure Const where
  name : Nat
  levelParams : List Nat
  type : Nat
  deriving DecidableEq, Inhabited

inductive Hints where
  | «abbrev» | «opaque»
  | regular (n : Nat)
  deriving DecidableEq, Inhabited

inductive Safety where
  | safe | «unsafe» | «partial»
  deriving DecidableEq, Inhabited

inductive QuotKind where
  | type | ctor | lift | ind
  deriving DecidableEq, Inhabited

/-- An inductive type of a block. -/
structure TypeRec where
  const : Const
  all : List Nat
  ctors : List Nat
  isRec : Bool
  isReflexive : Bool
  isUnsafe : Bool
  numIndices : Nat
  numNested : Nat
  numParams : Nat
  deriving DecidableEq, Inhabited

/-- A constructor. -/
structure CtorRec where
  const : Const
  cidx : Nat
  induct : Nat
  isUnsafe : Bool
  numFields : Nat
  numParams : Nat
  deriving DecidableEq, Inhabited

/-- A recursor's rule for one constructor. -/
structure RuleRec where
  ctor : Nat
  nfields : Nat
  rhs : Nat
  deriving DecidableEq, Inhabited

/-- A recursor. -/
structure RecRec where
  const : Const
  all : List Nat
  isUnsafe : Bool
  k : Bool
  numIndices : Nat
  numMinors : Nat
  numMotives : Nat
  numParams : Nat
  rules : List RuleRec
  deriving DecidableEq, Inhabited

/-- A constant, or an inductive type with its constructors and recursors. -/
inductive DeclRec where
  | axiomD (c : Const) (isUnsafe : Bool)
  | defnD (c : Const) (value : Nat) (hints : Hints) (safety : Safety) (all : List Nat)
  | thmD (c : Const) (value : Nat) (all : List Nat)
  | opaqueD (c : Const) (value : Nat) (isUnsafe : Bool) (all : List Nat)
  | quotD (c : Const) (kind : QuotKind)
  | indD (types : List TypeRec) (ctors : List CtorRec) (recs : List RecRec)
  deriving DecidableEq, Inhabited

/-- A line of the file after the first. -/
inductive Record where
  | name (n : NameRec)
  | level (l : LevelRec)
  | term (t : TermRec)
  | decl (d : DeclRec)
  deriving DecidableEq, Inhabited

/-- What the first line states, beside the format's version, which is always 3.1.0. -/
structure Header where
  exporterName : String
  exporterVersion : String
  leanGithash : String
  leanVersion : String
  deriving DecidableEq, Inhabited

/-- **An export file.** -/
structure File where
  header : Header
  records : List Record
  deriving DecidableEq, Inhabited

/-! ### The text -/

/-- A character inside a JSON string. -/
def escape (c : Char) : String :=
  if c = '"' then "\\\"" else if c = '\\' then "\\\\" else if c = '\n' then "\\n" else if c = '\r' then "\\r"
  else if c.toNat < 32 then String.ofList ['\\', 'u', '0', '0', Nat.digitChar (c.toNat / 16), Nat.digitChar (c.toNat % 16)]
  else String.ofList [c]

/-- A JSON string. -/
def quote (s : String) : String := s.foldl (fun out c => out ++ escape c) "\"" ++ "\""

/-- A JSON list. -/
def list {α : Type} (item : α → String) : List α → String
  | [] => "[]"
  | x :: xs => xs.foldl (fun out y => out ++ "," ++ item y) ("[" ++ item x) ++ "]"

def nat (n : Nat) : String := n.repr
def nats (l : List Nat) : String := list nat l
def bool (b : Bool) : String := if b then "true" else "false"

def Binder.text : Binder → String
  | .default => "\"default\"" | .implicit => "\"implicit\"" | .strictImplicit => "\"strictImplicit\"" | .instImplicit => "\"instImplicit\""

def Hints.text : Hints → String
  | .abbrev => "\"abbrev\"" | .opaque => "\"opaque\""
  | .regular n => "{\"regular\":" ++ nat n ++ "}"

def Safety.text : Safety → String
  | .safe => "\"safe\"" | .unsafe => "\"unsafe\"" | .partial => "\"partial\""

def QuotKind.text : QuotKind → String
  | .type => "\"type\"" | .ctor => "\"ctor\"" | .lift => "\"lift\"" | .ind => "\"ind\""

/-- Name number `i`. -/
def NameRec.line (i : Nat) : NameRec → String
  | .str p s => "{\"in\":" ++ nat i ++ ",\"str\":{\"pre\":" ++ nat p ++ ",\"str\":" ++ quote s ++ "}}\n"
  | .num p n => "{\"in\":" ++ nat i ++ ",\"num\":{\"i\":" ++ nat n ++ ",\"pre\":" ++ nat p ++ "}}\n"

/-- Level number `i`. -/
def LevelRec.line (i : Nat) : LevelRec → String
  | .succ u => "{\"il\":" ++ nat i ++ ",\"succ\":" ++ nat u ++ "}\n"
  | .max a b => "{\"il\":" ++ nat i ++ ",\"max\":[" ++ nat a ++ "," ++ nat b ++ "]}\n"
  | .imax a b => "{\"il\":" ++ nat i ++ ",\"imax\":[" ++ nat a ++ "," ++ nat b ++ "]}\n"
  | .param n => "{\"il\":" ++ nat i ++ ",\"param\":" ++ nat n ++ "}\n"

/-- Term number `i`. -/
def TermRec.line (i : Nat) : TermRec → String
  | .bvar k => "{\"bvar\":" ++ nat k ++ ",\"ie\":" ++ nat i ++ "}\n"
  | .sort u => "{\"ie\":" ++ nat i ++ ",\"sort\":" ++ nat u ++ "}\n"
  | .const n us => "{\"const\":{\"name\":" ++ nat n ++ ",\"us\":" ++ nats us ++ "},\"ie\":" ++ nat i ++ "}\n"
  | .app f a => "{\"app\":{\"arg\":" ++ nat a ++ ",\"fn\":" ++ nat f ++ "},\"ie\":" ++ nat i ++ "}\n"
  | .lam x b t e => "{\"ie\":" ++ nat i ++ ",\"lam\":{\"binderInfo\":" ++ b.text ++ ",\"body\":" ++ nat e ++ ",\"name\":" ++ nat x ++ ",\"type\":" ++ nat t ++ "}}\n"
  | .forallE x b t e => "{\"forallE\":{\"binderInfo\":" ++ b.text ++ ",\"body\":" ++ nat e ++ ",\"name\":" ++ nat x ++ ",\"type\":" ++ nat t ++ "},\"ie\":" ++ nat i ++ "}\n"
  | .letE x d t v e => "{\"ie\":" ++ nat i ++ ",\"letE\":{\"body\":" ++ nat e ++ ",\"name\":" ++ nat x ++ ",\"nondep\":" ++ bool d ++ ",\"type\":" ++ nat t ++ ",\"value\":" ++ nat v ++ "}}\n"
  | .proj n k s => "{\"ie\":" ++ nat i ++ ",\"proj\":{\"idx\":" ++ nat k ++ ",\"struct\":" ++ nat s ++ ",\"typeName\":" ++ nat n ++ "}}\n"
  | .natVal n => "{\"ie\":" ++ nat i ++ ",\"natVal\":\"" ++ nat n ++ "\"}\n"
  | .strVal s => "{\"ie\":" ++ nat i ++ ",\"strVal\":" ++ quote s ++ "}\n"

def TypeRec.text (t : TypeRec) : String :=
  "{\"all\":" ++ nats t.all ++ ",\"ctors\":" ++ nats t.ctors ++ ",\"isRec\":" ++ bool t.isRec ++ ",\"isReflexive\":" ++ bool t.isReflexive ++
  ",\"isUnsafe\":" ++ bool t.isUnsafe ++ ",\"levelParams\":" ++ nats t.const.levelParams ++ ",\"name\":" ++ nat t.const.name ++
  ",\"numIndices\":" ++ nat t.numIndices ++ ",\"numNested\":" ++ nat t.numNested ++ ",\"numParams\":" ++ nat t.numParams ++ ",\"type\":" ++ nat t.const.type ++ "}"

def CtorRec.text (c : CtorRec) : String :=
  "{\"cidx\":" ++ nat c.cidx ++ ",\"induct\":" ++ nat c.induct ++ ",\"isUnsafe\":" ++ bool c.isUnsafe ++ ",\"levelParams\":" ++ nats c.const.levelParams ++
  ",\"name\":" ++ nat c.const.name ++ ",\"numFields\":" ++ nat c.numFields ++ ",\"numParams\":" ++ nat c.numParams ++ ",\"type\":" ++ nat c.const.type ++ "}"

def RuleRec.text (r : RuleRec) : String :=
  "{\"ctor\":" ++ nat r.ctor ++ ",\"nfields\":" ++ nat r.nfields ++ ",\"rhs\":" ++ nat r.rhs ++ "}"

def RecRec.text (r : RecRec) : String :=
  "{\"all\":" ++ nats r.all ++ ",\"isUnsafe\":" ++ bool r.isUnsafe ++ ",\"k\":" ++ bool r.k ++ ",\"levelParams\":" ++ nats r.const.levelParams ++
  ",\"name\":" ++ nat r.const.name ++ ",\"numIndices\":" ++ nat r.numIndices ++ ",\"numMinors\":" ++ nat r.numMinors ++ ",\"numMotives\":" ++ nat r.numMotives ++
  ",\"numParams\":" ++ nat r.numParams ++ ",\"rules\":" ++ list RuleRec.text r.rules ++ ",\"type\":" ++ nat r.const.type ++ "}"

def DeclRec.line : DeclRec → String
  | .axiomD c u => "{\"axiom\":{\"isUnsafe\":" ++ bool u ++ ",\"levelParams\":" ++ nats c.levelParams ++ ",\"name\":" ++ nat c.name ++ ",\"type\":" ++ nat c.type ++ "}}\n"
  | .defnD c v h s al => "{\"def\":{\"all\":" ++ nats al ++ ",\"hints\":" ++ h.text ++ ",\"levelParams\":" ++ nats c.levelParams ++ ",\"name\":" ++ nat c.name ++
      ",\"safety\":" ++ s.text ++ ",\"type\":" ++ nat c.type ++ ",\"value\":" ++ nat v ++ "}}\n"
  | .thmD c v al => "{\"thm\":{\"all\":" ++ nats al ++ ",\"levelParams\":" ++ nats c.levelParams ++ ",\"name\":" ++ nat c.name ++
      ",\"type\":" ++ nat c.type ++ ",\"value\":" ++ nat v ++ "}}\n"
  | .opaqueD c v u al => "{\"opaque\":{\"all\":" ++ nats al ++ ",\"isUnsafe\":" ++ bool u ++ ",\"levelParams\":" ++ nats c.levelParams ++ ",\"name\":" ++ nat c.name ++
      ",\"type\":" ++ nat c.type ++ ",\"value\":" ++ nat v ++ "}}\n"
  | .quotD c k => "{\"quot\":{\"kind\":" ++ k.text ++ ",\"levelParams\":" ++ nats c.levelParams ++ ",\"name\":" ++ nat c.name ++ ",\"type\":" ++ nat c.type ++ "}}\n"
  | .indD ts cs rs => "{\"inductive\":{\"ctors\":" ++ list CtorRec.text cs ++ ",\"recs\":" ++ list RecRec.text rs ++ ",\"types\":" ++ list TypeRec.text ts ++ "}}\n"

/-- The numbers that the next name, the next level and the next term get. -/
structure Next where
  name : Nat := 1
  level : Nat := 1
  term : Nat := 0

def Record.line (k : Next) : Record → String
  | .name n => n.line k.name
  | .level l => l.line k.level
  | .term t => t.line k.term
  | .decl d => d.line

def Next.after (k : Next) : Record → Next
  | .name _ => { k with name := k.name + 1 }
  | .level _ => { k with level := k.level + 1 }
  | .term _ => { k with term := k.term + 1 }
  | .decl _ => k

def lines (k : Next) : List Record → String
  | [] => ""
  | r :: rs => r.line k ++ lines (k.after r) rs

def Header.line (h : Header) : String :=
  "{\"meta\":{\"exporter\":{\"name\":" ++ quote h.exporterName ++ ",\"version\":" ++ quote h.exporterVersion ++ "},\"format\":{\"version\":\"3.1.0\"},\"lean\":{\"githash\":" ++
  quote h.leanGithash ++ ",\"version\":" ++ quote h.leanVersion ++ "}}}\n"

/-- **The file's text**, whole. -/
def File.text (f : File) : String := f.header.line ++ lines {} f.records

/-- **The file's bytes**: its text in UTF-8. -/
def File.bytes (f : File) : ByteArray := f.text.toUTF8

/-! ### The order

The exporter writes a record after those whose numbers are in it. -/

def Const.after (k : Next) (c : Const) : Bool := c.name < k.name && c.levelParams.all (· < k.name) && c.type < k.term

/-- Every number in the record is that of a name, a level or a term before it. -/
def Record.inOrder (k : Next) : Record → Bool
  | .name (.str p _) | .name (.num p _) => p < k.name
  | .level (.succ u) => u < k.level
  | .level (.max a b) | .level (.imax a b) => a < k.level && b < k.level
  | .level (.param n) => n < k.name
  | .term t => match t with
    | .bvar _ | .natVal _ | .strVal _ => true
    | .sort u => u < k.level
    | .const n us => n < k.name && us.all (· < k.level)
    | .app f a => f < k.term && a < k.term
    | .lam x _ t b | .forallE x _ t b => x < k.name && t < k.term && b < k.term
    | .letE x _ t v b => x < k.name && t < k.term && v < k.term && b < k.term
    | .proj n _ s => n < k.name && s < k.term
  | .decl d => match d with
    | .axiomD c _ | .quotD c _ => c.after k
    | .defnD c v _ _ al | .thmD c v al | .opaqueD c v _ al => c.after k && v < k.term && al.all (· < k.name)
    | .indD ts cs rs =>
      ts.all (fun t => t.const.after k && t.all.all (· < k.name) && t.ctors.all (· < k.name)) &&
      cs.all (fun c => c.const.after k && c.induct < k.name) &&
      rs.all fun r => r.const.after k && r.all.all (· < k.name) && r.rules.all fun x => x.ctor < k.name && x.rhs < k.term

def inOrder (k : Next) : List Record → Bool
  | [] => true
  | r :: rs => r.inOrder k && inOrder (k.after r) rs

/-- **Every record of the file stands after those it speaks of.** -/
def File.inOrder (f : File) : Bool := ExportFile.inOrder {} f.records

/-! ## Part 2: what the records say -/

/-- The file's records by kind, each kind in the file's order. -/
structure Tables where
  names : Array NameRec
  levels : Array LevelRec
  terms : Array TermRec
  decls : Array DeclRec

def File.tables (f : File) : Tables where
  names := (f.records.filterMap fun | .name n => some n | _ => none).toArray
  levels := (f.records.filterMap fun | .level l => some l | _ => none).toArray
  terms := (f.records.filterMap fun | .term t => some t | _ => none).toArray
  decls := (f.records.filterMap fun | .decl d => some d | _ => none).toArray

/-- Two lists of one length, their items related one by one. -/
inductive Each {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Each R [] []
  | cons {a b as bs} : R a b → Each R as bs → Each R (a :: as) (b :: bs)

/-- A part of a name, close to how Lean prints it (Lean puts more parts between `«` and `»`, such as `a b` and `→`): here, between `«` and `»` when it is empty, begins with a digit, or has one of `.`, `«`, `»` in it. -/
def part (s : String) : String :=
  if (match s.toList with
    | [] => false
    | c :: _ => !c.isDigit && s.toList.all fun d => d != '.' && d != '«' && d != '»') then s else "«" ++ s ++ "»"

/-- **A name is its text**, the first of the four things written otherwise. (The checked declarations have strings for names. Two names of one file never have one text:
`File.Says.apart`.) -/
def nameText : Lean.Name → String
  | .anonymous => ""
  | .str .anonymous s => part s
  | .num .anonymous n => n.repr
  | .str p s => nameText p ++ "." ++ part s
  | .num p n => nameText p ++ "." ++ n.repr

/-- `s.i` in the checked terms: `lams [A₁, …, Aₙ] b` is `fun (x₁ : A₁) … (xₙ : Aₙ) => b`. -/
def lams (doms : List Expr) (b : Expr) : Expr := doms.foldr Expr.lam b

namespace Tables
variable (T : Tables)

/-- Name number `i` is `n`. -/
inductive NameIs : Nat → Lean.Name → Prop
  | anonymous : NameIs 0 .anonymous
  | str {i p s P} : T.names[i]? = some (.str p s) → NameIs p P → NameIs (i + 1) (.str P s)
  | num {i p n P} : T.names[i]? = some (.num p n) → NameIs p P → NameIs (i + 1) (.num P n)

/-- Name number `i` has the text `s`. -/
def NameSays (i : Nat) (s : Name) : Prop := ∃ n, T.NameIs i n ∧ nameText n = s

/-- Level number `i` says the level `u`. -/
inductive LevelSays : Nat → Level → Prop
  | zero : LevelSays 0 .zero
  | succ {i a A} : T.levels[i]? = some (.succ a) → LevelSays a A → LevelSays (i + 1) (.succ A)
  | max {i a b A B} : T.levels[i]? = some (.max a b) → LevelSays a A → LevelSays b B → LevelSays (i + 1) (.max A B)
  | imax {i a b A B} : T.levels[i]? = some (.imax a b) → LevelSays a A → LevelSays b B → LevelSays (i + 1) (.imax A B)
  | param {i n N} : T.levels[i]? = some (.param n) → T.NameSays n N → LevelSays (i + 1) (.param N)

/-- Term number `i` begins with `m` binders `∀`, and what stands after them is no `∀`. -/
inductive Foralls : Nat → Nat → Prop
  | stop {i t} : T.terms[i]? = some t → (∀ x bi d b, t ≠ .forallE x bi d b) → Foralls i 0
  | next {i x bi d b m} : T.terms[i]? = some (.forallE x bi d b) → Foralls b m → Foralls i (m + 1)

/-- Term number `i` is `∀ (x₀ : A₀) … (xₘ : Aₘ), …`, and `Aₘ` is term number `t`. -/
inductive Domain : Nat → Nat → Nat → Prop
  | here {i x bi t b} : T.terms[i]? = some (.forallE x bi t b) → Domain i 0 t
  | next {i x bi d b m t} : T.terms[i]? = some (.forallE x bi d b) → Domain b m t → Domain i (m + 1) t

/-- **The file declares a structure of the name `I`**: an inductive record with one type `I`, one constructor and one recursor without indices. It has `np` parameters and `nf` fields. The recursor's
type is `∀ params motive (premise : ∀ fields hypotheses, …) s, …`, and that premise (binder number `np + 1`, counted from 0) begins with `nb` binders `∀`: the constructor's fields, and after them an induction
hypothesis for each field that is recursive. -/
def Structure (I : Name) (np nf nb : Nat) : Prop :=
  ∃ (j : Nat) (t : TypeRec) (c : CtorRec) (r : RecRec) (premise : Nat), T.decls[j]? = some (.indD [t] [c] [r]) ∧
    T.NameSays t.const.name I ∧ r.numIndices = 0 ∧ t.numParams = np ∧ c.numFields = nf ∧ T.Domain r.const.type (np + 1) premise ∧ T.Foralls premise nb

/-- **Term number `i` says the term `e`.** The names and kinds of binders, and a `let`'s mark `nondep`, are left out: they change nothing of what a term is.

Three clauses say a term otherwise than the file:
* `natVal`: the number `n` is `Nat.succ (… (Nat.succ Nat.zero))` up to 256, and `Nat.add (Nat.mul 257 q) r` above, with `n = 257 * q + r` (`natLitTerm`);
* `strVal`: a string is `String.ofList` of the list of its characters, each `Char.ofNat` of its code (`Numbers.strLit`);
* `proj`: `s.k`, for `s` in the structure `I`, is `I.rec params motive (fun f₀ … h₀ … => f_k) s`: the recursor of `I` at a function that gives back field `k`. **The function has exactly as many binders as
  the recursor's premise** (`Structure`): the fields, then the induction hypotheses. So binder `k` is field `k`. The motive, the levels and the types of the binders are not said here, and the parameters only
  by their number; the check asks that the term is well typed, and no more is needed: that the term has the value of field `k` is a theorem (`verifyBytes_means`, bounded-fragment/link/).

What a number and a string mean in Lean is what its kernel takes them for: `n` is `Nat.succ` applied `n` times to `Nat.zero`, and a string is the term above, all of them constants of Lean's own library. This clause
takes the file's constants of these names, whatever they are; that they are Lean's own is asked apart from it, of every file with a number or a string (`KernelNamesOk`, KernelNames.lean). That the shorter term written for a number above
256 has the same value is a theorem too (the same one). -/
inductive TermSays : Nat → Expr → Prop
  | bvar {i k} : T.terms[i]? = some (.bvar k) → TermSays i (.bvar k)
  | sort {i u U} : T.terms[i]? = some (.sort u) → T.LevelSays u U → TermSays i (.sort U)
  | const {i n us N Us} : T.terms[i]? = some (.const n us) → T.NameSays n N → Each T.LevelSays us Us → TermSays i (.const N Us)
  | app {i f a F A} : T.terms[i]? = some (.app f a) → TermSays f F → TermSays a A → TermSays i (.app F A)
  | lam {i x bi t b A B} : T.terms[i]? = some (.lam x bi t b) → TermSays t A → TermSays b B → TermSays i (.lam A B)
  | forallE {i x bi t b A B} : T.terms[i]? = some (.forallE x bi t b) → TermSays t A → TermSays b B → TermSays i (.pi A B)
  | letE {i x nd t v b A V B} : T.terms[i]? = some (.letE x nd t v b) → TermSays t A → TermSays v V → TermSays b B → TermSays i (.letE A V B)
  | natVal {i n} : T.terms[i]? = some (.natVal n) → TermSays i (natLitTerm n)
  | strVal {i s} : T.terms[i]? = some (.strVal s) → TermSays i (Numbers.strLit s)
  | proj {i n k s I np nf nb S levels params motive binders} : T.terms[i]? = some (.proj n k s) → T.NameSays n I → T.Structure I np nf nb → TermSays s S →
      k < nf → params.length = np → binders.length = nb →
      TermSays i (Expr.mkAppN (.const (I ++ ".rec") levels) (params ++ [motive, lams binders (.bvar (binders.length - 1 - k)), S]))

/-- A constant's name, level parameters and type. -/
def ConstSays (c : Const) (C : FConst) : Prop :=
  T.NameSays c.name C.name ∧ Each T.NameSays c.levelParams C.lparams ∧ T.TermSays c.type C.type

/-- Left out: `isRec`, `isReflexive`, `numNested`, `all`; and `numIndices` is carried over, but **the check compares it with nothing**, and no clause of this file uses one of these: a file that states one of them wrongly
may get a yes, and the yes says nothing of it. (Only of the constants that have to be Lean's own is `numIndices` compared, as everything is: `LeansOwn`, KernelNames.lean.) What the type and its constructors are is in their types, which are checked, and in the recursor, which is compared with the one that con-leche's rules make. -/
def TypeSays (t : TypeRec) (X : FIndType) : Prop :=
  T.ConstSays t.const X.c ∧ X.numParams = t.numParams ∧ X.numIndices = t.numIndices ∧ Each T.NameSays t.ctors X.ctors ∧ t.isUnsafe = false

/-- `induct` is the type that lists the constructor: `X`, or none. What the record itself says about that is `claimedInduct`. -/
def CtorSays (X : FIndType) (c : CtorRec) (C : FCtor) : Prop :=
  T.ConstSays c.const C.c ∧ C.induct = (if C.c.name ∈ X.ctors then X.c.name else "") ∧ C.numParams = c.numParams ∧ C.numFields = c.numFields ∧
    C.cidx = some c.cidx ∧ (∃ I, C.claimedInduct = some I ∧ T.NameSays c.induct I) ∧ c.isUnsafe = false

def RuleSays (r : RuleRec) (R : FRule) : Prop :=
  T.NameSays r.ctor R.ctor ∧ R.nfields = r.nfields ∧ T.TermSays r.rhs R.rhs

/-- Left out: `all`. -/
def RecSays (r : RecRec) (R : FRec) : Prop :=
  T.ConstSays r.const R.c ∧ R.numParams = r.numParams ∧ R.numMotives = r.numMotives ∧ R.numMinors = r.numMinors ∧ R.numIndices = r.numIndices ∧
    R.k = r.k ∧ Each T.RuleSays r.rules R.rules ∧ r.isUnsafe = false

/-- **What one record declares.** (Left out: a definition's `hints`, and `all`. A record marked unsafe or partial, and a block of several types, say nothing here: a file with one is never checked.)

**`opaq` says a record otherwise than the file.** `opaque c : T := v` is the declaration `def c : T := v` here, and "def" means only: `c` has the type `T`, and in the model it has the value of `v`. The file does not say more, and Lean does not take `c = v` by unfolding `c`.
From `Says` alone a reader would not learn that. That nothing after the record used `v`, and that every declaration would pass the rules with any other value accepted there, is a second theorem about the same yes, `verifyBytes_hides` (bounded-fragment/link/), which takes the opaque constants from the file's
records (`Tables.IsOpaque`, OpaqueNames.lean). Of a file that has any, neither theorem should be told without the other. -/
inductive DeclSays : DeclRec → Rec → Prop
  | defn {c v h al C V} : T.ConstSays c C → T.TermSays v V → DeclSays (.defnD c v h .safe al) (.decl (.defn C V))
  | thm {c v al C V} : T.ConstSays c C → T.TermSays v V → DeclSays (.thmD c v al) (.decl (.thm C V))
  | opaq {c v al C V} : T.ConstSays c C → T.TermSays v V → DeclSays (.opaqueD c v false al) (.decl (.defn C V))
  | ax {c C} : T.ConstSays c C → DeclSays (.axiomD c false) (.ax C)
  | ind {t cs rs X Cs Rs} : T.TypeSays t X → Each (T.CtorSays X) cs Cs → Each T.RecSays rs Rs → DeclSays (.indD [t] cs rs) (.decl (.induct [X] Cs Rs))

/-- **What the records declare, in order.** The four records of `Quot`, `Quot.mk`, `Quot.lift` and `Quot.ind` follow one another, the last two either way, and are one declaration of the check. -/
inductive DeclsSay : List DeclRec → List Rec → Prop
  | nil : DeclsSay [] []
  | one {d f ds fs} : T.DeclSays d f → DeclsSay ds fs → DeclsSay (d :: ds) (f :: fs)
  | quot {q m l i Q M L I ds fs} : T.ConstSays q Q → T.ConstSays m M → T.ConstSays l L → T.ConstSays i I → DeclsSay ds fs →
      DeclsSay (.quotD q .type :: .quotD m .ctor :: .quotD l .lift :: .quotD i .ind :: ds) (.quot [Q, M, L, I] :: fs)
  | quot' {q m l i Q M L I ds fs} : T.ConstSays q Q → T.ConstSays m M → T.ConstSays l L → T.ConstSays i I → DeclsSay ds fs →
      DeclsSay (.quotD q .type :: .quotD m .ctor :: .quotD i .ind :: .quotD l .lift :: ds) (.quot [Q, M, L, I] :: fs)

end Tables

/-- **The file says the declarations `recs`**: its records declare them, in this order, and no two names in it have one text.

Nothing is said of the header (the exporter's name and version, Lean's version), of a name, level or term that no declaration reaches, or of two records that write the same name, level or term. Nothing says that the
file is whole: a file cut off at the end of a line is a shorter export, and says the declarations that are left, if it was not cut between the four quotient records. -/
structure File.Says (f : File) (recs : List Rec) : Prop where
  decls : f.tables.DeclsSay f.tables.decls.toList recs
  apart : ∀ i j a b, f.tables.NameIs i a → f.tables.NameIs j b → nameText a = nameText b → a = b

end ProvedCore.ExportFile
