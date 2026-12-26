/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.12.0 (2026-12-23). New: what a file's records declare, worked out with proofs.
-/
import ProvedCore.SayTerms

/-!
# The declarations of an export file

`sayDecls` gives the declarations that a file's records say, with a proof (`Tables.DeclsSay`). It is `Reader.Rewrite.go` and `Reader.toRecs` (0.11.2) with proofs: an axiom and a quotient constant
are read as such, where these put a theorem in their place and took it back.
-/

namespace ProvedCore.ExportFile

open Fragment (Level Expr Name)
open Reader (Rewrite.E Rewrite.TM Rewrite.TS Rewrite.Adds)
open Checker.Translate (FConst FRule FIndType FCtor FRec FDecl CKind CInfo Env Failure)

variable {T : Tables}

/-! ## One record -/

def sayConst (c : Ctx T) (env : Env) (x : Const) : M T {C : FConst // T.ConstSays x C} := do
  let n ← orThrow (c.names.get x.name)
  let ps ← orThrow (c.names.getAll x.levelParams)
  let t ← sayTerm c env c.depth 0 [] x.type
  pure ⟨⟨n.1, ps.1, t.1⟩, n.2, ps.2, t.2⟩

def sayType (c : Ctx T) (env : Env) (t : TypeRec) : M T {X : FIndType // T.TypeSays t X} := do
  let C ← sayConst c env t.const
  let cs ← orThrow (c.names.getAll t.ctors)
  if h : t.isUnsafe = false then
    pure ⟨⟨C.1, t.numParams, t.numIndices, cs.1⟩, C.2, rfl, rfl, cs.2, h⟩
  else throw "an unsafe type"

/-- `listed`: the constructors the type `X` lists. -/
def sayCtor (c : Ctx T) (env : Env) (X : FIndType) (listed : {s : Std.HashSet Name // ∀ n, s.contains n = true ↔ n ∈ X.ctors}) (x : CtorRec) :
    M T {C : FCtor // T.CtorSays X x C} := do
  let C ← sayConst c env x.const
  let I ← orThrow (c.names.get x.induct)
  if h : x.isUnsafe = false then
    pure ⟨⟨C.1, if listed.1.contains C.1.name then X.c.name else "", x.numParams, x.numFields, some x.cidx, some I.1⟩, C.2, by
      simp only [listed.2], rfl, rfl, rfl, ⟨_, rfl, I.2⟩, h⟩
  else throw "an unsafe constructor"

def sayRule (c : Ctx T) (env : Env) (x : RuleRec) : M T {R : FRule // T.RuleSays x R} := do
  let n ← orThrow (c.names.get x.ctor)
  let t ← sayTerm c env c.depth 0 [] x.rhs
  pure ⟨⟨n.1, x.nfields, t.1⟩, n.2, rfl, t.2⟩

def sayRec (c : Ctx T) (env : Env) (x : RecRec) : M T {R : FRec // T.RecSays x R} := do
  let C ← sayConst c env x.const
  let rs ← mapEach (sayRule c env) x.rules
  if h : x.isUnsafe = false then
    pure ⟨⟨C.1, x.numParams, x.numMotives, x.numMinors, x.numIndices, x.k, rs.1⟩, C.2, rfl, rfl, rfl, rfl, rfl, rs.2, h⟩
  else throw "an unsafe recursor"

/-- What one record gives: a declaration of the check, or one of the four quotient constants. -/
inductive One where
  | whole (f : Rec)
  | quot (kind : QuotKind) (C : FConst)

inductive OneSays (T : Tables) : DeclRec → One → Prop
  | whole {d f} : T.DeclSays d f → OneSays T d (.whole f)
  | quot {c k C} : T.ConstSays c C → OneSays T (.quotD c k) (.quot k C)

/-- One record: what it declares; the same as the pins look at it, where an axiom or a quotient constant is a theorem with its statement for its proof; what it adds to the environment
that `pieces` reads. -/
structure OneRead (T : Tables) (d : DeclRec) where
  one : One
  says : OneSays T d one
  pinned : FDecl
  adds : Rewrite.Adds

def sayDecl (c : Ctx T) (env : Env) : (d : DeclRec) → M T (OneRead T d)
  | .defnD x v _ safety _ => do
    let C ← sayConst c env x
    let V ← sayTerm c env c.depth 0 [] v
    if h : safety = .safe then
      let d := FDecl.defn C.1 V.1
      pure ⟨.whole (.decl d), h ▸ .whole (.defn C.2 V.2), d, #[(C.1.name, ⟨C.1.lparams, C.1.type, .defn V.1⟩)]⟩
    else throw "a definition that is not safe"
  | .thmD x v _ => do
    let C ← sayConst c env x
    let V ← sayTerm c env c.depth 0 [] v
    let d := FDecl.thm C.1 V.1
    pure ⟨.whole (.decl d), .whole (.thm C.2 V.2), d, #[(C.1.name, ⟨C.1.lparams, C.1.type, .opaqueC⟩)]⟩
  | .opaqueD x v u _ => do
    let C ← sayConst c env x
    let V ← sayTerm c env c.depth 0 [] v
    -- what `pieces` reads of it: a name with a type, as Lean's kernel has it, so no projection's type is found by its value
    if h : u = false then
      let d := FDecl.defn C.1 V.1
      pure ⟨.whole (.decl d), h ▸ .whole (.opaq C.2 V.2), d, #[(C.1.name, ⟨C.1.lparams, C.1.type, .opaqueC⟩)]⟩
    else throw "an opaque constant that is not safe"
  | .axiomD x u => do
    let C ← sayConst c env x
    if h : u = false then pure ⟨.whole (.ax C.1), h ▸ .whole (.ax C.2), .thm C.1 C.1.type, #[(C.1.name, ⟨C.1.lparams, C.1.type, .opaqueC⟩)]⟩
    else throw "an unsafe axiom"
  | .quotD x k => do
    let C ← sayConst c env x
    pure ⟨.quot k C.1, .quot C.2, .thm C.1 C.1.type, #[(C.1.name, ⟨C.1.lparams, C.1.type, .opaqueC⟩)]⟩
  | .indD [t] cs rs => do
    let X ← sayType c env t
    let Cs ← mapEach (sayCtor c env X.1 ⟨.ofList X.1.ctors, fun n => by simp⟩) cs
    let Rs ← mapEach (sayRec c env) rs
    let d := FDecl.induct [X.1] Cs.1 Rs.1
    let adds : Rewrite.Adds := #[(X.1.c.name, ⟨X.1.c.lparams, X.1.c.type, .induct X.1.numParams X.1.numIndices X.1.ctors Rs.1.head?⟩)] ++
      Cs.1.toArray.map (fun C => (C.c.name, ⟨C.c.lparams, C.c.type, .ctor C.numParams C.numFields⟩)) ++
      Rs.1.toArray.map (fun R => (R.c.name, ⟨R.c.lparams, R.c.type, .recr R⟩))
    pure ⟨.whole (.decl d), .whole (.ind X.2 Cs.2 Rs.2), d, adds⟩
  | _ => throw "a declaration kind outside the fragment reached the rewrite"

/-! ## All records -/

/-- What every record gives, in order. -/
structure OnesRead (T : Tables) where
  ones : Array One
  says : ∀ (i : Nat) (d : DeclRec) (o : One), T.decls[i]? = some d → ones[i]? = some o → OneSays T d o
  pinned : Array FDecl
  rewritten : Nat

/-- The records from number `k` on. A failed run gives what `Reader.Rewrite.go` gives. -/
def sayOnesGo (names : NamesRead T) (terms : TermsRead T) (depth : Nat) (k : Nat) (structures : Std.HashMap Name Nat) (env : Env) (s : Rewrite.TS)
    (acc : {a : Array One // a.size = k ∧ ∀ (i : Nat) (d : DeclRec) (o : One), T.decls[i]? = some d → a[i]? = some o → OneSays T d o}) (pinned : Array FDecl) : Except Failure (OnesRead T) :=
  if h : k < T.decls.size then
    let d := T.decls[k]
    match Id.run ((((sayDecl ⟨names, terms, structures, depth⟩ env d).run {}).run).run s) with
    | (.ok (o, _), s) =>
      let structures := match d with
        | .indD [_] [_] _ => match o.adds[0]? with
          | some (n, _) => structures.insert n k
          | none => structures
        | _ => structures
      sayOnesGo names terms depth (k + 1) structures (o.adds.foldl (fun env (n, c) => env.insert n c) env) s
        ⟨acc.1.push o.one, by simp [acc.2.1], fun i d' o' hd ho => by
          rcases getElem?_push_some ho with ⟨-, ho⟩ | ⟨rfl, rfl⟩
          · exact acc.2.2 i d' o' hd ho
          · rw [acc.2.1, Array.getElem?_eq_getElem h] at hd
            obtain rfl := Option.some.inj hd
            exact o.says⟩ (pinned.push o.pinned)
    | (.error msg, s) => .error ⟨msg, match d with | .indD .. => none | _ => s.fault, pinned⟩
  else .ok ⟨acc.1, acc.2.2, pinned, s.rewritten⟩
termination_by T.decls.size - k

theorem drop_of_getElem? {α : Type} {l : List α} {i : Nat} {x : α} (h : l[i]? = some x) : l.drop i = x :: l.drop (i + 1) := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact List.drop_eq_getElem_cons hi

/-- The records from the last to the first, the quotient constants four at a time; `none` when these do not stand so. `fs`: what the records from number `k` on declare. -/
def groupGo (r : OnesRead T) (k : Nat) (fs : {fs : List Rec // T.DeclsSay (T.decls.toList.drop k) fs}) : Option {fs : List Rec // T.DeclsSay T.decls.toList fs} :=
  match k, fs with
  | 0, fs => some ⟨fs.1, by simpa only [List.drop_zero] using fs.2⟩
  | k + 1, fs =>
    match hd : T.decls[k]?, ho : r.ones[k]? with
    | some d, some (.whole f) => groupGo r k ⟨f :: fs.1, by
        have h1 := r.says _ _ _ hd ho
        rw [drop_of_getElem? (by rw [Array.getElem?_toList]; exact hd)]
        cases h1 with
        | whole h1 => exact .one h1 fs.2⟩
    | some d₄, some (.quot k₄ C₄) =>
      match k, fs, hd, ho with
      | j + 3, fs, hd, ho =>
        match hd₁ : T.decls[j]?, ho₁ : r.ones[j]?, hd₂ : T.decls[j + 1]?, ho₂ : r.ones[j + 1]?, hd₃ : T.decls[j + 2]?, ho₃ : r.ones[j + 2]? with
        | some d₁, some (.quot .type C₁), some d₂, some (.quot .ctor C₂), some d₃, some (.quot k₃ C₃) =>
          have hdrop : T.decls.toList.drop j = d₁ :: d₂ :: d₃ :: d₄ :: T.decls.toList.drop (j + 3 + 1) := by
            rw [drop_of_getElem? (by rw [Array.getElem?_toList]; exact hd₁), drop_of_getElem? (by rw [Array.getElem?_toList]; exact hd₂),
              drop_of_getElem? (by rw [Array.getElem?_toList]; exact hd₃), drop_of_getElem? (by rw [Array.getElem?_toList]; exact hd)]
          if h3 : k₃ = .lift ∧ k₄ = .ind then
            groupGo r j ⟨.quot [C₁, C₂, C₃, C₄] :: fs.1, by
              obtain ⟨rfl, rfl⟩ := h3
              rw [hdrop]
              have h1 := r.says _ _ _ hd₁ ho₁; have h2 := r.says _ _ _ hd₂ ho₂; have h3 := r.says _ _ _ hd₃ ho₃; have h4 := r.says _ _ _ hd ho
              cases h1 with | quot h1 => cases h2 with | quot h2 => cases h3 with | quot h3 => cases h4 with | quot h4 => exact .quot h1 h2 h3 h4 fs.2⟩
          else if h3 : k₃ = .ind ∧ k₄ = .lift then
            groupGo r j ⟨.quot [C₁, C₂, C₄, C₃] :: fs.1, by
              obtain ⟨rfl, rfl⟩ := h3
              rw [hdrop]
              have h1 := r.says _ _ _ hd₁ ho₁; have h2 := r.says _ _ _ hd₂ ho₂; have h3 := r.says _ _ _ hd₃ ho₃; have h4 := r.says _ _ _ hd ho
              cases h1 with | quot h1 => cases h2 with | quot h2 => cases h3 with | quot h3 => cases h4 with | quot h4 => exact .quot' h1 h2 h4 h3 fs.2⟩
          else none
        | _, _, _, _, _, _ => none
      | _, _, _, _ => none
    | _, _ => none

/-- **The declarations that the records say**, or `none` when the quotient records are not the four, one after the other. -/
def OnesRead.decls? (r : OnesRead T) : Option {fs : List Rec // T.DeclsSay T.decls.toList fs} :=
  groupGo r T.decls.size ⟨[], by rw [← Array.length_toList, List.drop_length]; exact .nil⟩

end ProvedCore.ExportFile
