/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.12.0 (2026-12-23). New: what a file's records of terms say, worked out with proofs.
-/
import ProvedCore.SayNames
import ProvedCore.Rewrite

/-!
# The terms of an export file

`readTerms` gives the term of every record that has no projection below it; `sayTerm` gives any record's, with its projections rewritten; each with a proof that the file says it (`Tables.TermSays`).

`sayTerm` is `Reader.Rewrite.trans` (0.11.2) with these proofs: the same steps, the same budget, the same terms. The search for a projection's parameters, motive and minor premise
(`Rewrite.pieces`) is the same code and has no proof: what it finds is looked at (`projTerm?`): that it has the shape the clause of `TermSays` asks, the number of binders included.
-/

namespace ProvedCore.ExportFile

open Fragment (Level Expr Name)
open Reader (Rewrite.E Rewrite.TM Rewrite.TS)
open Reader.Rewrite (liftE freshCtx pieces depthMsg)
open Checker.Translate (LocalDecl)

variable {T : Tables}

/-! ## The terms without a projection -/

/-- A term for each record, but for those with a projection below them or a string that is too long to write out. -/
abbrev TermsRead (T : Tables) := {a : Array (Option Expr) // ∀ i e, a[i]? = some (some e) → T.TermSays i e}

abbrev Said (T : Tables) (i : Nat) := {e : Expr // T.TermSays i e}

/-- Term number `i`, if it has one. -/
def TermsRead.get (A : TermsRead T) (i : Nat) : Option (Said T i) :=
  match h : A.1[i]? with
  | some (some e) => some ⟨e, A.2 i e h⟩
  | _ => none

/-- The term that record `k` makes of those before it. -/
def readTerm (N : NamesRead T) (L : LevelsRead T) (A : TermsRead T) (k : Nat) (t : TermRec) (ht : T.terms[k]? = some t) : Except String (Option (Said T k)) :=
  match t, ht with
  | .bvar i, ht => .ok (some ⟨.bvar i, .bvar ht⟩)
  | .sort u, ht => match L.get u with
    | .ok u => .ok (some ⟨.sort u.1, .sort ht u.2⟩)
    | .error m => .error m
  | .const n us, ht => match N.get n, L.getAll us with
    | .ok n, .ok us => .ok (some ⟨.const n.1 us.1, .const ht n.2 us.2⟩)
    | .error m, _ => .error m
    | _, .error m => .error m
  | .app f a, ht => .ok <| match A.get f, A.get a with
    | some f, some a => some ⟨.app f.1 a.1, .app ht f.2 a.2⟩
    | _, _ => none
  | .lam _ _ t b, ht => .ok <| match A.get t, A.get b with
    | some t, some b => some ⟨.lam t.1 b.1, .lam ht t.2 b.2⟩
    | _, _ => none
  | .forallE _ _ t b, ht => .ok <| match A.get t, A.get b with
    | some t, some b => some ⟨.pi t.1 b.1, .forallE ht t.2 b.2⟩
    | _, _ => none
  | .letE _ _ t v b, ht => .ok <| match A.get t, A.get v, A.get b with
    | some t, some v, some b => some ⟨.letE t.1 v.1 b.1, .letE ht t.2 v.2 b.2⟩
    | _, _, _ => none
  | .proj .., _ => .ok none
  | .natVal n, ht => .ok (some ⟨(natLitShared n).1, by rw [(natLitShared n).2]; exact .natVal ht⟩)
  | .strVal s, ht => .ok (if Reader.strLitMax < s.length then none else some ⟨(strLitShared s).1, by rw [(strLitShared s).2]; exact .strVal ht⟩)

def readTermsGo (N : NamesRead T) (L : LevelsRead T) (k : Nat) (A : {a : Array (Option Expr) // a.size = k ∧ ∀ i e, a[i]? = some (some e) → T.TermSays i e}) :
    Except String (TermsRead T) :=
  if h : k < T.terms.size then
    match readTerm N L ⟨A.1, A.2.2⟩ k T.terms[k] (Array.getElem?_eq_getElem h) with
    | .ok e => readTermsGo N L (k + 1) ⟨A.1.push (e.map (·.1)), by simp [A.2.1], fun i x hi => by
        rcases getElem?_push_some hi with ⟨-, hi⟩ | ⟨rfl, he⟩
        · exact A.2.2 i x hi
        · rw [A.2.1]
          cases e with
          | none => simp at he
          | some e => simp only [Option.map_some, Option.some.injEq] at he; exact he ▸ e.2⟩
    | .error m => .error m
  else .ok ⟨A.1, A.2.2⟩
termination_by T.terms.size - k

def readTerms (N : NamesRead T) (L : LevelsRead T) : Except String (TermsRead T) :=
  readTermsGo N L 0 ⟨#[], rfl, fun i e h => by simp at h⟩

/-! ## Projections -/

/-- How many binders `∀` does term number `i` begin with? The first `Nat` bounds the search. -/
def forallsOf (T : Tables) : (fuel i : Nat) → Option {m : Nat // T.Foralls i m}
  | 0, _ => none
  | f + 1, i => match h : T.terms[i]? with
    | some (.forallE _ _ _ b) => (forallsOf T f b).map fun m => ⟨m.1 + 1, .next h m.2⟩
    | some t => if ht : (match t with | .forallE .. => true | _ => false) = false then some ⟨0, .stop h fun _ _ _ _ e => by subst e; cases ht⟩ else none
    | none => none

/-- The domain of binder number `m` of term number `i`. -/
def domainOf (T : Tables) : (m i : Nat) → Option {t : Nat // T.Domain i m t}
  | 0, i => match h : T.terms[i]? with
    | some (.forallE _ _ t _) => some ⟨t, .here h⟩
    | _ => none
  | m + 1, i => match h : T.terms[i]? with
    | some (.forallE _ _ _ b) => (domainOf T m b).map fun t => ⟨t.1, .next h t.2⟩
    | _ => none

/-- Is record `j` a structure of the name `I`? The numbers of its parameters, of its fields, and of the binders of its recursor's premise. -/
def structureAt (N : NamesRead T) (I : Name) (j : Nat) : Option {p : Nat × Nat × Nat // T.Structure I p.1 p.2.1 p.2.2} :=
  match h : T.decls[j]? with
  | some (.indD [t] [c] [r]) =>
    match N.get t.const.name, domainOf T (t.numParams + 1) r.const.type with
    | .ok s, some p =>
      match forallsOf T T.terms.size p.1 with
      | some nb => if hs : s.1 = I ∧ r.numIndices = 0 then some ⟨(t.numParams, c.numFields, nb.1), j, t, c, r, p.1, h, hs.1 ▸ s.2, hs.2, rfl, rfl, p.2, nb.2⟩ else none
      | none => none
    | _, _ => none
  | _ => none

def unlams : Expr → List Expr → List Expr × Expr
  | .lam A b, acc => unlams b (A :: acc)
  | e, acc => (acc, e)

theorem unlams_eq (e : Expr) (acc : List Expr) : lams (unlams e acc).1.reverse (unlams e acc).2 = lams acc.reverse e := by
  induction e generalizing acc with
  | lam A b _ ih => rw [unlams, ih]; simp [lams]
  | _ => rfl

/-- The term for a projection, from what `pieces` found, if it has the shape. -/
def projTerm? {i n k s : Nat} (hi : T.terms[i]? = some (.proj n k s)) (I : {I : Name // T.NameSays n I}) (S : Said T s) (p : {p : Nat × Nat × Nat // T.Structure I.1 p.1 p.2.1 p.2.2})
    (rc : Expr) (params : List Expr) (motive minor : Expr) : Option {e : Said T i // e.1 = Expr.mkAppN rc (params ++ [motive, minor, S.1])} :=
  match rc with
  | .const R ls =>
    let u := unlams minor []
    if h : R = I.1 ++ ".rec" ∧ k < p.1.2.1 ∧ params.length = p.1.1 ∧ u.1.length = p.1.2.2 ∧ u.2 = .bvar (u.1.length - 1 - k) then
      some ⟨⟨Expr.mkAppN (.const R ls) (params ++ [motive, minor, S.1]), by
        have h1 : lams u.1.reverse (.bvar (u.1.length - 1 - k)) = minor := by
          have h1 := unlams_eq minor []
          rwa [h.2.2.2.2] at h1
        have h2 := Tables.TermSays.proj (levels := ls) (motive := motive) (params := params) (binders := u.1.reverse) hi I.2 p.2 S.2 h.2.1 h.2.2.1 (by simpa using h.2.2.2.1)
        rwa [List.length_reverse, h1, ← h.1] at h2⟩, rfl⟩
    else none
  | _ => none

/-! ## Any term -/

/-- What `sayTerm` has beside its state: the file's names and levels, the terms without a projection, the structures met so far (a name's record; not trusted), the depth bound. -/
structure Ctx (T : Tables) where
  names : NamesRead T
  terms : TermsRead T
  structures : Std.HashMap Name Nat
  depth : Nat

/-- The terms met in a declaration, by their number and the context they stand in. -/
abbrev Memo (T : Tables) := Std.DHashMap (Nat × Nat) fun k => Said T k.1

abbrev M (T : Tables) := StateT (Memo T) Rewrite.TM

def orThrow {α : Type} (x : Except String α) : M T α :=
  match x with
  | .ok a => pure a
  | .error m => throw m

/-- **Term number `i`** in the context `ctx`, whose number is `cid`. The first `Nat` is the depth left. -/
def sayTerm (c : Ctx T) (env : Checker.Translate.Env) : Nat → Nat → List LocalDecl → (i : Nat) → M T (Said T i)
  | 0, _, _, _ => throw depthMsg
  | f + 1, cid, ctx, i => do
    liftE Reader.Rewrite.tick
    if let some e := c.terms.get i then return e
    if let some r := (← get).get? (i, cid) then return r
    let r : Said T i ← match h : T.terms[i]? with
      | some (.app a b) => do
        let x ← sayTerm c env f cid ctx a
        let y ← sayTerm c env f cid ctx b
        pure ⟨.app x.1 y.1, .app h x.2 y.2⟩
      | some (.lam _ _ t b) => do
        let x ← sayTerm c env f cid ctx t
        let y ← sayTerm c env f (← freshCtx) (⟨x.1, none⟩ :: ctx) b
        pure ⟨.lam x.1 y.1, .lam h x.2 y.2⟩
      | some (.forallE _ _ t b) => do
        let x ← sayTerm c env f cid ctx t
        let y ← sayTerm c env f (← freshCtx) (⟨x.1, none⟩ :: ctx) b
        pure ⟨.pi x.1 y.1, .forallE h x.2 y.2⟩
      | some (.letE _ _ t v b) => do
        let x ← sayTerm c env f cid ctx t
        let w ← sayTerm c env f cid ctx v
        let y ← sayTerm c env f (← freshCtx) (⟨x.1, some w.1⟩ :: ctx) b
        pure ⟨.letE x.1 w.1 y.1, .letE h x.2 w.2 y.2⟩
      | some (.proj n k s) => do
        let S ← sayTerm c env f cid ctx s
        let I ← orThrow (c.names.get n)
        match ← liftE (pieces env c.depth ctx I.1 k S.1) with
        | .error p =>
          if p.judgeable then
            modifyThe Rewrite.TS fun st => { st with fault := some ⟨ctx, S.1, I.1, k, p.msg⟩ }
          throw p.msg
        | .ok (rc, params, motive, minor) =>
          match (c.structures[I.1]?).bind (structureAt c.names I.1) with
          | none => throw s!"{I.1} is not a structure declared before"
          | some p =>
            match projTerm? h I S p rc params motive minor with
            | some e =>
              modifyThe Rewrite.TS fun st => { st with rewritten := st.rewritten + 1 }
              pure e.1
            | none => throw s!"what was written for field {k} of {I.1} does not have the shape it should have"
      | _ => throw s!"expression {i} cannot be rewritten"
    modify fun m => m.insert (i, cid) r
    pure r

end ProvedCore.ExportFile
