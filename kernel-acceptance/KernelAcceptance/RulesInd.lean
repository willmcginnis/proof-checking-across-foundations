/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance.
-/
import KernelAcceptance.Rules
import KernelAcceptance.Link

/-!
# Inductive blocks

`IndOk E S` for a block with no class, from: one Boolean evaluated by the kernel (`sideB`: the scope of
the specification, distinct names, the elimination test), the stored constants it mentions, fresh names,
and typing derivations for the generated types, listed constructor by constructor and field by field.
And the record facts of a block (`specOfE`, `BlockMatches`), which `run_accepts` states beside `Checks`.
-/

namespace KernelAcceptance

open Fragment ProvedCore

/-! ## Stored and fresh names -/

def AllSt (E : Env) (cs : List Name) : Prop := ∀ c ∈ cs, (E.find? c).isSome = true
theorem AllSt.nil (E : Env) : AllSt E [] := fun _ h => by simp at h
theorem AllSt.cons (E : Env) (c : Name) (ci : ConstInfo) (cs : List Name) (h : Look E c ci) (hs : AllSt E cs) :
    AllSt E (c :: cs) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · unfold Look at h; simp [h]
  · exact hs x hx

def AllFr (E : Env) (cs : List Name) : Prop := ∀ c ∈ cs, E.find? c = none
theorem AllFr.nil (E : Env) : AllFr E [] := fun _ h => by simp at h
theorem AllFr.cons (E : Env) (c : Name) (cs : List Name) (h : Fresh E c) (hs : AllFr E cs) :
    AllFr E (c :: cs) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs x hx

/-! ## The Boolean part -/

/-- A term in scope: closed at `k`, its constants among `cs`, its level parameters the block's. -/
def scB (ps : List Name) (cs : List Name) (k : Nat) (e : Expr) : Bool :=
  e.closedAt k && e.consts.all (fun c => cs.contains c) && e.lparamsIn ps

theorem scB_sound {E : Env} {ps cs : List Name} {k : Nat} {e : Expr} (hs : AllSt E cs) (h : scB ps cs k e = true) :
    Expr.Scoped E ps k e := by
  simp only [scB, Bool.and_eq_true] at h
  refine ⟨h.1.1, fun c hc => ?_, h.2⟩
  have := List.all_eq_true.mp h.1.2 c hc
  exact hs c (by simpa using this)

def fieldB (S : IndSpec) (cs : List Name) (k : Nat) : Field → Bool
  | .ordinary A => scB S.lparams cs (S.nP + k) A
  | .reflexive tele es =>
    Induct.idxAllB (fun t T => scB S.lparams cs (S.nP + k + (tele.length - 1 - t)) T) tele 0 &&
      (es.length == S.nI) && es.all (fun e => scB S.lparams cs (S.nP + k + tele.length) e)
  | .container => false

theorem fieldB_sound {E : Env} {S : IndSpec} {cs : List Name} (hs : AllSt E cs) {k : Nat} :
    ∀ {f : Field}, fieldB S cs k f = true → S.fieldScoped E k f
  | .ordinary _, h => scB_sound hs h
  | .reflexive tele es, h => by
    simp only [fieldB, Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨fun t T hT => ?_, h.1.2, fun e he => scB_sound hs (List.all_eq_true.mp h.2 e he)⟩
    have := Induct.idxAllB_sound h.1.1 t T hT
    rw [Nat.zero_add] at this
    exact scB_sound hs this
  | .container, h => by simp [fieldB] at h

def ctorB (S : IndSpec) (cs : List Name) (c : CtorSpec) : Bool :=
  Induct.idxAllB (fun i f => fieldB S cs (c.fields.length - 1 - i) f) c.fields 0 &&
    Induct.idxAllB (fun i f => Induct.noRecDepB (c.fields.drop (i + 1)) f) c.fields 0 &&
    (c.idx.length == S.nI) && c.idx.all (fun e => scB S.lparams cs (S.nP + c.fields.length) e)

theorem ctorB_sound {E : Env} {S : IndSpec} {cs : List Name} (hs : AllSt E cs) {c : CtorSpec}
    (h : ctorB S cs c = true) : Induct.CtorScope E S c := by
  simp only [ctorB, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨fun i f hf => ?_, fun i f hf => ?_, h.1.2, fun e he => scB_sound hs (List.all_eq_true.mp h.2 e he)⟩
  · have := Induct.idxAllB_sound h.1.1.1 i f hf
    rw [Nat.zero_add] at this
    exact fieldB_sound hs this
  · have := Induct.idxAllB_sound h.1.1.2 i f hf
    rw [Nat.zero_add] at this
    exact Induct.noRecDepB_sound this

/-- `1 ≤` the block's sort, at every valuation. -/
def neverB (S : IndSpec) : Bool := ProvedCore.Level.le (.succ .zero) S.sort

def sideB (S : IndSpec) (cs : List Name) : Bool :=
  S.nest.isNone && distinct (S.name :: S.recName :: S.ctors.map (·.name)) &&
    Induct.idxAllB (fun i A => scB S.lparams cs (S.nP - 1 - i) A) S.params 0 &&
    Induct.idxAllB (fun t T => scB S.lparams cs (S.nP + (S.nI - 1 - t)) T) S.indices 0 &&
    S.sort.paramsIn S.lparams && S.ctors.all (ctorB S cs) && (!S.large || !S.lparams.contains S.elim) &&
    distinct S.lparams && (!S.large || neverB S || decide (S.ctors.length ≤ 1))

/-! ## The typing part -/

/-- The bound on a field's sort: `FieldBound` and `SubsingletonField`. -/
def boundB (S : IndSpec) (c : CtorSpec) (i : Nat) (v : Level) : Bool :=
  (ProvedCore.Level.eq S.sort .zero || ProvedCore.Level.le v S.sort) &&
    (!S.large || neverB S || ProvedCore.Level.eq v .zero || c.idx.contains (.bvar i))
/-- The bound on a reflexive field's binder: `FieldBound`. -/
def teleB (S : IndSpec) (_ : Nat) (v : Level) : Bool :=
  ProvedCore.Level.eq S.sort .zero || ProvedCore.Level.le v S.sort

theorem teleB_sound {S : IndSpec} {i : Nat} {v : Level} (h : teleB S i v = true) (o : LevelOracle) :
    S.FieldBound v := by
  simp only [teleB, Bool.or_eq_true] at h
  exact h.imp LevelFacts.oracle_eq LevelFacts.oracle_le

theorem boundB_sound {S : IndSpec} {c : CtorSpec} {i : Nat} {v : Level} (h : boundB S c i v = true)
    (o : LevelOracle) : S.FieldBound v ∧ S.SubsingletonField v i c.idx := by
  simp only [boundB, Bool.and_eq_true] at h
  refine ⟨teleB_sound (i := i) h.1 o, fun hl hn => ?_⟩
  have h2 := h.2
  simp only [hl, Bool.not_true, Bool.false_or, Bool.or_eq_true] at h2
  rcases h2 with (h2 | h2) | h2
  · exact absurd (LevelFacts.oracle_le h2) hn
  · exact .inl (LevelFacts.oracle_eq h2)
  · exact .inr (by simpa using h2)

/-- Every entry of the context `l` (over `tail`) has a sort that passes `B` at its position. -/
def CtxTy (E : Env) (B : Nat → Level → Bool) (tail : List Expr) : List Expr → Nat → Prop
  | [], _ => True
  | A :: l, i => (∃ s v, J E (l ++ tail) A s ∧ R E (l ++ tail) s (.sort v) ∧ B i v = true) ∧ CtxTy E B tail l (i + 1)

theorem CtxTy.nil (E : Env) (B : Nat → Level → Bool) (tail : List Expr) (i : Nat) : CtxTy E B tail [] i := trivial
theorem CtxTy.cons (E : Env) (B : Nat → Level → Bool) (tail : List Expr) (A : Expr) (l : List Expr) (i : Nat)
    (s : Expr) (v : Level) (h : J E (l ++ tail) A s) (h' : R E (l ++ tail) s (.sort v)) (hB : B i v = true)
    (hs : CtxTy E B tail l (Nat.succ i)) : CtxTy E B tail (A :: l) i := ⟨⟨s, v, h, h', hB⟩, hs⟩

theorem CtxTy.get {E : Env} {B : Nat → Level → Bool} {tail : List Expr} :
    ∀ {l : List Expr} {j : Nat}, CtxTy E B tail l j → ∀ i A, l[i]? = some A →
      ∃ s v, J E (l.drop (i + 1) ++ tail) A s ∧ R E (l.drop (i + 1) ++ tail) s (.sort v) ∧ B (j + i) v = true
  | [], _, _, i, A, h => by simp at h
  | B' :: l, j, h, 0, A, hA => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hA
    subst hA
    simpa using h.1
  | B' :: l, j, h, i + 1, A, hA => by
    have := CtxTy.get h.2 i A (by simpa using hA)
    rw [show j + (i + 1) = j + 1 + i by omega]
    simpa using this

/-- Every reflexive field's telescope. -/
def TelesTy (E : Env) (S : IndSpec) (ctx : List Expr) : List Field → Nat → Prop
  | [], _ => True
  | .reflexive tele _ :: fs, i => CtxTy E (teleB S) (ctx.drop (i + 1) ++ S.params) tele 0 ∧ TelesTy E S ctx fs (i + 1)
  | .ordinary _ :: fs, i => TelesTy E S ctx fs (i + 1)
  | .container :: _, _ => False
theorem TelesTy.nil (E : Env) (S : IndSpec) (ctx : List Expr) (i : Nat) : TelesTy E S ctx [] i := trivial
theorem TelesTy.ord (E : Env) (S : IndSpec) (ctx : List Expr) (A : Expr) (fs : List Field) (i : Nat)
    (h : TelesTy E S ctx fs (Nat.succ i)) : TelesTy E S ctx (.ordinary A :: fs) i := h
theorem TelesTy.refl (E : Env) (S : IndSpec) (ctx tele es : List Expr) (fs : List Field) (i : Nat)
    (ht : CtxTy E (teleB S) (ctx.drop (Nat.succ i) ++ S.params) tele 0)
    (h : TelesTy E S ctx fs (Nat.succ i)) : TelesTy E S ctx (.reflexive tele es :: fs) i := ⟨ht, h⟩

theorem TelesTy.get {E : Env} {S : IndSpec} {ctx : List Expr} :
    ∀ {fs : List Field} {j : Nat}, TelesTy E S ctx fs j → ∀ i tele es, fs[i]? = some (.reflexive tele es) →
      CtxTy E (teleB S) (ctx.drop (j + i + 1) ++ S.params) tele 0
  | [], _, _, i, _, _, h => by simp at h
  | f :: fs, j, h, 0, tele, es, hf => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hf
    subst hf
    exact h.1
  | f :: fs, j, h, i + 1, tele, es, hf => by
    have h' : TelesTy E S ctx fs (j + 1) := by
      cases f with
      | ordinary _ => exact h
      | reflexive _ _ => exact h.2
      | container => exact h.elim
    have := TelesTy.get h' i tele es (by simpa using hf)
    rw [show j + (i + 1) + 1 = j + 1 + i + 1 by omega]
    exact this

/-- The typing conjuncts of a list of constructors, `E₁` holding the former and `E₂` the constructors too. -/
def CtorsTy (E₁ E₂ : Env) (S : IndSpec) (cs : List CtorSpec) : Prop := ∀ c ∈ cs,
  (∃ T u, J E₁ [] (S.ctorType c) T ∧ R E₁ [] T (.sort u)) ∧ CtxTy E₁ (boundB S c) S.params (S.fieldCtx c.fields) 0 ∧
    TelesTy E₁ S (S.fieldCtx c.fields) c.fields 0 ∧ (∃ T, J E₂ [] (S.ruleType c) T)
theorem CtorsTy.nil (E₁ E₂ : Env) (S : IndSpec) : CtorsTy E₁ E₂ S [] := fun _ h => by simp at h
theorem CtorsTy.cons (E₁ E₂ : Env) (S : IndSpec) (c : CtorSpec) (cs : List CtorSpec) (T : Expr) (u : Level) (T' : Expr)
    (h1 : J E₁ [] (S.ctorType c) T) (h1' : R E₁ [] T (.sort u))
    (h2 : CtxTy E₁ (boundB S c) S.params (S.fieldCtx c.fields) 0)
    (h3 : TelesTy E₁ S (S.fieldCtx c.fields) c.fields 0) (h4 : J E₂ [] (S.ruleType c) T')
    (hs : CtorsTy E₁ E₂ S cs) : CtorsTy E₁ E₂ S (c :: cs) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨⟨T, u, h1, h1'⟩, h2, h3, ⟨T', h4⟩⟩
  · exact hs x hx

/-- **The block's check**, from the parts. -/
theorem blockOk (E E₁ E₂ : Env) (S : IndSpec) (cs : List Name) (T T' : Expr) (hE₁ : S.envInd E = E₁)
    (hE₂ : S.envCtors E = E₂) (hside : sideB S cs = true) (hst : AllSt E cs)
    (hfr : AllFr E (S.name :: S.recName :: S.ctors.map (·.name))) (hT : J E [] S.indType T)
    (hcs : CtorsTy E₁ E₂ S S.ctors) (hrec : J E₂ [] S.recType T') : ∀ o : LevelOracle, @IndOk o E S := by
  intro o
  subst hE₁ hE₂
  simp only [sideB, Bool.and_eq_true] at hside
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩, s7⟩, s8⟩, s9⟩ := hside
  have hn : S.nest = none := by simpa using s1
  refine Induct.indOk_of hn (distinct_nodup s2) hfr
    (Induct.scoped_of hn (fun i A hA => ?_) (fun t A hA => ?_) s5
      (fun c hc => ctorB_sound hst (List.all_eq_true.mp s6 c hc)) (fun hl he => ?_) (distinct_nodup s8))
    ⟨T, hT o⟩ (fun c hc => ?_) (fun hl hn' => ?_) ⟨T', hrec o⟩
  · have := Induct.idxAllB_sound s3 i A hA
    rw [Nat.zero_add] at this
    exact scB_sound hst this
  · have := Induct.idxAllB_sound s4 t A hA
    rw [Nat.zero_add] at this
    exact scB_sound hst this
  · simp [hl, he] at s7
  · obtain ⟨⟨T, u, h1, h1'⟩, h2, h3, ⟨T', h4⟩⟩ := hcs c hc
    refine ⟨⟨T, u, h1 o, h1' o⟩, fun i A hA => ?_, fun i tele es hf t A hA => ?_, ⟨T', h4 o⟩⟩
    · obtain ⟨s, v, a, b, d⟩ := h2.get i A hA
      rw [Nat.zero_add] at d
      exact ⟨s, v, a o, b o, boundB_sound d o⟩
    · have h3' := h3.get i tele es hf
      obtain ⟨s, v, a, b, d⟩ := h3'.get t A hA
      rw [Nat.zero_add, ← List.append_assoc] at a b
      exact ⟨s, v, a o, b o, teleB_sound d o⟩
  · simp only [hl, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at s9
    exact s9.elim (fun h => absurd (LevelFacts.oracle_le h) hn') id

/-! ## The block's records -/

/-- What `run_accepts` says of a block beside `Checks`: the specification read off its records exists, and
the records agree with the block it generates. Nothing to say of another declaration. -/
def DeclFaith (d : Checker.Translate.FDecl) : Prop := ∀ types ctors recs, d = .induct types ctors recs →
  ∃ S, specOfE types ctors recs = .ok S ∧ BlockMatches types ctors recs S
theorem DeclFaith.defn (c : Checker.Translate.FConst) (v : Expr) : DeclFaith (.defn c v) := fun _ _ _ h => nomatch h
theorem DeclFaith.thm (c : Checker.Translate.FConst) (v : Expr) : DeclFaith (.thm c v) := fun _ _ _ h => nomatch h

def CtorsMatch (S : IndSpec) (ctors : List Checker.Translate.FCtor) (cs : List CtorSpec) : Prop :=
  ∀ c ∈ cs, ∃ cr, ctors.find? (·.c.name == c.name) = some cr ∧ cr.c.lparams = S.lparams ∧ cr.c.type = S.ctorType c
theorem CtorsMatch.nil (S : IndSpec) (ctors : List Checker.Translate.FCtor) : CtorsMatch S ctors [] :=
  fun _ h => by simp at h
theorem CtorsMatch.cons (S : IndSpec) (ctors : List Checker.Translate.FCtor) (c : CtorSpec) (cs : List CtorSpec)
    (cr : Checker.Translate.FCtor) (h : ctors.find? (·.c.name == c.name) = some cr)
    (h1 : cr.c.lparams = S.lparams) (h2 : cr.c.type = S.ctorType c) (hs : CtorsMatch S ctors cs) :
    CtorsMatch S ctors (c :: cs) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨cr, h, h1, h2⟩
  · exact hs x hx

theorem DeclFaith.ind (t : Checker.Translate.FIndType) (ctors : List Checker.Translate.FCtor)
    (r : Checker.Translate.FRec) (S : IndSpec) (hS : specOfE [t] ctors [r] = .ok S)
    (h1 : t.c.name = S.name) (h2 : t.c.lparams = S.lparams) (h3 : t.c.type = S.indType)
    (h4 : t.ctors = S.ctors.map (·.name)) (h5 : ctors.length = S.ctors.length) (h6 : CtorsMatch S ctors S.ctors)
    (h7 : r.c.name = S.recName) (h8 : r.c.lparams = S.recLparams) (h9 : r.c.type = consumeRecAnn S S.recType)
    (h10 : r.k = S.isK)
    (h11 : r.rules.map (fun x => (x.ctor, x.nfields, x.rhs)) =
      S.rules.map (fun x => (x.ctor, x.nfields, consumeRecAnn S x.rhs))) :
    DeclFaith (.induct [t] ctors [r]) := by
  intro types ctors' recs h
  cases h
  exact ⟨S, hS, t, r, rfl, rfl, specOfE_nest hS, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-! ## The whole list -/

def ListFaith (ds : List Checker.Translate.FDecl) : Prop := ∀ types ctors recs,
  Checker.Translate.FDecl.induct types ctors recs ∈ ds →
    ∃ S, specOfE types ctors recs = .ok S ∧ BlockMatches types ctors recs S
theorem ListFaith.nil : ListFaith [] := fun _ _ _ h => by simp at h
theorem ListFaith.cons (d : Checker.Translate.FDecl) (ds : List Checker.Translate.FDecl) (h : DeclFaith d)
    (hs : ListFaith ds) : ListFaith (d :: ds) := by
  intro t c r hm
  rcases List.mem_cons.mp hm with hm | hm
  · exact h t c r hm.symm
  · exact hs t c r hm

end KernelAcceptance
