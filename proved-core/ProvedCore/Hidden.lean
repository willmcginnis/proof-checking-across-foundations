/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.18.0 (2026-12-25). New: what is accepted where the values of some definitions are hidden is accepted where they are there.
-/
import ProvedCore.AxiomFile
import Fragment.InstallThm

/-!
# Values hidden and values there

An opaque constant of a file, `opaque c : T := v`, is judged as a definition, and stored without its value: as a name with a type, the way an axiom or a theorem is. So nothing after it can use `v`. This file proves that what is accepted so is
accepted with the value stored too, by con-leche's rules and by those with structure eta: reduction, equality and inference only ever ask what is stored, and where a definition's value is wanted it is asked for. Hence `FileOkH.fileOk`: a file checked with values
hidden is `FileOk`, and every theorem about such files holds of it as it stands.

`Shows env env'`: `env'` is `env` with values for some of its assumptions (con-leche's `ConstInfo.Le`, constant by constant).
-/

namespace ProvedCore

open Fragment
open BoundedFragment (Given quotBlock quotStored_addQuot)

/-- `env'` is `env` with values for some of its assumptions. -/
def Shows (env env' : Env) : Prop := ∀ c, (∀ ci, env.find? c = some ci → ∃ ci', env'.find? c = some ci' ∧ ci.Le ci') ∧ (env.find? c = none → env'.find? c = none)

section

variable [LevelOracle] {env env' : Env}

omit [LevelOracle] in
theorem Shows.kind (g : Shows env env') {c : Name} {ci : ConstInfo} (h : env.find? c = some ci) (hk : ci.kind ≠ .assumed) : env'.find? c = some ci := by
  obtain ⟨ci', h1, h2⟩ := (g c).1 _ h
  rw [h1, h2.eq_of_ne hk]

theorem Shows.const (g : Shows env env') {Γ : List Expr} {c : Name} {ls : List Level} {ci : ConstInfo} (h : env.find? c = some ci) (hl : ls.length = ci.lparams.length) :
    Infer env' Γ (.const c ls) (ci.type.instL ci.lparams ls) := by
  obtain ⟨ci', h1, h2⟩ := (g c).1 _ h
  rw [← h2.type_eq, ← h2.lparams_eq]
  exact Infer.const h1 (by rw [h2.lparams_eq]; exact hl)

omit [LevelOracle] in
theorem ne_of_value {ci : ConstInfo} {v : Expr} (h : ci.value? = some v) : ci.kind ≠ .assumed := by
  intro hk; simp [ConstInfo.value?, hk, ConstKind.value?] at h

omit [LevelOracle] in
theorem Shows.any (g : Shows env env') {c : Name} {ci : ConstInfo} (h : env.find? c = some ci) : ∃ k, env'.find? c = some { ci with kind := k } := by
  obtain ⟨ci', h1, rfl | ⟨-, k, rfl⟩⟩ := (g c).1 _ h
  · exact ⟨ci.kind, h1⟩
  · exact ⟨k, h1⟩

/-- A stored constant whose kind the rule states. -/
local macro "same" g:ident : tactic => `(tactic| (refine Shows.kind $g (by assumption) ?_; first | exact ne_of_value (by assumption) | (intro hk; simp_all; done)))

local macro "again" g:ident t:ident : tactic => `(tactic| (apply $t <;> first | assumption | same $g | exact (Shows.any $g (by assumption)).choose_spec))

local macro "show_again" g:ident : tactic => `(tactic| (intros; first
  | exact .refl | exact .beta | exact .zeta | exact .sort
  | exact Shows.const $g (by assumption) (by assumption)
  | again $g Red.trans | again $g Red.appFn | again $g Red.delta | again $g Red.iota | again $g Red.iotaProp
  | again $g Red.iotaNested | again $g Red.iotaSlot | again $g Red.iotaNestedSlot | again $g Red.iotaStrict
  | again $g Red.iotaNestedStrict | again $g Red.iotaK
  | again $g DefEq.symm | again $g DefEq.redL | again $g DefEq.sort | again $g DefEq.const | again $g DefEq.pi
  | again $g DefEq.lam | again $g DefEq.lamProp | again $g DefEq.lamConst | again $g DefEq.etaProp | again $g DefEq.appIn
  | again $g DefEq.app | again $g DefEq.eta | again $g DefEq.proofIrrel | again $g DefEq.lams
  | again $g DefEqLams.inner | again $g DefEqLams.outer
  | again $g DefEqIn.of | again $g DefEqIn.symm | again $g DefEqIn.lam | again $g DefEqIn.eta
  | again $g Infer.bvar | again $g Infer.pi | again $g Infer.lam | again $g Infer.app
  | again $g Infer.letE))

set_option maxHeartbeats 8000000 in
theorem Shows.infer (g : Shows env env') {Γ : List Expr} {a b : Expr} (h : Infer env Γ a b) : Infer env' Γ a b := by
  refine Infer.rec (motive_1 := fun Γ a b _ => Red env' Γ a b) (motive_2 := fun Γ a b _ => DefEq env' Γ a b)
    (motive_3 := fun Γ a b _ => DefEqLams env' Γ a b) (motive_4 := fun Γ T a b _ => DefEqIn env' Γ T a b)
    (motive_5 := fun Γ a b _ => Infer env' Γ a b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;> show_again g

set_option maxHeartbeats 8000000 in
theorem Shows.red (g : Shows env env') {Γ : List Expr} {a b : Expr} (h : Red env Γ a b) : Red env' Γ a b := by
  refine Red.rec (motive_1 := fun Γ a b _ => Red env' Γ a b) (motive_2 := fun Γ a b _ => DefEq env' Γ a b)
    (motive_3 := fun Γ a b _ => DefEqLams env' Γ a b) (motive_4 := fun Γ T a b _ => DefEqIn env' Γ T a b)
    (motive_5 := fun Γ a b _ => Infer env' Γ a b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;> show_again g

set_option maxHeartbeats 8000000 in
theorem Shows.defEq (g : Shows env env') {Γ : List Expr} {a b : Expr} (h : DefEq env Γ a b) : DefEq env' Γ a b := by
  refine DefEq.rec (motive_1 := fun Γ a b _ => Red env' Γ a b) (motive_2 := fun Γ a b _ => DefEq env' Γ a b)
    (motive_3 := fun Γ a b _ => DefEqLams env' Γ a b) (motive_4 := fun Γ T a b _ => DefEqIn env' Γ T a b)
    (motive_5 := fun Γ a b _ => Infer env' Γ a b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;> show_again g

/-! ## Declarations -/

omit [LevelOracle] in
theorem Shows.refl (E : Env) : Shows E E := fun _ => ⟨fun ci h => ⟨ci, h, .inl rfl⟩, id⟩

omit [LevelOracle] in
theorem Shows.add (g : Shows env env') (n : Name) {ci ci' : ConstInfo} (h : ci.Le ci') : Shows (env.add n ci) (env'.add n ci') := by
  intro c
  rw [Env.find?_add, Env.find?_add]
  split
  · exact ⟨fun x hx => ⟨ci', rfl, by cases hx; exact h⟩, fun h => by cases h⟩
  · exact g c

omit [LevelOracle] in
theorem Shows.some (g : Shows env env') {c : Name} (h : (env.find? c).isSome) : (env'.find? c).isSome := by
  obtain ⟨ci, h⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨ci', h', -⟩ := (g c).1 _ h
  rw [h']; rfl

theorem Shows.defOk (g : Shows env env') {c : Name} {ci : ConstInfo} (h : DefOk env c ci) : DefOk env' c ci := by
  obtain ⟨h1, ⟨s, u, h2, h3⟩, ⟨v, T, h4, h5, h6, h7⟩, h8⟩ := h
  exact ⟨(g c).2 h1, ⟨s, u, g.infer h2, g.red h3⟩, ⟨v, T, h4, g.infer h5, g.defEq h6, h7⟩, h8⟩

theorem Shows.thmOk (g : Shows env env') {c : Name} {ci : ConstInfo} {v : Expr} (h : ThmOk env c ci v) : ThmOk env' c ci v := by
  obtain ⟨h1, h2, s, u, h3, h4, h5⟩ := h
  exact ⟨h1, g.defOk h2, s, u, g.infer h3, g.red h4, h5⟩

omit [LevelOracle] in
theorem Shows.envInd (g : Shows env env') (S : IndSpec) : Shows (S.envInd env) (S.envInd env') := g.add _ (.inl rfl)

omit [LevelOracle] in
theorem Shows.envCtors (g : Shows env env') (S : IndSpec) : Shows (S.envCtors env) (S.envCtors env') := by
  unfold IndSpec.envCtors
  have : ∀ (cs : List CtorSpec) (E E' : Env), Shows E E' → Shows (cs.foldl (fun E c => E.add c.name (S.ctorInfo c)) E) (cs.foldl (fun E c => E.add c.name (S.ctorInfo c)) E') := by
    intro cs
    induction cs with
    | nil => intro _ _ h; exact h
    | cons c cs ih => intro _ _ h; exact ih _ _ (h.add _ (.inl rfl))
  exact this _ _ _ (g.envInd S)

theorem Shows.blockOk (g : Shows env env') {S : IndSpec} (h : S.Ok env) : S.Ok env' := by
  obtain ⟨h1, h2, h3, ⟨T, h4⟩, h5, h6, ⟨T', h7⟩⟩ := h
  refine ⟨h1, fun m hm => (g m).2 (h2 m hm), h3.mono fun _ h => g.some h, ⟨T, g.infer h4⟩, fun c hc => ?_, h6, ⟨T', (g.envCtors S).infer h7⟩⟩
  obtain ⟨⟨T1, u, a1, a2⟩, a3, a4, ⟨T2, a5⟩⟩ := h5 c hc
  refine ⟨⟨T1, u, (g.envInd S).infer a1, (g.envInd S).red a2⟩, fun i A hA => ?_, fun i tele es hf t T hT => ?_, ⟨T2, (g.envCtors S).infer a5⟩⟩
  · obtain ⟨s, v, b1, b2, b3⟩ := a3 i A hA
    exact ⟨s, v, (g.envInd S).infer b1, (g.envInd S).red b2, b3⟩
  · obtain ⟨s, w, b1, b2, b3⟩ := a4 i tele es hf t T hT
    exact ⟨s, w, (g.envInd S).infer b1, (g.envInd S).red b2, b3⟩

/-- No nested block, as in every file that is read today. -/
def plain : Decl → Prop
  | .ind S => S.nest = none
  | _ => True

theorem Shows.ok (g : Shows env env') {d : Decl} (hp : plain d) (h : d.Ok env) : d.Ok env' := by
  cases d with
  | defn c ci => exact g.defOk h
  | thm c ci v => exact g.thmOk h
  | hole c ps T => exact h
  | ind S =>
    have hp : S.nest = none := hp
    simp only [Decl.Ok, IndOk, hp] at h ⊢
    exact g.blockOk h

omit [LevelOracle] in
theorem Shows.apply (g : Shows env env') {d : Decl} (hp : plain d) : Shows (d.apply env) (d.apply env') := by
  cases d with
  | defn c ci => exact g.add _ (.inl rfl)
  | thm c ci v => exact g.add _ (.inl rfl)
  | hole c ps T => exact g.add _ (.inl rfl)
  | ind S =>
    have hp : S.nest = none := hp
    simp only [Decl.apply, IndSpec.install, hp]
    exact (g.envCtors S).add _ (.inl rfl)

/-! ## The records of a file -/

omit [LevelOracle] in
theorem Shows.cons (g : Shows env env') (Δ : List (Name × ConstInfo)) : Shows ⟨Δ ++ env.consts⟩ ⟨Δ ++ env'.consts⟩ := by
  intro c
  cases h : Δ.lookup c with
  | none => rw [Env.find?, Env.find?, lookup_append_of_none h, lookup_append_of_none h]; exact g c
  | some e =>
    rw [Env.find?, Env.find?, lookup_append_of_some h, lookup_append_of_some h]
    exact ⟨fun ci hc => ⟨ci, hc, .inl rfl⟩, id⟩

theorem Shows.checks_list {ds : List Decl} {E : Env} (h : Checks E ds) : ∀ {E' : Env}, Shows E E' → (∀ d ∈ ds, plain d) → Checks E' ds := by
  induction h with
  | nil => intro _ _ _; exact .nil
  | cons h _ ih => intro E' g hp; exact .cons (g.ok (hp _ List.mem_cons_self) h) (ih (g.apply (hp _ List.mem_cons_self)) fun d hd => hp d (List.mem_cons_of_mem _ hd))

omit [LevelOracle] in
theorem Shows.annValue (g : Shows env env') (lps : List Name) (a : Nat) (v : Expr) : annIdentValB env'.find? lps a v = annIdentValB env.find? lps a v := by
  have hw : ∀ D, annWitnessB env'.find? D = annWitnessB env.find? D := by
    intro D
    unfold annWitnessB
    split
    · rename_i m
      cases h : env.find? (m ++ ".missing") with
      | none => rw [(g _).2 h]
      | some ci => obtain ⟨ci', h1, h2⟩ := (g _).1 _ h; rw [h1]; simp only [h2.type_eq, h2.lparams_eq]
    · rfl
  unfold annIdentValB
  split <;> simp only [hw]

omit [LevelOracle] in
theorem Shows.annName (g : Shows env env') (n : Name) (lps : List Name) (v : Option Expr) : annNameWhy env'.find? n lps v = annNameWhy env.find? n lps v := by
  unfold annNameWhy
  simp only [g.annValue]

omit [LevelOracle] in
theorem Shows.annIdent (g : Shows env env') {n : Name} (h : annIdentB env.find? n = true) : annIdentB env'.find? n = true := by
  unfold annIdentB at h ⊢
  split at h
  · rename_i a ci ha hf
    split at h
    · rename_i v hk
      rw [ha, g.kind hf (by rw [hk]; intro h; cases h)]
      simp only [hk, g.annValue]
      exact h
    · cases h
  · cases h

omit [LevelOracle] in
theorem Shows.annOk (g : Shows env env') {d : Checker.Translate.FDecl} (h : AnnOk env d .accepted) : AnnOk env' d .accepted := by
  cases d with
  | defn c v => simpa only [AnnOk, g.annName] using h
  | thm c v => simpa only [AnnOk, g.annName] using h
  | induct ts cs rs =>
    simp only [AnnOk, g.annName] at h ⊢
    exact ⟨let ⟨S, h1, h2⟩ := h.1; ⟨S, h1, fun n hn => g.annIdent (h2 n hn)⟩, h.2⟩

end

/-! ## The records of a file, some values hidden -/

/-- What an accepted record stores when the values of the definitions named by `H` are hidden: of such a definition `c` its name, its level parameters and its type (`axInfo`), as of an axiom; of every other record what it stores (`recDecls`). -/
def recDeclsH (H : Name → Bool) : Rec → List Decl
  | .decl (.defn c v) => if H c.name then [.defn c.name (axInfo c)] else recDecls (.decl (.defn c v))
  | f => recDecls f

/-- The declarations stored for the records `fs`. -/
def hiddenDecls (H : Name → Bool) (fs : List Rec) : List Decl := fs.flatMap (recDeclsH H)

/-- **The environment of the records `fs` in which each definition named by `H` is a name with a type, and nothing more.** -/
abbrev hiddenEnv (H : Name → Bool) (fs : List Rec) : Env := applyAll (hiddenDecls H fs) Env.empty

/-- Every record is accepted in the environment of the ones before it, in which the values of the definitions named by `H` are hidden. (`FileOk`, but for what is stored.) -/
inductive FileOkH (H : Name → Bool) : Bool → Env → List Rec → Prop
  | nil {q : Bool} {E : Env} : FileOkH H q E []
  | cons {q : Bool} {E : Env} {f : Rec} {fs : List Rec} : RecOk q E f → FileOkH H (q || f.isQuot) (applyAll (recDeclsH H f) E) fs → FileOkH H q E (f :: fs)

/-- Two environments of the same records, in the first some values hidden; `q`: is the quotient block stored? -/
structure Hid (q : Bool) (E E' : Env) : Prop where
  toShows : Shows E E'
  quot : q = true → ∀ p ∈ quotStores, E'.find? p.1 = E.find? p.1 ∧ (E.find? p.1).isSome

theorem Shows.block {env env' : Env} (g : Shows env env') {S : IndSpec} (h : BoundedFragment.StoredBlock env S) : BoundedFragment.StoredBlock env' S :=
  ⟨g.kind h.1 (by intro h; cases h), fun c hc => g.kind (h.2.1 c hc) (by intro h; cases h), g.kind h.2.2 (by intro h; cases h)⟩

theorem Hid.given {q : Bool} {E E' : Env} (g : Hid q E E') {gs : List Decl} (h : Given q E gs) : Given q E' gs := by
  cases h with
  | propext h1 h2 h3 => exact .propext ((g.toShows _).2 h1) (let ⟨e, h⟩ := h2; ⟨e, g.toShows.block h⟩) (let ⟨u, e, h0, h⟩ := h3; ⟨u, e, h0, g.toShows.block h⟩)
  | quot h1 h2 => exact .quot (let ⟨u, e, h0, h⟩ := h1; ⟨u, e, h0, g.toShows.block h⟩) fun p hp => (g.toShows _).2 (h2 p hp)
  | sound h0 h1 h2 => exact .sound h0 ((g.toShows _).2 h1) fun p hp => by rw [(g.quot h0 p hp).1]; exact h2 p hp
  | choice h1 h2 => exact .choice ((g.toShows _).2 h1) (let ⟨u, e, h⟩ := h2; ⟨u, e, g.toShows.block h⟩)

theorem plain_of_toDecls {d : Checker.Translate.FDecl} : ∀ x ∈ toDecls d .accepted, plain x := by
  intro x hx
  cases d with
  | defn c v => obtain rfl := List.mem_singleton.1 hx; trivial
  | thm c v => obtain rfl := List.mem_singleton.1 hx; trivial
  | induct ts cs rs =>
    simp only [toDecls] at hx
    split at hx
    · rename_i S hS
      obtain rfl := List.mem_singleton.1 hx
      exact specOfE_nest hS
    · cases hx

/-- A record accepted where values are hidden is accepted where they are there. -/
theorem Hid.recOk {q : Bool} {E E' : Env} (g : Hid q E E') {f : Rec} (h : RecOk q E f) : RecOk q E' f := by
  cases f with
  | ax c => exact g.given h
  | quot cs => exact ⟨h.1, g.given h.2⟩
  | decl d => exact ⟨fun o => @Shows.checks_list o _ _ (h.1 o) _ g.toShows plain_of_toDecls, h.2.1, g.toShows.annOk h.2.2.1, h.2.2.2⟩

/-- What a list stores is found the same in both. -/
theorem find?_applyAll_isSome {ds : List Decl} {E : Env} {n : Name} (h : (E.find? n).isSome) : ((applyAll ds E).find? n).isSome := by
  rw [applyAll_eq]
  cases h1 : (storesAll ds).lookup n with
  | none => rw [Env.find?, lookup_append_of_none h1]; exact h
  | some e => rw [Env.find?, lookup_append_of_some h1]; rfl

theorem find?_applyAll_congr {ds : List Decl} {E E' : Env} {n : Name} (h : E'.find? n = E.find? n) : (applyAll ds E').find? n = (applyAll ds E).find? n := by
  rw [applyAll_eq, applyAll_eq]
  cases h1 : (storesAll ds).lookup n with
  | none => rw [Env.find?, Env.find?, lookup_append_of_none h1, lookup_append_of_none h1]; exact h
  | some e => rw [Env.find?, Env.find?, lookup_append_of_some h1, lookup_append_of_some h1]

/-- A record's name is new where it is accepted, for a definition. -/
theorem recOk_fresh {q : Bool} {E : Env} {c : Checker.Translate.FConst} {v : Expr} (h : RecOk q E (.decl (.defn c v))) : E.find? c.name = none := by
  have h1 := h.1 classicalOracle
  cases h1 with
  | cons h1 _ => exact h1.1

/-- One record more: hidden on one side, if `H` names it, and there on the other. The hypotheses are what is used of its being accepted. -/
theorem Hid.next {q : Bool} {E E' : Env} (g : Hid q E E') {f : Rec} (H : Name → Bool) (hd : ∀ c v, f = .decl (.defn c v) → E.find? c.name = none) (hq : ∀ cs, f = .quot cs → Given q E quotBlock) :
    Hid (q || f.isQuot) (applyAll (recDeclsH H f) E) (applyAll (recDecls f) E') := by
  have same : recDeclsH H f = recDecls f → Hid (q || f.isQuot) (applyAll (recDeclsH H f) E) (applyAll (recDecls f) E') := by
    intro h
    rw [h]
    refine ⟨by rw [applyAll_eq, applyAll_eq]; exact g.toShows.cons _, fun h1 p hp => ?_⟩
    cases f with
    | quot cs =>
      have h2 := quotStored_addQuot E p hp
      have h3 := quotStored_addQuot E' p hp
      rw [show applyAll (recDecls (.quot cs)) E = addQuot E from rfl, show applyAll (recDecls (.quot cs)) E' = addQuot E' from rfl, h2, h3]
      exact ⟨rfl, rfl⟩
    | _ =>
      have h2 := g.quot (by simpa [Rec.isQuot] using h1) p hp
      exact ⟨find?_applyAll_congr h2.1, find?_applyAll_isSome h2.2⟩
  cases f with
  | ax c => exact same rfl
  | quot cs => exact same rfl
  | decl d =>
    cases d with
    | thm c v => exact same rfl
    | induct ts cs rs => exact same rfl
    | defn c v =>
      cases hc : H c.name with
      | false => exact same (by simp [recDeclsH, hc])
      | true =>
        have h1 : recDeclsH H (.decl (.defn c v)) = [.defn c.name (axInfo c)] := by simp [recDeclsH, hc]
        rw [h1]
        refine ⟨g.toShows.add _ (.inr ⟨rfl, .defn v, rfl⟩), fun h2 p hp => ?_⟩
        have h3 := g.quot (by simpa [Rec.isQuot] using h2) p hp
        have h4 : p.1 ≠ c.name := fun h => by have h5 := h3.2; rw [h, hd c v rfl] at h5; cases h5
        show (E'.add _ _).find? p.1 = (E.add _ _).find? p.1 ∧ ((E.add _ _).find? p.1).isSome
        rw [Env.find?_add_of_ne _ _ h4, Env.find?_add_of_ne _ _ h4]
        exact h3

theorem Hid.next_ok {q : Bool} {E E' : Env} (g : Hid q E E') {f : Rec} (H : Name → Bool) (h : RecOk q E f) : Hid (q || f.isQuot) (applyAll (recDeclsH H f) E) (applyAll (recDecls f) E') :=
  g.next H (fun _ _ hf => by subst hf; exact recOk_fresh h) (fun _ hf => by subst hf; exact h.2)

theorem Hid.empty : Hid false Env.empty Env.empty := ⟨Shows.refl _, fun h => Bool.noConfusion h⟩

/-- **A file checked with values hidden is accepted with the values there**, as `FileOk` says it: so every theorem about `FileOk` holds of it. -/
theorem FileOkH.fileOk {H : Name → Bool} {q : Bool} {E : Env} {fs : List Rec} (h : FileOkH H q E fs) : ∀ {E' : Env}, Hid q E E' → FileOk q E' fs := by
  induction h with
  | nil => intro _ _; exact .nil
  | cons h _ ih => intro E' g; exact .cons (g.recOk h) (ih (g.next_ok H h))

/-- An accepted file, cut in two. -/
theorem fileOkH_append {H : Name → Bool} : ∀ {before after : List Rec} {q : Bool} {E : Env}, FileOkH H q E (before ++ after) →
    FileOkH H q E before ∧ FileOkH H (q || hasQuot before) (applyAll (hiddenDecls H before) E) after
  | [], _, q, _, h => ⟨.nil, by rw [show hasQuot [] = false from rfl, Bool.or_false]; exact h⟩
  | f :: before, after, q, E, .cons h1 h => by
    obtain ⟨h2, h3⟩ := fileOkH_append (before := before) h
    refine ⟨.cons h1 h2, ?_⟩
    rw [show hiddenDecls H (f :: before) = recDeclsH H f ++ hiddenDecls H before from List.flatMap_cons, BoundedFragment.ChecksGiven.applyAll_append,
      show hasQuot (f :: before) = (f.isQuot || hasQuot before) from rfl, ← Bool.or_assoc]
    exact h3

/-- Two of them put together. -/
theorem FileOkH.append {H : Name → Bool} : ∀ {before after : List Rec} {q : Bool} {E : Env}, FileOkH H q E before →
    FileOkH H (q || hasQuot before) (applyAll (hiddenDecls H before) E) after → FileOkH H q E (before ++ after)
  | [], _, q, _, _, h => by rw [show hasQuot [] = false from rfl, Bool.or_false] at h; exact h
  | f :: before, after, q, E, .cons h1 h, h' => by
    rw [show hiddenDecls H (f :: before) = recDeclsH H f ++ hiddenDecls H before from List.flatMap_cons, BoundedFragment.ChecksGiven.applyAll_append,
      show hasQuot (f :: before) = (f.isQuot || hasQuot before) from rfl, ← Bool.or_assoc] at h'
    exact .cons h1 (h.append h')

/-- **Every record is accepted where the values of the definitions before it that `H` names are hidden.** -/
theorem FileOkH.record {H : Name → Bool} {before : List Rec} {f : Rec} {after : List Rec} (h : FileOkH H false Env.empty (before ++ f :: after)) : RecOk (hasQuot before) (hiddenEnv H before) f := by
  have h1 := (fileOkH_append h).2
  rw [Bool.false_or] at h1
  cases h1 with
  | cons h1 _ => exact h1

/-- **No later record used which value it is**: with any other value `w` that is accepted there in the place of `v`, the whole file is accepted, values hidden as before; and so with all of them there. -/
theorem FileOkH.other_value {H : Name → Bool} {before : List Rec} {c : Checker.Translate.FConst} {v w : Expr} {after : List Rec} (hc : H c.name = true)
    (h : FileOkH H false Env.empty (before ++ .decl (.defn c v) :: after)) (hw : RecOk (hasQuot before) (hiddenEnv H before) (.decl (.defn c w))) :
    FileOkH H false Env.empty (before ++ .decl (.defn c w) :: after) := by
  obtain ⟨h1, h2⟩ := fileOkH_append h
  refine h1.append ?_
  rw [Bool.false_or] at h2 ⊢
  cases h2 with
  | cons _ h2 =>
    refine .cons hw ?_
    simpa [recDeclsH, hc, Rec.isQuot] using h2

end ProvedCore

/-! ## The rules with structure eta -/

-- in this namespace the rules' names are those with structure eta
namespace BoundedFragment.Eta

open Fragment
open ProvedCore (Shows)

theorem isStructure_shows {env env' : Env} (g : Shows env env') {S : IndSpec} {c : CtorSpec} (h : BoundedFragment.IsStructure env S c) : BoundedFragment.IsStructure env' S c :=
  { h with type := g.kind h.type (by intro h; cases h), ctor := g.kind h.ctor (by intro h; cases h), recursor := g.kind h.recursor (by intro h; cases h) }

variable [LevelOracle] {env env' : Env}

theorem const_shows (g : Shows env env') {Γ : List Expr} {c : Name} {ls : List Level} {ci : ConstInfo} (h : env.find? c = some ci) (hl : ls.length = ci.lparams.length) :
    Infer env' Γ (.const c ls) (ci.type.instL ci.lparams ls) := infer_of_fragment (g.const h hl)

local macro "same" g:ident : tactic => `(tactic| (refine Shows.kind $g (by assumption) ?_; first | exact ProvedCore.ne_of_value (by assumption) | (intro hk; simp_all; done)))

local macro "again" g:ident t:ident : tactic => `(tactic| (apply $t <;> first | assumption | same $g | exact (Shows.any $g (by assumption)).choose_spec | exact isStructure_shows $g (by assumption)))

local macro "show_again" g:ident : tactic => `(tactic| (intros; first
  | exact .refl | exact .beta | exact .zeta | exact .sort
  | exact const_shows $g (by assumption) (by assumption)
  | again $g Red.trans | again $g Red.appFn | again $g Red.delta | again $g Red.iota | again $g Red.iotaProp
  | again $g Red.iotaNested | again $g Red.iotaSlot | again $g Red.iotaNestedSlot | again $g Red.iotaStrict
  | again $g Red.iotaNestedStrict | again $g Red.iotaK | again $g Red.etaStruct
  | again $g DefEq.symm | again $g DefEq.redL | again $g DefEq.sort | again $g DefEq.const | again $g DefEq.pi
  | again $g DefEq.lam | again $g DefEq.lamProp | again $g DefEq.lamConst | again $g DefEq.etaProp | again $g DefEq.appIn
  | again $g DefEq.app | again $g DefEq.eta | again $g DefEq.proofIrrel | again $g DefEq.lams
  | again $g DefEqLams.inner | again $g DefEqLams.outer
  | again $g DefEqIn.of | again $g DefEqIn.symm | again $g DefEqIn.lam | again $g DefEqIn.eta
  | again $g Infer.bvar | again $g Infer.pi | again $g Infer.lam | again $g Infer.app
  | again $g Infer.letE))

set_option maxHeartbeats 8000000 in
theorem infer_shows (g : Shows env env') {Γ : List Expr} {a b : Expr} (h : Infer env Γ a b) : Infer env' Γ a b := by
  refine Infer.rec (motive_1 := fun Γ a b _ => Red env' Γ a b) (motive_2 := fun Γ a b _ => DefEq env' Γ a b)
    (motive_3 := fun Γ a b _ => DefEqLams env' Γ a b) (motive_4 := fun Γ T a b _ => DefEqIn env' Γ T a b)
    (motive_5 := fun Γ a b _ => Infer env' Γ a b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;> show_again g

set_option maxHeartbeats 8000000 in
theorem red_shows (g : Shows env env') {Γ : List Expr} {a b : Expr} (h : Red env Γ a b) : Red env' Γ a b := by
  refine Red.rec (motive_1 := fun Γ a b _ => Red env' Γ a b) (motive_2 := fun Γ a b _ => DefEq env' Γ a b)
    (motive_3 := fun Γ a b _ => DefEqLams env' Γ a b) (motive_4 := fun Γ T a b _ => DefEqIn env' Γ T a b)
    (motive_5 := fun Γ a b _ => Infer env' Γ a b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;> show_again g

set_option maxHeartbeats 8000000 in
theorem defEq_shows (g : Shows env env') {Γ : List Expr} {a b : Expr} (h : DefEq env Γ a b) : DefEq env' Γ a b := by
  refine DefEq.rec (motive_1 := fun Γ a b _ => Red env' Γ a b) (motive_2 := fun Γ a b _ => DefEq env' Γ a b)
    (motive_3 := fun Γ a b _ => DefEqLams env' Γ a b) (motive_4 := fun Γ T a b _ => DefEqIn env' Γ T a b)
    (motive_5 := fun Γ a b _ => Infer env' Γ a b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;> show_again g

theorem defOk_shows (g : Shows env env') {c : Name} {ci : ConstInfo} (h : DefOk env c ci) : DefOk env' c ci := by
  obtain ⟨h1, ⟨s, u, h2, h3⟩, ⟨v, T, h4, h5, h6, h7⟩, h8⟩ := h
  exact ⟨(g c).2 h1, ⟨s, u, infer_shows g h2, red_shows g h3⟩, ⟨v, T, h4, infer_shows g h5, defEq_shows g h6, h7⟩, h8⟩

/-- A declaration accepted with structure eta where values are hidden is so where they are there. -/
theorem declOk_shows (g : Shows env env') {d : Decl} (hp : ProvedCore.plain d) (h : DeclOk env d) : DeclOk env' d := by
  cases d with
  | defn c ci => exact defOk_shows g h
  | thm c ci v =>
    obtain ⟨h1, h2, s, u, h3, h4, h5⟩ := h
    exact ⟨h1, defOk_shows g h2, s, u, infer_shows g h3, red_shows g h4, h5⟩
  | hole c ps T => exact h
  | ind S => exact g.ok (d := .ind S) hp h

end BoundedFragment.Eta
