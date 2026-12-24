/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: in `ChecksGiven.ind_of_find?` the lines from `hC` on, in the case of a block, restate con-leche's `ind_stores_not_stmt` and its proof (the file ModularModel.lean of its proof
fragment at 4d39834, Apache-2.0, a copy in bounded-fragment/LICENSE-con-leche), modified: another conclusion, for lists with given constants. The rest is new.)
Part of bounded-fragment 0.3.0 (the notice since 0.3.2). New: what may be stored without con-leche's check, all of it in one place. It imports only the
unchanged fragment (no set theory).
-/
import BoundedFragment.Axioms.LeansOwn
import BoundedFragment.Quot.Decls
import BoundedFragment.Choice.Decls

/-!
# What is given: Lean's three axioms and Lean's quotient constants

* `Given q E gs`: **the whole list of what may be stored without con-leche's check** in the environment `E`: `propext`, the quotient block, `Quot.sound`,
  `Classical.choice`. Each under its own name, not taken yet; as Lean states it, the names of its level parameters included; and over Lean's own
  constants, stored before it. `givenB` decides it (`givenB_iff`);
* `ChecksGiven q E ds`: a list of declarations each of which passes con-leche's check on top of the ones before it, or is so given. After the
  quotient block no declaration may name the two constants of ours that the block stores (`auxFree`): one of them proves the statement of `Quot.sound`.

`q` says whether the quotient block came before. A given constant `c` stands in a list as `.defn c ci`, which stores `c` as `ci`; con-leche's check
accepts none of these but `Quot.lift`'s, which is a definition.
-/

namespace BoundedFragment
open Fragment

/-! ## The names of ours -/

/-- The names of the two constants the quotient block stores that Lean does not have. -/
def auxNames : List Name := [liftAux, soundAux]

/-- The term names neither. -/
def auxFreeE (e : Expr) : Bool := e.consts.all fun c => !auxNames.contains c

/-- **The declaration neither uses nor declares our two auxiliary constants.** con-leche's check alone does not refuse a file that uses them: once the
quotient block is stored they are stored, and `soundAux` proves the statement of `Quot.sound` in a file without that axiom
(`BoundedFragmentTests/ChoicePins.lean`, `soundAux_usable`). So `ChecksGiven` asks this of every declaration after the block. -/
def auxFree (d : Decl) : Bool :=
  (d.names.all fun n => !auxNames.contains n) && match d with
    | .defn _ ci => auxFreeE ci.type && match ci.value? with
      | some v => auxFreeE v
      | none => true
    | .thm _ ci v => auxFreeE ci.type && auxFreeE v
    | .ind S => (Decl.ind S).stores.all fun p => auxFreeE p.2.type
    | .hole _ _ T => auxFreeE T

/-- It stores neither. -/
theorem ne_aux_of_auxFree {d : Decl} (h : auxFree d = true) {p : Name × ConstInfo} (hp : p ∈ d.stores) : p.1 ≠ liftAux ∧ p.1 ≠ soundAux := by
  have h1 := List.all_eq_true.1 (Bool.and_eq_true _ _ ▸ h : _ ∧ _).1 p.1 ((d.mem_names_iff p.1).2 ⟨p.2, hp⟩)
  simpa [auxNames] using h1

/-! ## What is given -/

/-- **What the quotient block stores is stored in `E`**, all of it. -/
def QuotStored (E : Env) : Prop := ∀ p ∈ quotStores, E.find? p.1 = some p.2

/-- The block as entries of a list of declarations. -/
def quotBlock : List Decl := quotStores.map fun p => .defn p.1 p.2

/-- Are the entries the quotient block? -/
def isQuotBlock (gs : List Decl) : Bool := decide (gs = quotBlock)

/-- **What may be stored without con-leche's check in the environment `E`, and nothing else**; `q`: did the quotient block come before? -/
inductive Given (q : Bool) (E : Env) : List Decl → Prop
  /-- `propext`, over Lean's `Iff` and `Eq`. -/
  | propext : E.find? "propext" = none → LeansIff E → LeansEq E → Given q E [.defn "propext" propextCI]
  /-- `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`, with the two constants of ours, over Lean's `Eq`. -/
  | quot : LeansEq E → (∀ p ∈ quotStores, E.find? p.1 = none) → Given q E quotBlock
  /-- `Quot.sound`, over the quotient block. -/
  | sound : q = true → E.find? "Quot.sound" = none → QuotStored E → Given q E [.defn "Quot.sound" soundCI]
  /-- `Classical.choice`, over Lean's `Nonempty`. -/
  | choice : E.find? "Classical.choice" = none → LeansNonempty E → Given q E [.defn "Classical.choice" choiceCI]

/-- **Are these entries given, in this environment?** -/
def givenB (q : Bool) (E : Env) (gs : List Decl) : Bool :=
  decide (gs = [.defn "propext" propextCI]) && (E.find? "propext").isNone && leansIffB E && leansEqB E ||
  isQuotBlock gs && leansEqB E && decide (∀ p ∈ quotStores, E.find? p.1 = none) ||
  decide (gs = [.defn "Quot.sound" soundCI]) && q && (E.find? "Quot.sound").isNone && decide (∀ p ∈ quotStores, E.find? p.1 = some p.2) ||
  decide (gs = [.defn "Classical.choice" choiceCI]) && (E.find? "Classical.choice").isNone && leansNonemptyB E

/-- It answers right, both ways. -/
theorem givenB_iff {q : Bool} {E : Env} {gs : List Decl} : givenB q E gs = true ↔ Given q E gs := by
  simp only [givenB, isQuotBlock, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none]
  constructor
  · rintro (((⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩ | ⟨⟨rfl, h1⟩, h2⟩) | ⟨⟨⟨rfl, h0⟩, h1⟩, h2⟩) | ⟨⟨rfl, h1⟩, h2⟩)
    · exact .propext h1 (leansIffB_iff.1 h2) (leansEqB_iff.1 h3)
    · exact .quot (leansEqB_iff.1 h1) h2
    · exact .sound h0 h1 h2
    · exact .choice h1 (leansNonemptyB_iff.1 h2)
  · intro h
    cases h with
    | propext h1 h2 h3 => exact .inl (.inl (.inl ⟨⟨⟨rfl, h1⟩, leansIffB_iff.2 h2⟩, leansEqB_iff.2 h3⟩))
    | quot h1 h2 => exact .inl (.inl (.inr ⟨⟨rfl, leansEqB_iff.2 h1⟩, h2⟩))
    | sound h0 h1 h2 => exact .inl (.inr ⟨⟨⟨rfl, h0⟩, h1⟩, h2⟩)
    | choice h1 h2 => exact .inr ⟨⟨rfl, h1⟩, leansNonemptyB_iff.2 h2⟩

section
variable [LevelOracle]

/-- **A list of declarations passes con-leche's check, but for what is given.** Each declaration passes con-leche's check (`Decl.Ok`) on top of the
ones before it, and, once the quotient block is stored, names no constant of ours; or it is one of Lean's axioms or the quotient block (`Given`),
where that may stand. `q`: is the quotient block stored? -/
inductive ChecksGiven : Bool → Env → List Decl → Prop
  | nil {q : Bool} {E : Env} : ChecksGiven q E []
  | ok {q : Bool} {E : Env} {d : Decl} {ds : List Decl} : d.Ok E → (q = true → auxFree d = true) → ChecksGiven q (d.apply E) ds →
      ChecksGiven q E (d :: ds)
  | given {q : Bool} {E : Env} {gs ds : List Decl} : Given q E gs → ChecksGiven (q || isQuotBlock gs) (applyAll gs E) ds → ChecksGiven q E (gs ++ ds)

end

/-! ## What is stored stays stored -/

/-- One constant more hides none, if its name is new. -/
theorem find?_add_of_fresh {E : Env} {c n : Name} {ci ci' : ConstInfo} (hc : E.find? c = none) (h : E.find? n = some ci') :
    (E.add c ci).find? n = some ci' := by
  rw [Env.find?_add_of_ne _ _ (fun hn => by subst hn; rw [hc] at h; cases h)]; exact h

theorem applyAll_quotBlock (E : Env) : applyAll quotBlock E = addQuot E := rfl

/-- What the block stores is found after it. -/
theorem quotStored_addQuot (E : Env) : QuotStored (addQuot E) := by
  simp [QuotStored, quotStores, addQuot, Env.find?_add, liftAux, soundAux]

theorem find?_after_quot {E : Env} (h : ∀ p ∈ quotStores, E.find? p.1 = none) {n : Name} {ci : ConstInfo} (hf : E.find? n = some ci) :
    (addQuot E).find? n = some ci := by
  have hne : ∀ p ∈ quotStores, n ≠ p.1 := fun p hp hn => by rw [hn, h p hp] at hf; cases hf
  simp only [quotStores, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hne
  simpa [addQuot, Env.find?_add, hne] using hf

theorem mem_stores_defn {c : Name} {ci : ConstInfo} {p : Name × ConstInfo} : p ∈ (Decl.defn c ci).stores ↔ p = (c, ci) := by
  simp [Decl.stores, Decl.apply, Env.add, Env.empty]

namespace Given
variable {q : Bool} {E : Env} {gs : List Decl}

theorem find?_context (h : Given q E gs) {n : Name} {ci : ConstInfo} (hf : E.find? n = some ci) :
    (applyAll gs E).find? n = some ci := by
  cases h with
  | propext h => exact find?_add_of_fresh h hf
  | quot _ h => rw [applyAll_quotBlock]; exact find?_after_quot h hf
  | sound _ h _ => exact find?_add_of_fresh h hf
  | choice h _ => exact find?_add_of_fresh h hf

/-- What the given entries are: definitions, by con-leche's word for them, of names not taken. -/
theorem entry (h : Given q E gs) {d : Decl} (hd : d ∈ gs) : ∃ c ci, d = .defn c ci ∧ E.find? c = none ∧ ∀ nP nI cs S, ci.kind ≠ .induct nP nI cs S := by
  have no : ∀ {ci : ConstInfo}, ci.kind = .assumed → ∀ nP nI cs S, ci.kind ≠ .induct nP nI cs S := fun h _ _ _ _ h' => by rw [h] at h'; cases h'
  cases h with
  | propext h => exact ⟨_, _, List.mem_singleton.1 hd, h, no rfl⟩
  | quot _ h =>
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hd
    refine ⟨_, _, rfl, h p hp, ?_⟩
    simp only [quotStores, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> intro _ _ _ _ h <;> cases h
  | sound _ h _ => exact ⟨_, _, List.mem_singleton.1 hd, h, no rfl⟩
  | choice h _ => exact ⟨_, _, List.mem_singleton.1 hd, h, no rfl⟩

/-- **A single given constant is one of Lean's three axioms**, as it is stored: name, level parameters and statement. -/
theorem one {c : Name} {ci : ConstInfo} (h : Given q E [.defn c ci]) :
    c = "propext" ∧ ci = propextCI ∨ c = "Quot.sound" ∧ ci = soundCI ∨ c = "Classical.choice" ∧ ci = choiceCI := by
  generalize hl : [Decl.defn c ci] = gs at h
  cases h with
  | propext => simp only [List.cons.injEq, Decl.defn.injEq, and_true] at hl; exact .inl hl
  | sound => simp only [List.cons.injEq, Decl.defn.injEq, and_true] at hl; exact .inr (.inl hl)
  | choice => simp only [List.cons.injEq, Decl.defn.injEq, and_true] at hl; exact .inr (.inr hl)
  | quot =>
    have h1 := congrArg List.length hl
    simp [quotBlock, quotStores] at h1

/-- The names of a given quotient block are new. -/
theorem quot_fresh (h : Given q E quotBlock) : ∀ p ∈ quotStores, E.find? p.1 = none := by
  generalize hl : quotBlock = gs at h
  have hn : ∀ d : Decl, quotBlock = [d] → False := fun d hd => by
    have h1 := congrArg List.length hd
    simp [quotBlock, quotStores] at h1
  cases h with
  | quot _ h => exact h
  | _ => exact (hn _ hl).elim

/-- What the given entries store is found after them. -/
theorem find?_of_stores (h : Given q E gs) {d : Decl} {n : Name} {ci : ConstInfo} (hd : d ∈ gs) (hm : (n, ci) ∈ d.stores) :
    (applyAll gs E).find? n = some ci := by
  have one : ∀ (c : Name) (ci' : ConstInfo), d ∈ [Decl.defn c ci'] → (E.add c ci').find? n = some ci := by
    intro c ci' hd
    obtain rfl := List.mem_singleton.1 hd
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_stores_defn.1 hm)
    exact Env.find?_add_self _ _ _
  cases h with
  | propext => exact one _ _ hd
  | quot =>
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hd
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_stores_defn.1 hm)
    exact quotStored_addQuot E p hp
  | sound => exact one _ _ hd
  | choice => exact one _ _ hd

end Given

namespace ChecksGiven
variable [LevelOracle] {q : Bool} {E : Env} {ds : List Decl}

omit [LevelOracle] in
theorem applyAll_append (xs ys : List Decl) (E : Env) : applyAll (xs ++ ys) E = applyAll ys (applyAll xs E) := by
  induction xs generalizing E with
  | nil => rfl
  | cons x xs ih => exact ih _

/-- A list that con-leche's check accepts, before the quotient block. -/
theorem of_checks (h : Checks E ds) : ChecksGiven false E ds := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .ok h (fun h => by cases h) ih

/-- The same, in front of a list; after the quotient block it has to name none of ours. -/
theorem of_checks_append {ds' : List Decl} (h : Checks E ds) (ha : q = true → ∀ d ∈ ds, auxFree d = true) (h' : ChecksGiven q (applyAll ds E) ds') :
    ChecksGiven q E (ds ++ ds') := by
  induction h with
  | nil => exact h'
  | cons h _ ih => exact .ok h (fun hq => ha hq _ List.mem_cons_self) (ih (fun hq d hd => ha hq d (List.mem_cons_of_mem _ hd)) h')

/-- A checked list keeps what was stored. -/
theorem find?_context (h : ChecksGiven q E ds) {n : Name} {ci : ConstInfo} (hf : E.find? n = some ci) :
    (applyAll ds E).find? n = some ci := by
  induction h with
  | nil => exact hf
  | @ok q E d ds h _ _ ih => exact ih (Checks.find?_context (ds := [d]) (.cons h .nil) hf)
  | given h _ ih => rw [applyAll_append]; exact ih (h.find?_context hf)

/-- What a declaration of a checked list stores is found in the end. -/
theorem find?_of_stores (h : ChecksGiven q E ds) {d : Decl} {n : Name} {ci : ConstInfo} (hd : d ∈ ds) (hm : (n, ci) ∈ d.stores) :
    (applyAll ds E).find? n = some ci := by
  induction h with
  | nil => cases hd
  | @ok q E d' ds h _ h' ih =>
    rcases List.mem_cons.1 hd with rfl | hd
    · exact h'.find?_context (Checks.find?_of_stores (ds := [d]) (.cons h .nil) (by simp) hm)
    · exact ih hd
  | given h h' ih =>
    rw [applyAll_append]
    rcases List.mem_append.1 hd with hd | hd
    · exact h'.find?_context (h.find?_of_stores hd hm)
    · exact ih hd

/-- **Every constant of a checked list was new** where the list began. -/
theorem fresh (h : ChecksGiven q E ds) {d : Decl} (hd : d ∈ ds) {p : Name × ConstInfo} (hp : p ∈ d.stores) : E.find? p.1 = none := by
  have back : ∀ {E E' : Env} {n : Name}, (∀ ci, E.find? n = some ci → E'.find? n = some ci) → E'.find? n = none → E.find? n = none := by
    intro E E' n h1 h2
    cases h3 : E.find? n with
    | none => rfl
    | some ci => rw [h1 ci h3] at h2; cases h2
  induction h with
  | nil => cases hd
  | @ok q E d' ds h _ _ ih =>
    rcases List.mem_cons.1 hd with rfl | hd
    · exact h.fresh _ ((d.mem_names_iff p.1).2 ⟨p.2, hp⟩)
    · exact back (fun ci hf => Checks.find?_context (ds := [d']) (.cons h .nil) hf) (ih hd)
  | given h _ ih =>
    rcases List.mem_append.1 hd with hd | hd
    · obtain ⟨c, ci, rfl, hf, -⟩ := h.entry hd
      rw [mem_stores_defn.1 hp]; exact hf
    · exact back (fun ci hf => h.find?_context hf) (ih hd)

/-- A theorem or an inductive type of a checked list passed con-leche's check. -/
theorem ok_of_mem (h : ChecksGiven q E ds) {d : Decl} (hd : d ∈ ds) (hk : ∀ c ci, d ≠ .defn c ci) : ∃ E', d.Ok E' := by
  induction h with
  | nil => cases hd
  | ok h _ _ ih =>
    rcases List.mem_cons.1 hd with rfl | hd
    · exact ⟨_, h⟩
    · exact ih hd
  | given h _ ih =>
    rcases List.mem_append.1 hd with hd | hd
    · obtain ⟨c, ci, h, -⟩ := h.entry hd
      exact absurd h (hk c ci)
    · exact ih hd

/-- A constant a checked list gives as a definition is no inductive type. -/
theorem defn_not_induct (h : ChecksGiven q E ds) {c : Name} {ci : ConstInfo} (hd : Decl.defn c ci ∈ ds) : ∀ nP nI cs S, ci.kind ≠ .induct nP nI cs S := by
  induction h with
  | nil => cases hd
  | ok h _ _ ih =>
    rcases List.mem_cons.1 hd with rfl | hd
    · obtain ⟨-, -, ⟨v, -, hk, -⟩, -⟩ := h
      intro _ _ _ _ h; rw [hk] at h; cases h
    · exact ih hd
  | given h _ ih =>
    rcases List.mem_append.1 hd with hd | hd
    · obtain ⟨c', ci', he, -, h⟩ := h.entry hd
      cases he
      exact h
    · exact ih hd

/-- **A stored inductive type is a block of the list.** (The case of a block follows con-leche's `ind_stores_not_stmt`; see the notice at the top.) -/
theorem ind_of_find? (h : ChecksGiven q Env.empty ds) {n : Name} {ps : List Name} {T : Expr} {nP nI : Nat} {cs : List Name} {S : IndSpec}
    (hf : (applyAll ds Env.empty).find? n = some ⟨ps, T, .induct nP nI cs S⟩) : Decl.ind S ∈ ds := by
  rcases find?_applyAll hf with ⟨d, hd, hl⟩ | hf
  · have hm := key_of_lookup hl
    cases d with
    | defn c ci =>
      simp only [Decl.stores, Decl.apply, Env.add, Env.empty, List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact absurd rfl (h.defn_not_induct hd nP nI cs S)
    | thm c ci v =>
      simp only [Decl.stores, Decl.apply, Env.add, Env.empty, List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      obtain ⟨E', hok⟩ := h.ok_of_mem hd (fun _ _ h => by cases h)
      cases hok.1
    | hole c ps' T' =>
      obtain ⟨E', hok⟩ := h.ok_of_mem hd (fun _ _ h => by cases h)
      exact hok.elim
    | ind S' =>
      have hC : (S'.envCtors Env.empty).consts = (S'.ctors.map fun c => (c.name, S'.ctorInfo c)).reverse ++ [(S'.name, S'.indInfo)] :=
        IndSpec.foldl_add_empty S' S'.ctors [(S'.name, S'.indInfo)]
      have hS : S' = S := by
        simp only [Decl.stores, Decl.apply, IndSpec.install, IndSpec.installN] at hm
        cases hn : S'.nest <;> simp only [hn, Env.add, hC] at hm <;>
          simp only [List.mem_cons, List.mem_append, List.mem_reverse, List.mem_map, Prod.mk.injEq] at hm <;>
          grind [IndSpec.indInfo, IndSpec.ctorInfo, IndSpec.recInfo, IndSpec.recInfoN, IndSpec.rec1Info]
      exact hS ▸ hd
  · simp at hf

/-- **A list with `Quot.sound` has the quotient block before it**: it is a part before the block, in which the block's names are new, the block, and
a part after it. -/
theorem split_of_sound (h : ChecksGiven q E ds) (hq : q = false) (hm : Decl.defn "Quot.sound" soundCI ∈ ds) :
    ∃ pre post, ds = pre ++ (quotBlock ++ post) ∧ ChecksGiven false E pre ∧ (∀ p ∈ quotStores, (applyAll pre E).find? p.1 = none) ∧
      ChecksGiven true (addQuot (applyAll pre E)) post := by
  induction h with
  | nil => cases hm
  | @ok q E d ds h ha h' ih =>
    subst hq
    rcases List.mem_cons.1 hm with rfl | hm
    · obtain ⟨-, -, ⟨v, -, hk, -⟩, -⟩ := h
      cases hk
    · obtain ⟨pre, post, rfl, h1, h2, h3⟩ := ih rfl hm
      exact ⟨d :: pre, post, rfl, .ok h (fun h => by cases h) h1, h2, h3⟩
  | @given q E gs ds h h' ih =>
    subst hq
    have step : isQuotBlock gs = false → (∀ d ∈ gs, d ≠ .defn "Quot.sound" soundCI) →
        ∃ pre post, gs ++ ds = pre ++ (quotBlock ++ post) ∧ ChecksGiven false E pre ∧ (∀ p ∈ quotStores, (applyAll pre E).find? p.1 = none) ∧
          ChecksGiven true (addQuot (applyAll pre E)) post := fun h1 h2 => by
      rcases List.mem_append.1 hm with hm | hm
      · exact absurd rfl (h2 _ hm)
      · obtain ⟨pre, post, rfl, h3, h4, h5⟩ := ih (by rw [h1]; rfl) hm
        exact ⟨gs ++ pre, post, by rw [List.append_assoc], .given h (by rw [h1]; exact h3), by rw [applyAll_append]; exact h4,
          by rw [applyAll_append]; exact h5⟩
    cases h with
    | propext => exact step (by decide +kernel) (by simp)
    | choice => exact step (by decide +kernel) (by simp)
    | sound h => cases h
    | quot h1 h2 => exact ⟨[], ds, rfl, .nil, h2, h'⟩

/-- **Only the quotient block stores the block's names**, before it and after it. -/
theorem block_once {pre post : List Decl} (h1 : ChecksGiven q Env.empty pre) (h2 : ∀ p ∈ quotStores, (applyAll pre Env.empty).find? p.1 = none)
    (h3 : ChecksGiven true (addQuot (applyAll pre Env.empty)) post) {r : Name × ConstInfo} (hr : r ∈ quotStores) {d : Decl}
    (hd : d ∈ pre ++ (quotBlock ++ post)) {p : Name × ConstInfo} (hp : p ∈ d.stores) (hn : p.1 = r.1) : d = .defn r.1 r.2 := by
  rcases List.mem_append.1 hd with hd | hd
  · have h := h1.find?_of_stores (n := p.1) (ci := p.2) hd hp
    rw [hn, h2 r hr] at h
    cases h
  · rcases List.mem_append.1 hd with hd | hd
    · obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hd
      rw [mem_stores_defn.1 hp] at hn
      have h4 := quotStored_addQuot Env.empty r' hr'
      have h5 := quotStored_addQuot Env.empty r hr
      simp only at hn
      rw [hn, h5] at h4
      rw [hn, Option.some.inj h4]
    · have h := h3.fresh hd hp
      rw [hn, quotStored_addQuot _ r hr] at h
      cases h

end ChecksGiven

end BoundedFragment
