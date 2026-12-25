/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: `DeclOk.fresh`, `DeclOk.keys_nodup` and the case of a block in `ind_of_find?` restate con-leche's `Decl.Ok.fresh`, `Decl.Ok.keys_nodup` and `ind_stores_not_stmt`, ModularModel.lean of its proof fragment at 4d39834, Apache-2.0, a copy in bounded-fragment/LICENSE-con-leche, MODIFIED: for lists checked with structure eta.)
New in bounded-fragment. Made from BoundedFragment/Axioms/Given.lean and BoundedFragment/Choice/All.lean by a script.
-/
import BoundedFragment.Eta.Checks
import BoundedFragment.Choice.All

/-!
# What a list checked with structure eta stores

The facts about names and stored constants that Axioms/Given.lean and Choice/All.lean have for con-leche's lists, for `Eta.ChecksGiven`. Nothing here looks at a rule.
-/

namespace BoundedFragment.Eta
open Fragment

variable [LevelOracle] {q : Bool} {E : Env} {ds : List Decl}

/-- An inductive type by itself is a list that con-leche's rules accept. -/
theorem DeclOk.ind_checks {S : IndSpec} (h : DeclOk E (.ind S)) : Checks E [.ind S] := .cons (show IndOk E S from h) .nil

/-- An accepted declaration's names were new. -/
theorem DeclOk.fresh {d : Decl} (h : DeclOk E d) : ∀ n ∈ d.names, E.find? n = none := by
  cases d with
  | defn c ci => intro n hn; rw [List.mem_singleton.1 hn]; exact h.1
  | thm c ci v => intro n hn; rw [List.mem_singleton.1 hn]; exact h.2.1.1
  | ind S => exact Decl.Ok.fresh (d := .ind S) h
  | hole _ _ _ => exact h.elim

theorem DeclOk.keys_nodup {d : Decl} (h : DeclOk E d) : (d.stores.map Prod.fst).Nodup := by
  cases d with
  | defn c ci => simp [Decl.stores, Decl.apply, Env.add, Env.empty]
  | thm c ci v => simp [Decl.stores, Decl.apply, Env.add, Env.empty]
  | ind S => exact Decl.Ok.keys_nodup (d := .ind S) h
  | hole _ _ _ => exact h.elim

/-- It keeps what was stored. -/
theorem DeclOk.find?_context {d : Decl} (h : DeclOk E d) {n : Name} {ci : ConstInfo} (hf : E.find? n = some ci) : (d.apply E).find? n = some ci := by
  rw [Decl.apply_eq]
  cases hl : d.stores.lookup n with
  | none => simpa only [Env.find?, lookup_append_of_none hl] using hf
  | some e =>
    rw [h.fresh n ((d.mem_names_iff n).2 ⟨e, key_of_lookup hl⟩)] at hf
    cases hf

/-- What it stores is found after it. -/
theorem DeclOk.find?_of_stores {d : Decl} (h : DeclOk E d) {n : Name} {ci : ConstInfo} (hm : (n, ci) ∈ d.stores) : (d.apply E).find? n = some ci := by
  rw [Decl.apply_eq]
  exact lookup_append_of_some (lookup_of_mem_nodup h.keys_nodup hm)

namespace ChecksGiven

/-- A checked list keeps what was stored. -/
theorem find?_context (h : ChecksGiven q E ds) {n : Name} {ci : ConstInfo} (hf : E.find? n = some ci) :
    (applyAll ds E).find? n = some ci := by
  induction h with
  | nil => exact hf
  | @ok q E d ds h _ _ ih => exact ih (h.find?_context hf)
  | given h _ ih => rw [BoundedFragment.ChecksGiven.applyAll_append]; exact ih (h.find?_context hf)

/-- What a declaration of a checked list stores is found in the end. -/
theorem find?_of_stores (h : ChecksGiven q E ds) {d : Decl} {n : Name} {ci : ConstInfo} (hd : d ∈ ds) (hm : (n, ci) ∈ d.stores) :
    (applyAll ds E).find? n = some ci := by
  induction h with
  | nil => cases hd
  | @ok q E d' ds h _ h' ih =>
    rcases List.mem_cons.1 hd with rfl | hd
    · exact h'.find?_context (h.find?_of_stores hm)
    · exact ih hd
  | given h h' ih =>
    rw [BoundedFragment.ChecksGiven.applyAll_append]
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
    · exact back (fun ci hf => h.find?_context hf) (ih hd)
  | given h _ ih =>
    rcases List.mem_append.1 hd with hd | hd
    · obtain ⟨c, ci, rfl, hf, -⟩ := h.entry hd
      rw [mem_stores_defn.1 hp]; exact hf
    · exact back (fun ci hf => h.find?_context hf) (ih hd)

/-- A theorem or an inductive type of a checked list passed the check. -/
theorem ok_of_mem (h : ChecksGiven q E ds) {d : Decl} (hd : d ∈ ds) (hk : ∀ c ci, d ≠ .defn c ci) : ∃ E', DeclOk E' d := by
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
        exact ⟨gs ++ pre, post, by rw [List.append_assoc], .given h (by rw [h1]; exact h3), by rw [BoundedFragment.ChecksGiven.applyAll_append]; exact h4,
          by rw [BoundedFragment.ChecksGiven.applyAll_append]; exact h5⟩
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

/-- No inductive type has a name of the quotient block. -/
theorem block_no_ind {q : Bool} {pre post : List Decl} (h1 : ChecksGiven q Env.empty pre)
    (h2 : ∀ p ∈ quotStores, (applyAll pre Env.empty).find? p.1 = none) (h3 : ChecksGiven true (addQuot (applyAll pre Env.empty)) post)
    {r : Name × ConstInfo} (hr : r ∈ quotStores) (S : IndSpec) (hS : Decl.ind S ∈ pre ++ (quotBlock ++ post)) : S.name ≠ r.1 := fun hc => by
  obtain ⟨ci, hci⟩ := ((Decl.ind S).mem_names_iff S.name).1 (by simp only [Decl.names, IndSpec.names]; split <;> exact List.mem_cons_self)
  cases ChecksGiven.block_once h1 h2 h3 hr hS hci hc

/-- **The largest set of covered level values** covers `Quot.mk` wherever it covers `Quot.lift`, for a list with the quotient block in it. -/
theorem lift_covered {N : Nat} {q : Bool} {pre post : List Decl} (h1 : ChecksGiven q Env.empty pre)
    (h2 : ∀ p ∈ quotStores, (applyAll pre Env.empty).find? p.1 = none) (h3 : ChecksGiven true (addQuot (applyAll pre Env.empty)) post) {n v : Nat}
    (h : ∃ P, DeclsBelow P N (pre ++ (quotBlock ++ post)) ∧ P "Quot.lift" [n, v]) : ∃ P, DeclsBelow P N (pre ++ (quotBlock ++ post)) ∧ P "Quot.mk" [n] :=
  covered_mk (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨("Quot.lift", liftCI), by simp [quotStores], rfl⟩)))
    (fun _ hd _ hp hpc => ChecksGiven.block_once h1 h2 h3 (r := ("Quot.mk", mkCI)) (by simp [quotStores]) hd hp hpc)
    (block_no_ind h1 h2 h3 (r := ("Quot.mk", mkCI)) (by simp [quotStores])) h

/-- **The largest set of covered level values** (the union of all sets that have the first condition; the link package's `StaysBelow`) has the third
condition of `CoversAll`, for every list `ChecksGiven` accepts. -/
theorem sound_covered {N : Nat} {ds : List Decl} (h : ChecksGiven false Env.empty ds) (hm : Decl.defn "Quot.sound" soundCI ∈ ds) :
    SoundCovered fun c vs => ∃ P, DeclsBelow P N ds ∧ P c vs := by
  obtain ⟨pre, post, rfl, h1, h2, h3⟩ := h.split_of_sound rfl hm
  exact fun _ hn => covered_soundAux hm (fun _ hd _ hp hpc => ChecksGiven.block_once h1 h2 h3 (r := (soundAux, soundCI)) (by simp [quotStores]) hd hp hpc)
    (block_no_ind h1 h2 h3 (r := (soundAux, soundCI)) (by simp [quotStores])) hn

end BoundedFragment.Eta
