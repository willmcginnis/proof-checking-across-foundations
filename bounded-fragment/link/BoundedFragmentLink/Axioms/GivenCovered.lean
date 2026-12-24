/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the link package bounded-fragment/link/ 0.9.0. New: at which level values Lean's axioms and quotient constants are covered.
It imports only core packages (no Mathlib).
-/
import BoundedFragment.Axioms.Given
import BoundedFragmentLink.StaysBelow

/-!
# Lean's axioms and quotient constants are covered at every level value below the bound

A model is asked about a constant at the level values at which it, and everything it is built from, uses only sorts below the bound `N` (`StaysBelow`). At level
values 0 every quotient is a proposition, where all proofs are one: `Quot.sound`, `Classical.choice` and the computation of `Quot.lift` say nothing
there. So it matters that they are covered at the other values too. They are, at **all** values below `N`, in every checked list that has them (`staysBelow_quot`,
`staysBelow_sound`, `staysBelow_choice`), and at no others (`lt_of_staysBelow`). `propext` has no level parameter.

**Why.** Every level written in Lean's `Eq`, in `Nonempty`, in the quotient block, in `Quot.sound` and in `Classical.choice` is `0` or a level parameter
(`Plain`), and these constants speak only of one another. So the pairs of these constants with values below `N` are a closed set by
themselves (`staysBelow_core`), whatever else the list holds.
-/

namespace BoundedFragmentLink

open Fragment BoundedFragment

/-- The level is `0` or one of the parameters `ps`. -/
def PlainLevel (ps : List Name) (u : Level) : Prop := u = .zero ∨ ∃ p ∈ ps, u = .param p

/-- Every level in the term is `0` or one of the parameters `ps`, and every constant one of `cs`. -/
def Plain (cs ps : List Name) : Expr → Prop
  | .bvar _ => True
  | .sort u => PlainLevel ps u
  | .const c ls => c ∈ cs ∧ ∀ l ∈ ls, PlainLevel ps l
  | .app f a => Plain cs ps f ∧ Plain cs ps a
  | .lam A b => Plain cs ps A ∧ Plain cs ps b
  | .pi A B => Plain cs ps A ∧ Plain cs ps B
  | .letE T v b => Plain cs ps T ∧ Plain cs ps v ∧ Plain cs ps b

/-- All that a declaration stores is so. (Asked only of blocks and of constants without a proof.) -/
def PlainDecl (cs : List Name) : Decl → Prop
  | .defn _ ci => ∀ e ∈ ciRoots ci, Plain cs ci.lparams e
  | .ind S => ∀ p ∈ (Decl.ind S).stores, ∀ e ∈ ciRoots p.2, Plain cs p.2.lparams e
  | _ => False

/-- The constants `cs` at level values below `N`. -/
def CoreAt (cs : List Name) (N : Nat) (c : Name) (vs : List Nat) : Prop := c ∈ cs ∧ ∀ v ∈ vs, v < N

variable {N : Nat} {cs : List Name}

theorem PlainLevel.lt {ps : List Name} {φ : Name → Nat} (h0 : 0 < N) (hφ : ∀ p ∈ ps, φ p < N) {u : Level} (h : PlainLevel ps u) : Level.eval φ u < N := by
  rcases h with rfl | ⟨p, hp, rfl⟩
  · simpa using h0
  · simpa using hφ p hp

theorem Plain.below {ps : List Name} {φ : Name → Nat} (h0 : 0 < N) (hφ : ∀ p ∈ ps, φ p < N) : ∀ e : Expr, Plain cs ps e → Below (CoreAt cs N) N φ e
  | .bvar _, _ => trivial
  | .sort _, h => PlainLevel.lt h0 hφ h
  | .const _ _, h => ⟨h.1, fun v hv => by obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hv; exact PlainLevel.lt h0 hφ (h.2 l hl)⟩
  | .app f a, h => ⟨below h0 hφ f h.1, below h0 hφ a h.2⟩
  | .lam A b, h => ⟨below h0 hφ A h.1, below h0 hφ b h.2⟩
  | .pi A B, h => ⟨below h0 hφ A h.1, below h0 hφ B h.2⟩
  | .letE T v b, h => ⟨below h0 hφ T h.1, below h0 hφ v h.2.1, below h0 hφ b h.2.2⟩

/-- A parameter's value, where the arguments' values are below `N`. -/
theorem substVal_lt {φ : Name → Nat} {ps : List Name} {ls : List Level} (hl : ls.length = ps.length) (h : ∀ v ∈ ls.map (Level.eval φ), v < N) :
    ∀ p ∈ ps, Level.substVal φ ps ls p < N := by
  intro p hp
  obtain ⟨⟨l, hm⟩, h1⟩ := lookup_zip_isSome ps ls.attach p hp (by simp [hl])
  have h2 := lookup_zip_map Subtype.val ps ls.attach p
  rw [h1, List.attach_map_subtype_val] at h2
  have h3 : Level.substVal φ ps ls p = l.eval φ := by unfold Level.substVal Level.lookupLevel; rw [h2]; rfl
  rw [h3]
  exact h _ (List.mem_map.2 ⟨l, hm, rfl⟩)

theorem ciBelow_plain (h0 : 0 < N) {c : Name} {ci : ConstInfo} (h : ∀ e ∈ ciRoots ci, Plain cs ci.lparams e) : CIBelow (CoreAt cs N) N c ci :=
  ciBelow_of_roots fun φ ls hl hadm e he => by
    rw [below_instL]
    exact (h e he).below h0 (substVal_lt hl hadm.2)

section
variable [LevelOracle] {ds : List Decl}

/-- **A checked list stores no name twice**: two of its declarations that store one name are the same. -/
theorem same_decl {q : Bool} {E : Env} (h : ChecksGiven q E ds) {d d' : Decl} (hd : d ∈ ds) (hd' : d' ∈ ds) {p p' : Name × ConstInfo}
    (hp : p ∈ d.stores) (hp' : p' ∈ d'.stores) (hn : p.1 = p'.1) : d = d' := by
  induction h with
  | nil => cases hd
  | @ok q E x ds hx ha ht ih =>
    have stored : ∀ {r : Name × ConstInfo}, r ∈ x.stores → (x.apply E).find? r.1 = some r.2 := fun hr =>
      Checks.find?_of_stores (ds := [x]) (.cons hx .nil) (List.mem_singleton_self _) hr
    rcases List.mem_cons.1 hd with a | a <;> rcases List.mem_cons.1 hd' with b | b
    · rw [a, b]
    · have h1 := ht.fresh b hp'
      rw [← hn, stored (a ▸ hp)] at h1; cases h1
    · have h1 := ht.fresh a hp
      rw [hn, stored (b ▸ hp')] at h1; cases h1
    · exact ih a b
  | @given q E gs ds hg ht ih =>
    rcases List.mem_append.1 hd with hd | hd <;> rcases List.mem_append.1 hd' with hd' | hd'
    · cases hg with
      | propext => rw [List.mem_singleton.1 hd, List.mem_singleton.1 hd']
      | sound => rw [List.mem_singleton.1 hd, List.mem_singleton.1 hd']
      | choice => rw [List.mem_singleton.1 hd, List.mem_singleton.1 hd']
      | quot =>
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hd
        obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hd'
        rw [mem_stores_defn.1 hp, mem_stores_defn.1 hp'] at hn
        have h4 := quotStored_addQuot Env.empty r hr
        have h5 := quotStored_addQuot Env.empty r' hr'
        simp only at hn
        rw [hn, h5] at h4
        rw [hn, Option.some.inj h4]
    · have h1 := ht.fresh hd' hp'
      rw [← hn, hg.find?_of_stores hd hp] at h1; cases h1
    · have h1 := ht.fresh hd hp
      rw [hn, hg.find?_of_stores hd' hp'] at h1; cases h1
    · exact ih hd hd'

/-- **A part of a checked list that speaks only of itself, in plain levels, is covered at all level values below the bound.** -/
theorem staysBelow_core {core : List Decl} (hc : ChecksGiven false Env.empty ds) (hs : ∀ d ∈ core, d ∈ ds)
    (hp : ∀ d ∈ core, PlainDecl (core.flatMap (·.names)) d) (h0 : 0 < N) {c : Name} (hcn : c ∈ core.flatMap (·.names)) {vs : List Nat}
    (hvs : ∀ v ∈ vs, v < N) : StaysBelow ds N c vs := by
  refine ⟨CoreAt (core.flatMap (·.names)) N, fun d hd => ?_, hcn, hvs⟩
  by_cases hx : ∃ p ∈ d.stores, p.1 ∈ core.flatMap (·.names)
  · -- a declaration of the part itself
    obtain ⟨p, h1, h2⟩ := hx
    obtain ⟨d', hd', h3⟩ := List.mem_flatMap.1 h2
    obtain ⟨ci, h4⟩ := (d'.mem_names_iff p.1).1 h3
    obtain rfl := same_decl hc hd (hs _ hd') h1 h4 rfl
    have h5 := hp _ hd'
    cases d with
    | defn n ci => exact ciBelow_plain h0 h5
    | ind S =>
      refine ⟨fun r hr => ciBelow_plain h0 (h5 r hr), fun us hus k hk => ⟨List.mem_flatMap.2 ⟨_, hd', ?_⟩, hus.2⟩⟩
      simp only [Decl.names, IndSpec.names]
      split <;> simp only [List.mem_cons, List.mem_map] <;> grind
    | _ => exact h5.elim
  · -- none of whose names is one of the part's
    have no : ∀ p ∈ d.stores, CIBelow (CoreAt (core.flatMap (·.names)) N) N p.1 p.2 := fun p hp φ ls _ h => (hx ⟨p, hp, h.1⟩).elim
    cases d with
    | defn n ci => exact no (n, ci) (mem_stores_defn.2 rfl)
    | thm n ci v =>
      have hm : (n, ci) ∈ (Decl.thm n ci v).stores := by simp [Decl.stores, Decl.apply, Env.add, Env.empty]
      exact ⟨no (n, ci) hm, fun φ ls _ h => (hx ⟨(n, ci), hm, h.1⟩).elim⟩
    | ind S =>
      refine ⟨no, fun us hus k _ => ?_⟩
      obtain ⟨ci, hci⟩ := ((Decl.ind S).mem_names_iff S.name).1 (by simp only [Decl.names, IndSpec.names]; split <;> exact List.mem_cons_self)
      exact (hx ⟨_, hci, hus.1⟩).elim
    | hole n ps T =>
      obtain ⟨E', hok⟩ := hc.ok_of_mem hd (fun _ _ h => by cases h)
      exact hok.elim

/-- A block stored in an environment the list goes on from is in the list. -/
theorem mem_of_storedBlock (hc : ChecksGiven false Env.empty ds) {E : Env} (hg : ∀ n ci, E.find? n = some ci → (applyAll ds Env.empty).find? n = some ci)
    {S : IndSpec} (h : StoredBlock E S) : Decl.ind S ∈ ds :=
  hc.ind_of_find? (hg _ _ h.1)

end

/-! ## Lean's constants are plain -/

/-- Proves `Plain cs ps e` for a term `e` that is written out: a level is `0` or one of at most two parameters. -/
macro "plain" : tactic => `(tactic| (
  repeat' first
    | exact True.intro
    | exact Or.inl rfl
    | exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    | exact Or.inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
    | exact List.forall_mem_nil _
    | refine List.forall_mem_cons.2 ⟨?_, ?_⟩
    | exact List.mem_cons_self
    | refine And.intro ?_ ?_
    | refine List.mem_cons_of_mem _ ?_))

/-- `Eq` and the quotient block. -/
def quotCore (u e : Name) : List Decl := .ind (eqSpec u e) :: quotBlock

/-- `Eq`, the quotient block and `Quot.sound`. -/
def soundCore (u e : Name) : List Decl := .ind (eqSpec u e) :: .defn "Quot.sound" soundCI :: quotBlock

/-- `Nonempty` and `Classical.choice`. -/
def choiceCore (u e : Name) : List Decl := [.ind (nonemptySpec u e), .defn "Classical.choice" choiceCI]

theorem plain_quotCore (u e : Name) : ∀ d ∈ quotCore u e, PlainDecl ["Eq", "Eq.rec", "Eq.refl", "Quot", "Quot.mk", liftAux, "Quot.lift", "Quot.ind", soundAux] d := by
  plain

theorem plain_soundCore (u e : Name) : ∀ d ∈ soundCore u e,
    PlainDecl ["Eq", "Eq.rec", "Eq.refl", "Quot.sound", "Quot", "Quot.mk", liftAux, "Quot.lift", "Quot.ind", soundAux] d := by
  plain

theorem plain_choiceCore (u e : Name) : ∀ d ∈ choiceCore u e, PlainDecl ["Nonempty", "Nonempty.rec", "Nonempty.intro", "Classical.choice"] d := by
  plain

section
variable [LevelOracle] {ds : List Decl}

/-- **The quotient constants are covered at all level values below the bound**, in a checked list with Lean's `Eq` and the quotient block. -/
theorem staysBelow_quot (hc : ChecksGiven false Env.empty ds) (hE : ∃ u e, Decl.ind (eqSpec u e) ∈ ds) (hQ : ∀ d ∈ quotBlock, d ∈ ds)
    {p : Name × ConstInfo} (hp : p ∈ quotStores) {vs : List Nat} (hl : vs.length = p.2.lparams.length) (hvs : ∀ v ∈ vs, v < N) : StaysBelow ds N p.1 vs := by
  obtain ⟨u, e, hE⟩ := hE
  have h0 : 0 < N := by
    cases vs with
    | nil => exact absurd hl (by revert p; decide)
    | cons v _ => exact Nat.lt_of_le_of_lt (Nat.zero_le v) (hvs v List.mem_cons_self)
  refine staysBelow_core (core := quotCore u e) hc (List.forall_mem_cons.2 ⟨hE, hQ⟩) (plain_quotCore u e) h0 ?_ hvs
  exact List.mem_flatMap.2 ⟨.defn p.1 p.2, List.mem_cons_of_mem _ (List.mem_map.2 ⟨p, hp, rfl⟩), List.mem_singleton_self _⟩

/-- **So is `Quot.sound`.** -/
theorem staysBelow_sound (hc : ChecksGiven false Env.empty ds) (hE : ∃ u e, Decl.ind (eqSpec u e) ∈ ds) (hQ : ∀ d ∈ quotBlock, d ∈ ds)
    (hS : Decl.defn "Quot.sound" soundCI ∈ ds) {n : Nat} (hn : n < N) : StaysBelow ds N "Quot.sound" [n] := by
  obtain ⟨u, e, hE⟩ := hE
  refine staysBelow_core (core := soundCore u e) hc (List.forall_mem_cons.2 ⟨hE, List.forall_mem_cons.2 ⟨hS, hQ⟩⟩) (plain_soundCore u e) (by omega) ?_
    (by simpa using hn)
  exact List.mem_flatMap.2 ⟨.defn "Quot.sound" soundCI, by simp [soundCore], List.mem_singleton_self _⟩

/-- **So is `Classical.choice`**, in a checked list with Lean's `Nonempty`. -/
theorem staysBelow_choice (hc : ChecksGiven false Env.empty ds) (hE : ∃ u e, Decl.ind (nonemptySpec u e) ∈ ds)
    (hS : Decl.defn "Classical.choice" choiceCI ∈ ds) {n : Nat} (hn : n < N) : StaysBelow ds N "Classical.choice" [n] := by
  obtain ⟨u, e, hE⟩ := hE
  refine staysBelow_core (core := choiceCore u e) hc (List.forall_mem_cons.2 ⟨hE, List.forall_mem_singleton.2 hS⟩) (plain_choiceCore u e) (by omega) ?_
    (by simpa using hn)
  exact List.mem_flatMap.2 ⟨.defn "Classical.choice" choiceCI, by simp [choiceCore], List.mem_singleton_self _⟩

end

/-! ## What a given constant stands over -/

section
variable {q : Bool} {E : Env}

theorem leansEq_of_given (h : Given q E quotBlock) : LeansEq E := by
  generalize hl : quotBlock = gs at h
  have no : ∀ d : Decl, quotBlock ≠ [d] := fun d hd => by simpa [quotBlock, quotStores] using congrArg List.length hd
  cases h with
  | quot h _ => exact h
  | _ => exact absurd hl (no _)

theorem quot_of_given_sound (h : Given q E [.defn "Quot.sound" soundCI]) : q = true := by
  generalize hl : [Decl.defn "Quot.sound" soundCI] = gs at h
  cases h with
  | sound h _ _ => exact h
  | quot => exact absurd (congrArg List.length hl) (by simp [quotBlock, quotStores])
  | _ => simp at hl

theorem leansNonempty_of_given (h : Given q E [.defn "Classical.choice" choiceCI]) : LeansNonempty E := by
  generalize hl : [Decl.defn "Classical.choice" choiceCI] = gs at h
  cases h with
  | choice _ h => exact h
  | quot => exact absurd (congrArg List.length hl) (by simp [quotBlock, quotStores])
  | _ => simp at hl

end

/-- **And at no others**: a constant whose type begins with `Π (_ : Sort u)`, `u` its only level parameter, is not covered at `N` or above. -/
theorem lt_of_staysBelow {ds : List Decl} {c : Name} {ci : ConstInfo} (hd : Decl.defn c ci ∈ ds) {u : Name} {T : Expr} (hp : ci.lparams = [u])
    (hT : ci.type = .pi (.sort (.param u)) T) {n : Nat} (h : StaysBelow ds N c [n]) : n < N := by
  obtain ⟨P, hP, hc⟩ := h
  have h1 := ((hP _ hd) (fun _ => n) [.param u] (by rw [hp]; rfl) (by simpa using hc)).1
  rw [below_instL, hT, hp] at h1
  simpa [Level.substVal, Level.lookupLevel] using below_sort.1 h1.1

/-- The same for `Quot.lift`, which has two. -/
theorem lt_of_staysBelow_lift {ds : List Decl} (hd : Decl.defn "Quot.lift" liftCI ∈ ds) {n v : Nat} (h : StaysBelow ds N "Quot.lift" [n, v]) : n < N ∧ v < N := by
  obtain ⟨P, hP, hc⟩ := h
  obtain ⟨h1, -, h2, -⟩ := ((hP _ hd) (fun x => if x = "v" then v else n) [.param "u", .param "v"] rfl hc).1
  exact ⟨h1, h2⟩

end BoundedFragmentLink
