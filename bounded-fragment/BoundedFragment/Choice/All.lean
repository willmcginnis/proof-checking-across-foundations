/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: `ChecksGiven.blockModel` and `model_exists_all` restate con-leche's `Checks.blockModel` and `model_exists` (its ModularModel.lean and
Main.lean at 4d39834, Apache-2.0, a copy in bounded-fragment/LICENSE-con-leche), as bounded-fragment has them, modified: for lists with given constants.)
Part of bounded-fragment 0.3.0. New: one model for a list with all three of Lean's axioms.
-/
import BoundedFragment.Quot.Cover
import BoundedFragment.Choice.Value
import BoundedFragment.Axioms.Given

/-!
# All three of Lean's axioms at once

* `model_exists_all`: a list of declarations in which `propext`, the quotient constants, `Quot.sound` and `Classical.choice` are given, in any order
  their dependencies allow and with any declarations between them that con-leche's check accepts, has one model of all its constants, if the bound is above 0, the covered level values are as `CoversAll` asks, and no inductive type is nested;
* `value_of_proof`, `no_proof_of_all`: a closed proof is a member of what it proves, so no closed term within the bound proves `∀ p : Prop, p`, whatever axioms it uses;
* `sound_covered`: the one condition of the theorem that is new in this layer, about the level values of `Quot.sound`, holds for the largest set of
  covered level values.

**Why an axiom that does not reduce is enough.** `value_of_proof` reads nothing of the environment but that it has a model and that its stored syntax
is within the bound. con-leche's rules are sound in every environment with a model, and an assumption owes the model one thing: a member of its type.
So a further axiom costs a member of its statement, and no rule.
-/

namespace BoundedFragment
open Fragment
open BoundedFragment.SetLib

universe u

/-! ## One step -/

section Step
variable {V : Type u} [IndLib V] {adm : Name → List Nat → Prop}

/-- Lean's `Eq`, stored whole, has the types the quotient layer asks for. -/
theorem eqPins_of_leans {E : Env} (h : LeansEq E) : EqPins E := by
  obtain ⟨u, e, hne, h1, h2, h3⟩ := h
  exact ⟨⟨u, _, h1.trans rfl⟩, ⟨u, _, (h2 _ (List.mem_singleton_self _)).trans rfl⟩, ⟨e, u, _, hne, h3.trans rfl⟩⟩

/-- **Where `Quot.sound` is covered, its statement in the quotient block is.** The two have one type. -/
def SoundCovered (adm : Name → List Nat → Prop) : Prop := ∀ n, adm "Quot.sound" [n] → adm soundAux [n]

theorem envBelow_given {N : Nat} {E : Env} {gs : List Decl} (hE : EnvBelow adm N E) (h : DeclsBelow adm N gs) : EnvBelow adm N (applyAll gs E) :=
  envBelow_applyAll hE h

variable [LevelOracle]

/-- Are the quotient constants or `Classical.choice` among the entries? Their steps use that the bound is not 0. -/
def NeedsSort (ds : List Decl) : Prop := Decl.defn "Quot" quotCI ∈ ds ∨ Decl.defn "Classical.choice" choiceCI ∈ ds

omit [LevelOracle] in
theorem NeedsSort.mono {ds ds' : List Decl} (h : NeedsSort ds) (hs : ∀ d, d ∈ ds → d ∈ ds') : NeedsSort ds' := h.imp (hs _) (hs _)

/-- What is given leaves the environment in scope, and a model of the environment extends by it. -/
theorem Given.extend {q : Bool} {E : Env} {gs : List Decl} (h : Given q E gs) (hs : Env.Scoped E) (hE : EnvBelow adm (SetLib.bound (V := V)) E)
    (hlev : DeclsBelow adm (SetLib.bound (V := V)) gs) (hcov : BlocksCovered adm (SetLib.bound (V := V)) E)
    (hsound : Decl.defn "Quot.sound" soundCI ∈ gs → SoundCovered adm) (hb : NeedsSort gs → 0 < SetLib.bound (V := V))
    (m : BlockModel V adm E) (hp : ProofsPt adm E m.M) (hh : Holds adm E m.M) :
    Env.Scoped (applyAll gs E) ∧ ∃ m' : BlockModel V adm (applyAll gs E), ExtendsTo m m' := by
  have pack : ∀ {E' : Env} (m' : BlockModel V adm E'), AgreeOn E m.M m'.M → Holds adm E' m'.M → ExtendsTo m m' :=
    fun m' h1 h2 => ⟨fun n hn ls => (h1 n hn ls).symm, proofsPt_of_model m'.toEnvModel, h2⟩
  cases h with
  | propext h1 h2 h3 => exact ⟨hs.add h1 (propextCI_scoped h2 h3) (fun v hv => by simp [propextCI, ConstInfo.value?, ConstKind.value?] at hv)
      (fun nP nI nm k rules hk => by cases hk), propext_step h1 h2 h3 hs hE (hlev _ (List.mem_singleton_self _)) hcov m hp hh⟩
  | quot h1 h2 =>
    have ha : ∀ v, adm "Eq" [v] → adm "Eq.refl" [v] ∧ adm "Eq.rec" [0, v] := by
      obtain ⟨u, e, -, h1⟩ := h1
      intro v hv
      obtain ⟨h3, h4⟩ := hcov _ h1.1 [v] hv
      exact ⟨h3 _ (List.mem_singleton_self _), h4 0 (hb (.inl (List.mem_map.2 ⟨("Quot", quotCI), by simp [quotStores], rfl⟩)))⟩
    obtain ⟨m', g1, g2, g3⟩ := quot_step hs (eqPins_of_leans h1) ha h2 (declsBelow_quotDecls.1 hlev) m hh
    exact ⟨g2, m', pack m' g1 g3⟩
  | sound _ h1 h2 =>
    obtain ⟨m', g1, g2, g3⟩ := sound_step hs (h2 (soundAux, soundCI) (by simp [quotStores])) h1 (hsound (List.mem_singleton_self _)) m hh
    exact ⟨g2, m', pack m' g1 g3⟩
  | choice h1 h2 =>
    have ha : NonemptyAdm adm := by
      obtain ⟨u, e, h2⟩ := h2
      intro n hn
      obtain ⟨h3, h4⟩ := hcov _ h2.1 [n] hn
      exact ⟨h3 _ (List.mem_singleton_self _), h4 0 (hb (.inr (List.mem_singleton_self _)))⟩
    obtain ⟨m', g1, g2, g3, -⟩ := choice_step hs h2 ha h1 (hlev _ (List.mem_singleton_self _)) m hh
    exact ⟨g2, m', pack m' g1 g3⟩

/-! ## The list -/

/-- **Installing a list with all three axioms preserves having a model.** -/
theorem ChecksGiven.blockModel {q : Bool} {E : Env} {ds : List Decl} (hc : ChecksGiven q E ds) :
    (NeedsSort ds → 0 < SetLib.bound (V := V)) → Env.Scoped E → EnvBelow adm (SetLib.bound (V := V)) E → DeclsBelow adm (SetLib.bound (V := V)) ds →
    (∀ S, Decl.ind S ∈ ds → S.nest = none) → BlocksCovered adm (SetLib.bound (V := V)) (applyAll ds E) →
    (Decl.defn "Quot.sound" soundCI ∈ ds → SoundCovered adm) →
    ∀ m : BlockModel V adm E, ProofsPt adm E m.M → Holds adm E m.M →
      Env.Scoped (applyAll ds E) ∧ ∃ m' : BlockModel V adm (applyAll ds E), ExtendsTo m m' := by
  induction hc with
  | nil => intro _ hs _ _ _ _ _ m hp hh; exact ⟨hs, m, fun _ _ _ => rfl, hp, hh⟩
  | @ok q E d ds h _ h' ih =>
    intro hb hs hE hds hpl hcov hsd m hp hh
    have h1 : Checks E [d] := .cons h .nil
    obtain ⟨m₁, hag₁, hp₁, hh₁⟩ := Checks.blockModel h1 hs hE (fun d' hd' => hds d' (by simp_all)) (fun S hS => hpl S (by simp_all)) m hp hh
    obtain ⟨hs₂, m₂, hag₂, hp₂, hh₂⟩ := ih (fun h => hb (h.mono fun _ => List.mem_cons_of_mem _)) (Checks.scoped h1 hs) (envBelow_apply hE (hds d List.mem_cons_self))
      (fun d' hd' => hds d' (List.mem_cons_of_mem _ hd')) (fun S hS => hpl S (List.mem_cons_of_mem _ hS)) hcov
      (fun h => hsd (List.mem_cons_of_mem _ h)) m₁ hp₁ hh₁
    exact ⟨hs₂, m₂, fun n hn ls => (hag₂ n (isSome_find?_apply hn d) ls).trans (hag₁ n hn ls), hp₂, hh₂⟩
  | @given q E gs ds h h' ih =>
    intro hb hs hE hds hpl hcov hsd m hp hh
    rw [ChecksGiven.applyAll_append] at hcov ⊢
    have hg : DeclsBelow adm (SetLib.bound (V := V)) gs := fun d hd => hds d (List.mem_append_left _ hd)
    obtain ⟨hs₁, m₁, hag₁, hp₁, hh₁⟩ := h.extend hs hE hg
      (fun S hS => hcov S (h'.find?_context (h.find?_context hS))) (fun h => hsd (List.mem_append_left _ h)) (fun h => hb (h.mono fun _ => List.mem_append_left _)) m hp hh
    obtain ⟨hs₂, m₂, hag₂, hp₂, hh₂⟩ := ih (fun h => hb (h.mono fun _ => List.mem_append_right _)) hs₁ (envBelow_given hE hg) (fun d hd => hds d (List.mem_append_right _ hd))
      (fun S hS => hpl S (List.mem_append_right _ hS)) hcov (fun h => hsd (List.mem_append_right _ h)) m₁ hp₁ hh₁
    refine ⟨hs₂, m₂, fun n hn ls => (hag₂ n ?_ ls).trans (hag₁ n hn ls), hp₂, hh₂⟩
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.1 hn
    rw [h.find?_context hci]; rfl

end Step

/-! ## The theorem -/

section Main
variable (V : Type u) [IndLib V] [LevelOracle]

/-- **What the theorem asks of the covered level values**: every stored term is within the bound at them; a block's constructors and recursor are
covered with its type former; and, if the list has the axiom `Quot.sound`, `SoundCovered`. The largest set of covered level values has the third
(`sound_covered`) wherever it has the first. -/
structure CoversAll (adm : Name → List Nat → Prop) (N : Nat) (ds : List Decl) : Prop where
  below : DeclsBelow adm N ds
  blocks : BlocksCovered adm N (applyAll ds Env.empty)
  sound : Decl.defn "Quot.sound" soundCI ∈ ds → SoundCovered adm

/-- **One model for a list with all three of Lean's axioms.** The list is any `ChecksGiven` accepts from the empty environment, without nested inductive types, and it needs a bound above 0 and covered level values as `CoversAll` asks. Its model gives every
constant, the axioms and the quotient constants among them, a member of its type (`IsModel`); where the list has the quotient block, `Quot.lift`
computes in it. The model is one of the environment the list ends in, and gives every closed, well-typed term over it whose constants and sorts are covered a member of its type (`value_of_proof`). -/
theorem model_exists_all {ds : List Decl} (h : ChecksGiven false Env.empty ds) (adm : Name → List Nat → Prop) (hb : 0 < SetLib.bound (V := V))
    (hcov : CoversAll adm (SetLib.bound (V := V)) ds) (hpl : ∀ S, Decl.ind S ∈ ds → S.nest = none) :
    ∃ m : BlockModel V adm (applyAll ds Env.empty), IsModel V adm m.M (constantsOf ds) ∧
      ((∀ p ∈ quotStores, constantsOf ds p.1 p.2) → LiftComputes adm m.M) := by
  obtain ⟨-, m, -, -, hh⟩ := h.blockModel (fun _ => hb) Env.Scoped.empty envBelow_empty hcov.below hpl hcov.blocks hcov.sound
    (BlockModel.empty (V := V) adm fun _ _ => pt) (fun _ _ hf => by simp at hf) (Holds.empty _ _)
  refine ⟨m, fun n ci ⟨d, hd, hm⟩ => hh n ci (h.find?_of_stores hd hm), fun hq => ?_⟩
  have hf : ∀ p ∈ quotStores, (applyAll ds Env.empty).find? p.1 = some p.2 := fun p hp => by
    obtain ⟨d, hd, hm⟩ := hq p hp
    exact h.find?_of_stores hd hm
  exact lift_computes m.toEnvModel hf (envBelow_applyAll_empty hcov.below _ _ (hf ("Quot.lift", liftCI) (by simp [quotStores])))

end Main

/-- No inductive type has a name of the quotient block. -/
theorem block_no_ind [LevelOracle] {q : Bool} {pre post : List Decl} (h1 : ChecksGiven q Env.empty pre)
    (h2 : ∀ p ∈ quotStores, (applyAll pre Env.empty).find? p.1 = none) (h3 : ChecksGiven true (addQuot (applyAll pre Env.empty)) post)
    {r : Name × ConstInfo} (hr : r ∈ quotStores) (S : IndSpec) (hS : Decl.ind S ∈ pre ++ (quotBlock ++ post)) : S.name ≠ r.1 := fun hc => by
  obtain ⟨ci, hci⟩ := ((Decl.ind S).mem_names_iff S.name).1 (by simp only [Decl.names, IndSpec.names]; split <;> exact List.mem_cons_self)
  cases ChecksGiven.block_once h1 h2 h3 hr hS hci hc

/-- **The largest set of covered level values** covers `Quot.mk` wherever it covers `Quot.lift`, for a list with the quotient block in it. -/
theorem lift_covered [LevelOracle] {N : Nat} {q : Bool} {pre post : List Decl} (h1 : ChecksGiven q Env.empty pre)
    (h2 : ∀ p ∈ quotStores, (applyAll pre Env.empty).find? p.1 = none) (h3 : ChecksGiven true (addQuot (applyAll pre Env.empty)) post) {n v : Nat}
    (h : ∃ P, DeclsBelow P N (pre ++ (quotBlock ++ post)) ∧ P "Quot.lift" [n, v]) : ∃ P, DeclsBelow P N (pre ++ (quotBlock ++ post)) ∧ P "Quot.mk" [n] :=
  covered_mk (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨("Quot.lift", liftCI), by simp [quotStores], rfl⟩)))
    (fun _ hd _ hp hpc => ChecksGiven.block_once h1 h2 h3 (r := ("Quot.mk", mkCI)) (by simp [quotStores]) hd hp hpc)
    (block_no_ind h1 h2 h3 (r := ("Quot.mk", mkCI)) (by simp [quotStores])) h

/-- **The largest set of covered level values** (the union of all sets that have the first condition; the link package's `StaysBelow`) has the third
condition of `CoversAll`, for every list `ChecksGiven` accepts. -/
theorem sound_covered [LevelOracle] {N : Nat} {ds : List Decl} (h : ChecksGiven false Env.empty ds) (hm : Decl.defn "Quot.sound" soundCI ∈ ds) :
    SoundCovered fun c vs => ∃ P, DeclsBelow P N ds ∧ P c vs := by
  obtain ⟨pre, post, rfl, h1, h2, h3⟩ := h.split_of_sound rfl hm
  exact fun _ hn => covered_soundAux hm (fun _ hd _ hp hpc => ChecksGiven.block_once h1 h2 h3 (r := (soundAux, soundCI)) (by simp [quotStores]) hd hp hpc)
    (block_no_ind h1 h2 h3 (r := (soundAux, soundCI)) (by simp [quotStores])) hn

/-! ## No closed proof of a false statement -/

section NoProof
variable {V : Type u} [IndLib V] [LevelOracle] {adm : Name → List Nat → Prop} {env : Env} {φ : Name → Nat}

/-- **A closed proof is a member of what it proves**, in every model of the environment, whatever kinds of constants that stores. `F` is a type by
con-leche's rules, `t` has a type definitionally equal to `F`, and both are within the bound. -/
theorem value_of_proof (m : EnvModel V adm env) (hE : EnvBelow adm (SetLib.bound (V := V)) env) {t T F s : Expr} {u : Level}
    (hF : Infer env [] F s) (hu : Red env [] s (.sort u)) (hbF : Below adm (SetLib.bound (V := V)) φ F)
    (hbt : Below adm (SetLib.bound (V := V)) φ t) (ht : Infer env [] t T) (hd : DefEq env [] T F) (ρ : Nat → V) :
    interp m.M φ ρ t ∈ˢ interp m.M φ ρ F := by
  obtain ⟨-, hwT, hTT, hm⟩ := infer_sound (m := m) (φ := φ) hE ht ctxBelow_nil hbt ρ (Sat_nil m.M φ ρ)
  obtain ⟨hwF, hmF⟩ := Infer.mem_typeU_of (infer_sound (m := m) (φ := φ) hE hF ctxBelow_nil hbF)
    (red_sound (m := m) (φ := φ) hE hu ctxBelow_nil (infer_belowTy hE hF ctxBelow_nil hbF)) (Sat_nil m.M φ ρ)
  rwa [defeq_sound (m := m) (φ := φ) hE hd ctxBelow_nil (infer_belowTy hE ht ctxBelow_nil hbt) (belowTy_of_below hbF) ρ (Sat_nil m.M φ ρ)
    hwT hwF hTT.ne_pt (IsTy_of_mem_typeU hmF).ne_pt] at hm

variable (V) in
/-- **No closed term within the bound proves `∀ p : Prop, p`**, whichever of the three axioms it uses. The conditions on the list are those of `model_exists_all`. -/
theorem no_proof_of_all {ds : List Decl} (h : ChecksGiven false Env.empty ds) (hb : 0 < SetLib.bound (V := V))
    (hcov : CoversAll adm (SetLib.bound (V := V)) ds) (hpl : ∀ S, Decl.ind S ∈ ds → S.nest = none) {t T : Expr}
    (hbt : Below adm (SetLib.bound (V := V)) φ t) (ht : Infer (applyAll ds Env.empty) [] t T) :
    ¬ DefEq (applyAll ds Env.empty) [] T (.pi (.sort .zero) (.bvar 0)) := by
  intro hd
  obtain ⟨m, -⟩ := model_exists_all V h adm hb hcov hpl
  have h1 := value_of_proof m.toEnvModel (envBelow_applyAll_empty hcov.below) (φ := φ) (F := .pi (.sort .zero) (.bvar 0)) (.pi .sort .refl (.bvar (A := .sort .zero) rfl) .refl) .refl
    (below_pi.2 ⟨below_sort.2 hb, trivial⟩) hbt ht hd fun _ => pt
  exact of_mem_truthVal (app_mem_piV (B := fun x => x) h1 (mem_typeU_zero.2 (truthVal_mem_univ_zero False)))

end NoProof

end BoundedFragment
