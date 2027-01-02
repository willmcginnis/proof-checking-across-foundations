/-
SPDX-License-Identifier: Apache-2.0
Part of finite-tower 0.4.0. The first statement follows con-leche's `model_exists` (whitepaper/Fragment/Main.lean at 4d39834,
Apache License 2.0), changed; `theorem_with_a_limit_empty` takes a part of its proof from con-leche's Consistency.lean there, changed.
-/
import FiniteTower.Checks
import FiniteTower.Relabel
import FiniteTower.Model.IsModel
import FiniteTower.Tower.Instance
import FiniteTower.Model.StepInd
import FiniteTower.First

/-!
# The theorem with a limit

**What is accepted within `N` levels of types has a model in the tower of `N + 1` levels of sets over the natural numbers** (`tower_model`). Accepted means:
the declarations pass con-leche's checks of definitions, theorems and inductive types, read with heights (`Rules.lean`, `Checks.lean`). A model is what
con-leche means by one (`Model/IsModel.lean`), at the admitted numbers only: for a constant one set, or for a recursor that eliminates into any sort one
for each number that `elims` lists, which is a member of what the constant's type denotes; a definition is what its value denotes; and a recursor's rules hold.

What it does not say: that any particular file is accepted, and with which `N`; and nothing about Principia.
-/

namespace FiniteTower
open Fragment
open TowerLib

universe u

/-- **The theorem over the laws**: in every structure with the laws of a tower with `top` levels for types (`Laws.lean`), a file that is accepted within `top`
levels has a model, at the numbers that `elims` admits. -/
theorem model_exists (V : Type u) [TowerIndLib V] [LevelOracle] {elims : Name → Nat → Prop} {ds : List Decl}
    (h : TowerChecks (top (V := V)) elims ds) :
    ∃ M : Name → List Nat → V, IsModel V (admits elims) M (constantsOf ds) := by
  refine holds_of_steps ?_ h
  intro E d _ m hs hh hok
  cases d with
  | defn c ci => exact step_defn hs m hh hok
  | thm c ci v => exact step_thm hs m hh hok
  | ind S => exact step_ind hs m hh hok
  | hole _ _ _ => exact False.elim hok

/-- **The theorem with a limit**: a file that is accepted within `N` levels of types has a model in `Tower.V N`, the sets of level `N + 1` over the natural
numbers, at the numbers that `elims` admits. -/
theorem tower_model [LevelOracle] {N : Nat} (hN : N ≠ 0) {elims : Name → Nat → Prop} {ds : List Decl} (h : TowerChecks N elims ds) :
    letI := towerIndLib N hN
    ∃ M : Name → List Nat → Tower.V N, IsModel (Tower.V N) (admits elims) M (constantsOf ds) := by
  letI := towerIndLib N hN
  exact model_exists (Tower.V N) h

/-- A declaration in a checked list passed its check after a prefix of that list. -/
theorem theorem_with_a_limit_prefix [LevelOracle] {N : Nat} {adm : Name → List Nat → Prop}
    {E : Env} {ds : List Decl} {d : Decl} (h : Checks N adm E ds) (hd : d ∈ ds) :
    ∃ pre : List Decl, pre ⊆ ds ∧ DeclOk N adm (applyAll pre E) d := by
  induction h with
  | nil => cases hd
  | @cons E a ds ha _ ih =>
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ⟨[], List.nil_subset _, ha⟩
    · obtain ⟨pre, hpre, hok⟩ := ih hd
      exact ⟨a :: pre, List.cons_subset_cons a hpre, hok⟩

/-- In a model of an accepted file, each theorem belongs to its statement at the empty valuation. -/
theorem theorem_with_a_limit_thm_mem [LevelOracle] {V : Type u} [TowerLib V] {N : Nat}
    {elims : Name → Nat → Prop} {ds : List Decl} (h : TowerChecks N elims ds)
    {M : Name → List Nat → V} (hm : IsModel V (admits elims) M (constantsOf ds))
    {c : Name} {ci : ConstInfo} {v : Expr} (ht : .thm c ci v ∈ ds) :
    M c [] ∈ˢ interp M (valOf ci.lparams []) base ci.type := by
  obtain ⟨_, _, hok⟩ := theorem_with_a_limit_prefix h ht
  have hl : ci.lparams = [] := hok.2.1.2.1
  exact (hm c ci ⟨_, ht, List.mem_cons_self⟩ [] (congrArg List.length hl.symm) (.inl rfl)).1

/-- Applying the recursor to the constantly false motive rules out a member of its domain. -/
theorem theorem_with_a_limit_empty {V : Type u} [TowerLib V] {M : Name → List Nat → V} {S : IndSpec}
    (hctors : S.ctors = []) (hparams : S.params = []) (hindices : S.indices = []) (hlp : S.lparams = [])
    (hA : M S.name [] ∈ˢ univ (top (V := V)))
    {r : V} (hR : r ∈ˢ interp M (fun _ => 0) base S.recType) {x : V} (hx : x ∈ˢ M S.name []) : False := by
  have hℓ : Level.eval (fun _ => 0) S.ℓ = 0 := by
    unfold IndSpec.ℓ
    split <;> rfl
  simp only [IndSpec.recType, IndSpec.famVars, IndSpec.famAt, IndSpec.indicesAt, IndSpec.minorsCtx,
    IndSpec.motiveTy, IndSpec.n, IndSpec.nI, IndSpec.nP, IndSpec.lvls, hctors, hparams, hindices, hlp,
    Expr.varsAt, List.range_zero, List.map_nil, List.length_nil, Expr.liftCtx_nil, List.reverse_nil,
    List.nil_append, List.append_nil, List.singleton_append, Expr.mkAppN, List.foldl_cons,
    List.foldl_nil, Expr.mkPis, interp_app, interp_bvar, interp_pi, interp_sort, interp_const,
    hℓ, Nat.add_zero, cons_zero, cons_succ] at hR
  have hmo : lamV (M S.name []) (fun _ => truthVal False) ∈ˢ
      piV (M S.name []) fun _ => (typeU 0 : V) :=
    lamV_mem hA (fun _ _ => mem_typeU_zero.mpr (truthVal_mem_univ_zero _))
      (fun _ _ => IsTy_typeU 0 (Nat.zero_le _))
  have hfun := app_mem_piV hR hmo
  have hbad := app_mem_piV hfun hx
  rw [app_lamV hx] at hbad
  exact of_mem_truthVal hbad

/-- **Nothing is proved of an empty proposition**: a file that is accepted within some number of levels has no theorem that states an empty type of it (an
inductive type without constructors, parameters and indices, `False` say). -/
theorem no_proof_of_empty [LevelOracle] {N : Nat} (hN : N ≠ 0) {elims : Name → Nat → Prop} {ds : List Decl} (h : TowerChecks N elims ds)
    {S : IndSpec} (hS : .ind S ∈ ds) (hctors : S.ctors = []) (hparams : S.params = []) (hindices : S.indices = []) :
    ∀ c ci v, .thm c ci v ∈ ds → ci.type ≠ .const S.name [] := by
  intro c ci v ht he
  letI := towerIndLib N hN
  obtain ⟨M, hm⟩ := tower_model hN h
  have hx := theorem_with_a_limit_thm_mem h hm ht
  rw [he, interp_const, List.map_nil] at hx
  obtain ⟨_, _, hok⟩ := theorem_with_a_limit_prefix h hS
  obtain ⟨hplain, hlp, _, _, _, ⟨T, hi⟩, _, _, hadm, _⟩ := hok
  have hstore : (Decl.ind S).stores = [(S.recName, S.recInfo), (S.name, S.indInfo)] := by
    simp [Decl.stores, Decl.apply, IndSpec.install, hplain, IndSpec.envCtors, hctors,
      IndSpec.envInd, Env.add, Env.empty]
  have hI : constantsOf ds S.name S.indInfo := ⟨_, hS, by rw [hstore]; simp⟩
  have hrec : constantsOf ds S.recName S.recInfo := ⟨_, hS, by rw [hstore]; simp⟩
  have hA := (hm _ _ hI [] (congrArg List.length hlp.symm) (.inl rfl)).1
  simp only [IndSpec.indInfo, IndSpec.indType, hindices, hparams, List.nil_append,
    Expr.mkPis, interp_sort] at hA
  have hbound : S.sort.eval (valOf S.lparams []) ≤ N := by
    simp only [IndSpec.indType, hindices, hparams, List.nil_append, Expr.mkPis] at hi
    cases hi with
    | sort hlt hle =>
      have hn := hle (valOf S.lparams [])
      rw [Infer.typing_eval_num] at hn
      exact Nat.le_trans (Nat.le_of_lt (hlt _)) hn
  have hR := (hm _ _ hrec _ (List.length_map (as := S.recLparams) (f := fun _ => (0 : Nat))) hadm).1
  have hzero : valOf S.recLparams (S.recLparams.map fun _ => 0) = fun _ => 0 := by
    rw [valOf_map]
    funext n
    split <;> rfl
  simp only [IndSpec.recInfo, hzero] at hR
  exact theorem_with_a_limit_empty hctors hparams hindices hlp
    (univ_mono hbound (Nat.le_refl N) (mem_univ_of_mem_typeU hA)) hR hx

/-- **No file proves every proposition**: none of its theorems states `∀ p : Prop, p`. No inductive type is spoken of. -/
theorem not_every_proposition [LevelOracle] {N : Nat} (hN : N ≠ 0) {elims : Name → Nat → Prop} {ds : List Decl} (h : TowerChecks N elims ds) :
    ∀ c ci v, .thm c ci v ∈ ds → ci.type ≠ .pi (.sort .zero) (.bvar 0) := by
  intro c ci v ht he
  letI := towerIndLib N hN
  obtain ⟨M, hm⟩ := tower_model hN h
  have hx := theorem_with_a_limit_thm_mem h hm ht
  rw [he, interp_pi, interp_sort] at hx
  have hf : (truthVal False : Tower.V N) ∈ˢ typeU 0 :=
    mem_typeU_zero.mpr (truthVal_mem_univ_zero _)
  have hbad := app_mem_piV hx hf
  simp only [interp_bvar, cons_zero] at hbad
  exact of_mem_truthVal hbad

/-- A name in a copied declaration comes from a name of the original declaration. -/
theorem theorem_with_a_limit_origin {K : Copies} {d d' : Decl} (hc : DeclCopy K d d')
    {n : Name} (hn : n ∈ d'.names) : K.origin n ∈ d.names := by
  cases d <;> cases d' <;> simp only [DeclCopy] at hc <;> try contradiction
  · simp only [Decl.names, List.mem_singleton] at hn ⊢
    exact (congrArg K.origin hn).trans hc.1.symm
  · simp only [Decl.names, List.mem_singleton] at hn ⊢
    exact (congrArg K.origin hn).trans hc.1.symm
  · obtain ⟨hpl, hpl', _, hname, _, _, hrec, _, _, _, _, _, _, hctors⟩ := hc
    simp only [Decl.names, IndSpec.names, hpl, hpl', List.mem_cons] at hn ⊢
    rcases hn with rfl | rfl | hn
    · exact .inl hname.symm
    · exact .inr (.inl hrec.symm)
    · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hn
      rw [← List.map_snd_zip (Nat.le_of_eq hctors.1.symm)] at hc'
      obtain ⟨⟨c, b⟩, hp, rfl⟩ := List.mem_map.mp hc'
      exact .inr (.inr (List.mem_map.mpr ⟨c, (List.of_mem_zip hp).1, (hctors.2 _ hp).1⟩))

/-- A constant used as a theorem statement must be named by some declaration in the file. -/
theorem theorem_with_a_limit_named [LevelOracle] {N : Nat} {elims : Name → Nat → Prop}
    {ds : List Decl} (h : TowerChecks N elims ds) {c : Name} {ci : ConstInfo} {v : Expr}
    (ht : .thm c ci v ∈ ds) {n : Name} {ls : List Level} (he : ci.type = .const n ls) :
    ∃ d ∈ ds, n ∈ d.names := by
  obtain ⟨pre, hsub, hok⟩ := theorem_with_a_limit_prefix h ht
  obtain ⟨_, _, hi, _⟩ := hok.2.2
  have hn := hi.consts n (by simp [he])
  obtain ⟨info, hf⟩ := Option.isSome_iff_exists.mp hn
  rcases find?_applyAll hf with ⟨d, hd, hlookup⟩ | hempty
  · exact ⟨d, hsub hd, (d.mem_names_iff n).mpr ⟨_, key_of_lookup hlookup⟩⟩
  · simp at hempty

/-- **The same for the file it was written out from**: when `ds'` is `ds` with other numbers in its sorts and is accepted, `ds` has no theorem that states an
empty type of it, whose name nothing else has. -/
theorem no_proof_of_empty_of_relabels [LevelOracle] {N : Nat} (hN : N ≠ 0) {elims : Name → Nat → Prop} {ds ds' : List Decl}
    (hr : Relabels ds ds') (h : TowerChecks N elims ds')
    {S : IndSpec} (hS : .ind S ∈ ds) (hctors : S.ctors = []) (hparams : S.params = []) (hindices : S.indices = [])
    (hone : ∀ d ∈ ds, S.name ∈ d.names → d = .ind S) (hrec : S.recName ≠ S.name) :
    ∀ c ci v, .thm c ci v ∈ ds → ∀ ls, ci.type ≠ .const S.name ls := by
  intro c ci v ht ls he
  obtain ⟨K, back, fwd⟩ := hr
  obtain ⟨t', ht', hc⟩ := fwd _ ht
  cases t' with
  | thm c' ci' v' =>
    obtain ⟨_, _, _, _, _, _, htype, _⟩ := hc
    rw [he] at htype
    generalize hname : S.name = n at htype
    generalize he' : ci'.type = t at htype
    cases htype with
    | @const n' _ ls' huse =>
      obtain ⟨d', hd', hn⟩ := theorem_with_a_limit_named h ht' he'
      obtain ⟨d, hd, hcopy⟩ := back _ hd'
      have horig := theorem_with_a_limit_origin hcopy hn
      rw [← hname] at horig
      obtain rfl := hone d hd horig
      cases d' with
      | ind S' =>
        obtain ⟨_, hpl', _, _, helim, _, hrec', _, _, _, _, hp, hi, hc'⟩ := hcopy
        have hcs : S'.ctors = [] := List.length_eq_zero_iff.mp (by rw [← hc'.1, hctors]; rfl)
        have hps : S'.params = [] := List.length_eq_zero_iff.mp (by rw [← hp.1, hparams]; rfl)
        have his : S'.indices = [] := List.length_eq_zero_iff.mp (by rw [← hi.1, hindices]; rfl)
        simp [Decl.names, IndSpec.names, hpl', hcs] at hn
        rcases hn with rfl | rfl
        · have hnils : ls' = [] := by
            simp only [SameUse, helim, Bool.false_eq_true, ↓reduceIte] at huse
            exact huse.1
          rw [hnils] at he'
          exact no_proof_of_empty hN h hd' hcs hps his c' ci' v' ht' he'
        · exact hrec (hrec'.trans hname.symm)
      | _ => exact False.elim hcopy
  | _ => exact False.elim hc

/-- **The second for the file it was written out from**: `ds` has no theorem `∀ p : Prop, p` either. No inductive type is spoken of. -/
theorem not_every_proposition_of_relabels [LevelOracle] {N : Nat} (hN : N ≠ 0) {elims : Name → Nat → Prop} {ds ds' : List Decl}
    (hr : Relabels ds ds') (h : TowerChecks N elims ds') :
    ∀ c ci v, .thm c ci v ∈ ds → ci.type ≠ .pi (.sort .zero) (.bvar 0) := by
  intro c ci v ht he
  letI := towerIndLib N hN
  obtain ⟨K, _, fwd⟩ := hr
  obtain ⟨t', ht', hc⟩ := fwd _ ht
  cases t' with
  | thm c' ci' v' =>
    obtain ⟨_, _, _, _, _, _, htype, _⟩ := hc
    rw [he] at htype
    generalize he' : ci'.type = t at htype
    cases htype with
    | pi ha hb =>
      cases hb
      cases ha with
      | @sort _ u' hs =>
        obtain ⟨M, hm⟩ := tower_model hN h
        have hx := theorem_with_a_limit_thm_mem h hm ht'
        have hz : u'.eval (valOf ci'.lparams []) = 0 := (hs _).1 rfl
        rw [he', interp_pi, interp_sort, hz] at hx
        have hb := app_mem_piV hx (mem_typeU_zero.mpr (truthVal_mem_univ_zero False))
        simp only [interp_bvar, cons_zero] at hb
        exact of_mem_truthVal hb
  | _ => exact False.elim hc

/-- In a model of an accepted file, each definition belongs to its declared type at the empty valuation. -/
theorem definitions_defn_mem [LevelOracle] {V : Type u} [TowerLib V] {N : Nat}
    {elims : Name → Nat → Prop} {ds : List Decl} (h : TowerChecks N elims ds)
    {M : Name → List Nat → V} (hm : IsModel V (admits elims) M (constantsOf ds))
    {c : Name} {ci : ConstInfo} (hd : .defn c ci ∈ ds) :
    M c [] ∈ˢ interp M (valOf ci.lparams []) base ci.type := by
  obtain ⟨_, _, hok⟩ := theorem_with_a_limit_prefix h hd
  have hl : ci.lparams = [] := hok.2.1
  exact (hm c ci ⟨_, hd, List.mem_cons_self⟩ [] (congrArg List.length hl.symm) (.inl rfl)).1

/-- **No definition of an accepted file has an empty type either**: `def bad : False := …` does not pass. -/
theorem no_definition_of_empty [LevelOracle] {N : Nat} (hN : N ≠ 0) {elims : Name → Nat → Prop} {ds : List Decl} (h : TowerChecks N elims ds)
    {S : IndSpec} (hS : .ind S ∈ ds) (hctors : S.ctors = []) (hparams : S.params = []) (hindices : S.indices = []) :
    ∀ c ci, .defn c ci ∈ ds → ci.type ≠ .const S.name [] := by
  intro c ci hd he
  letI := towerIndLib N hN
  obtain ⟨M, hm⟩ := tower_model hN h
  have hx := definitions_defn_mem h hm hd
  rw [he, interp_const, List.map_nil] at hx
  obtain ⟨_, _, hok⟩ := theorem_with_a_limit_prefix h hS
  obtain ⟨hplain, hlp, _, _, _, ⟨T, hi⟩, _, _, hadm, _⟩ := hok
  have hstore : (Decl.ind S).stores = [(S.recName, S.recInfo), (S.name, S.indInfo)] := by
    simp [Decl.stores, Decl.apply, IndSpec.install, hplain, IndSpec.envCtors, hctors,
      IndSpec.envInd, Env.add, Env.empty]
  have hI : constantsOf ds S.name S.indInfo := ⟨_, hS, by rw [hstore]; simp⟩
  have hrec : constantsOf ds S.recName S.recInfo := ⟨_, hS, by rw [hstore]; simp⟩
  have hA := (hm _ _ hI [] (congrArg List.length hlp.symm) (.inl rfl)).1
  simp only [IndSpec.indInfo, IndSpec.indType, hindices, hparams, List.nil_append,
    Expr.mkPis, interp_sort] at hA
  have hbound : S.sort.eval (valOf S.lparams []) ≤ N := by
    simp only [IndSpec.indType, hindices, hparams, List.nil_append, Expr.mkPis] at hi
    cases hi with
    | sort hlt hle =>
      have hn := hle (valOf S.lparams [])
      rw [Infer.typing_eval_num] at hn
      exact Nat.le_trans (Nat.le_of_lt (hlt _)) hn
  have hR := (hm _ _ hrec _ (List.length_map (as := S.recLparams) (f := fun _ => (0 : Nat))) hadm).1
  have hzero : valOf S.recLparams (S.recLparams.map fun _ => 0) = fun _ => 0 := by
    rw [valOf_map]
    funext n
    split <;> rfl
  simp only [IndSpec.recInfo, hzero] at hR
  exact theorem_with_a_limit_empty hctors hparams hindices hlp
    (univ_mono hbound (Nat.le_refl N) (mem_univ_of_mem_typeU hA)) hR hx

/-- **Nor is any the function that gives a proof of every proposition**: none has the type `∀ p : Prop, p`. -/
theorem no_definition_of_every_proposition [LevelOracle] {N : Nat} (hN : N ≠ 0) {elims : Name → Nat → Prop} {ds : List Decl} (h : TowerChecks N elims ds) :
    ∀ c ci, .defn c ci ∈ ds → ci.type ≠ .pi (.sort .zero) (.bvar 0) := by
  intro c ci hd he
  letI := towerIndLib N hN
  obtain ⟨M, hm⟩ := tower_model hN h
  have hx := definitions_defn_mem h hm hd
  rw [he, interp_pi, interp_sort] at hx
  have hf : (truthVal False : Tower.V N) ∈ˢ typeU 0 :=
    mem_typeU_zero.mpr (truthVal_mem_univ_zero _)
  have hbad := app_mem_piV hx hf
  simp only [interp_bvar, cons_zero] at hbad
  exact of_mem_truthVal hbad

end FiniteTower
