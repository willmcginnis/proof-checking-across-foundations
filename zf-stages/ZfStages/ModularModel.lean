/-
SPDX-License-Identifier: Apache-2.0
Copied from con-leche (github.com/leanprover/con-leche), whitepaper/Fragment/ModularModel.lean at commit
4d3983423b57b7aa127118e1677517e5b40b959e,
Apache License 2.0, a copy in zf-stages/LICENSE-con-leche;
by way of bounded-fragment 0.1.0 (bounded-fragment/BoundedFragment/ModularModel.lean); part of zf-stages 0.1.0.
CHANGED: classic file in namespace ZfStages, over the stage interface; class-free names are imported from the unchanged
`Fragment.ModularModel`. `PropType.of_infer`, `defVal_eq_pt` and `Checks.blockModel` take the shape of the stored syntax;
the declared type is read through `type_sound` (a truth value where its sort is zero). The modular development (assembly,
amalgamation, `ProofIn.eq_dflt`) is not copied: `model_exists` does not use it. Every other statement is con-leche's text.
-/

import ZfStages.Holds
import Fragment.ModularModel

/-!
# Installing a checked list

Con-leche's file holds what the fragment's instance of the modular interface is made of; this copy
keeps the part `model_exists` reads:

* **proofs are the point** (`ProofsPt`): in the models the argument
  builds, a definition or an assumption whose type reads as a truth
  value has the point as its set; a definition's set is its value's,
  which lies in its type (`defVal_eq_pt`);
* **the step**: the declarations are installed one after another (`Checks.blockModel`, the theorems of
  `Install.lean` and `BlockModel.lean`), keeping every set of the context and proofs the
  point, every stored constant holding (`Holds`, `Holds.lean`).
-/

namespace ZfStages
open Fragment
open ZfStages.SetLib ZfStages.IndLib

universe u

variable {V : Type u} [IndLib V] [LevelOracle]

/-! ## Proofs denote the point -/

/-- A proof's set, and the value off the family: the point. -/
def dflt : List Nat → V := fun _ => pt

/-- **A type read as a truth value** under `M`, at every list of levels. -/
def PropType (M : Name → List Nat → V) (ci : ConstInfo) : Prop :=
  ∀ ls, interp M (valOf ci.lparams ls) base ci.type ∈ˢ univ 0

/-- **Proofs denote the point**: every constant of a statement kind
whose type reads as a truth value has the point as its set.  The models the argument builds keep it. -/
def ProofsPt (E : Env) (M : Name → List Nat → V) : Prop :=
  ∀ n ci, E.find? n = some ci → ci.IsStmt → PropType M ci → M n = dflt

/-- **A type inferred to be a proposition reads as a truth value** in
every model: a declared type is a truth value where its sort is zero, whatever its shape as a term. -/
theorem PropType.of_infer {E : Env} (m : EnvModel V E) (hE : EnvShape E) {ci : ConstInfo} {s : Expr} {u : Level}
    (hTt : Typ ci.type) (hT : Infer E [] ci.type s) (hr : Red E [] s (.sort u))
    (hu : LevelOracle.eq u .zero = true) : PropType m.M ci := fun ls =>
  (type_sound m (valOf ci.lparams ls) hE ctxTyp_nil hTt hT hr).zero
    (by rw [Fragment.eval_eq_of_oracle hu, Level.eval_zero]) base (Sat_nil _ _ _)

omit [LevelOracle] in
/-- Two assignments agreeing on the constants of a type in scope read
it alike. -/
theorem PropType.congr {D : Env} {M M' : Name → List Nat → V} {ci : ConstInfo}
    (hs : Expr.Scoped D ci.lparams 0 ci.type) (h : AgreeOn D M M') :
    PropType M ci ↔ PropType M' ci := by
  have hc : ∀ c ∈ ci.type.consts, ∀ ls, M c ls = M' c ls := fun c hc => h c (hs.2.1 c hc)
  unfold PropType
  constructor
  · intro hp ls; rw [← interp_consts hc]; exact hp ls
  · intro hp ls; rw [interp_consts hc]; exact hp ls

/-- **A definition's set is the point** where its type reads as a truth
value: the value lies in the type. -/
theorem defVal_eq_pt {env : Env} (m : EnvModel V env) (hE : EnvShape env) {ci : ConstInfo} {c : Name} {v : Expr}
    (hci : CIShape ci) (hok : DefOk env c ci) (hk : ci.kind = .defn v) (hp : PropType m.M ci)
    (ls : List Nat) : defVal m.M ci v ls = pt := by
  obtain ⟨-, ⟨s₀, u₀, hT, hsu⟩, ⟨v', T, hk', hv, hd, -⟩, -⟩ := hok
  rw [hk] at hk'; cases hk'
  have hTt : Typ ci.type := hci.1
  have hvb : Val v := by
    have h := hci.2
    rw [hk] at h
    exact h
  have hvsem := (infer_sound (m := m) (φ := valOf ci.lparams ls) hE hv ctxTyp_nil (typ_of_val hvb)).val hvb
    base (Sat_nil _ _ _)
  have hTs := type_sound m (valOf ci.lparams ls) hE ctxTyp_nil hTt hT hsu
  have heq := defeq_sound (m := m) (φ := valOf ci.lparams ls) hE hd ctxTyp_nil
    (infer_typ hE hv ctxTyp_nil (typ_of_val hvb)) hTt base (Sat_nil _ _ _)
    hvsem.2.1 (hTs.wd base (Sat_nil _ _ _)) hvsem.2.2.1.ne_pt (hTs.ty base (Sat_nil _ _ _)).ne_pt
  have hmem := hvsem.2.2.2
  rw [heq] at hmem
  exact eq_pt_of_mem_univ_zero (hp ls) hmem

/-! ## Installing a checked list -/

/-- **Installing a checked list preserves having a model**: every
stored constant keeps its set, proofs stay the point, and every stored
constant holds (`Holds`, `Holds.lean`), where the environment's stored syntax and every declaration have the
shape. -/
theorem Checks.blockModel {E : Env} {ds : List Decl}
    (hc : Checks E ds) :
    Env.Scoped E → EnvShape E → DeclsShape ds →
    ∀ m : BlockModel V E, ProofsPt E m.M → Holds E m.M →
      ∃ m' : BlockModel V (applyAll ds E),
        (∀ n, (E.find? n).isSome → ∀ ls, m'.M n ls = m.M n ls) ∧
        ProofsPt (applyAll ds E) m'.M ∧ Holds (applyAll ds E) m'.M := by
  induction hc with
  | nil => intro _ _ _ m hp hh; exact ⟨m, fun _ _ _ => rfl, hp, hh⟩
  | @cons E d ds hd _ ih =>
    intro hs hEb hds m hp hh
    -- the shape: this declaration's, the next environment's, the rest's
    have hdb : DeclShape d := hds d List.mem_cons_self
    have hEb₁ : EnvShape (d.apply E) := envShape_apply hEb hdb
    have hds₁ : DeclsShape ds := fun d' h => hds d' (List.mem_cons_of_mem _ h)
    -- an old name keeps its set, and its type its reading
    have hold : ∀ m₁ : BlockModel V (d.apply E),
        (∀ n, (E.find? n).isSome → ∀ ls, m₁.M n ls = m.M n ls) →
        ∀ n ci, d.stores.lookup n = none → (d.apply E).find? n = some ci → ci.IsStmt →
          PropType m₁.M ci → m₁.M n = dflt := by
      intro m₁ hag n ci hl hf hk hpt
      have hEn : E.find? n = some ci := by
        rw [Decl.apply_eq] at hf
        simpa only [Env.find?, lookup_append_of_none hl] using hf
      rw [show m₁.M n = m.M n from funext (hag n (by rw [hEn]; rfl))]
      exact hp n ci hEn hk ((PropType.congr (hs n ci hEn).1 fun c hc ls => hag c hc ls).1 hpt)
    -- the new name of a definition or a theorem: its set is its value's
    have hnew : ∀ (m₁ : BlockModel V (d.apply E)) (c : Name) (ci : ConstInfo) (v : Expr),
        (∀ n, (E.find? n).isSome → ∀ ls, m₁.M n ls = m.M n ls) →
        d.stores = [(c, ci)] → DefOk E c { ci with kind := .defn v } →
        CIShape { ci with kind := .defn v } →
        (∀ ls, m₁.M c ls = defVal m.M { ci with kind := .defn v } v ls) →
        ProofsPt (d.apply E) m₁.M := by
      intro m₁ c ci v hag hst hok hcb hval n ci' hf hk hpt
      cases hl : d.stores.lookup n with
      | none => exact hold m₁ hag n ci' hl hf hk hpt
      | some e =>
        rw [hst] at hl
        simp only [List.lookup] at hl
        split at hl
        · rename_i hnc
          cases hl
          have hnc' : n = c := beq_iff_eq.mp hnc
          subst hnc'
          have he : ci' = ci := by
            rw [Decl.apply_eq, hst] at hf
            simpa [Env.find?, List.lookup] using hf.symm
          subst he
          have hsc := hok.type_scoped
          have hpt' : PropType m.M { ci' with kind := .defn v } :=
            (PropType.congr (ci := { ci' with kind := .defn v }) hsc
              fun c hc ls => hag c hc ls).1 hpt
          funext ls
          rw [hval ls]
          exact defVal_eq_pt m.toEnvModel hEb hcb hok rfl hpt' ls
        · cases hl
    -- a statement's new constant holds by the typing and unfolding laws
    have hstmt : ∀ (m₁ : BlockModel V (d.apply E)) (c : Name) (ci : ConstInfo),
        (∀ n, (E.find? n).isSome → ∀ ls, m₁.M n ls = m.M n ls) → d.stores = [(c, ci)] →
        ci.IsStmt → Holds (d.apply E) m₁.M := by
      intro m₁ c ci hag hst hk
      refine Holds.apply hs hh (fun n hn ls => (hag n hn ls).symm) fun n ci' hl => ?_
      rw [hst] at hl
      simp only [List.lookup] at hl
      split at hl
      · cases hl
        rename_i hnc
        have hnc' : n = c := beq_iff_eq.mp hnc
        subst hnc'
        refine m₁.toEnvModel.modelOf ?_ fun _ _ _ _ _ h => ?_
        · rw [Decl.apply_eq, hst]; simp [Env.find?]
        · rcases hk with h' | ⟨v, h'⟩ <;> rw [h'] at h <;> cases h
      · cases hl
    obtain ⟨m₁, hag₁, hp₁, hh₁⟩ : ∃ m₁ : BlockModel V (d.apply E),
        (∀ n, (E.find? n).isSome → ∀ ls, m₁.M n ls = m.M n ls) ∧
        ProofsPt (d.apply E) m₁.M ∧ Holds (d.apply E) m₁.M := by
      cases d with
      | defn c ci =>
        have hcb : CIShape ci := hdb
        obtain ⟨m₁, hag, hval⟩ := install_def' hs m hEb hcb hd
        obtain ⟨v, -, hk, -⟩ := hd.2.2.1
        have hci : { ci with kind := .defn v } = ci := by
          obtain ⟨l, t, k⟩ := ci; simp only at hk; rw [hk]
        refine ⟨m₁, hag, hnew m₁ c ci v hag rfl (hci ▸ hd) (hci ▸ hcb) fun ls => ?_,
          hstmt m₁ c ci hag rfl (.inr ⟨v, hk⟩)⟩
        rw [hval v hk ls, hci]
      | thm c ci v =>
        obtain ⟨m₁, hag, hval⟩ := install_thm' hs m hEb hdb hd
        exact ⟨m₁, hag, hnew m₁ c ci v hag rfl hd.2.1 (ciShape_defn_of_thm hdb) hval,
          hstmt m₁ c ci hag rfl (.inl hd.1)⟩
      | hole _ _ _ => exact hd.elim
      | ind S =>
        obtain ⟨m₁, hag, hnewS⟩ :=
          install_ind_holds hdb.ind_block.1.1 hs m hd hEb hdb
        refine ⟨m₁, hag, fun n ci hf hk hpt => ?_,
          Holds.apply hs hh (fun n hn ls => (hag n hn ls).symm) hnewS⟩
        cases hl : (Decl.ind S).stores.lookup n with
        | none => exact hold m₁ hag n ci hl hf hk hpt
        | some e =>
          have he : ci = e := by
            rw [Decl.apply_eq] at hf
            have := lookup_append_of_some (cs := E.consts) hl
            exact Option.some.inj (hf.symm.trans this)
          subst he
          exact absurd hk (ind_stores_not_stmt hl)
    have hs₁ : Env.Scoped (d.apply E) := by
      cases d with
      | defn c ci => exact hs.add_def hd
      | thm c ci v => exact hs.add_thm hd
      | ind S =>
        have hpl : S.nest = none := hdb.ind_block.1.1
        have hd' : IndOk E S := hd
        have hok : S.Ok E := by
          unfold IndOk at hd'
          split at hd'
          · exact hd'
          · rename_i N hN
            rw [hpl] at hN
            cases hN
        exact hs.install S hpl hok
      | hole _ _ _ => exact hd.elim
    obtain ⟨m', hag', hp', hh'⟩ := ih hs₁ hEb₁ hds₁ m₁ hp₁ hh₁
    exact ⟨m', fun n hn ls => (hag' n (isSome_find?_apply hn d) ls).trans (hag₁ n hn ls), hp', hh'⟩

end ZfStages
