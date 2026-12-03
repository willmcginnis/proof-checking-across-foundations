/-
SPDX-License-Identifier: Apache-2.0
Copied from con-leche (github.com/leanprover/con-leche), whitepaper/Fragment/ModularModel.lean at commit
4d3983423b57b7aa127118e1677517e5b40b959e,
Apache License 2.0, a copy in bounded-fragment/LICENSE-con-leche;
part of bounded-fragment.
CHANGED: classic file in namespace BoundedFragment; imports the unchanged `Fragment.ModularModel` for its
class-free declarations (each marked where it stood: `ConstInfo.IsStmt`, `isSome_find?_apply`,
`isSome_find?_applyAll`, `Decl.Ok.fresh`, `Checks.find?_context`, `lookup_of_mem_nodup`,
`Decl.Ok.keys_nodup`, `Checks.find?_of_stores`, `ind_stores_not_stmt`, and the class-free part of
the modular development). Restated over bounded valuations: `PropType adm M c ci`
takes the constant's name and asks its clause where `adm` admits the level list; `ProofsPt adm E M`
asks `M n ls = pt` at every level list of the constant's length that `adm` admits (`∀ ls,
ls.length = ci.lparams.length → adm n ls → M n ls = pt`; the length premise is NOT in the design's list
of restatements, see an unpublished report); `PropType.congr` carries the name; `defVal_eq_pt` takes the environment's
`hE : EnvBelow adm bound env`, the definition's `hci : CIBelow adm bound c ci`, and the level list's
length and admission (`hls`, `hadm`), and runs the bounded soundness at upstream's valuation `valOf
ci.lparams ls`; `Checks.blockModel` takes `EnvBelow adm bound E`, `DeclsBelow adm bound ds` and
`∀ S, Decl.ind S ∈ ds → S.nest = none` (each declaration's step gets the prefix environment's
`EnvBelow` by `envBelow_apply`, its own `DeclBelow`, and the rest the remaining declarations'), and
calls the bounded `install_def'`, `install_thm`, `install_ind_holds` (a block is plain by `hplain`;
upstream's `Env.Scoped.install_any` is replaced by the plain `Env.Scoped.install`). Dropped:
`PropType.of_infer` (not on `model_exists`'s path: used only by the modular development's
`ProofIn.eq_dflt`, `ProofBy.eq_dflt`; over bounded valuations it would need a length premise on
`PropType`); `glueM`, `Assembled.model`, `Assembled.proofsPt`, `ProofIn.eq_dflt`, `ProofBy.eq_dflt`
(modular development: not on `model_exists`'s path). Text otherwise upstream's.
-/

import BoundedFragment.Holds
import BoundedFragment.InstallThm
import Fragment.ModularModel


/-!
# Modular checking: the fragment's modules and their local checks (bounded copy: the plain path)

Upstream's file holds what the fragment's instance of the modular interface is made of; this copy
keeps the part `model_exists` reads:

* **proofs are the point** (`ProofsPt`): in the models the argument
  builds, a definition or an assumption whose type reads as a truth
  value has the point as its set, at the admitted level lists; a definition's set is its value's,
  which lies in its type (`defVal_eq_pt`);
* **the step**: the module's declarations are installed on the
  context's model (`Checks.blockModel`, the theorems of
  `Install.lean`), keeping every set of the context and proofs the
  point, every stored constant holding (`Holds`, `Holds.lean`).

The modular development (assembly, amalgamation, proofs among copies, modules and their local
checks) is out of scope: its class-free declarations are upstream's, imported; its
class-dependent ones are not copied.
-/

namespace BoundedFragment
open Fragment
open BoundedFragment.SetLib BoundedFragment.IndLib

universe u

variable {V : Type u} [IndLib V] [LevelOracle]

/-! ## Proofs denote the point -/

/-- A proof's set, and the value off the family: the point. -/
def dflt : List Nat → V := fun _ => pt

/-- **A type read as a truth value** under `M`, at every list of levels `adm` admits for the
constant `c`. -/
def PropType (adm : Name → List Nat → Prop) (M : Name → List Nat → V) (c : Name) (ci : ConstInfo) :
    Prop :=
  ∀ ls, adm c ls → interp M (valOf ci.lparams ls) base ci.type ∈ˢ univ 0

-- (class-free, reused by import: Fragment.ConstInfo.IsStmt)

/-- **Proofs denote the point**: every constant of a statement kind
whose type reads as a truth value has the point as its set, at every level list of its length that
`adm` admits.  The models the modular argument builds keep it. -/
def ProofsPt (adm : Name → List Nat → Prop) (E : Env) (M : Name → List Nat → V) : Prop :=
  ∀ n ci, E.find? n = some ci → ci.IsStmt → PropType adm M n ci →
    ∀ ls, ls.length = ci.lparams.length → adm n ls → M n ls = pt

omit [LevelOracle] in
/-- Two assignments agreeing on the constants of a type in scope read
it alike. -/
theorem PropType.congr {adm : Name → List Nat → Prop} {D : Env} {M M' : Name → List Nat → V}
    {c : Name} {ci : ConstInfo}
    (hs : Expr.Scoped D ci.lparams 0 ci.type) (h : AgreeOn D M M') :
    PropType adm M c ci ↔ PropType adm M' c ci := by
  have hc : ∀ c ∈ ci.type.consts, ∀ ls, M c ls = M' c ls := fun c hc => h c (hs.2.1 c hc)
  unfold PropType
  constructor
  · intro hp ls hadm; rw [← interp_consts hc]; exact hp ls hadm
  · intro hp ls hadm; rw [interp_consts hc]; exact hp ls hadm

/-- **A definition's set is the point** where its type reads as a truth
value: the value lies in the type.  Over bounded valuations: at a level list of the constant's
length that `adm` admits, the definition's syntax is `Below` the bound (`hci`) at upstream's
valuation `valOf ci.lparams ls`. -/
theorem defVal_eq_pt {adm : Name → List Nat → Prop} {env : Env} (m : EnvModel V adm env)
    (hE : EnvBelow adm (SetLib.bound (V := V)) env) {c : Name} {ci : ConstInfo} {v : Expr}
    (hci : CIBelow adm (SetLib.bound (V := V)) c ci)
    (hok : DefOk env c ci) (hk : ci.kind = .defn v) (hp : PropType adm m.M c ci)
    (ls : List Nat) (hls : ls.length = ci.lparams.length) (hadm : adm c ls) :
    defVal m.M ci v ls = pt := by
  obtain ⟨-, ⟨s₀, u₀, hT, hsu⟩, ⟨v', T, hk', hv, hd, -⟩, -⟩ := hok
  rw [hk] at hk'; cases hk'
  obtain ⟨φ, hφd⟩ : ∃ φ : Name → Nat, φ = valOf ci.lparams ls := ⟨_, rfl⟩
  -- `Below` of the type and the value at `φ`, from `hci` at the use `ls` (as levels)
  have hl : (ls.map Level.ofNat).length = ci.lparams.length := by simpa using hls
  have hadm' : adm c ((ls.map Level.ofNat).map (Level.eval φ)) := by
    rw [Level.map_eval_ofNat]; exact hadm
  have hcb := hci φ (ls.map Level.ofNat) hl hadm'
  have hφ : Level.substVal φ ci.lparams (ls.map Level.ofNat) = φ := by
    rw [hφd]; exact Level.substVal_ofNat _ _ hls
  have hval? : ci.value? = some v := by simp only [ConstInfo.value?, hk, ConstKind.value?]
  have hTb : Below adm (SetLib.bound (V := V)) φ ci.type := by
    have h := (below_instL ci.lparams (ls.map Level.ofNat) ci.type).1 hcb.1
    rwa [hφ] at h
  have hvb : Below adm (SetLib.bound (V := V)) φ v := by
    have h := (below_instL ci.lparams (ls.map Level.ofNat) v).1 (hcb.2.1 v hval?)
    rwa [hφ] at h
  have hvsem := infer_sound (m := m) (φ := φ) hE hv ctxBelow_nil hvb base (Sat_nil _ _ _)
  obtain ⟨hTw, hTmem⟩ := Infer.mem_typeU_of (m := m) (φ := φ)
    (infer_sound hE hT ctxBelow_nil hTb)
    (red_sound hE hsu ctxBelow_nil (infer_belowTy hE hT ctxBelow_nil hTb)) (Sat_nil _ _ base)
  have heq := defeq_sound (m := m) (φ := φ) hE hd ctxBelow_nil
    (infer_belowTy hE hv ctxBelow_nil hvb) (belowTy_of_below hTb) base (Sat_nil _ _ _)
    hvsem.2.1 hTw hvsem.2.2.1.ne_pt (IsTy_of_mem_typeU hTmem).ne_pt
  have hmem := hvsem.2.2.2
  rw [heq] at hmem
  subst hφd
  exact eq_pt_of_mem_univ_zero (hp ls hadm) hmem

/-! ## Installing a checked list -/

-- (class-free, reused by import: Fragment.isSome_find?_apply)

-- (class-free, reused by import: Fragment.isSome_find?_applyAll)

-- (class-free, reused by import: Fragment.Decl.Ok.fresh)

-- (class-free, reused by import: Fragment.Checks.find?_context)

-- (class-free, reused by import: Fragment.lookup_of_mem_nodup)

-- (class-free, reused by import: Fragment.Decl.Ok.keys_nodup)

-- (class-free, reused by import: Fragment.Checks.find?_of_stores)

-- (class-free, reused by import: Fragment.ind_stores_not_stmt)

/-- **Installing a checked list preserves having a model**: every
stored constant keeps its set, proofs stay the point, and every stored
constant holds (`Holds`, `Holds.lean`).  Over bounded valuations: the environment's stored syntax and
every declaration's are `Below` the bound at every admissible use, and every block is plain. -/
theorem Checks.blockModel {adm : Name → List Nat → Prop} {E : Env} {ds : List Decl}
    (hc : Checks E ds) :
    Env.Scoped E → EnvBelow adm (SetLib.bound (V := V)) E → DeclsBelow adm (SetLib.bound (V := V)) ds →
    (∀ S, Decl.ind S ∈ ds → S.nest = none) →
    ∀ m : BlockModel V adm E, ProofsPt adm E m.M → Holds adm E m.M →
      ∃ m' : BlockModel V adm (applyAll ds E),
        (∀ n, (E.find? n).isSome → ∀ ls, m'.M n ls = m.M n ls) ∧
        ProofsPt adm (applyAll ds E) m'.M ∧ Holds adm (applyAll ds E) m'.M := by
  induction hc with
  | nil => intro _ _ _ _ m hp hh; exact ⟨m, fun _ _ _ => rfl, hp, hh⟩
  | @cons E d ds hd _ ih =>
    intro hs hEb hds hplain m hp hh
    -- the level invariant: this declaration's, the next environment's, the rest's
    have hdb : DeclBelow adm (SetLib.bound (V := V)) d := hds d List.mem_cons_self
    have hEb₁ : EnvBelow adm (SetLib.bound (V := V)) (d.apply E) := envBelow_apply hEb hdb
    have hds₁ : DeclsBelow adm (SetLib.bound (V := V)) ds :=
      fun d' h => hds d' (List.mem_cons_of_mem _ h)
    have hplain₁ : ∀ S, Decl.ind S ∈ ds → S.nest = none :=
      fun S h => hplain S (List.mem_cons_of_mem _ h)
    -- an old name keeps its set, and its type its reading
    have hold : ∀ m₁ : BlockModel V adm (d.apply E),
        (∀ n, (E.find? n).isSome → ∀ ls, m₁.M n ls = m.M n ls) →
        ∀ n ci, d.stores.lookup n = none → (d.apply E).find? n = some ci → ci.IsStmt →
          PropType adm m₁.M n ci → ∀ ls, ls.length = ci.lparams.length → adm n ls →
            m₁.M n ls = pt := by
      intro m₁ hag n ci hl hf hk hpt ls hls hadm
      have hEn : E.find? n = some ci := by
        rw [Decl.apply_eq] at hf
        simpa only [Env.find?, lookup_append_of_none hl] using hf
      rw [hag n (by rw [hEn]; rfl) ls]
      exact hp n ci hEn hk ((PropType.congr (hs n ci hEn).1 fun c hc ls => hag c hc ls).1 hpt)
        ls hls hadm
    -- the new name of a definition or a theorem: its set is its value's
    have hnew : ∀ (m₁ : BlockModel V adm (d.apply E)) (c : Name) (ci : ConstInfo) (v : Expr),
        (∀ n, (E.find? n).isSome → ∀ ls, m₁.M n ls = m.M n ls) →
        d.stores = [(c, ci)] → DefOk E c { ci with kind := .defn v } →
        CIBelow adm (SetLib.bound (V := V)) c { ci with kind := .defn v } →
        (∀ ls, m₁.M c ls = defVal m.M { ci with kind := .defn v } v ls) →
        ProofsPt adm (d.apply E) m₁.M := by
      intro m₁ c ci v hag hst hok hcb hval n ci' hf hk hpt ls hls hadm
      cases hl : d.stores.lookup n with
      | none => exact hold m₁ hag n ci' hl hf hk hpt ls hls hadm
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
          have hpt' : PropType adm m.M n { ci' with kind := .defn v } :=
            (PropType.congr (ci := { ci' with kind := .defn v }) hsc
              fun c hc ls => hag c hc ls).1 hpt
          rw [hval ls]
          exact defVal_eq_pt m.toEnvModel hEb hcb hok rfl hpt' ls hls hadm
        · cases hl
    -- a statement's new constant holds by the typing and unfolding laws
    have hstmt : ∀ (m₁ : BlockModel V adm (d.apply E)) (c : Name) (ci : ConstInfo),
        (∀ n, (E.find? n).isSome → ∀ ls, m₁.M n ls = m.M n ls) → d.stores = [(c, ci)] →
        ci.IsStmt → Holds adm (d.apply E) m₁.M := by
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
    obtain ⟨m₁, hag₁, hp₁, hh₁⟩ : ∃ m₁ : BlockModel V adm (d.apply E),
        (∀ n, (E.find? n).isSome → ∀ ls, m₁.M n ls = m.M n ls) ∧
        ProofsPt adm (d.apply E) m₁.M ∧ Holds adm (d.apply E) m₁.M := by
      cases d with
      | defn c ci =>
        have hcb : CIBelow adm (SetLib.bound (V := V)) c ci := hdb
        obtain ⟨m₁, hag, hval⟩ := install_def' hs m hEb hcb hd
        obtain ⟨v, -, hk, -⟩ := hd.2.2.1
        have hci : { ci with kind := .defn v } = ci := by
          obtain ⟨l, t, k⟩ := ci; simp only at hk; rw [hk]
        refine ⟨m₁, hag, hnew m₁ c ci v hag rfl (hci ▸ hd) (hci ▸ hcb) fun ls => ?_,
          hstmt m₁ c ci hag rfl (.inr ⟨v, hk⟩)⟩
        rw [hval v hk ls, hci]
      | thm c ci v =>
        obtain ⟨m₁, hag, hval⟩ := install_thm hs m hEb hdb hd
        exact ⟨m₁, hag, hnew m₁ c ci v hag rfl hd.2.1 (ciBelow_defn_of_thm hdb) hval,
          hstmt m₁ c ci hag rfl (.inl hd.1)⟩
      | hole _ _ _ => exact hd.elim
      | ind S =>
        obtain ⟨m₁, hag, hnewS⟩ :=
          install_ind_holds (hplain S List.mem_cons_self) hs m hd hEb hdb
        refine ⟨m₁, hag, fun n ci hf hk hpt ls hls hadm => ?_,
          Holds.apply hs hh (fun n hn ls => (hag n hn ls).symm) hnewS⟩
        cases hl : (Decl.ind S).stores.lookup n with
        | none => exact hold m₁ hag n ci hl hf hk hpt ls hls hadm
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
        have hpl : S.nest = none := hplain S List.mem_cons_self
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
    obtain ⟨m', hag', hp', hh'⟩ := ih hs₁ hEb₁ hds₁ hplain₁ m₁ hp₁ hh₁
    exact ⟨m', fun n hn ls => (hag' n (isSome_find?_apply hn d) ls).trans (hag₁ n hn ls), hp', hh'⟩

/-! ## Assembling an environment from others (the modular development)

Out of scope: not on `model_exists`'s path.  Class-free, reused by import (unchanged
`Fragment.ModularModel`): `find?_filter`, `common`, `find?_common`, `EntryScoped`, `Assembled`,
`Refines`, `find?_common_eq`, `Expr.Scoped.inter`, `IndSpec.fieldScoped_inter`, `IndSpec.Scoped_inter`,
`Assembled.restrict`, `Assembled.scoped`, `ProofIn`, `ProofBy`, `Module`, `Module.own`, `sources`,
`mem_sources`, `ProofSide`, `Agrees`, `ReadsOk`, `FromViews`, `InterfaceOk`, `ImportOk`, `LocalOk`,
`FromViews.restrict`.  Dropped (class-dependent, modular development): `glueM`, `Assembled.model`,
`Assembled.proofsPt`, `ProofIn.eq_dflt`, `ProofBy.eq_dflt`. -/

end BoundedFragment
