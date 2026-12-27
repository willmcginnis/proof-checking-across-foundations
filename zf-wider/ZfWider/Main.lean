/-
SPDX-License-Identifier: Apache-2.0
Part of zf-wider 0.3.0. The part of zf-stages' Install.lean and BlockModel.lean and Holds.lean and ModularModel.lean and Main.lean that speaks of the condition, for the wider one; adapted there from
con-leche (github.com/leanprover/con-leche), whitepaper/Fragment at 4d39834, Apache License 2.0, a copy in zf-stages/LICENSE-con-leche.
CHANGED: the shape is the wider one; the model kept along the list has `OneLaw`; and a list may put a family of proofs on the list `one` after its
block (`DeclsShape.grow`), so the lists of constants change along the way.
-/
import ZfWider.InstallIota
import ZfWider.Grow
import ZfStages.ModularModel

/-!
# The main theorem for the wider condition

`model_exists`: a list of declarations that con-leche's rules accept from the empty environment (`Checks`), with the wider condition (`DeclsShape H ds H'`), has a model of
its constants in every structure with the 28 laws, at every list of level values. The conclusion is that of zf-stages' `model_exists`, word for word; the
condition is weaker (`declsShape_of_old`: what meets zf-stages' condition meets this one).

The lists of constants `H` are not trusted. Any lists may be given: `DeclShape` asks at each stored constant that the list of propositions is right about its type,
and that it is not on the list `one`; a family gets there by `DeclsShape.grow` only, where its fields are proofs. `HeadsOk` and `OneLaw` are proved along the way.

-/

namespace ZfStages.Wider
open Fragment
open ZfStages ZfStages.SetLib ZfStages.IndLib

universe u

variable {V : Type u} [IndLib V] [LevelOracle] {H : Heads}

namespace IndSpec
open ZfStages.IndSpec
open Fragment.IndSpec hiding M₃ mCtors mInstall mInstall_M rec_rule_law rec_rule_lawK rec_rule_slot type_ok_rec

variable {env : Env} {S : IndSpec}

variable (hpl : S.nest = none) (hs : Env.Scoped env) (m : EnvModel V env) (hok : S.Ok env)
  (hE : EnvShape H env) (hO : OneLaw H m) (hD : DeclShape H (.ind S))
include hpl hs m hok hE hO hD

/-- **The model of the installed block**: the final assignment `M₃`
with the laws of `EnvModel`, by cases on where a name is found: the new
recursor (`type_ok_rec`, `rec_rule_law`), or a constant of the
environment with the former and the constructors (`mCtors`). -/
noncomputable def mInstall : EnvModel V (S.install env) where
  M := IndSpec.M₃ (S := S) m.M
  type_ok := fun c ci hfind φ ρ ls hls => by
    rw [S.install_find? hpl] at hfind
    split at hfind
    · rename_i hc
      subst hc
      cases hfind
      exact type_ok_rec hpl hs m hok hE hO hD φ ρ hls
    · exact (mCtors hpl hs m hok hE hO hD).type_ok c ci hfind φ ρ ls hls
  unfold := fun c ci v hfind hv φ ρ ls hls => by
    rw [S.install_find? hpl] at hfind
    split at hfind
    · cases hfind
      simp [recInfo, ConstInfo.value?, ConstKind.value?] at hv
    · exact (mCtors hpl hs m hok hE hO hD).unfold c ci v hfind hv φ ρ ls hls
  rec_rules := fun c ci nP nM nMin nI rules hfind hkind rl hrl hinst cij hcij => by
    rw [S.install_find? hpl] at hfind
    split at hfind
    · -- the new recursor: one of the generated rules, at its constructor
      rename_i hc
      subst hc
      cases hfind
      simp only [recInfo, ConstKind.recursor.injEq] at hkind
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hkind
      obtain ⟨j, c', hc', rfl⟩ := S.mem_rules hrl
      have hcij' : (S.install env).find? c'.name = some (S.ctorInfo c') := by
        rw [S.install_find? hpl, ite_eq_right (hok.ctor_ne_rec hc'), S.envCtors_find? env hok.nodup_ctors,
          S.ctorOf?_of_getElem? hok.nodup_ctors hc']
      rw [hcij'] at hcij
      cases hcij
      exact rec_rule_law hpl hs m hok hE hO hD hc'
    · -- a stored recursor: its rule's constructor is stored, hence not the new recursor
      have hstored : (env.find? rl.ctor).isSome := by
        rw [S.envCtors_find? env hok.nodup_ctors] at hfind
        split at hfind
        · cases hfind; simp [ctorInfo] at hkind
        · rw [S.envInd_find?] at hfind
          split at hfind
          · cases hfind; simp [indInfo] at hkind
          · exact ((hs c ci hfind).2.2 nP nM nMin nI rules hkind rl hrl).2
      have hne : rl.ctor ≠ S.recName :=
        Env.ne_of_isSome_find? hstored (hok.fresh _ (by simp))
      rw [S.install_find? hpl, ite_eq_right hne] at hcij
      exact (mCtors hpl hs m hok hE hO hD).rec_rules c ci nP nM nMin nI rules hfind hkind rl hrl hinst cij hcij
  rec_rules_slot := fun c ci nP nM nMin nI rules hfind hkind rl hrl cij hcij => by
    rw [S.install_find? hpl] at hfind
    split at hfind
    · -- the new recursor: one of the generated rules, at its constructor
      rename_i hc
      subst hc
      cases hfind
      simp only [recInfo, ConstKind.recursor.injEq] at hkind
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hkind
      obtain ⟨j, c', hc', rfl⟩ := S.mem_rules hrl
      have hcij' : (S.install env).find? c'.name = some (S.ctorInfo c') := by
        rw [S.install_find? hpl, ite_eq_right (hok.ctor_ne_rec hc'), S.envCtors_find? env hok.nodup_ctors,
          S.ctorOf?_of_getElem? hok.nodup_ctors hc']
      rw [hcij'] at hcij
      cases hcij
      exact rec_rule_slot m hok hc'
    · -- a stored recursor: its rule's constructor is stored, hence not the new recursor
      have hstored : (env.find? rl.ctor).isSome := by
        rw [S.envCtors_find? env hok.nodup_ctors] at hfind
        split at hfind
        · cases hfind; simp [ctorInfo] at hkind
        · rw [S.envInd_find?] at hfind
          split at hfind
          · cases hfind; simp [indInfo] at hkind
          · exact ((hs c ci hfind).2.2 nP nM nMin nI rules hkind rl hrl).2
      have hne : rl.ctor ≠ S.recName :=
        Env.ne_of_isSome_find? hstored (hok.fresh _ (by simp))
      rw [S.install_find? hpl, ite_eq_right hne] at hcij
      exact (mCtors hpl hs m hok hE hO hD).rec_rules_slot c ci nP nM nMin nI rules hfind hkind rl hrl cij hcij
  ind_fib := fun I ci nP nI cs S' hfind hkind => by
    rw [S.install_find? hpl] at hfind
    split at hfind
    · cases hfind; simp [recInfo] at hkind
    · exact (mCtors hpl hs m hok hE hO hD).ind_fib I ci nP nI cs S' hfind hkind
  rec_rules_k := fun c ci nP nM nMin nI rules hfind hkind rl hrl hk => by
    rw [S.install_find? hpl] at hfind
    split at hfind
    · -- the new recursor: its rules are flagged K only for a K-like block
      rename_i hc
      subst hc
      cases hfind
      simp only [recInfo, ConstKind.recursor.injEq] at hkind
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hkind
      obtain ⟨j, c', hc', rfl⟩ := S.mem_rules hrl
      obtain ⟨c, hK, hnf⟩ := isK_spec hk
      rw [hK] at hc'
      obtain ⟨rfl, rfl⟩ : j = 0 ∧ c' = c := by
        cases j with
        | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hc'; exact ⟨rfl, hc'.symm⟩
        | succ j => simp at hc'
      exact rec_rule_lawK hpl hs m hok hE hO hD hK hnf
    · exact (mCtors hpl hs m hok hE hO hD).rec_rules_k c ci nP nM nMin nI rules hfind hkind rl hrl hk

theorem mInstall_M : (mInstall hpl hs m hok hE hO hD).M = IndSpec.M₃ (S := S) m.M := rfl

end IndSpec

/-- **Installing a plain inductive block preserves having a block
model**, and the new block satisfies its law (the model of
`Install.lean`, whose assignment is `S.M₃`). -/
theorem install_ind' {env : Env} {S : IndSpec} (hpl : S.nest = none)
    (hs : Env.Scoped env) (m : BlockModel V env) (hok : S.Ok env)
    (hE : EnvShape H env) (hO : OneLaw H m.toEnvModel)
    (hD : DeclShape H (.ind S)) :
    ∃ m' : BlockModel V (S.install env), (∀ n, (env.find? n).isSome → ∀ ls, m'.M n ls = m.M n ls) ∧
      m'.M = IndSpec.M₃ (S := S) m.M := by
  have hagree : AgreeOn env m.M (IndSpec.M₃ (S := S) m.M) := IndSpec.agree_M₃ hok m.M
  have hS := hok.scoped
  have hK := S.contScoped_of_plain (env := env) hpl
  have hA : ∀ ls, S.Agree env m.M (IndSpec.M₃ (S := S) m.M) ls ls := fun ls => ⟨hS, hK, hagree, rfl⟩
  have hmono : ∀ n, (env.find? n).isSome → ((S.install env).find? n).isSome := by
    intro n hn
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hn
    rw [S.find?_mono_install hpl env hok.fresh hci]
    rfl
  have hinst : S.install env = (S.envCtors env).add S.recName S.recInfo := by
    simp only [IndSpec.install, hpl]
  -- the block's names are fresh along the way
  have hfreshC : ∀ c ∈ S.ctors, (S.envInd env).find? c.name = none := by
    intro c hc
    rw [S.envInd_find?, ite_eq_right fun h => hok.name_not_mem (by
      rw [← h]; exact List.mem_cons_of_mem _ (List.mem_map_of_mem hc))]
    exact hok.fresh _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hc)))
  have hfreshR : (S.envCtors env).find? S.recName = none := by
    rw [S.envCtors_find? env hok.nodup_ctors, hok.ctorOf?_rec, S.envInd_find?,
      ite_eq_right hok.name_ne_rec.symm]
    exact hok.fresh _ (List.mem_cons_of_mem _ List.mem_cons_self)
  -- the universe bound on the fields at every level list and fitting parameters, in the old model
  have hnc : S.NoCont := S.noCont_of_plain hpl hS
  have hbO : ∀ ls ps, FitsVals m.M (S.ψ ls) base S.params ps → IndSpec.DomsBounded S m.M ls ps := by
    intro ls ps hp
    have hB : S.Agree env m.M m.M ls (S.lparams.map (S.ψ ls)) :=
      ⟨hS, hK, fun _ _ _ => rfl, (valOf_map_valOf S.lparams ls).symm⟩
    have hps : ps.length = S.nP := FitsVals_length m.M (S.ψ ls) hp
    exact IndSpec.Agree.domsBounded_imp hB.symm ps
      (IndSpec.bounded_of hpl hs m.toEnvModel hok hE hO hD (S.ψ ls) base hps
        ((IndSpec.Agree.fitsParams_iff hB ps).mp hp)).1
  -- the new block's equalities of `M`, by the installation's definition (at every level list)
  have hfamM : ∀ ls, IndSpec.M₃ (S := S) m.M S.name ls = IndSpec.famSet S m.M ls := by
    intro ls
    rw [IndSpec.famSet_eq_famSetF]
    simp [IndSpec.M₃, IndSpec.M₂, IndSpec.M₁, IndSpec.M₁F, hok.name_ne_rec, hok.ctorOf?_name]
  have hctorM : ∀ (j : Nat) (c : CtorSpec), S.ctors[j]? = some c → ∀ ls,
      IndSpec.M₃ (S := S) m.M c.name ls = IndSpec.ctorSet S m.M ls j c := by
    intro j c hc ls
    simp [IndSpec.M₃, IndSpec.M₂, hok.ctor_ne_rec hc, S.ctorOf?_of_getElem? hok.nodup_ctors hc]
  refine ⟨{ toEnvModel := IndSpec.mInstall hpl hs m.toEnvModel hok hE hO hD, blocks := ?_ },
    fun n hn ls => (hagree n hn ls).symm, rfl⟩
  intro K ci nP nI cs spec hfind hkind
  show IndSpec.BlockLaw spec (S.install env) (IndSpec.M₃ (S := S) m.M)
  rw [S.install_find? hpl] at hfind
  split at hfind
  · -- the new recursor is not a block
    cases hfind
    simp [IndSpec.recInfo] at hkind
  · rw [S.envCtors_find? env hok.nodup_ctors] at hfind
    split at hfind
    · -- a new constructor is not a block
      cases hfind
      simp [IndSpec.ctorInfo] at hkind
    · rw [S.envInd_find?] at hfind
      split at hfind
      · -- the new block: its law
        rename_i hKn
        subst hKn
        cases hfind
        simp only [IndSpec.indInfo, ConstKind.induct.injEq] at hkind
        obtain ⟨-, -, -, rfl⟩ := hkind
        intro _
        refine ⟨hS.mono hmono, hnc, ?_, fun j c hc => ?_, fun ls => ?_,
          fun j c hc ls => ?_, fun ls ps hp => ?_⟩
        · rw [S.install_find? hpl, ite_eq_right hok.name_ne_rec, S.envCtors_find? env hok.nodup_ctors,
            hok.ctorOf?_name, S.envInd_find?, ite_eq_left rfl]
        · rw [S.install_find? hpl, ite_eq_right (hok.ctor_ne_rec hc),
            S.envCtors_find? env hok.nodup_ctors, S.ctorOf?_of_getElem? hok.nodup_ctors hc]
        · rw [hfamM ls, IndSpec.Agree.famSet_eq (hA ls)]
        · rw [hctorM j c hc ls, IndSpec.Agree.ctorSet_eq (hA ls) j (List.mem_of_getElem? hc)]
        · -- the domains' bound: the checker's, at the block's own valuation
          exact IndSpec.Agree.domsBounded_imp (hA ls) ps
            (hbO ls ps ((IndSpec.Agree.fitsParams_iff (hA ls) ps).mpr hp))
      · -- an old block: its law, transported and grown
        have h₁ := IndSpec.BlockLaw_transport spec hagree (m.blocks K ci nP nI cs spec hfind hkind)
        have h₂ := IndSpec.BlockLaw_add spec h₁ S.name S.indInfo hok.freshI
        have h₃ := IndSpec.BlockLaw_foldl spec S.ctorInfo h₂ hfreshC hok.nodup_ctors
        rw [hinst]
        exact IndSpec.BlockLaw_add spec h₃ S.recName S.recInfo hfreshR

/-- **Installing an accepted plain block**: a model of the installed
environment, keeping every stored constant's set, in which the block's
constants hold (plain blocks only, `hpl`). -/
theorem install_ind_holds {env : Env} {S : IndSpec}
    (hpl : S.nest = none) (hs : Env.Scoped env) (m : BlockModel V env) (hok : IndOk env S)
    (hE : EnvShape H env) (hO : OneLaw H m.toEnvModel)
    (hD : DeclShape H (.ind S)) :
    ∃ m' : BlockModel V (S.install env), (∀ n, (env.find? n).isSome → ∀ ls, m'.M n ls = m.M n ls) ∧
      (∀ n ci, (Decl.ind S).stores.lookup n = some ci → ModelOf m'.M n ci) ∧ m'.M = ZfStages.IndSpec.M₃ (S := S) m.M := by
  have hfind : ∀ (m' : BlockModel V (S.install env)) n ci, (Decl.ind S).stores.lookup n = some ci →
      (S.install env).find? n = some ci := by
    intro m' n ci hl
    rw [show S.install env = (Decl.ind S).apply env from rfl, Decl.apply_eq]
    exact lookup_append_of_some hl
  -- a recursor's clause: membership, and its rules by the given reading
  have hrec : ∀ (m' : BlockModel V (S.install env)) n ci, (S.install env).find? n = some ci →
      (∀ nP nM nMin nI rules, ci.kind = .recursor nP nM nMin nI rules → ∀ vals,
        vals.length = ci.lparams.length → ∀ i rl, rules[i]? = some rl →
          RuleHolds m'.M (valOf ci.lparams vals) (m'.M n vals) ci.type (nP + nM + nMin) i rl) →
      ModelOf m'.M n ci := by
    intro m' n ci hf hR vals hvals
    refine ⟨(m'.modelOf_mem hf vals hvals).1, ?_⟩
    obtain ⟨ps, T, k⟩ := ci
    cases k with
    | recursor nP nM nMin nI rules => exact hR nP nM nMin nI rules rfl vals hvals
    | defn v => exact (m'.modelOf_mem hf vals hvals).2 v rfl
    | _ => trivial
  have hok' : S.Ok env := by
    unfold IndOk at hok
    split at hok
    · exact hok
    · rename_i N hN
      rw [hpl] at hN
      cases hN
  obtain ⟨m', hag, hM⟩ := install_ind' hpl hs m hok' hE hO hD
  refine ⟨m', hag, fun n ci hl => hrec m' n ci (hfind m' n ci hl) ?_, hM⟩
  intro nP nM nMin nI rules hk vals hvals i rl hrl
  obtain ⟨rfl, rfl⟩ := (ind_stores_recursor (key_of_lookup hl) hk).1 hpl
  simp only [IndSpec.recInfo, ConstKind.recursor.injEq] at hk hvals ⊢
  obtain ⟨rfl, rfl, rfl, -, rfl⟩ := hk
  rw [hM]
  exact IndSpec.rule_holds hpl hs m.toEnvModel hok' hE hO hD vals hvals hrl

/-- **A type inferred to be a proposition reads as a truth value** in
every model: a declared type is a truth value where its sort is zero, whatever its shape as a term. -/
theorem PropType.of_infer {E : Env} (m : EnvModel V E) (hE : EnvShape H E) (hO : OneLaw H m) {ci : ConstInfo} {s : Expr} {u : Level}
    (hTt : Typ H ci.type) (hT : Infer E [] ci.type s) (hr : Red E [] s (.sort u))
    (hu : LevelOracle.eq u .zero = true) : PropType m.M ci := fun ls =>
  (type_sound m (valOf ci.lparams ls) hE hO ctxTyp_nil hTt hT hr).zero
    (by rw [Fragment.eval_eq_of_oracle hu, Level.eval_zero]) base (Sat_nil _ _ _)

/-- **A definition's set is the point** where its type reads as a truth
value: the value lies in the type. -/
theorem defVal_eq_pt {env : Env} (m : EnvModel V env) (hE : EnvShape H env) (hO : OneLaw H m) {ci : ConstInfo} {c : Name} {v : Expr}
    (hci : CIShape H ci) (hok : DefOk env c ci) (hk : ci.kind = .defn v) (hp : PropType m.M ci)
    (ls : List Nat) : defVal m.M ci v ls = pt := by
  obtain ⟨-, ⟨s₀, u₀, hT, hsu⟩, ⟨v', T, hk', hv, hd, -⟩, -⟩ := hok
  rw [hk] at hk'; cases hk'
  have hTt : Typ H ci.type := hci.1
  have hvb : Val H v := by
    have h := hci.2
    rw [hk] at h
    exact h
  have hvsem := (infer_sound (m := m) (φ := valOf ci.lparams ls) hE hO hv ctxTyp_nil (typ_of_val hvb)).val hvb
    base (Sat_nil _ _ _)
  have hTs := type_sound m (valOf ci.lparams ls) hE hO ctxTyp_nil hTt hT hsu
  have heq := defeq_sound (m := m) (φ := valOf ci.lparams ls) hE hO hd ctxTyp_nil
    (infer_typ hE hv ctxTyp_nil (typ_of_val hvb)) hTt base (Sat_nil _ _ _)
    hvsem.2.1 (hTs.wd base (Sat_nil _ _ _)) hvsem.2.2.1.ne_pt (hTs.ty base (Sat_nil _ _ _)).ne_pt
  have hmem := hvsem.2.2.2
  rw [heq] at hmem
  exact eq_pt_of_mem_univ_zero (hp ls) hmem

/-! ## Installing a checked list -/

/-- A plain block that the checker accepts. -/
theorem ok_of_indOk {E : Env} {S : IndSpec} (hpl : S.nest = none) (h : IndOk E S) : S.Ok E := by
  unfold IndOk at h
  split at h
  · exact h
  · rename_i N hN
    rw [hpl] at hN
    cases hN

/-- What a declaration stores is not on the list `one`. -/
theorem new_apply {E : Env} {d : Decl} (hD : DeclShape H d) (hd : d.Ok E) {c : Name} {ci : ConstInfo} {n : Nat}
    (hf : (d.apply E).find? c = some ci) (h1 : H.one c n = true) : E.find? c = some ci := by
  have hadd : ∀ {E' : Env} {c' : Name} {ci' : ConstInfo}, NewConst H c' ci' → (E'.add c' ci').find? c = some ci → E'.find? c = some ci := by
    intro E' c' ci' hn hf
    rw [Env.find?_add] at hf
    split at hf
    · rename_i h
      subst h
      rw [hn.2 n] at h1
      cases h1
    · exact hf
  cases d with
  | defn c' ci' => exact hadd hD.2 hf
  | thm c' ci' v => exact hadd hD.1.2 hf
  | hole _ _ _ => exact hD.elim
  | ind S =>
    have hpl : S.nest = none := hD.ind_block.1.1
    have hf' : ((S.envCtors E).add S.recName S.recInfo).find? c = some ci := by
      simpa only [Decl.apply, IndSpec.install, hpl] using hf
    exact IndSpec.new_envCtors (ok_of_indOk hpl hd) hD (hadd hD.ind_rec.2 hf') h1

/-- **Installing a checked list preserves having a model**: every stored constant keeps its set, proofs stay the point, and every stored
constant holds, where the environment's stored syntax and the list have the shape and the model keeps the law of the list `one`. The lists end as `H'`, which have
all that they had on the way, and each declaration was checked in an environment `P` that the last one extends. -/
theorem Checks.blockModel {E : Env} {ds : List Decl}
    (hc : Checks E ds) :
    ∀ H H' : Heads, Env.Scoped E → EnvShape H E → DeclsShape H ds H' →
    ∀ m : BlockModel V E, OneLaw H m.toEnvModel → ProofsPt E m.M → Holds E m.M →
      ∃ m' : BlockModel V (applyAll ds E),
        (∀ n, (E.find? n).isSome → ∀ ls, m'.M n ls = m.M n ls) ∧
        (ProofsPt (applyAll ds E) m'.M ∧ Holds (applyAll ds E) m'.M) ∧
        H.Le H' ∧ EnvShape H' (applyAll ds E) ∧ OneLaw H' m'.toEnvModel ∧
          ∀ d ∈ ds, ∃ (H₀ : Heads) (P : Env), H₀.Le H' ∧ EnvShape H₀ P ∧ DeclShape H₀ d ∧ d.Ok P ∧
            ∀ n ci, P.find? n = some ci → (applyAll ds E).find? n = some ci := by
  induction hc with
  | nil =>
    intro H _ _ hE hds m hO hp hh
    cases hds
    exact ⟨m, fun _ _ _ => rfl, ⟨hp, hh⟩, H.le_refl, hE, hO, fun _ h => by cases h⟩
  | @cons E d ds hd hrest ih =>
    intro H H'' hs hEb hds m hO hp hh
    -- the shape: this declaration's, the next environment's, the rest's
    have hdb : DeclShape H d := by cases hds <;> assumption
    have hEb₁ : EnvShape H (d.apply E) := envShape_apply hEb hdb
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
        CIShape H { ci with kind := .defn v } →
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
          exact defVal_eq_pt m.toEnvModel hEb hO hcb hok rfl hpt' ls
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
    obtain ⟨m₁, hag₁, ⟨hp₁, hh₁⟩, hM₁⟩ : ∃ m₁ : BlockModel V (d.apply E),
        (∀ n, (E.find? n).isSome → ∀ ls, m₁.M n ls = m.M n ls) ∧
        (ProofsPt (d.apply E) m₁.M ∧ Holds (d.apply E) m₁.M) ∧
          ∀ S, d = .ind S → m₁.M = ZfStages.IndSpec.M₃ (S := S) m.M := by
      cases d with
      | defn c ci =>
        have hcb : CIShape H ci := hdb.1
        obtain ⟨m₁, hag, hval⟩ := install_def' hs m hEb hO hcb hd
        obtain ⟨v, -, hk, -⟩ := hd.2.2.1
        have hci : { ci with kind := .defn v } = ci := by
          obtain ⟨l, t, k⟩ := ci; simp only at hk; rw [hk]
        refine ⟨m₁, hag, ⟨hnew m₁ c ci v hag rfl (hci ▸ hd) (hci ▸ hcb) fun ls => ?_,
          hstmt m₁ c ci hag rfl (.inr ⟨v, hk⟩)⟩, fun _ h => by cases h⟩
        rw [hval v hk ls, hci]
      | thm c ci v =>
        obtain ⟨m₁, hag, hval⟩ := install_thm' hs m hEb hO hdb hd
        exact ⟨m₁, hag, ⟨hnew m₁ c ci v hag rfl hd.2.1 (ciShape_defn_of_thm hdb) hval,
          hstmt m₁ c ci hag rfl (.inl hd.1)⟩, fun _ h => by cases h⟩
      | hole _ _ _ => exact hd.elim
      | ind S =>
        obtain ⟨m₁, hag, hnewS, hM⟩ :=
          install_ind_holds hdb.ind_block.1.1 hs m hd hEb hO hdb
        refine ⟨m₁, hag, ⟨fun n ci hf hk hpt => ?_,
          Holds.apply hs hh (fun n hn ls => (hag n hn ls).symm) hnewS⟩, fun S' h => by cases h; exact hM⟩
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
    -- the law of the list `one`, for the constants of the declaration are not on it
    have hO₁ : OneLaw H m₁.toEnvModel := hO.of_agree hag₁ fun _ _ _ hf h1 => new_apply hdb hd hf h1
    -- the lists as they go on: the same, or with this block's family on the list
    obtain ⟨H', hle, hEb', hds', hO'⟩ : ∃ H', H.Le H' ∧ EnvShape H' (d.apply E) ∧ DeclsShape H' ds H'' ∧ OneLaw H' m₁.toEnvModel := by
      cases hds with
      | cons _ h => exact ⟨H, H.le_refl, hEb₁, h, hO₁⟩
      | @grow _ _ S _ hdS hP h =>
        have hpl : S.nest = none := hdS.ind_block.1.1
        have hok : S.Ok E := ok_of_indOk hpl hd
        have hf : (S.install E).find? S.name = some S.indInfo := by
          rw [S.install_find? hpl, ite_eq_right hok.name_ne_rec, S.envCtors_find? E hok.nodup_ctors,
            hok.ctorOf?_name, S.envInd_find?, ite_eq_left rfl]
        refine ⟨_, H.le_addOne _ _, envShape_grow hEb₁ hf, h, IndSpec.oneLaw_grow hpl hs m.toEnvModel hok hEb hO hdS hP hO₁ hf fun ls => ?_⟩
        rw [show m₁.toEnvModel.M = _ from hM₁ S rfl, ZfStages.IndSpec.famSet_eq_famSetF]
        simp [ZfStages.IndSpec.M₃, ZfStages.IndSpec.M₂, ZfStages.IndSpec.M₁, ZfStages.IndSpec.M₁F, hok.name_ne_rec, hok.ctorOf?_name]
    obtain ⟨m', hag', hph', hle', hE', hO'', hin⟩ := ih H' H'' hs₁ hEb' hds' m₁ hO' hp₁ hh₁
    refine ⟨m', fun n hn ls => (hag' n (isSome_find?_apply hn d) ls).trans (hag₁ n hn ls), hph', hle.trans hle', hE', hO'', ?_⟩
    intro d' hd'
    rcases List.mem_cons.mp hd' with rfl | h
    · exact ⟨H, E, hle.trans hle', hEb, hdb, hd, fun _ _ hf => (Checks.cons hd hrest).find?_context hf⟩
    · exact hin d' h

omit [LevelOracle] in
/-- **The main theorem for the wider condition.** Every list of declarations that con-leche's rules accept from the empty environment and that has the wider
condition, whatever lists of constants show it, has a model of its constants in any structure with the 28 laws. -/
theorem model_exists (V : Type u) [IndLib V] [LevelOracle] {H H' : Heads} {ds : List Decl} (h : Checks Env.empty ds)
    (hshape : DeclsShape H ds H') : ∃ M : Name → List Nat → V, IsModel V M (constantsOf ds) := by
  obtain ⟨m, -, ⟨-, hh⟩, -⟩ := Checks.blockModel h H H' Env.Scoped.empty envShape_empty hshape
    (BlockModel.empty (V := V) fun _ _ => pt) (fun _ _ _ _ hf => by simp at hf) (fun _ _ hf => by simp at hf) (Holds.empty _)
  exact ⟨m.M, fun n ci ⟨d, hd, hm⟩ => hh n ci (h.find?_of_stores hd hm)⟩

/-! ## It asks no more than zf-stages does -/

/-- Lists with nothing on them. -/
def Heads.none : Heads := ⟨fun _ _ => false, fun _ _ => false⟩

omit [LevelOracle] in
/-- **What meets zf-stages' condition meets this one**, with nothing on the lists. -/
theorem declsShape_of_old : ∀ {ds : List Decl}, ZfStages.DeclsShape ds → DeclsShape Heads.none ds Heads.none
  | [], _ => .nil
  | d :: ds, h => by
    have hn : ∀ c ci, NewConst Heads.none c ci := fun _ _ => ⟨fun _ h => (by cases h), fun _ => rfl⟩
    have hci : ∀ {ci : ConstInfo}, ZfStages.CIShape ci → CIShape Heads.none ci := by
      intro ci h
      refine ⟨shape_of_old h.1, ?_⟩
      have h2 := h.2
      revert h2
      unfold ZfStages.KindShape KindShape
      cases ci.kind <;> intro h2
      case defn => exact shape_of_old h2
      case recursor => exact fun rl hrl => ⟨shape_of_old (h2 rl hrl).1, (h2 rl hrl).2⟩
      all_goals trivial
    refine .cons ?_ (declsShape_of_old fun d' h' => h d' (List.mem_cons_of_mem _ h'))
    have hd := h d List.mem_cons_self
    cases d with
    | defn c ci => exact ⟨hci hd, hn _ _⟩
    | thm c ci v => exact ⟨⟨hci hd.1, hn _ _⟩, shape_of_old hd.2⟩
    | hole _ _ _ => exact hd.elim
    | ind S =>
      obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8⟩ := hd
      have hctx : ∀ {Γ : List Expr}, ZfStages.CtxTyp Γ → CtxTyp Heads.none Γ := fun h A hA => shape_of_old (h A hA)
      refine ⟨⟨h1, hctx h2, hctx h3, fun c hc => ⟨fun f hf => ?_, fun e he => shape_of_old ((h4 c hc).2 e he)⟩,
        h5.imp id fun h c hc => ?_⟩, ⟨hci h6, hn _ _⟩, fun c hc => ⟨hci (h7 c hc), hn _ _⟩, hci h8, hn _ _⟩
      · have := (h4 c hc).1 f hf
        cases f with
        | ordinary A => exact shape_of_old this
        | reflexive tele es => exact ⟨hctx this.1, fun e he => shape_of_old (this.2 e he)⟩
        | container => exact this
      · have key : ∀ {fs : List Field}, ZfStages.FieldsShape fs → FieldsShape Heads.none fs := by
          intro fs
          induction fs with
          | nil => intro _; trivial
          | cons f fs ih =>
            intro h
            refine ⟨?_, ih h.2⟩
            have h1 := h.1
            cases f with
            | ordinary A => exact ⟨shape_of_old h1.1, .inl h1.2⟩
            | reflexive tele _ => exact h1
            | container => exact h1
        exact key (h c hc)

end ZfStages.Wider
