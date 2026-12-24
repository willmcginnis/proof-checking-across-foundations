/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: `install_assumed` and its proof restate con-leche's `install_def` and `install_def'` (its InstallDef.lean and BlockModel.lean at
4d39834, Apache-2.0, a copy in bounded-fragment/LICENSE-con-leche), as bounded-fragment has them, modified: for a constant without a value.)
Part of bounded-fragment 0.3.0. New: Lean's `propext` holds in the model.
(The other two axioms: Choice/ and Quot/.)
-/
import BoundedFragment.Main
import BoundedFragment.Axioms.LeansOwn

/-!
# `propext`, in the model

* `install_assumed`: a model of an environment extends by a constant without a value whose type has a member in it;
* `propext_mem`: where Lean's `Iff` and `Eq` are stored, the statement of `propext` holds in every model of the environment;
* `propext_step`: so a model extends by the axiom.

The other two axioms and the quotient constants have their steps in `Choice/Value.lean` and `Quot/Model.lean`; `Choice/All.lean` puts them together.
Nothing is assumed about the axioms: that they hold in the model is proved.
-/

namespace BoundedFragment
open Fragment
open BoundedFragment.SetLib

universe u

section Assumed
variable {V : Type u} [IndLib V]

/-- **A constant without a value, whose type has a member, installs**: its set is `x`, every stored constant keeps its set. -/
theorem install_assumed {adm : Name → List Nat → Prop} {env : Env} {c : Name} {ps : List Name} {T : Expr}
    (hs : Env.Scoped env) (m : BlockModel V adm env) (hfresh : env.find? c = none) (hT : Expr.Scoped env ps 0 T)
    (x : List Nat → V)
    (hx : ∀ (φ : Name → Nat) (ρ : Nat → V) (ls : List Level), ls.length = ps.length → adm c (ls.map (Level.eval φ)) →
      WellDenoted m.M φ ρ (T.instL ps ls) ∧ IsTy (interp m.M φ ρ (T.instL ps ls)) ∧
        x (ls.map (Level.eval φ)) ∈ˢ interp m.M φ ρ (T.instL ps ls)) :
    ∃ m' : BlockModel V adm (env.add c ⟨ps, T, .assumed⟩),
      (∀ n, (env.find? n).isSome → ∀ ls, m'.M n ls = m.M n ls) ∧ ∀ ls, m'.M c ls = x ls := by
  obtain ⟨M', hM'c, hM'n⟩ : ∃ M' : Name → List Nat → V,
      (∀ ls, M' c ls = x ls) ∧ (∀ n, n ≠ c → ∀ ls, M' n ls = m.M n ls) :=
    ⟨fun n ls => if n = c then x ls else m.M n ls, fun ls => by simp, fun n hn ls => by simp [hn]⟩
  have hM' : ∀ n, (env.find? n).isSome → ∀ ls, m.M n ls = M' n ls :=
    fun n hn ls => (hM'n n (Env.ne_of_isSome_find? hn hfresh) ls).symm
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : EnvModel V adm env, m₀.M = M' := ⟨m.toEnvModel.transport hs M' hM', rfl⟩
  have hnew : ∀ (φ : Name → Nat) (ρ : Nat → V) (ls : List Level), ls.length = ps.length →
      adm c (ls.map (Level.eval φ)) →
      WellDenoted M' φ ρ (T.instL ps ls) ∧ IsTy (interp M' φ ρ (T.instL ps ls)) ∧
        x (ls.map (Level.eval φ)) ∈ˢ interp M' φ ρ (T.instL ps ls) := by
    intro φ ρ ls hlen hadm
    have hc := consts_agree hT hM' ls
    have := hx φ ρ ls hlen hadm
    rwa [WellDenoted_consts hc, interp_consts hc] at this
  let m₁ : EnvModel V adm (env.add c ⟨ps, T, .assumed⟩) :=
    { M := M'
      type_ok := by
        intro n ci' hfind φ ρ ls hlen hadm
        rw [Env.find?_add] at hfind
        split at hfind
        · rename_i h
          cases hfind
          subst h
          rw [hM'c]
          exact hnew φ ρ ls hlen hadm
        · have := m₀.type_ok n ci' hfind φ ρ ls hlen hadm
          rwa [hm₀] at this
      unfold := by
        intro n ci' v' hfind hv' φ ρ ls hlen hadm
        rw [Env.find?_add] at hfind
        split at hfind
        · cases hfind
          simp [ConstInfo.value?, ConstKind.value?] at hv'
        · have := m₀.unfold n ci' v' hfind hv' φ ρ ls hlen hadm
          rwa [hm₀] at this
      rec_rules := by
        intro n ci' nP nM nMin nI rules hfind hk rl hrl hinst cij hcij
        rw [Env.find?_add] at hfind
        split at hfind
        · cases hfind
          cases hk
        · have hctor := ((hs n ci' hfind).2.2 nP nM nMin nI rules hk rl hrl).2
          rw [Env.find?_add_of_ne env _ (Env.ne_of_isSome_find? hctor hfresh)] at hcij
          have := m₀.rec_rules n ci' nP nM nMin nI rules hfind hk rl hrl hinst cij hcij
          rwa [hm₀] at this
      rec_rules_nested := by
        intro n ci' nP nM nMin nI rules hfind hk rl hrl lvs pinst hinst cij I nPc nf hcij hcijk
        rw [Env.find?_add] at hfind
        split at hfind
        · cases hfind
          cases hk
        · have hctor := ((hs n ci' hfind).2.2 nP nM nMin nI rules hk rl hrl).2
          rw [Env.find?_add_of_ne env _ (Env.ne_of_isSome_find? hctor hfresh)] at hcij
          have := m₀.rec_rules_nested n ci' nP nM nMin nI rules hfind hk rl hrl lvs pinst hinst cij I nPc nf hcij hcijk
          rwa [hm₀] at this
      ind_fib := by
        intro n ci' nP nI cs S' hfind hk
        rw [Env.find?_add] at hfind
        split at hfind
        · cases hfind
          cases hk
        · have := m₀.ind_fib n ci' nP nI cs S' hfind hk
          rwa [hm₀] at this
      rec_rules_slot := by
        intro n ci' nP nM nMin nI rules hfind hk rl hrl cij hcij
        rw [Env.find?_add] at hfind
        split at hfind
        · cases hfind
          cases hk
        · have hctor := ((hs n ci' hfind).2.2 nP nM nMin nI rules hk rl hrl).2
          rw [Env.find?_add_of_ne env _ (Env.ne_of_isSome_find? hctor hfresh)] at hcij
          have := m₀.rec_rules_slot n ci' nP nM nMin nI rules hfind hk rl hrl cij hcij
          rwa [hm₀] at this
      rec_rules_k := by
        intro n ci' nP nM nMin nI rules hfind hk rl hrl hkr
        rw [Env.find?_add] at hfind
        split at hfind
        · cases hfind
          cases hk
        · have := m₀.rec_rules_k n ci' nP nM nMin nI rules hfind hk rl hrl hkr
          rwa [hm₀] at this }
  refine ⟨{ toEnvModel := m₁, blocks := ?_ }, fun n hn ls => (hM' n hn ls).symm, hM'c⟩
  intro K ci' nP nI cs spec hfind hkind
  rw [Env.find?_add] at hfind
  split at hfind
  · cases hfind
    cases hkind
  · exact IndSpec.BlockLaw_add spec
      (IndSpec.BlockLaw_transport spec hM' (m.blocks K ci' nP nI cs spec hfind hkind)) c _ hfresh

end Assumed

/-! ## The statement of `propext` holds -/

/-- The five constants `propext` speaks of or rests on, with Lean's types at the levels it needs them at. -/
structure PropextPins (env : Env) : Prop where
  iff : ∃ ci, env.find? "Iff" = some ci ∧ ci.lparams = [] ∧ ci.type = .pi P0 (.pi P0 P0)
  intro : ∃ ci, env.find? "Iff.intro" = some ci ∧ ci.lparams = [] ∧
    ci.type = .pi P0 (.pi P0 (.pi (.pi (.bvar 1) (.bvar 1)) (.pi (.pi (.bvar 1) (.bvar 3)) (iffE (.bvar 3) (.bvar 2)))))
  elim : ∃ ci, env.find? "Iff.rec" = some ci ∧ ci.lparams.length = 1 ∧
    ci.type.instL ci.lparams [.zero] = .pi P0 (.pi P0 (.pi (.pi (iffE (.bvar 1) (.bvar 0)) P0)
      (.pi (.pi (.pi (.bvar 2) (.bvar 2)) (.pi (.pi (.bvar 2) (.bvar 4))
          (.app (.bvar 2) (.app (.app (.app (.app (.const "Iff.intro" []) (.bvar 4)) (.bvar 3)) (.bvar 1)) (.bvar 0)))))
        (.pi (iffE (.bvar 3) (.bvar 2)) (.app (.bvar 2) (.bvar 0))))))
  eq : ∃ ci, env.find? "Eq" = some ci ∧ ci.lparams.length = 1 ∧
    ci.type.instL ci.lparams [.succ .zero] = .pi (.sort (.succ .zero)) (.pi (.bvar 0) (.pi (.bvar 1) P0))
  refl : ∃ ci, env.find? "Eq.refl" = some ci ∧ ci.lparams.length = 1 ∧
    ci.type.instL ci.lparams [.succ .zero] =
      .pi (.sort (.succ .zero)) (.pi (.bvar 0) (eqE (.succ .zero) (.bvar 1) (.bvar 0) (.bvar 0)))

/-- The level values the five constants are needed at. -/
structure PropextAdm (adm : Name → List Nat → Prop) : Prop where
  iff : adm "Iff" []
  intro : adm "Iff.intro" []
  elim : adm "Iff.rec" [0]
  eq : adm "Eq" [1]
  refl : adm "Eq.refl" [1]

section Holds
variable {V : Type u} [SetLib V]

/-- The point is in a function space whose fibres are types that hold it. -/
theorem pt_mem_piV {A : V} {B : V → V} (hB : ∀ x, x ∈ˢ A → IsTy (B x)) (h : ∀ x, x ∈ˢ A → pt ∈ˢ B x) : pt ∈ˢ piV A B := by
  have := lamV_mem (F := fun _ => pt) h hB
  rwa [lamV_eq_pt fun _ _ => rfl] at this

/-- **Propositional extensionality holds in every model**: read off the types of the five constants. -/
theorem propext_mem {adm : Name → List Nat → Prop} {env : Env} (m : EnvModel V adm env) (hp : PropextPins env)
    (ha : PropextAdm adm) (hb : 0 < SetLib.bound (V := V)) (φ : Name → Nat) (ρ : Nat → V) :
    pt ∈ˢ interp m.M φ ρ propextTy := by
  obtain ⟨⟨c₁, h₁, l₁, t₁⟩, ⟨c₂, h₂, l₂, t₂⟩, ⟨c₃, h₃, l₃, t₃⟩, ⟨c₄, h₄, l₄, t₄⟩, ⟨c₅, h₅, l₅, t₅⟩⟩ := hp
  have k₂ := (m.type_ok _ c₂ h₂ φ ρ [] (by simp [l₂]) (by simpa using ha.intro)).2.2
  have k₃ := (m.type_ok _ c₃ h₃ φ ρ [.zero] (by simp [l₃]) (by simpa using ha.elim)).2.2
  have k₄ := (m.type_ok _ c₄ h₄ φ ρ [.succ .zero] (by simp [l₄]) (by simpa using ha.eq)).2.2
  have k₅ := (m.type_ok _ c₅ h₅ φ ρ [.succ .zero] (by simp [l₅]) (by simpa using ha.refl)).2.2
  rw [l₂, t₂] at k₂
  rw [t₃] at k₃
  rw [t₄] at k₄
  rw [t₅] at k₅
  simp only [Expr.instL, interp_pi, interp_app, interp_const, interp_sort, interp_bvar, cons, List.map_cons, List.map_nil,
    Level.eval_succ, Level.eval_zero] at k₂ k₃ k₄ k₅
  simp only [propextTy, interp_pi, interp_app, interp_const, interp_sort, interp_bvar, cons, List.map_cons, List.map_nil,
    Level.eval_succ, Level.eval_zero]
  have hP : (typeU 0 : V) ∈ˢ typeU (0 + 1) := typeU_mem_typeU_succ 0 hb
  have hEq : ∀ a, a ∈ˢ (typeU 0 : V) → ∀ b, b ∈ˢ (typeU 0 : V) →
      app (app (app (m.M "Eq" [0 + 1]) (typeU 0)) a) b ∈ˢ (univ 0 : V) := by
    intro a h b h'
    have e₁ := app_mem_piV k₄ hP
    have e₂ := app_mem_piV e₁ h
    have e₃ := app_mem_piV e₂ h'
    exact mem_typeU_zero.1 e₃
  refine pt_mem_piV (fun a _ => IsTy_piV) fun a hA => pt_mem_piV (fun b _ => IsTy_piV) fun b hB => ?_
  refine pt_mem_piV (fun _ _ => .inl (hEq a hA b hB)) fun t ht => ?_
  -- `Iff a b` has the member `t`: by the recursor at the motive "a = b", a = b
  have hab : a = b := by
    have hA0 := mem_typeU_zero.1 hA
    have hB0 := mem_typeU_zero.1 hB
    have q₁ := app_mem_piV k₃ hA
    have r₁ := app_mem_piV q₁ hB
    have hmot : lamV (app (app (m.M "Iff" []) a) b) (fun _ => truthVal (a = b)) ∈ˢ
        piV (app (app (m.M "Iff" []) a) b) (fun _ => (typeU 0 : V)) :=
      lamV_mem (fun _ _ => mem_typeU_zero.2 (truthVal_mem_univ_zero _)) (fun _ _ => IsTy_typeU 0 (Nat.zero_le _))
    have r₂ := app_mem_piV r₁ hmot
    have hin : ∀ mp, mp ∈ˢ piV a (fun _ => b) → ∀ mpr, mpr ∈ˢ piV b (fun _ => a) →
        app (app (app (app (m.M "Iff.intro" []) a) b) mp) mpr ∈ˢ app (app (m.M "Iff" []) a) b := by
      intro mp h mpr h'
      have i₁ := app_mem_piV k₂ hA
      have i₂ := app_mem_piV i₁ hB
      have i₃ := app_mem_piV i₂ h
      exact app_mem_piV i₃ h'
    have r₃ := app_mem_piV r₂ (a := pt) (pt_mem_piV (fun _ _ => IsTy_piV) fun mp h => pt_mem_piV
      (fun mpr h' => by rw [app_lamV (hin mp h mpr h')]; exact .inl (truthVal_mem_univ_zero _))
      (fun mpr h' => by
        rw [app_lamV (hin mp h mpr h')]
        refine pt_mem_truthVal (SetLib.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩)
        · have := app_mem_piV h hz
          rwa [eq_pt_of_mem_univ_zero hB0 this, ← eq_pt_of_mem_univ_zero hA0 hz] at this
        · have := app_mem_piV h' hz
          rwa [eq_pt_of_mem_univ_zero hA0 this, ← eq_pt_of_mem_univ_zero hB0 hz] at this))
    have r₄ := app_mem_piV r₃ ht
    simp only [app_lamV ht] at r₄
    exact of_mem_truthVal r₄
  subst hab
  have j₁ := app_mem_piV k₅ hP
  have := app_mem_piV j₁ hA
  rwa [eq_pt_of_mem_univ_zero (hEq a hA a hA) this] at this

end Holds


/-! ## A model extends by the axiom -/

/-- **The level values asked about hold a block's constructors and its recursor wherever they hold its type former**; the recursor, if it
eliminates into data, at every elimination level below the bound. -/
def BlocksCovered (adm : Name → List Nat → Prop) (N : Nat) (E : Env) : Prop :=
  ∀ S : IndSpec, E.find? S.name = some S.indInfo → ∀ vs, adm S.name vs →
    (∀ c ∈ S.ctors, adm c.name vs) ∧ ∀ e, e < N → adm S.recName (if S.large then e :: vs else vs)

section Extend
variable {V : Type u} [IndLib V] [LevelOracle]

/-- What a step along a list keeps: every stored constant's set, and that proofs are the point and every stored constant holds. -/
def ExtendsTo {adm : Name → List Nat → Prop} {E E' : Env} (m : BlockModel V adm E) (m' : BlockModel V adm E') : Prop :=
  (∀ n, (E.find? n).isSome → ∀ ls, m'.M n ls = m.M n ls) ∧ ProofsPt adm E' m'.M ∧ Holds adm E' m'.M

/-- **A model extends by a constant without a value**, if its type is a type by con-leche's rules and has, at the level values asked
about, the member `x`. This is the step every axiom goes through. -/
theorem extend_assumed {adm : Name → List Nat → Prop} {E : Env} {c : Name} {ci : ConstInfo} (hs : Env.Scoped E)
    (hE : EnvBelow adm (SetLib.bound (V := V)) E) (hci : CIBelow adm (SetLib.bound (V := V)) c ci) (m : BlockModel V adm E)
    (hp : ProofsPt adm E m.M) (hh : Holds adm E m.M) (hfresh : E.find? c = none) (hk : ci.kind = .assumed)
    (hsc : Expr.Scoped E ci.lparams 0 ci.type) (hty : ∃ s u, Infer E [] ci.type s ∧ Red E [] s (.sort u)) (x : List Nat → V)
    (hx : ∀ (φ : Name → Nat) (ρ : Nat → V) (ls : List Level), ls.length = ci.lparams.length → adm c (ls.map (Level.eval φ)) →
      Below adm (SetLib.bound (V := V)) (Level.substVal φ ci.lparams ls) ci.type →
        x (ls.map (Level.eval φ)) ∈ˢ interp m.M (Level.substVal φ ci.lparams ls) ρ ci.type) :
    ∃ m' : BlockModel V adm (E.add c ci), ExtendsTo m m' := by
  obtain ⟨ps, T, k⟩ := ci
  simp only at hk hsc hty hx
  subst hk
  obtain ⟨s, u, hT, hu⟩ := hty
  obtain ⟨m', hag, hval⟩ := install_assumed (c := c) (ps := ps) hs m hfresh hsc x (by
    intro φ ρ ls hls hadm
    have hb := (hci φ ls hls hadm).1
    simp only [below_instL] at hb
    obtain ⟨hw, hmem⟩ := Infer.mem_typeU_of (m := m.toEnvModel) (infer_sound hE hT ctxBelow_nil hb)
      (red_sound hE hu ctxBelow_nil (infer_belowTy hE hT ctxBelow_nil hb)) (Sat_nil _ _ ρ)
    rw [WellDenoted_instL, interp_instL]
    exact ⟨hw, IsTy_of_mem_typeU hmem, hx φ ρ ls hls hadm hb⟩)
  have hfind : (E.add c ⟨ps, T, .assumed⟩).find? c = some ⟨ps, T, .assumed⟩ := by rw [Env.find?_add, ite_eq_left rfl]
  refine ⟨m', hag, ?_, ?_⟩
  · intro n ci hf hk hpt ls hls hadm
    rw [Env.find?_add] at hf
    split at hf
    · rename_i hn
      subst hn
      cases hf
      exact eq_pt_of_mem_univ_zero (hpt ls hadm) (m'.toEnvModel.modelOf_mem hfind ls hls hadm).1
    · rw [hag n (by rw [hf]; rfl) ls]
      exact hp n ci hf hk ((PropType.congr (hs n ci hf).1 fun c hc ls => hag c hc ls).1 hpt) ls hls hadm
  · refine Holds.apply (d := .defn c ⟨ps, T, .assumed⟩) hs hh (fun n hn ls => (hag n hn ls).symm) fun n ci hl => ?_
    simp only [Decl.stores, Decl.apply, Env.add, Env.empty, List.lookup] at hl
    split at hl
    · cases hl
      rename_i hnc
      obtain rfl : n = c := beq_iff_eq.mp hnc
      exact m'.toEnvModel.modelOf hfind fun _ _ _ _ _ h => by cases h
    · cases hl

omit [LevelOracle] in
/-- What a stored `Iff` and a stored `Eq` give: the five types. -/
theorem propextPins_of_stored {E : Env} {e u e' : Name} (hI : StoredBlock E (iffSpec e))
    (hQ : StoredBlock E (eqSpec u e')) : PropextPins E where
  iff := ⟨_, hI.1, rfl, rfl⟩
  intro := ⟨_, hI.2.1 _ (List.mem_singleton_self _), rfl, rfl⟩
  elim := ⟨_, hI.2.2, rfl, by
    have h : (iffSpec e).recInfo.type = .pi P0 (.pi P0 (.pi (.pi (iffE (.bvar 1) (.bvar 0)) (.sort (.param e)))
        (.pi (.pi (.pi (.bvar 2) (.bvar 2)) (.pi (.pi (.bvar 2) (.bvar 4))
            (.app (.bvar 2) (.app (.app (.app (.app (.const "Iff.intro" []) (.bvar 4)) (.bvar 3)) (.bvar 1)) (.bvar 0)))))
          (.pi (iffE (.bvar 3) (.bvar 2)) (.app (.bvar 2) (.bvar 0)))))) := rfl
    have h' : (iffSpec e).recInfo.lparams = [e] := rfl
    rw [h, h']
    simp [Level.subst, Level.lookupLevel]⟩
  eq := ⟨_, hQ.1, rfl, by simp [IndSpec.indInfo, IndSpec.indType, eqSpec, Expr.mkPis, Level.subst, Level.lookupLevel]⟩
  refl := ⟨_, hQ.2.1 _ (List.mem_singleton_self _), rfl, by
    have h : ((eqSpec u e').ctorInfo ⟨"Eq.refl", [], [.bvar 0]⟩).type =
        .pi (.sort (.param u)) (.pi (.bvar 0) (eqE (.param u) (.bvar 1) (.bvar 0) (.bvar 0))) := rfl
    have h' : ((eqSpec u e').ctorInfo ⟨"Eq.refl", [], [.bvar 0]⟩).lparams = [u] := rfl
    rw [h, h']
    simp [Level.subst, Level.lookupLevel]⟩

/-- **A model extends by `propext`**, where it is given. -/
theorem propext_step {adm : Name → List Nat → Prop} {E : Env} (h1 : E.find? "propext" = none) (h2 : LeansIff E) (h3 : LeansEq E)
    (hs : Env.Scoped E) (hE : EnvBelow adm (SetLib.bound (V := V)) E) (hci : CIBelow adm (SetLib.bound (V := V)) "propext" propextCI)
    (hcov : BlocksCovered adm (SetLib.bound (V := V)) E) (m : BlockModel V adm E) (hp : ProofsPt adm E m.M) (hh : Holds adm E m.M) :
    ∃ m' : BlockModel V adm (E.add "propext" propextCI), ExtendsTo m m' := by
  have hsc := propextCI_scoped h2 h3
  obtain ⟨e, h2⟩ := h2
  obtain ⟨u, e', -, h3⟩ := h3
  obtain ⟨v, hv⟩ := infer_propextTy h2 h3
  refine extend_assumed hs hE hci m hp hh h1 rfl hsc ⟨_, v, hv, .refl⟩ (fun _ => pt) ?_
  intro φ ρ ls _ _ hb
  obtain ⟨hb0, -, ⟨⟨hI, -⟩, -⟩, ⟨⟨hQ, -⟩, -⟩, -⟩ := hb
  have hI' := hcov _ h2.1 [] hI
  have hQ' := hcov _ h3.1 [1] hQ
  exact propext_mem m.toEnvModel (propextPins_of_stored h2 h3)
    ⟨hI, hI'.1 _ (List.mem_singleton_self _), hI'.2 0 hb0, hQ, hQ'.1 _ (List.mem_singleton_self _)⟩ hb0 _ ρ

end Extend

end BoundedFragment
