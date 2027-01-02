/-
SPDX-License-Identifier: Apache-2.0
Changed copy, by way of Fragment/Sound.lean, of con-leche's whitepaper/Fragment/Sound.lean (github.com/leanprover/con-leche at 4d39834,
Apache License 2.0). Part of finite-tower 0.4.0.
-/
import Fragment.Sound
import FiniteTower.Checks
import FiniteTower.Model.Motive
import FiniteTower.Model.Tele
import FiniteTower.Model.Hygiene

/-!
# Soundness, one lemma for one rule: everything but ι

con-leche's lemmas (Fragment/Sound.lean, its first part), over the rules with heights. New: the lemmas on `SubTy`, `eta_rev_sound`, and the heights in
`Infer.sort_sound`, `Infer.pi_sound` and `Infer.lam_sound`.
-/

namespace FiniteTower
open Fragment
open TowerLib TowerIndLib

universe u

variable {V : Type u} [TowerLib V] {adm : Name → List Nat → Prop} {env : Env} {m : EnvModel V adm env} {φ : Name → Nat}

/-! ## Small facts -/

/-- The head of an application that is not the point is not the point. -/
theorem fn_ne_pt {f a : Expr} {ρ : Nat → V}
    (h : interp m.M φ ρ (.app f a) ≠ pt) : interp m.M φ ρ f ≠ pt := by
  intro hf; apply h; rw [interp_app, hf, app_pt]

/-! ## Reduction -/

namespace Red

theorem refl_sound {Γ : List Expr} {e : Expr} : RedSem m φ Γ e e :=
  fun _ _ h _ => ⟨h, rfl⟩

theorem trans_sound {Γ : List Expr} {e₁ e₂ e₃ : Expr}
    (h₁ : RedSem m φ Γ e₁ e₂) (h₂ : RedSem m φ Γ e₂ e₃) : RedSem m φ Γ e₁ e₃ := by
  intro ρ hs hw hn
  obtain ⟨hw₁, he₁⟩ := h₁ ρ hs hw hn
  obtain ⟨hw₂, he₂⟩ := h₂ ρ hs hw₁ (he₁ ▸ hn)
  exact ⟨hw₂, he₁.trans he₂⟩

theorem appFn_sound {Γ : List Expr} {f f' a : Expr} (h : RedSem m φ Γ f f') :
    RedSem m φ Γ (.app f a) (.app f' a) := by
  intro ρ hs hw hn
  rw [WellDenoted_app] at hw
  obtain ⟨hf, ha, hap⟩ := hw
  obtain ⟨hf', he⟩ := h ρ hs hf (fn_ne_pt hn)
  refine ⟨?_, by simp [he]⟩
  rw [WellDenoted_app]
  exact ⟨hf', ha, by rw [← he]; exact hap⟩

/-- **β at every binder, with no premise** — `beta_of_ne_pt`.  The
redex is not the point, so neither is its lambda; a lambda that is not the point
is the graph of its body over its own domain; the application clause (`AppliesTo`)
puts the argument in that domain. -/
theorem beta_sound {Γ : List Expr} {A b a : Expr} :
    RedSem m φ Γ (.app (.lam A b) a) (b.inst a) := by
  intro ρ _ hw hn
  rw [WellDenoted_app] at hw
  obtain ⟨hl, ha, hap⟩ := hw
  rw [WellDenoted_lam] at hl
  obtain ⟨-, -, hbody⟩ := hl
  have hlam := fn_ne_pt hn
  have hval : interp m.M φ ρ (.lam A b) =
      graph (fun x => interp m.M φ (cons x ρ) b) (interp m.M φ ρ A) := by
    rw [interp_lam] at hlam ⊢; exact lamV_eq_graph hlam
  rw [hval] at hap
  have haA : interp m.M φ ρ a ∈ˢ interp m.M φ ρ A := (appliesTo_graph.mp hap).2
  refine ⟨(WellDenoted_inst0 adm m.M φ ha).mpr (hbody _ haA), ?_⟩
  rw [interp_app, interp_lam, app_lamV haA, interp_inst0]

/-- **ζ, with no certificate**: the `let` and its
reduct denote alike at every environment (`interp_zeta`), so neither
the point hypothesis nor the context is used; the reduct's invariant is
the `let`'s, through the substitution lemma. -/
theorem zeta_sound {Γ : List Expr} {T v b : Expr} :
    RedSem m φ Γ (.letE T v b) (b.inst v) := by
  intro ρ _ hw _
  rw [WellDenoted_letE] at hw
  exact ⟨(WellDenoted_inst0 adm m.M φ hw.1).mpr hw.2, interp_zeta m.M φ T v b ρ⟩

theorem delta_sound {Γ : List Expr} {c : Name} {ls : List Level} {ci : ConstInfo} {v : Expr}
    (hfind : env.find? c = some ci) (hv : ci.value? = some v)
    (hls : ls.length = ci.lparams.length) :
    RedSem m φ Γ (.const c ls) (v.instL ci.lparams ls) := by
  intro ρ _ hadm _
  obtain ⟨hw, he⟩ := m.unfold c ci v hfind hv φ ρ ls hls hadm
  exact ⟨hw, by rw [interp_const, he]⟩

end Red

/-! ## Definitional equality -/

namespace DefEq

theorem refl_sound {Γ : List Expr} {a : Expr} : DefEqSem m φ Γ a a :=
  fun _ _ _ _ _ _ => rfl

theorem symm_sound {Γ : List Expr} {a b : Expr} (h : DefEqSem m φ Γ a b) :
    DefEqSem m φ Γ b a :=
  fun ρ hs hb ha hnb hna => (h ρ hs ha hb hna hnb).symm

/-- Reduce, then continue — sound with no typing: the side is not the
point, so its reduction is. -/
theorem redL_sound {Γ : List Expr} {a a' b : Expr}
    (hr : RedSem m φ Γ a a') (h : DefEqSem m φ Γ a' b) : DefEqSem m φ Γ a b := by
  intro ρ hs ha hb hna hnb
  obtain ⟨ha', he⟩ := hr ρ hs ha hna
  exact he.trans (h ρ hs ha' hb (he ▸ hna) hnb)

theorem sort_sound [LevelOracle] {Γ : List Expr} {u v : Level} (h : LevelOracle.eq u v = true) :
    DefEqSem m φ Γ (.sort u) (.sort v) :=
  fun _ _ _ _ _ _ => by simp [eval_eq_of_oracle h]

theorem const_sound [LevelOracle] {Γ : List Expr} {c : Name} {ls ls' : List Level}
    (h : Level.eqList ls ls' = true) : DefEqSem m φ Γ (.const c ls) (.const c ls') :=
  fun _ _ _ _ _ _ => by simp [(Level.eqList_iff ls ls').mp h φ]

/-- **`∀`-congruence, with no premise beyond domains and bodies**:
a `∀`'s value is a function of its domain's and fibres' values
(`TowerLib.piV_congr`), and both are types, never the point. -/
theorem pi_sound {Γ : List Expr} {A₁ B₁ A₂ B₂ : Expr}
    (hA : DefEqSem m φ Γ A₁ A₂) (hB : DefEqSem m φ (A₂ :: Γ) B₁ B₂) :
    DefEqSem m φ Γ (.pi A₁ B₁) (.pi A₂ B₂) := by
  intro ρ hs h₁ h₂ _ _
  rw [WellDenoted_pi] at h₁ h₂
  have heA := hA ρ hs h₁.1 h₂.1 (IsTy_of_mem_typeU h₁.2.1).ne_pt
    (IsTy_of_mem_typeU h₂.2.1).ne_pt
  simp only [interp_pi]
  rw [heA]
  apply piV_congr
  intro x hx
  have hx₁ : x ∈ˢ interp m.M φ ρ A₁ := by rw [heA]; exact hx
  exact hB (cons x ρ) ((Sat_cons adm m.M φ).mpr ⟨hs, h₂.1, h₂.2.1, hx⟩) (h₁.2.2.1 x hx₁)
    (h₂.2.2.1 x hx) (h₁.2.2.2 x hx₁).ne_pt (h₂.2.2.2 x hx).ne_pt

/-- **Lambda congruence, typed**: the two bodies lie in one type
at every value of the variable — their inferred types are equal there
— so they are both the point or neither is, and where neither is the
bodies' claim makes them equal.  Neither lambda need be a graph. -/
theorem lam_sound {Γ : List Expr} {A₁ b₁ A₂ b₂ t₁ t₂ : Expr}
    (hA : DefEqSem m φ Γ A₁ A₂) (hb : DefEqSem m φ (A₂ :: Γ) b₁ b₂)
    (ht₁ : InferSem m φ (A₂ :: Γ) b₁ t₁) (ht₂ : InferSem m φ (A₂ :: Γ) b₂ t₂)
    (ht : SubTySem m φ (A₂ :: Γ) t₁ t₂) :
    DefEqSem m φ Γ (.lam A₁ b₁) (.lam A₂ b₂) := by
  intro ρ hs h₁ h₂ _ _
  rw [WellDenoted_lam] at h₁ h₂
  have heA := hA ρ hs h₁.1 h₂.1 (IsTy_of_mem_typeU h₁.2.1).ne_pt
    (IsTy_of_mem_typeU h₂.2.1).ne_pt
  simp only [interp_lam]
  rw [heA]
  apply lamV_congr
  intro x hx
  have hs' : Sat adm m.M φ (A₂ :: Γ) (cons x ρ) :=
    (Sat_cons adm m.M φ).mpr ⟨hs, h₂.1, h₂.2.1, hx⟩
  obtain ⟨hw₁, hwt₁, hT₁, hm₁⟩ := ht₁ _ hs'
  obtain ⟨hw₂, hwt₂, hT₂, hm₂⟩ := ht₂ _ hs'
  have hm₁' := ht _ hs' hwt₁ hwt₂ hT₁ hT₂ _ hm₁
  exact hT₂.eq_of_ne_pt hm₁' hm₂ (hb _ hs' hw₁ hw₂)

/-- An application that is not the point has a graph as head, whose
domain is a type holding the argument. -/
theorem app_slot {f a : Expr} {ρ : Nat → V} (hw : WellDenoted adm m.M φ ρ (.app f a))
    (hn : interp m.M φ ρ (.app f a) ≠ pt) :
    ∃ (F : V → V) (A : V), interp m.M φ ρ f = graph F A ∧ IsTy A ∧ interp m.M φ ρ a ∈ˢ A := by
  rw [WellDenoted_app] at hw
  rcases hw.2.2 with h | h
  · exact absurd h (fn_ne_pt hn)
  · exact h

/-- **Application congruence**: the two heads are equal graphs, so the
two arguments lie in one domain, which is a type — both arguments are
the point, or neither is. -/
theorem app_sound {Γ : List Expr} {f₁ a₁ f₂ a₂ : Expr}
    (hf : DefEqSem m φ Γ f₁ f₂) (ha : DefEqSem m φ Γ a₁ a₂) :
    DefEqSem m φ Γ (.app f₁ a₁) (.app f₂ a₂) := by
  intro ρ hs h₁ h₂ hn₁ hn₂
  obtain ⟨F₁, A₁, he₁, hT₁, hm₁⟩ := app_slot h₁ hn₁
  obtain ⟨F₂, A₂, he₂, -, hm₂⟩ := app_slot h₂ hn₂
  have h₁' := h₁
  have h₂' := h₂
  rw [WellDenoted_app] at h₁' h₂'
  have heF := hf ρ hs h₁'.1 h₂'.1 (fn_ne_pt hn₁) (fn_ne_pt hn₂)
  have hA : A₁ = A₂ := graph_dom_unique (he₁.symm.trans (heF.trans he₂))
  rw [← hA] at hm₂
  have heA : interp m.M φ ρ a₁ = interp m.M φ ρ a₂ := by
    rcases hT₁ with hT | hT
    · rw [eq_pt_of_mem_univ_zero hT hm₁, eq_pt_of_mem_univ_zero hT hm₂]
    · exact ha ρ hs h₁'.2.1 h₂'.2.1 (ne_pt_of_mem_strict hT hm₁) (ne_pt_of_mem_strict hT hm₂)
  simp only [interp_app]
  rw [heF, heA]

end DefEq

/-! ## Inference, and the two rules that use it -/

namespace Infer

theorem bvar_sound {Γ : List Expr} {i : Nat} {A : Expr} (h : Γ[i]? = some A) :
    InferSem m φ Γ (.bvar i) (A.liftN (i + 1)) := by
  intro ρ hs
  obtain ⟨hw, hT, hmem⟩ := Sat_get adm m.M φ hs h
  refine ⟨trivial, ?_, ?_, ?_⟩
  · rw [WellDenoted_liftN]; exact hw
  · rw [interp_liftN]; exact IsTy_of_mem_typeU hT
  · rw [interp_bvar, interp_liftN]; exact hmem

/-- A numeral level evaluates to its number under every valuation. -/
theorem typing_eval_num (φ : Name → Nat) (n : Nat) : Level.eval φ (num n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [num, Level.eval_succ, ih]

theorem sort_sound {Γ : List Expr} {u w : Level} (huw : LevelLt u w) (hw : LevelLe w (num (top (V := V)))) :
    InferSem m φ Γ (.sort u) (.sort w) := by
  intro ρ _
  have hwN := hw φ
  rw [typing_eval_num] at hwN
  have huN := Nat.lt_of_lt_of_le (huw φ) hwN
  refine ⟨Nat.le_of_lt huN, hwN, IsTy_typeU _ hwN, ?_⟩
  exact typeU_mono (Nat.succ_le_of_lt (huw φ)) hwN (typeU_mem_typeU_succ _ huN)

theorem const_sound {Γ : List Expr} {c : Name} {ls : List Level} {ci : ConstInfo}
    (hfind : env.find? c = some ci) (hls : ls.length = ci.lparams.length) (hadm : adm c (ls.map (Level.eval φ))) :
    InferSem m φ Γ (.const c ls) (ci.type.instL ci.lparams ls) := by
  intro ρ _
  exact ⟨hadm, m.type_ok c ci hfind φ ρ ls hls hadm⟩

/-- A type whose type reduces to `Sort u` is a member of `typeU u`. -/
theorem mem_typeU_of {Γ : List Expr} {A s : Expr} {u : Level} {ρ : Nat → V}
    (hA : InferSem m φ Γ A s) (hu : RedSem m φ Γ s (.sort u)) (hs : Sat adm m.M φ Γ ρ) :
    WellDenoted adm m.M φ ρ A ∧ interp m.M φ ρ A ∈ˢ typeU (Level.eval φ u) := by
  obtain ⟨hwA, hws, hTs, hmem⟩ := hA ρ hs
  obtain ⟨-, hes⟩ := hu ρ hs hws hTs.ne_pt
  rw [hes, interp_sort] at hmem
  exact ⟨hwA, hmem⟩

theorem pi_sound {Γ : List Expr} {A B s t : Expr} {u v w : Level}
    (hA : InferSem m φ Γ A s) (hu : RedSem m φ Γ s (.sort u))
    (hB : InferSem m φ (A :: Γ) B t) (hv : RedSem m φ (A :: Γ) t (.sort v))
    (hh : PiHeight (top (V := V)) u v w) :
    InferSem m φ Γ (.pi A B) (.sort w) := by
  intro ρ hs
  obtain ⟨hwA, hmemA⟩ := mem_typeU_of hA hu hs
  obtain ⟨huN, hheight⟩ := hh φ
  have htop := typeU_mono huN (Nat.le_refl _) hmemA
  have hwN : w.eval φ ≤ top (V := V) := by
    rcases hheight with ⟨_, hw⟩ | ⟨_, _, hw⟩
    · rw [hw]; exact Nat.zero_le _
    · exact hw
  have hbody : ∀ x, x ∈ˢ interp m.M φ ρ A →
      WellDenoted adm m.M φ (cons x ρ) B ∧ interp m.M φ (cons x ρ) B ∈ˢ typeU (Level.eval φ v) :=
    fun x hx => mem_typeU_of hB hv ((Sat_cons adm m.M φ).mpr ⟨hs, hwA, htop, hx⟩)
  refine ⟨?_, hwN, IsTy_typeU _ hwN, ?_⟩
  · rw [WellDenoted_pi]
    exact ⟨hwA, htop, fun x hx => (hbody x hx).1, fun x hx => IsTy_of_mem_typeU (hbody x hx).2⟩
  · rw [interp_pi, interp_sort]
    exact piV_mem_typeU hheight hmemA fun x hx => (hbody x hx).2

/-- **Lambda**: Lean's rule.  The body's type is a type (`InferSem`), which
is all `lamV_mem` asks of the fibres. -/
theorem lam_sound {Γ : List Expr} {A b s bt : Expr} {u : Level}
    (hA : InferSem m φ Γ A s) (hu : RedSem m φ Γ s (.sort u)) (huN : LevelLe u (num (top (V := V))))
    (hb : InferSem m φ (A :: Γ) b bt) :
    InferSem m φ Γ (.lam A b) (.pi A bt) := by
  intro ρ hs
  obtain ⟨hwA, hmemA⟩ := mem_typeU_of hA hu hs
  have hbound := huN φ
  rw [typing_eval_num] at hbound
  have htop := typeU_mono hbound (Nat.le_refl _) hmemA
  have hbody : ∀ x, x ∈ˢ interp m.M φ ρ A →
      WellDenoted adm m.M φ (cons x ρ) b ∧ WellDenoted adm m.M φ (cons x ρ) bt ∧
      IsTy (interp m.M φ (cons x ρ) bt) ∧
      interp m.M φ (cons x ρ) b ∈ˢ interp m.M φ (cons x ρ) bt :=
    fun x hx => hb (cons x ρ) ((Sat_cons adm m.M φ).mpr ⟨hs, hwA, htop, hx⟩)
  refine ⟨?_, ?_, by rw [interp_pi]; exact IsTy_piV, ?_⟩
  · rw [WellDenoted_lam]
    exact ⟨hwA, htop, fun x hx => (hbody x hx).1⟩
  · rw [WellDenoted_pi]
    exact ⟨hwA, htop, fun x hx => (hbody x hx).2.1, fun x hx => (hbody x hx).2.2.1⟩
  · rw [interp_lam, interp_pi]
    exact lamV_mem (mem_univ_of_mem_typeU htop) (fun x hx => (hbody x hx).2.2.2)
      fun x hx => (hbody x hx).2.2.1

theorem app_sound {Γ : List Expr} {f a tf A B ta : Expr}
    (hf : InferSem m φ Γ f tf) (hr : RedSem m φ Γ tf (.pi A B))
    (ha : InferSem m φ Γ a ta) (hd : SubTySem m φ Γ ta A) :
    InferSem m φ Γ (.app f a) (B.inst a) := by
  intro ρ hs
  obtain ⟨hwf, hwtf, hTtf, hmemf⟩ := hf ρ hs
  obtain ⟨hwpi, hepi⟩ := hr ρ hs hwtf hTtf.ne_pt
  rw [hepi, interp_pi] at hmemf
  rw [WellDenoted_pi] at hwpi
  obtain ⟨hwA, htop, hwB, hfib⟩ := hwpi
  have hTA := IsTy_of_mem_typeU htop
  obtain ⟨hwa, hwta, hTta, hmema⟩ := ha ρ hs
  have haA := hd ρ hs hwta hwA hTta hTA _ hmema
  refine ⟨?_, (WellDenoted_inst0 adm m.M φ hwa).mpr (hwB _ haA), ?_, ?_⟩
  · rw [WellDenoted_app]
    exact ⟨hwf, hwa, appliesTo_of_mem_piR hmemf hTA haA⟩
  · rw [interp_inst0]; exact hfib _ haA
  · rw [interp_app, interp_inst0]
    exact app_mem_piV hmemf haA

/-- **`let`, by substitution**: the body with the value
substituted carries the claim, and the `let` denotes what it denotes
(`interp_zeta`); its invariant is the `let`'s (`WellDenoted_letE`
against `WellDenoted_inst0`).  The type checks on the value (`hT`,
`hu`, `hv`, `hd`) are not used: `interp` reads no type, and the body
is inferred at the value itself, not at a variable of the type. -/
theorem letE_sound {Γ : List Expr} {T v b s tv B : Expr} {u : Level}
    (_hT : InferSem m φ Γ T s) (_hu : RedSem m φ Γ s (.sort u))
    (hv : InferSem m φ Γ v tv) (_hd : SubTySem m φ Γ tv T)
    (hb : InferSem m φ Γ (b.inst v) B) :
    InferSem m φ Γ (.letE T v b) B := by
  intro ρ hs
  obtain ⟨hwv, -⟩ := hv ρ hs
  obtain ⟨hwb, hwB, hTB, hmem⟩ := hb ρ hs
  refine ⟨?_, hwB, hTB, ?_⟩
  · rw [WellDenoted_letE]; exact ⟨hwv, (WellDenoted_inst0 adm m.M φ hwv).mp hwb⟩
  · rw [interp_zeta]; exact hmem

end Infer

namespace DefEq

/-- Expanding a function at its domain preserves its value and gives a
well-denoted lambda whose body lies in the corresponding fibre. -/
theorem equality_eta_expand {ρ : Nat → V} {A b : Expr} {B : V → V}
    (hwA : WellDenoted adm m.M φ ρ A) (hA : interp m.M φ ρ A ∈ˢ typeU (top (V := V)))
    (hwb : WellDenoted adm m.M φ ρ b)
    (hm : interp m.M φ ρ b ∈ˢ piV (interp m.M φ ρ A) B)
    (hB : ∀ x, x ∈ˢ interp m.M φ ρ A → IsTy (B x)) :
    WellDenoted adm m.M φ ρ (.lam A (.app (b.liftN 1) (.bvar 0))) ∧
    interp m.M φ ρ (.lam A (.app (b.liftN 1) (.bvar 0))) = interp m.M φ ρ b ∧
    ∀ x, x ∈ˢ interp m.M φ ρ A →
      interp m.M φ (cons x ρ) (.app (b.liftN 1) (.bvar 0)) ∈ˢ B x := by
  have hsh : ∀ x, shiftE 1 0 (cons x ρ) = ρ := by
    intro x
    exact (shiftE_succ_cons x 0 ρ).trans (shiftE_zero_zero ρ)
  have hlift : ∀ x, interp m.M φ (cons x ρ) (b.liftN 1) = interp m.M φ ρ b := by
    intro x
    rw [interp_liftN, hsh]
  refine ⟨?_, ?_, ?_⟩
  · rw [WellDenoted_lam]
    refine ⟨hwA, hA, ?_⟩
    intro x hx
    rw [WellDenoted_app, WellDenoted_liftN, hsh, interp_bvar, cons_zero, hlift]
    exact ⟨hwb, trivial, appliesTo_of_mem_piR hm (IsTy_of_mem_typeU hA) hx⟩
  · simp only [interp_lam, interp_app, interp_bvar, cons_zero, hlift]
    exact lamV_eta hm hB
  · intro x hx
    rw [interp_app, interp_bvar, cons_zero, hlift]
    exact app_mem_piV hm hx

/-- In either direction of inclusion, both bodies belong to the larger
type at every argument, so their conditional comparison gives equality. -/
theorem equality_eta {Γ : List Expr} {A₁ b₁ b tb A₂ B t₁ : Expr}
    (htb : ∀ ρ, Sat adm m.M φ Γ ρ → WellDenoted adm m.M φ ρ b → interp m.M φ ρ b ≠ pt →
      WellDenoted adm m.M φ ρ tb ∧ IsTy (interp m.M φ ρ tb) ∧
        interp m.M φ ρ b ∈ˢ interp m.M φ ρ tb)
    (hr : RedSem m φ Γ tb (.pi A₂ B))
    (hA : DefEqSem m φ Γ A₂ A₁)
    (hbody : DefEqSem m φ (A₁ :: Γ) b₁ (.app (b.liftN 1) (.bvar 0)))
    (ht₁ : InferSem m φ (A₁ :: Γ) b₁ t₁)
    (htB : SubTySem m φ (A₁ :: Γ) t₁ B ∨ SubTySem m φ (A₁ :: Γ) B t₁) :
    DefEqSem m φ Γ (.lam A₁ b₁) b := by
  intro ρ hs hlam hwb _ hnb
  obtain ⟨hwtb, hTtb, hmemb⟩ := htb ρ hs hwb hnb
  obtain ⟨hwpi, hepi⟩ := hr ρ hs hwtb hTtb.ne_pt
  rw [hepi, interp_pi] at hmemb
  rw [WellDenoted_pi] at hwpi
  rw [WellDenoted_lam] at hlam
  have heA := hA ρ hs hwpi.1 hlam.1 (IsTy_of_mem_typeU hwpi.2.1).ne_pt
    (IsTy_of_mem_typeU hlam.2.1).ne_pt
  rw [heA] at hmemb hwpi
  obtain ⟨hwexp, he, hmem⟩ := equality_eta_expand hlam.1 hlam.2.1 hwb hmemb hwpi.2.2.2
  rw [WellDenoted_lam] at hwexp
  refine Eq.trans ?_ he
  simp only [interp_lam]
  apply lamV_congr
  intro x hx
  have hs' : Sat adm m.M φ (A₁ :: Γ) (cons x ρ) :=
    (Sat_cons adm m.M φ).mpr ⟨hs, hlam.1, hlam.2.1, hx⟩
  obtain ⟨hwb₁, hwt₁, hT₁, hm₁⟩ := ht₁ _ hs'
  have hwB := hwpi.2.2.1 x hx
  have hTB := hwpi.2.2.2 x hx
  have heq := hbody _ hs' hwb₁ (hwexp.2.2 x hx)
  rcases htB with h | h
  · exact hTB.eq_of_ne_pt (h _ hs' hwt₁ hwB hT₁ hTB _ hm₁) (hmem x hx) heq
  · exact hT₁.eq_of_ne_pt hm₁ (h _ hs' hwB hwt₁ hTB hT₁ _ (hmem x hx)) heq

/-- **η, typed**: at every value of the variable the lambda's
body and `b` applied lie in one type — the body's inferred type is the
`∀`'s fibre — so they are both the point or neither is, and where
neither is the body's claim makes them equal; a member of a function space is
the abstraction of its applications (`TowerLib.lamV_eta`). -/
theorem eta_sound {Γ : List Expr} {A₁ b₁ b tb A₂ B t₁ : Expr}
    (htb : ∀ ρ, Sat adm m.M φ Γ ρ → WellDenoted adm m.M φ ρ b → interp m.M φ ρ b ≠ pt →
      WellDenoted adm m.M φ ρ tb ∧ IsTy (interp m.M φ ρ tb) ∧
        interp m.M φ ρ b ∈ˢ interp m.M φ ρ tb)
    (hr : RedSem m φ Γ tb (.pi A₂ B))
    (hA : DefEqSem m φ Γ A₂ A₁)
    (hbody : DefEqSem m φ (A₁ :: Γ) b₁ (.app (b.liftN 1) (.bvar 0)))
    (ht₁ : InferSem m φ (A₁ :: Γ) b₁ t₁) (htB : SubTySem m φ (A₁ :: Γ) t₁ B) :
    DefEqSem m φ Γ (.lam A₁ b₁) b := by
  exact equality_eta htb hr hA hbody ht₁ (Or.inl htB)

/-- **η, typed the other way round** (new): the fibre is a part of the body's inferred type. -/
theorem eta_rev_sound {Γ : List Expr} {A₁ b₁ b tb A₂ B t₁ : Expr}
    (htb : ∀ ρ, Sat adm m.M φ Γ ρ → WellDenoted adm m.M φ ρ b → interp m.M φ ρ b ≠ pt →
      WellDenoted adm m.M φ ρ tb ∧ IsTy (interp m.M φ ρ tb) ∧
        interp m.M φ ρ b ∈ˢ interp m.M φ ρ tb)
    (hr : RedSem m φ Γ tb (.pi A₂ B))
    (hA : DefEqSem m φ Γ A₂ A₁)
    (hbody : DefEqSem m φ (A₁ :: Γ) b₁ (.app (b.liftN 1) (.bvar 0)))
    (ht₁ : InferSem m φ (A₁ :: Γ) b₁ t₁) (htB : SubTySem m φ (A₁ :: Γ) B t₁) :
    DefEqSem m φ Γ (.lam A₁ b₁) b := by
  exact equality_eta htb hr hA hbody ht₁ (Or.inr htB)

/-- An abstraction that is not the point has a body value that is not. -/
theorem exists_ne_pt_of_lamV {A : V} {F : V → V} (h : lamV A F ≠ pt) :
    ∃ x, x ∈ˢ A ∧ F x ≠ pt :=
  Classical.byContradiction fun hne => h (lamV_eq_pt fun x hx =>
    Classical.byContradiction fun hx' => hne ⟨x, hx, hx'⟩)

/-- **λ-congruence over a propositional domain, untyped** (task #345):
the domain has at most one member, so a λ that is not the point has
its one body value not the point, on both sides, and there the
bodies' claim applies. -/
theorem lamProp_sound [LevelOracle] {Γ : List Expr} {A₁ b₁ A₂ b₂ s : Expr} {u : Level}
    (hA : DefEqSem m φ Γ A₁ A₂) (hb : DefEqSem m φ (A₂ :: Γ) b₁ b₂)
    (hs : InferSem m φ Γ A₂ s) (hu : RedSem m φ Γ s (.sort u))
    (hu0 : LevelOracle.eq u .zero = true) :
    DefEqSem m φ Γ (.lam A₁ b₁) (.lam A₂ b₂) := by
  intro ρ hsat h₁ h₂ hn₁ hn₂
  obtain ⟨-, hmemT⟩ := Infer.mem_typeU_of hs hu hsat
  rw [eval_eq_of_oracle hu0, Level.eval_zero, mem_typeU_zero] at hmemT
  rw [WellDenoted_lam] at h₁ h₂
  have heA := hA ρ hsat h₁.1 h₂.1 (IsTy_of_mem_typeU h₁.2.1).ne_pt (IsTy_of_mem_typeU h₂.2.1).ne_pt
  simp only [interp_lam] at hn₁ hn₂ ⊢
  rw [heA] at hn₁ ⊢
  apply lamV_congr
  intro x hx
  have hone : ∀ {F : V → V}, lamV (interp m.M φ ρ A₂) F ≠ pt → F x ≠ pt := by
    intro F hF
    obtain ⟨y, hy, hFy⟩ := exists_ne_pt_of_lamV hF
    obtain rfl : y = x := (eq_pt_of_mem_univ_zero hmemT hy).trans
      (eq_pt_of_mem_univ_zero hmemT hx).symm
    exact hFy
  have hx₁ : x ∈ˢ interp m.M φ ρ A₁ := by rw [heA]; exact hx
  exact hb (cons x ρ) ((Sat_cons adm m.M φ).mpr ⟨hsat, h₂.1, h₂.2.1, hx⟩) (h₁.2.2 x hx₁)
    (h₂.2.2 x hx) (hone hn₁) (hone hn₂)

/-- **η over a propositional domain, untyped** (task #345): the λ and
`b` (the abstraction of its applications, `TowerLib.lamV_eta`) are not
the point, so their one body value is not, and the body's claim
applies there. -/
theorem etaProp_sound [LevelOracle] {Γ : List Expr} {A₁ b₁ b tb A₂ B s : Expr} {u : Level}
    (htb : InferSem m φ Γ b tb) (hr : RedSem m φ Γ tb (.pi A₂ B))
    (hA : DefEqSem m φ Γ A₂ A₁)
    (hbody : DefEqSem m φ (A₁ :: Γ) b₁ (.app (b.liftN 1) (.bvar 0)))
    (hs : InferSem m φ Γ A₁ s) (hu : RedSem m φ Γ s (.sort u))
    (hu0 : LevelOracle.eq u .zero = true) :
    DefEqSem m φ Γ (.lam A₁ b₁) b := by
  intro ρ hsat hlam hwb hn₁ hn₂
  obtain ⟨-, hwtb, hTtb, hmemb⟩ := htb ρ hsat
  obtain ⟨hwpi, hepi⟩ := hr ρ hsat hwtb hTtb.ne_pt
  rw [hepi, interp_pi] at hmemb
  rw [WellDenoted_pi] at hwpi
  have hw := hlam
  rw [WellDenoted_lam] at hw
  have heA := hA ρ hsat hwpi.1 hw.1 (IsTy_of_mem_typeU hwpi.2.1).ne_pt
    (IsTy_of_mem_typeU hw.2.1).ne_pt
  rw [heA] at hmemb hwpi
  obtain ⟨hwexp, he, -⟩ := equality_eta_expand hw.1 hw.2.1 hwb hmemb hwpi.2.2.2
  exact (lamProp_sound refl_sound hbody hs hu hu0 ρ hsat hlam hwexp hn₁
    (by rw [he]; exact hn₂)).trans he

/-- **λ-congruence of two constant bodies, untyped** (task #345): each
body's value is the same at every value of the variable; a λ that is
not the point has it not the point. -/
theorem lamConst_sound {Γ : List Expr} {A₁ b₁ A₂ b₂ : Expr}
    (hA : DefEqSem m φ Γ A₁ A₂) (hb : DefEqSem m φ (A₂ :: Γ) b₁ b₂)
    (hc₁ : b₁.usesVar 0 = false) (hc₂ : b₂.usesVar 0 = false) :
    DefEqSem m φ Γ (.lam A₁ b₁) (.lam A₂ b₂) := by
  intro ρ hsat h₁ h₂ hn₁ hn₂
  rw [WellDenoted_lam] at h₁ h₂
  have heA := hA ρ hsat h₁.1 h₂.1 (IsTy_of_mem_typeU h₁.2.1).ne_pt (IsTy_of_mem_typeU h₂.2.1).ne_pt
  simp only [interp_lam] at hn₁ hn₂ ⊢
  rw [heA] at hn₁ ⊢
  have hcst : ∀ {b : Expr}, b.usesVar 0 = false → ∀ x y : V,
      interp m.M φ (cons x ρ) b = interp m.M φ (cons y ρ) b := by
    intro b hc x y
    apply interp_usesVar
    intro i hi
    cases i with
    | zero => rw [hc] at hi; exact absurd hi Bool.false_ne_true
    | succ i => rfl
  obtain ⟨x₁, hx₁, hF₁⟩ := exists_ne_pt_of_lamV hn₁
  obtain ⟨x₂, -, hF₂⟩ := exists_ne_pt_of_lamV hn₂
  apply lamV_congr
  intro x _
  rw [hcst hc₁ x x₁, hcst hc₂ x x₁]
  have hx₁' : x₁ ∈ˢ interp m.M φ ρ A₁ := by rw [heA]; exact hx₁
  exact hb (cons x₁ ρ) ((Sat_cons adm m.M φ).mpr ⟨hsat, h₂.1, h₂.2.1, hx₁⟩) (h₁.2.2 x₁ hx₁')
    (h₂.2.2 x₁ hx₁) hF₁ (by rw [hcst hc₂ x₁ x₂]; exact hF₂)

/-- **Application congruence at the head's type** (task #345): the
heads are equal graphs whose domain is the denotation of `S`, the
domain of the head's type; both arguments lie in it, and the
comparison at `S` makes them equal. -/
theorem appIn_sound {Γ : List Expr} {f₁ a₁ f₂ a₂ tf S B : Expr}
    (hf : DefEqSem m φ Γ f₁ f₂) (hI : InferSem m φ Γ f₁ tf) (hr : RedSem m φ Γ tf (.pi S B))
    (ha : DefEqInSem m φ Γ S a₁ a₂) :
    DefEqSem m φ Γ (.app f₁ a₁) (.app f₂ a₂) := by
  intro ρ hs h₁ h₂ hn₁ hn₂
  obtain ⟨F₁, A₁', he₁, -, hm₁⟩ := app_slot h₁ hn₁
  obtain ⟨F₂, A₂', he₂, -, hm₂⟩ := app_slot h₂ hn₂
  have h₁' := h₁
  have h₂' := h₂
  rw [WellDenoted_app] at h₁' h₂'
  have heF := hf ρ hs h₁'.1 h₂'.1 (fn_ne_pt hn₁) (fn_ne_pt hn₂)
  obtain ⟨-, hwtf, hTtf, hmf⟩ := hI ρ hs
  obtain ⟨hwpi, hetf⟩ := hr ρ hs hwtf hTtf.ne_pt
  rw [hetf, interp_pi] at hmf
  have hfS := mem_piSet_of_mem_piV hmf (fn_ne_pt hn₁)
  have hA₁ : A₁' = interp m.M φ ρ S :=
    graph_dom_unique (he₁.symm.trans (graph_app_eq hfS).symm)
  have hA₂ : A₂' = interp m.M φ ρ S :=
    graph_dom_unique (he₂.symm.trans (heF.symm.trans (graph_app_eq hfS).symm))
  rw [WellDenoted_pi] at hwpi
  have heA := ha ρ hs hwpi.1 (IsTy_of_mem_typeU hwpi.2.1) h₁'.2.1 h₂'.2.1 (hA₁ ▸ hm₁) (hA₂ ▸ hm₂)
  simp only [interp_app]
  rw [heF, heA]

/-- **Proof irrelevance claims nothing**: a side whose type's sort is
`Prop` is the point, and the claim is about sides that are not. -/
theorem proofIrrel_sound [LevelOracle] {Γ : List Expr} {a ta tta b : Expr} {u : Level}
    (hta : InferSem m φ Γ a ta) (htta : InferSem m φ Γ ta tta)
    (hu : RedSem m φ Γ tta (.sort u)) (hu0 : LevelOracle.eq u .zero = true) :
    DefEqSem m φ Γ a b := by
  intro ρ hs _ _ hna _
  obtain ⟨-, hmemT⟩ := Infer.mem_typeU_of htta hu hs
  obtain ⟨-, -, -, hmem⟩ := hta ρ hs
  rw [eval_eq_of_oracle hu0, Level.eval_zero, mem_typeU_zero] at hmemT
  exact absurd (eq_pt_of_mem_univ_zero hmemT hmem) hna

end DefEq


/-! ## Comparison at a known type (task #345) -/

namespace DefEqIn

theorem of_sound {Γ : List Expr} {T a b : Expr} (h : DefEqSem m φ Γ a b) :
    DefEqInSem m φ Γ T a b :=
  fun ρ hs _ hT ha hb hma hmb => hT.eq_of_ne_pt hma hmb (h ρ hs ha hb)

theorem symm_sound {Γ : List Expr} {T a b : Expr} (h : DefEqInSem m φ Γ T a b) :
    DefEqInSem m φ Γ T b a :=
  fun ρ hs hwT hT hb ha hmb hma => (h ρ hs hwT hT ha hb hma hmb).symm

/-- A λ that is not the point, in a function space, is the graph of its
body over the function space's domain. -/
theorem lam_in_piV {ρ : Nat → V} {A b : Expr} {D : V} {E : V → V}
    (hm : interp m.M φ ρ (.lam A b) ∈ˢ piV D E)
    (hn : interp m.M φ ρ (.lam A b) ≠ pt) :
    interp m.M φ ρ A = D ∧ interp m.M φ ρ (.lam A b) ∈ˢ piSet D E := by
  have hS := mem_piSet_of_mem_piV hm hn
  refine ⟨?_, hS⟩
  rw [interp_lam] at hn hS
  exact graph_dom_unique ((lamV_eq_graph hn).symm.trans (graph_app_eq hS).symm)

/-- **λ-congruence at a `∀`**: no inference, no domain comparison.  Both
λs lie in one type, so both are the point or neither is; two that are
not are graphs over the `∀`'s domain, whose body values lie in its
fibres, where the bodies' claim at the `∀`'s body applies. -/
theorem lam_sound {Γ : List Expr} {T D E A₁ b₁ A₂ b₂ : Expr}
    (hr : RedSem m φ Γ T (.pi D E)) (hb : DefEqInSem m φ (A₂ :: Γ) E b₁ b₂) :
    DefEqInSem m φ Γ T (.lam A₁ b₁) (.lam A₂ b₂) := by
  intro ρ hs hwT hT h₁ h₂ hm₁ hm₂
  refine hT.eq_of_ne_pt hm₁ hm₂ fun hn₁ hn₂ => ?_
  obtain ⟨hwpi, heT⟩ := hr ρ hs hwT hT.ne_pt
  rw [heT, interp_pi] at hm₁ hm₂
  rw [WellDenoted_pi] at hwpi
  obtain ⟨hD₁, hS₁⟩ := lam_in_piV hm₁ hn₁
  obtain ⟨hD₂, hS₂⟩ := lam_in_piV hm₂ hn₂
  have h₁' := h₁
  have h₂' := h₂
  rw [WellDenoted_lam] at h₁' h₂'
  have hval : ∀ {A b : Expr}, interp m.M φ ρ (.lam A b) ≠ pt → ∀ x, x ∈ˢ interp m.M φ ρ A →
      interp m.M φ (cons x ρ) b = TowerLib.app (interp m.M φ ρ (.lam A b)) x := by
    intro A b hn x hx
    rw [interp_lam] at hn ⊢
    rw [lamV_eq_graph hn, app_graph hx]
  simp only [interp_lam] at hn₁ hn₂ ⊢
  rw [hD₁, hD₂]
  apply lamV_congr
  intro x hx
  have hx₁ : x ∈ˢ interp m.M φ ρ A₁ := by rw [hD₁]; exact hx
  have hx₂ : x ∈ˢ interp m.M φ ρ A₂ := by rw [hD₂]; exact hx
  refine hb (cons x ρ) ((Sat_cons adm m.M φ).mpr ⟨hs, h₂'.1, h₂'.2.1, hx₂⟩) (hwpi.2.2.1 x hx)
    (hwpi.2.2.2 x hx) (h₁'.2.2 x hx₁) (h₂'.2.2 x hx₂) ?_ ?_
  · rw [hval (by rw [interp_lam]; exact hn₁) x hx₁]; exact app_mem_piSet hS₁ hx
  · rw [hval (by rw [interp_lam]; exact hn₂) x hx₂]; exact app_mem_piSet hS₂ hx

/-- **η at a `∀`**: no inference of `b`'s type, no domain comparison;
`b` is the abstraction of its applications (`TowerLib.lamV_eta`). -/
theorem eta_sound {Γ : List Expr} {T D E A₁ b₁ b : Expr}
    (hr : RedSem m φ Γ T (.pi D E))
    (hb : DefEqInSem m φ (A₁ :: Γ) E b₁ (.app (b.liftN 1) (.bvar 0))) :
    DefEqInSem m φ Γ T (.lam A₁ b₁) b := by
  intro ρ hs hwT hT h₁ hwb hm₁ hmb
  refine hT.eq_of_ne_pt hm₁ hmb fun hn₁ _ => ?_
  obtain ⟨hwpi, heT⟩ := hr ρ hs hwT hT.ne_pt
  have hm := hm₁
  rw [heT, interp_pi] at hm hmb
  rw [WellDenoted_pi] at hwpi
  obtain ⟨hD, -⟩ := lam_in_piV hm hn₁
  have hw := h₁
  rw [WellDenoted_lam] at hw
  rw [← hD] at hmb hwpi
  obtain ⟨hwexp, he, -⟩ := DefEq.equality_eta_expand hw.1 hw.2.1 hwb hmb hwpi.2.2.2
  refine (lam_sound hr hb ρ hs hwT hT h₁ hwexp hm₁ ?_).trans he
  rw [he, heT, interp_pi, ← hD]
  exact hmb

end DefEqIn

/-! ## λ-telescopes typed at the innermost level (task #349) -/

namespace DefEqLams

/-- Syntactically equal sides denote alike. -/
theorem refl_sound {Γ : List Expr} {a : Expr} : LamsSem m φ Γ a a :=
  fun _ _ _ _ => rfl

/-- **The innermost level**: `DefEq.lam`'s premises give an
unconditional equality.  The bodies lie in one type at every value of
the variable, so they are both the point or neither, and where neither
is the bodies' claim makes them equal; no side need be off the point. -/
theorem inner_sound {Γ : List Expr} {A₁ b₁ A₂ b₂ t₁ t₂ : Expr}
    (hA : DefEqSem m φ Γ A₁ A₂) (hb : DefEqSem m φ (A₂ :: Γ) b₁ b₂)
    (ht₁ : InferSem m φ (A₂ :: Γ) b₁ t₁) (ht₂ : InferSem m φ (A₂ :: Γ) b₂ t₂)
    (ht : SubTySem m φ (A₂ :: Γ) t₁ t₂) :
    LamsSem m φ Γ (.lam A₁ b₁) (.lam A₂ b₂) := by
  intro ρ hs h₁ h₂
  rw [WellDenoted_lam] at h₁ h₂
  have heA := hA ρ hs h₁.1 h₂.1 (IsTy_of_mem_typeU h₁.2.1).ne_pt (IsTy_of_mem_typeU h₂.2.1).ne_pt
  simp only [interp_lam]
  rw [heA]
  apply lamV_congr
  intro x hx
  have hs' : Sat adm m.M φ (A₂ :: Γ) (cons x ρ) := (Sat_cons adm m.M φ).mpr ⟨hs, h₂.1, h₂.2.1, hx⟩
  obtain ⟨hw₁, hwt₁, hT₁, hm₁⟩ := ht₁ _ hs'
  obtain ⟨hw₂, hwt₂, hT₂, hm₂⟩ := ht₂ _ hs'
  have hm₁' := ht _ hs' hwt₁ hwt₂ hT₁ hT₂ _ hm₁
  exact hT₂.eq_of_ne_pt hm₁' hm₂ (hb _ hs' hw₁ hw₂)

/-- **An outer level needs no type**: the bodies are equal
at every value of the variable, unconditionally, so the lambdas are; the
domains are types, never the point, so their conditional claim
applies.  This is why the type comparison is owed only at the
innermost level of a lambda telescope pair. -/
theorem outer_sound {Γ : List Expr} {A₁ b₁ A₂ b₂ : Expr}
    (hA : DefEqSem m φ Γ A₁ A₂) (hb : LamsSem m φ (A₂ :: Γ) b₁ b₂) :
    LamsSem m φ Γ (.lam A₁ b₁) (.lam A₂ b₂) := by
  intro ρ hs h₁ h₂
  rw [WellDenoted_lam] at h₁ h₂
  have heA := hA ρ hs h₁.1 h₂.1 (IsTy_of_mem_typeU h₁.2.1).ne_pt (IsTy_of_mem_typeU h₂.2.1).ne_pt
  simp only [interp_lam]
  rw [heA]
  apply lamV_congr
  intro x hx
  have hx₁ : x ∈ˢ interp m.M φ ρ A₁ := by rw [heA]; exact hx
  exact hb (cons x ρ) ((Sat_cons adm m.M φ).mpr ⟨hs, h₂.1, h₂.2.1, hx⟩) (h₁.2.2 x hx₁)
    (h₂.2.2 x hx)

end DefEqLams

/-- The telescope relation's unconditional claim gives `DefEq`'s. -/
theorem DefEq.lams_sound {Γ : List Expr} {a b : Expr} (h : LamsSem m φ Γ a b) :
    DefEqSem m φ Γ a b :=
  fun ρ hs ha hb _ _ => h ρ hs ha hb

/-! ## Inclusion of types (new) -/

namespace SubTy

theorem of_sound {Γ : List Expr} {a b : Expr} (h : DefEqSem m φ Γ a b) : SubTySem m φ Γ a b := by
  intro ρ hs ha hb hTa hTb x hx
  rw [← h ρ hs ha hb hTa.ne_pt hTb.ne_pt]
  exact hx

/-- The sorts of the tower are cumulative (`typeU_mono`); a well-denoted sort is within `top`. -/
theorem sort_sound {Γ : List Expr} {u v : Level} (h : LevelLe u v) : SubTySem m φ Γ (.sort u) (.sort v) := by
  intro ρ _ _ hv _ _ x hx
  rw [WellDenoted_sort] at hv
  rw [interp_sort] at hx ⊢
  exact typeU_mono (h φ) hv hx

theorem redL_sound {Γ : List Expr} {a a' b : Expr} (h : RedSem m φ Γ a a') (hb : SubTySem m φ Γ a' b) : SubTySem m φ Γ a b := by
  intro ρ hs ha hb' hTa hTb
  obtain ⟨ha', he⟩ := h ρ hs ha hTa.ne_pt
  rw [he] at hTa ⊢
  exact hb ρ hs ha' hb' hTa hTb

theorem redR_sound {Γ : List Expr} {a b b' : Expr} (h : RedSem m φ Γ b b') (hb : SubTySem m φ Γ a b') : SubTySem m φ Γ a b := by
  intro ρ hs ha hw hTa hTb
  obtain ⟨hw', he⟩ := h ρ hs hw hTb.ne_pt
  rw [he] at hTb ⊢
  exact hb ρ hs ha hw' hTa hTb

/-- Function spaces grow with their fibres (`piV_mono`), the domain being small because the function type is well-denoted. -/
theorem pi_sound {Γ : List Expr} {A₁ B₁ A₂ B₂ : Expr} (hA : DefEqSem m φ Γ A₁ A₂) (hB : SubTySem m φ (A₂ :: Γ) B₁ B₂) :
    SubTySem m φ Γ (.pi A₁ B₁) (.pi A₂ B₂) := by
  intro ρ hs h₁ h₂ _ _ f hf
  rw [WellDenoted_pi] at h₁ h₂
  have heA := hA ρ hs h₁.1 h₂.1 (IsTy_of_mem_typeU h₁.2.1).ne_pt (IsTy_of_mem_typeU h₂.2.1).ne_pt
  rw [interp_pi, heA] at hf
  rw [interp_pi]
  rw [heA] at h₁
  refine piV_mono (mem_univ_of_mem_typeU h₂.2.1) h₁.2.2.2 h₂.2.2.2 ?_ hf
  intro x hx
  exact hB (cons x ρ) ((Sat_cons adm m.M φ).mpr ⟨hs, h₂.1, h₂.2.1, hx⟩)
    (h₁.2.2.1 x hx) (h₂.2.2.1 x hx) (h₁.2.2.2 x hx) (h₂.2.2.2 x hx)

end SubTy

end FiniteTower
