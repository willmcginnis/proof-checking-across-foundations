/-
SPDX-License-Identifier: Apache-2.0
Part of zf-wider 0.3.0. New.
-/
import ZfWider.Fam

/-!
# The list of families with one bound: kept by an installation, and grown after one

`OneLaw H m`: each family of the list `one` has, at every list of level values, one member of its sort's stage that includes all its fibres.

* It is kept when constants are stored that are not on the list (`OneLaw.of_agree`), and nothing is asked of the empty list;
* after a block all of whose fields are proofs, its family may go on the list (`IndSpec.oneLaw_grow`): one set of the stage holds every fibre at all parameters
  together (`proof_fields`);
* the condition is kept when the list grows (`shape_mono`, `envShape_grow`).
-/

namespace ZfStages.Wider
open Fragment
open ZfStages ZfStages.SetLib ZfStages.IndLib

universe u

variable {V : Type u} [IndLib V] {H : Heads}

/-- The law is kept by a model that agrees on the old constants, where the new ones are not on the list. -/
theorem OneLaw.of_agree {E E' : Env} {m : EnvModel V E} {m' : EnvModel V E'} (h : OneLaw H m)
    (hag : ∀ c, (E.find? c).isSome → ∀ ls, m'.M c ls = m.M c ls)
    (hnew : ∀ c ci n, E'.find? c = some ci → H.one c n = true → E.find? c = some ci) : OneLaw H m' := by
  intro c ci n w hf ho hp hc φ ls hls
  have hf' := hnew c ci n hf ho
  rw [hag c (by rw [hf']; rfl)]
  exact h c ci n w hf' ho hp hc φ ls hls

/-! ## The condition is kept when the list grows -/

/-- `H'` has the same propositions and at least the families of `H`. -/
def Heads.Le (H H' : Heads) : Prop := H.prop = H'.prop ∧ ∀ c n, H.one c n = true → H'.one c n = true

theorem Heads.le_refl (H : Heads) : H.Le H := ⟨rfl, fun _ _ h => h⟩
theorem Heads.Le.trans {H H' H'' : Heads} (h : H.Le H') (h' : H'.Le H'') : H.Le H'' := ⟨h.1.trans h'.1, fun c n h1 => h'.2 c n (h.2 c n h1)⟩

theorem headed_mono {p p' : Name → Nat → Bool} (h : ∀ c n, p c n = true → p' c n = true) :
    ∀ (e : Expr) (n : Nat), headed p e n = true → headed p' e n = true
  | .const _ _, _, he => h _ _ he
  | .app f _, n, he => headed_mono h f (n + 1) he
  | .bvar _, _, he => by cases he
  | .sort _, _, he => by cases he
  | .lam _ _, _, he => by cases he
  | .pi _ _, _, he => by cases he
  | .letE _ _ _, _, he => by cases he

theorem isProp_eq {H' : Heads} (h : H.Le H') : ∀ e : Expr, isProp H e = isProp H' e
  | .pi _ B => isProp_eq h B
  | .const _ _ | .app _ _ | .bvar _ | .sort _ | .lam _ _ | .letE _ _ _ => by simp only [isProp, h.1]

theorem oneBound_mono {H' : Heads} (h : H.Le H') : ∀ (e : Expr) (D : List Bool), oneBound H e D = true → oneBound H' e D = true
  | .pi A B, D, he => by
    simp only [oneBound, Bool.or_eq_true, Bool.and_eq_true] at he ⊢
    rw [← isProp_eq h A, ← isProp_eq h B]
    exact he.imp id fun ⟨h1, h2⟩ => ⟨h1, oneBound_mono h B _ h2⟩
  | .const _ _, D, he | .app _ _, D, he | .bvar _, D, he | .sort _, D, he | .lam _ _, D, he | .letE _ _ _, D, he => by
    simp only [oneBound, Bool.or_eq_true] at he ⊢
    rw [← h.1]
    exact he.imp id (headed_mono h.2 _ _)

theorem shape_mono {H' : Heads} (h : H.Le H') : ∀ {e : Expr} {t : Bool}, Shape H e t → Shape H' e t
  | .bvar _, _, _ => trivial
  | .sort _, _, _ => trivial
  | .const _ _, _, _ => trivial
  | .app _ _, _, he => ⟨shape_mono h he.1, shape_mono h he.2⟩
  | .lam _ _, _, he => ⟨shape_mono h he.1, shape_mono h he.2⟩
  | .pi _ _, true, he => ⟨shape_mono h he.1, shape_mono h he.2⟩
  | .pi A B, false, he => ⟨shape_mono h he.1, shape_mono h he.2.1, by
      rw [← isProp_eq h A]
      exact he.2.2.imp id (oneBound_mono h B _)⟩
  | .letE _ _ _, _, he => ⟨shape_mono h he.1, shape_mono h he.2.1, shape_mono h he.2.2⟩

theorem ciShape_mono {H' : Heads} (h : H.Le H') {ci : ConstInfo} (hc : CIShape H ci) : CIShape H' ci := by
  refine ⟨shape_mono h hc.1, ?_⟩
  have h2 := hc.2
  revert h2
  cases ci.kind <;> simp only [KindShape] <;> intro h2
  · exact shape_mono h h2
  all_goals first | trivial | exact fun rl hrl => ⟨shape_mono h (h2 rl hrl).1, (h2 rl hrl).2⟩

theorem Heads.le_addOne (H : Heads) (c : Name) (n : Nat) : H.Le (H.addOne c n) :=
  ⟨rfl, fun _ _ h => by simp [Heads.addOne, h]⟩

/-! ## The former's type -/

theorem piCount_mkPis (u : Level) : ∀ Γ : List Expr, (Expr.mkPis Γ (.sort u)).piCount = Γ.length := by
  have key : ∀ (Γ : List Expr) (b : Expr), (Expr.mkPis Γ b).piCount = Γ.length + b.piCount := by
    intro Γ
    induction Γ with
    | nil => intro b; simp [Expr.mkPis]
    | cons A Γ ih => intro b; rw [Expr.mkPis_cons, ih]; simp [Expr.piCount]; omega
  intro Γ
  rw [key]; rfl

theorem piConcl_mkPis (u : Level) : ∀ Γ : List Expr, (Expr.mkPis Γ (.sort u)).piConcl = .sort u := by
  have key : ∀ (Γ : List Expr) (b : Expr), (Expr.mkPis Γ b).piConcl = b.piConcl := by
    intro Γ
    induction Γ with
    | nil => intro b; rfl
    | cons A Γ ih => intro b; rw [Expr.mkPis_cons, ih]; rfl
  intro Γ
  rw [key]; rfl

/-- The environment keeps the condition when an installed family goes on the list. -/
theorem envShape_grow {E : Env} {S : IndSpec} (hE : EnvShape H E) (hS : E.find? S.name = some S.indInfo) :
    EnvShape (H.addOne S.name (S.nP + S.nI)) E := by
  refine ⟨fun c ci hf => ciShape_mono (H.le_addOne _ _) (hE.1 c ci hf), fun c ci n hf => ⟨(hE.2 c ci n hf).1, fun h1 => ?_⟩⟩
  simp only [Heads.addOne, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
  rcases h1 with ⟨rfl, rfl⟩ | h1
  · rw [hS] at hf
    cases hf
    refine ⟨?_, S.sort, ?_⟩
    · show (Expr.mkPis (S.indices ++ S.params) (.sort S.sort)).piCount = _
      rw [piCount_mkPis, List.length_append]
      unfold IndSpec.nP IndSpec.nI
      omega
    · exact piConcl_mkPis _ _
  · exact (hE.2 c ci n hf).2 h1

end ZfStages.Wider
