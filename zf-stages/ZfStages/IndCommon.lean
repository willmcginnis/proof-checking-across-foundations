/-
SPDX-License-Identifier: Apache-2.0
Copied from con-leche (github.com/leanprover/con-leche), whitepaper/Fragment/IndCommon.lean at commit
4d3983423b57b7aa127118e1677517e5b40b959e,
Apache License 2.0, a copy in zf-stages/LICENSE-con-leche;
by way of bounded-fragment 0.1.0 (bounded-fragment/BoundedFragment/IndCommon.lean); part of zf-stages 0.1.0.
CHANGED: classic file in namespace ZfStages, over the stage interface; class-free names are imported from the
unchanged `Fragment.IndCommon`. What reads a nested block's container is not copied (`classArgsV`, `classSet`,
`memberIdx`, `psK`): every block is plain here (`Shape.lean`). New: `IndSpec.ctorVal_mem_univ`. Every other
statement is con-leche's text.
-/

import ZfStages.Lib
import ZfStages.Ctx
import ZfStages.IsModel
import Fragment.IndCommon

/-!
# The model of an inductive block: the common pieces

What the model of a block (`IndSem.lean`) and the readers of its
generated syntax use before any family is built — the environment of parameter values, index expressions read as
index values, a constructor's value (the point at a proposition, the tagged tuple above), the reading of a field
list (the value and the earlier values at a position), and the admissible part of a set.  Nothing here depends
on how the family is constructed.
-/

namespace ZfStages
open Fragment
open ZfStages.SetLib ZfStages.IndLib

universe u

variable {V : Type u} [IndLib V]

/-! ## Small pieces -/

/-- The point applied to anything is the point. -/
theorem appList_pt : ∀ vs : List V, appList (pt : V) vs = pt
  | [] => rfl
  | v :: vs => by rw [appList_cons, app_pt, appList_pt vs]

/-! Class-free, so not copied: `ListRel`, `ListRel.mono`, `ListRel.map`, `ListRel.unique`,
`lookup_zip_map`, `valOf_map`, `lookup_zip_none`, `valOf_map_valOf`, `valOf_map_congr`, `valOf_map_eval`
and `RecP` are imported from the unchanged `Fragment.IndCommon`. -/

/-- The environment of parameter values. -/
def envP (ps : List V) : Nat → V := consList ps base

namespace IndSpec
open Fragment.IndSpec

variable (S : IndSpec) (M : Name → List Nat → V) (ls : List Nat)

/-! Class-free, so not copied: `ψ`, `u₀`, `z`, `z_iff` are imported from the unchanged
`Fragment.IndCommon`. -/

/-- Index expressions (a spine, outermost first) read under an
environment, as index values (innermost first). -/
noncomputable def idxVals (env : Nat → V) (es : List Expr) : List V := (es.map (interp M (S.ψ ls) env)).reverse

/-- **The admissible part of a set**: at a proposition the set itself;
above it the members that are neither the point nor a member of it —
a strict set (`adm_mem_typeU`), and the set itself on a
set of tagged values (`adm_eq_self`), such as a fibre of the family. -/
def adm (X : V) : V := if S.z ls then X else sep X fun x => x ≠ pt ∧ ¬ x ∈ˢ pt

theorem mem_adm {X x : V} : x ∈ˢ IndSpec.adm S ls X ↔ x ∈ˢ X ∧ (S.z ls = false → x ≠ pt ∧ ¬ x ∈ˢ pt) := by
  unfold adm
  cases S.z ls
  · simp [mem_sep]
  · simp

theorem adm_true (hz : S.z ls = true) (X : V) : IndSpec.adm S ls X = X := by
  unfold adm; rw [hz]; rfl

theorem adm_sub (X : V) : IndSpec.adm S ls X ⊆ˢ X := fun _ h => ((IndSpec.mem_adm S ls).mp h).1

theorem adm_mono {X Y : V} (h : X ⊆ˢ Y) : IndSpec.adm S ls X ⊆ˢ IndSpec.adm S ls Y := fun x hx => by
  rw [mem_adm] at hx ⊢
  exact ⟨h x hx.1, hx.2⟩

/-- On a set none of whose members is the point or a member of it (a
set of tagged values), the admissible part is the set. -/
theorem adm_eq_self {X : V} (h : ∀ x, x ∈ˢ X → x ≠ pt ∧ ¬ x ∈ˢ pt) : IndSpec.adm S ls X = X :=
  ext fun x => by
    rw [mem_adm]
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, fun _ => h x hx⟩⟩

theorem adm_mem_univ {X : V} (hX : X ∈ˢ (univ (S.u₀ ls) : V)) :
    IndSpec.adm S ls X ∈ˢ (univ (S.u₀ ls) : V) := by
  unfold adm
  split
  · exact hX
  · exact sep_mem_univ hX

/-- **The admissible part is a type** of the result universe. -/
theorem adm_mem_typeU {X : V} (hX : X ∈ˢ (univ (S.u₀ ls) : V)) :
    IndSpec.adm S ls X ∈ˢ (typeU (S.u₀ ls) : V) := by
  cases hz : S.z ls with
  | true =>
    have h0 := (S.z_iff ls).mp hz
    unfold adm
    rw [hz, ite_eq_left rfl, h0, mem_typeU_zero]
    rw [h0] at hX
    exact hX
  | false =>
    have h0 : S.u₀ ls ≠ 0 := fun h => by rw [(S.z_iff ls).mpr h] at hz; cases hz
    refine (mem_typeU_pos h0).mpr ⟨IndSpec.adm_mem_univ S ls hX, Or.inr ⟨fun he => ?_, fun hp => ?_⟩⟩
    · obtain ⟨z, hz'⟩ := exists_mem_pt (V := V)
      have := hz'
      rw [← he, mem_adm] at this
      exact (this.2 hz).2 hz'
    · exact ((IndSpec.mem_adm S ls).mp hp).2 hz |>.1 rfl

/-- **The admissible part is a type**, wherever it is read: at a
proposition the set is a truth value, above it the part is strict. -/
theorem IsTy_adm {X : V} (hX : S.z ls = true → X ∈ˢ (univ 0 : V)) : IsTy (IndSpec.adm S ls X) := by
  cases hz : S.z ls with
  | true => rw [IndSpec.adm_true S ls hz]; exact Or.inl (hX hz)
  | false =>
    refine Or.inr ⟨fun he => ?_, fun hp => ?_⟩
    · obtain ⟨z, hz'⟩ := exists_mem_pt (V := V)
      have := hz'
      rw [← he, mem_adm] at this
      exact (this.2 hz).2 hz'
    · exact ((IndSpec.mem_adm S ls).mp hp).2 hz |>.1 rfl

/-- **Above a proposition the admissible part is strict** (task #342
F1): its members are neither the point nor a member of it, so it is
not the point (which has a member) and does not hold it. -/
theorem strict_adm (hz : S.z ls = false) (X : V) : Strict (IndSpec.adm S ls X) := by
  refine ⟨fun he => ?_, fun hp => ((IndSpec.mem_adm S ls).mp hp).2 hz |>.1 rfl⟩
  obtain ⟨z, hz'⟩ := exists_mem_pt (V := V)
  have := hz'
  rw [← he, mem_adm] at this
  exact (this.2 hz).2 hz'

/-- A member of an admissible part that is a member of another set is
a member of that set's admissible part. -/
theorem mem_adm_of {X X' x : V} (hx : x ∈ˢ IndSpec.adm S ls X) (hx' : x ∈ˢ X') : x ∈ˢ IndSpec.adm S ls X' :=
  (IndSpec.mem_adm S ls).mpr ⟨hx', ((IndSpec.mem_adm S ls).mp hx).2⟩

/-- **The body of a reflexive field's function space**: the family's fibre —
its admissible part under at least one binder.  The
function space is read by values (`SetLib.piV`), and over an arbitrary family
in the universe a fibre `{pt}` would put a Type-sorted field's function space
in the propositional regime; the admissible part, a strict set above a
proposition, keeps it a function space wherever its domain is
inhabited, so the field's set grows with the family (`piCtx_retype`).
On the block's own family the fibres are admissible already. -/
def reflBody (tele : List Expr) (X : V) : V := if tele = [] then X else IndSpec.adm S ls X

@[simp] theorem reflBody_nil (X : V) : IndSpec.reflBody S ls [] X = X := rfl

theorem reflBody_sub (tele : List Expr) (X : V) : IndSpec.reflBody S ls tele X ⊆ˢ X := by
  unfold reflBody; split
  · exact fun _ h => h
  · exact IndSpec.adm_sub S ls X

theorem mem_reflBody_of {tele : List Expr} {X X' x : V} (hx : x ∈ˢ IndSpec.reflBody S ls tele X)
    (hx' : x ∈ˢ X') : x ∈ˢ IndSpec.reflBody S ls tele X' := by
  unfold reflBody at hx ⊢; split
  · exact hx'
  · rename_i h; rw [ite_eq_right h] at hx; exact IndSpec.mem_adm_of S ls hx hx'

theorem IsTy_reflBody {tele : List Expr} (ht : tele ≠ []) {X : V}
    (hX : S.z ls = true → X ∈ˢ (univ 0 : V)) : IsTy (IndSpec.reflBody S ls tele X) := by
  unfold reflBody; rw [ite_eq_right ht]; exact IndSpec.IsTy_adm S ls hX

theorem reflBody_eq_self (tele : List Expr) {X : V} (h : IndSpec.adm S ls X = X) :
    IndSpec.reflBody S ls tele X = X := by
  unfold reflBody; split
  · rfl
  · exact h

theorem reflBody_mem_univ (tele : List Expr) {X : V}
    (hX : X ∈ˢ (univ (S.u₀ ls) : V)) :
    IndSpec.reflBody S ls tele X ∈ˢ (univ (S.u₀ ls) : V) := by
  unfold reflBody; split
  · exact hX
  · exact IndSpec.adm_mem_univ S ls hX

/-! Class-free, so not copied: `nKS`, `tagOf` are imported from the unchanged `Fragment.IndCommon`. -/

/-- **A constructor's value** at its fields: the point at a
proposition, the tagged tuple above. -/
def ctorVal (j : Nat) (fs : List V) : V := if S.z ls then pt else tag (S.tagOf j) (tuple fs.reverse)
/-- The value of the field with `k` earlier fields. -/
def fieldVal (fs : List V) (k : Nat) : V := fs.getD (fs.length - 1 - k) pt

/-- **A constructor's value lies one stage above its fields**, whatever they are: the closed set `hull` gives around
the fields' stage holds the tagged tuple. -/
theorem ctorVal_mem_univ (j : Nat) {k : Nat} {fs : List V} (h : ∀ v ∈ fs, v ∈ˢ (univ k : V)) :
    IndSpec.ctorVal S ls j fs ∈ˢ (univ (k + 1) : V) := by
  unfold ctorVal
  split
  · exact pt_mem_univ_succ k
  · obtain ⟨Y, hY, hsub, htup, htag⟩ := hull [(univ k : V)] (Nat.succ_ne_zero k)
      fun X hX => by rw [List.mem_singleton.mp hX]; exact univ_mem_succ k
    exact univ_trans (Nat.succ_ne_zero k) hY (htag _ _ (htup _ fun x hx =>
      hsub _ (List.mem_singleton.mpr rfl) _ (h x (List.mem_reverse.mp hx))))

/-! Class-free, so not copied: `earlier` is imported from the unchanged `Fragment.IndCommon`. -/
theorem fieldVal_cons {v : V} {fs : List V} {k : Nat} (hk : k < fs.length) :
    fieldVal (v :: fs) k = fieldVal fs k := by
  simp only [fieldVal, List.length_cons]
  rw [show fs.length + 1 - 1 - k = (fs.length - 1 - k) + 1 by omega, List.getD_cons_succ]

/-! Class-free, so not copied: `earlier_cons`, `NoRecDep`, `NoCont` are imported from the unchanged
`Fragment.IndCommon`. -/
/-- The minor for constructor `j` among the minors (innermost first). -/
def minorAt (mins : List V) (j : Nat) : V := mins.getD (S.n - 1 - j) pt
/-! Class-free, so not copied: `noCont_absurd`, `Fragment.mem_recFields` (declared at `_root_.Fragment`
by upstream) and `ctorOf?` are imported from the unchanged `Fragment.IndCommon`. -/
end IndSpec

end ZfStages
