/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: one clause for each rule of con-leche's whitepaper/Fragment/Rules.lean at 4d39834, Apache-2.0, a copy in bounded-fragment/LICENSE-con-leche.)
Part of proved-core 0.19.0 (2026-12-26). New: a derivation holds under other names of the variables.
-/
import ProvedCore.Switch.Rules
import ProvedCore.RenameStruct

/-!
# A judgement under other names of the variables

`Weaken.lean` says that a judgement keeps holding when a context gets more variables outside. Here the variables may stand anywhere: when each variable of `Γ` stands in `Δ` under the name `ρ` gives it, with the same type (`Ren ρ Γ Δ`,
Rename.lean), what is judged in `Γ` is judged in `Δ` of the renamed terms. The core uses it where it asks a question in a part of its context, and to use what it has
worked out there where these variables stand in another (Thin.lean).

It needs that the environment's own terms are closed (`ClosedEnv`): a constant's type, a definition's value, a recursor's rules. The core tests that when it stores a constant (`PEnv.closed`). And it is said for environments without the rules of nested
types; the same test asks that.
-/

namespace ProvedCore

open Fragment (Env Expr Level LevelOracle ConstInfo ConstKind RecRule Name IndSpec CtorSpec)
open Sw BoundedFragment

/-- The rules of a kind. -/
def kindRules : ConstKind → List RecRule
  | .recursor _ _ _ _ rs => rs
  | _ => []

/-- A constant whose terms are closed, and whose rules are of its own constructors. -/
structure ClosedConst (ci : ConstInfo) : Prop where
  type : ci.type.closedAt 0 = true
  value : ∀ v, ci.value? = some v → v.closedAt 0 = true
  rules : ∀ r ∈ kindRules ci.kind, r.rhs.closedAt 0 = true ∧ r.inst = none

/-- An environment of such constants. -/
def ClosedEnv (env : Env) : Prop := ∀ (c : Name) (ci : ConstInfo), env.find? c = some ci → ClosedConst ci

theorem ClosedEnv.empty : ClosedEnv Env.empty := fun c ci h => by simp at h

theorem ClosedEnv.add {env : Env} (h : ClosedEnv env) (c : Name) {ci : ConstInfo} (hc : ClosedConst ci) : ClosedEnv (env.add c ci) := fun d di hd => by
  rw [Env.find?_add] at hd
  split at hd
  · cases hd; exact hc
  · exact h d di hd

namespace Rename

/-- A fact of all pairs, of the renamed ones. -/
theorem zip_ren {ρ : Nat → Nat} {R : Expr → Expr → Prop} {as bs : List Expr} (h : ∀ p ∈ as.zip bs, R (ren ρ p.1) (ren ρ p.2)) :
    ∀ q ∈ (as.map (ren ρ)).zip (bs.map (ren ρ)), R q.1 q.2 := fun q hq => by
  rw [List.zip_map] at hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
  exact h p hp

variable [Switch] [LevelOracle] {env : Env}

omit [Switch] [LevelOracle] in
/-- The reduct of a step of a recursor, renamed. -/
theorem ren_reduct {ρ : Nat → Nat} {rl : RecRule} (h : rl.rhs.closedAt 0 = true) (ps : List Name) (us : List Level) (as bs : List Expr) (m n : Nat) :
    ren ρ (Expr.mkAppN (rl.rhs.instL ps us) (as.take m ++ bs.drop n)) = Expr.mkAppN (rl.rhs.instL ps us) ((as.map (ren ρ)).take m ++ (bs.map (ren ρ)).drop n) := by
  rw [ren_mkAppN, ren_instL ρ h, List.map_append, List.map_take, List.map_drop]

omit [Switch] [LevelOracle] in
theorem ren_slot {ρ : Nat → Nat} {T : Expr} (hT : T.closedAt 0 = true) {ps : List Name} {us : List Level} {as : List Expr} {n : Nat} {A B : Expr}
    (h : Expr.piResidual (T.instL ps us) (as.take n) = some (.pi A B)) :
    Expr.piResidual (T.instL ps us) ((as.map (ren ρ)).take n) = some (.pi (ren ρ A) (ren (up ρ) B)) := by
  have := ren_piResidual ρ _ _ h
  rwa [ren_instL ρ hT, List.map_take] at this

omit [Switch] [LevelOracle] in
theorem ren_res {ρ : Nat → Nat} {T : Expr} (hT : T.closedAt 0 = true) {ps : List Name} {us : List Level} {as : List Expr} {R : Expr}
    (h : Expr.piResidual (T.instL ps us) as = some R) : Expr.piResidual (T.instL ps us) (as.map (ren ρ)) = some (ren ρ R) := by
  have := ren_piResidual ρ _ _ h
  rwa [ren_instL ρ hT] at this

omit [Switch] [LevelOracle] in
theorem ren_doms {ρ : Nat → Nat} {T : Expr} (hT : T.closedAt 0 = true) {ps : List Name} {us : List Level} {as ds : List Expr}
    (h : Expr.piDomains (T.instL ps us) as = some ds) : Expr.piDomains (T.instL ps us) (as.map (ren ρ)) = some (ds.map (ren ρ)) := by
  have := ren_piDomains ρ _ _ h
  rwa [ren_instL ρ hT] at this

omit [Switch] [LevelOracle] in
theorem ren_spine {ρ : Nat → Nat} {e : Expr} {c : Name} {us : List Level} {as : List Expr} (h : e = Expr.mkAppN (.const c us) as) :
    ren ρ e = Expr.mkAppN (.const c us) (as.map (ren ρ)) := by rw [h, ren_mkAppN]; rfl

omit [Switch] [LevelOracle] in
/-- No rule of a stored recursor is a nested one. -/
theorem no_nested (hE : ClosedEnv env) {c : Name} {ci : ConstInfo} {a b d e : Nat} {rules : List RecRule} {rl : RecRule} {x : List Level × List Expr}
    (h1 : env.find? c = some ci) (h2 : ci.kind = .recursor a b d e rules) (h3 : rl ∈ rules) (h4 : rl.inst = some x) : False := by
  have h := ((hE c ci h1).rules rl (by rw [h2]; exact h3)).2
  rw [h] at h4; cases h4

omit [Switch] [LevelOracle] in
theorem rhs_closed (hE : ClosedEnv env) {c : Name} {ci : ConstInfo} {a b d e : Nat} {rules : List RecRule} {rl : RecRule}
    (h1 : env.find? c = some ci) (h2 : ci.kind = .recursor a b d e rules) (h3 : rl ∈ rules) : rl.rhs.closedAt 0 = true :=
  ((hE c ci h1).rules rl (by rw [h2]; exact h3)).1

variable (hE : ClosedEnv env)
include hE

-- each of the five uses hE through the others, which the linter does not count
set_option linter.unusedSectionVars false

mutual

theorem red {Γ : List Expr} {a b : Expr} : Red env Γ a b → ∀ {ρ : Nat → Nat} {Δ : List Expr}, Ren ρ Γ Δ → Red env Δ (ren ρ a) (ren ρ b)
  | .refl, _, _, _ => .refl
  | .trans h1 h2, _, _, H => .trans (red h1 H) (red h2 H)
  | .appFn h1, _, _, H => .appFn (red h1 H)
  | .beta, ρ, _, _ => by rw [ren_inst0]; exact .beta
  | .zeta, ρ, _, _ => by rw [ren_inst0]; exact .zeta
  | .delta h1 h2 h3, ρ, _, _ => by rw [ren_instL ρ ((hE _ _ h1).value _ h2)]; exact .delta h1 h2 h3
  | .iota (tM := tM) (rps := rps) (ridx := ridx) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27, ρ, _, H => by
    have hT := (hE _ _ h1).type
    have hJ := (hE _ _ h11).type
    rw [ren_mkAppN, ren_reduct (rhs_closed hE h1 h2 h8)]
    refine .iota (tM := ren ρ tM) (rps := rps.map (ren ρ)) (ridx := ridx.map (ren ρ)) h1 h2 h3 (by rw [List.length_map]; exact h4) h5 ?_ (ren_spine h7) h8 h9 h10 h11 h12
      (by rw [List.length_map]; exact h13) h14 (ren_slot hT h15) (infer h16 H) (defEq h17 H) (ren_doms hJ h18) (by simp only [List.length_map]; exact h19)
      (zip_ren fun p hp => infer (h20 p hp) H) (zip_ren fun p hp => defEq (h21 p hp) H) h22 ?_ (ren_res hJ h24)
      (by rw [ren_spine h25, List.map_append]) (by rw [List.length_map]; exact h26) ?_
    · rw [getD_map_ren ρ _ (by omega)]; exact red h6 H
    · rw [← List.map_take, ← List.map_take]; exact zip_ren fun p hp => defEq (h23 p hp) H
    · rw [← List.map_take, ← List.map_drop]; exact zip_ren fun p hp => defEq (h27 p hp) H
  | .iotaProp (rps := rps) (ridx := ridx) (u := u) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30, ρ, _, H => by
    have hT := (hE _ _ h1).type
    have hJ := (hE _ _ h11).type
    rw [ren_mkAppN, ren_reduct (rhs_closed hE h1 h2 h8)]
    refine .iotaProp (rps := rps.map (ren ρ)) (ridx := ridx.map (ren ρ)) (u := u) h1 h2 h3 (by rw [List.length_map]; exact h4) h5 ?_ (ren_spine h7) h8 h9 h10 h11 h12
      (by rw [List.length_map]; exact h13) h14 (ren_slot hT h15) (ren_doms hJ h16) (by simp only [List.length_map]; exact h17)
      (zip_ren fun p hp => infer (h18 p hp) H) (zip_ren fun p hp => defEq (h19 p hp) H) h20 ?_ (ren_res hJ h22)
      (by rw [ren_spine h23, List.map_append]) (by rw [List.length_map]; exact h24) ?_ h26 h27 (by rw [← List.map_append, List.length_map]; exact h28)
      (by rw [← List.map_append]; exact ren_res (hE _ _ h26).type h29) h30
    · rw [getD_map_ren ρ _ (by omega)]; exact red h6 H
    · rw [← List.map_take, ← List.map_take]; exact zip_ren fun p hp => defEq (h21 p hp) H
    · rw [← List.map_take, ← List.map_drop]; exact zip_ren fun p hp => defEq (h25 p hp) H
  | .iotaNested h1 h2 _ _ _ _ _ h8 _ h10 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, _, _, _ => (no_nested hE h1 h2 h8 h10).elim
  | .iotaSlot (rps := rps) (ridx := ridx) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25, ρ, _, H => by
    have hT := (hE _ _ h1).type
    have hJ := (hE _ _ h11).type
    rw [ren_mkAppN, ren_reduct (rhs_closed hE h1 h2 h8)]
    refine .iotaSlot (rps := rps.map (ren ρ)) (ridx := ridx.map (ren ρ)) h1 h2 h3 (by rw [List.length_map]; exact h4) h5 ?_ (ren_spine h7) h8 h9 h10 h11 h12
      (by rw [List.length_map]; exact h13) h14 (ren_slot hT h15) (ren_doms hJ h16) (by simp only [List.length_map]; exact h17)
      (zip_ren fun p hp => infer (h18 p hp) H) (zip_ren fun p hp => defEq (h19 p hp) H) h20 ?_ (ren_res hJ h22)
      (by rw [ren_spine h23, List.map_append]) (by rw [List.length_map]; exact h24) ?_
    · rw [getD_map_ren ρ _ (by omega)]; exact red h6 H
    · rw [← List.map_take, ← List.map_take]; exact zip_ren fun p hp => defEq (h21 p hp) H
    · rw [← List.map_take, ← List.map_drop]; exact zip_ren fun p hp => defEq (h25 p hp) H
  | .iotaNestedSlot h1 h2 _ _ _ _ _ h8 _ h10 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, _, _, _ => (no_nested hE h1 h2 h8 h10).elim
  | .iotaStrict (dargs := dargs) (S₀ := S₀) (rps := rps) (ridx := ridx) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28, ρ, _, H => by
    have hT := (hE _ _ h1).type
    have hJ := (hE _ _ h11).type
    rw [ren_mkAppN, ren_reduct (rhs_closed hE h1 h2 h8)]
    refine .iotaStrict (dargs := dargs.map (ren ρ)) (S₀ := S₀) (rps := rps.map (ren ρ)) (ridx := ridx.map (ren ρ)) h1 h2 h3 (by rw [List.length_map]; exact h4) h5 ?_ (ren_spine h7) h8 h9 h10 h11 h12
      (by rw [List.length_map]; exact h13) h14 (ren_slot hT h15) (ren_spine h16) h17 h18 h19 (by rw [List.length_map]; exact h20) h21 h22 h23 ?_ (ren_res hJ h25)
      (by rw [ren_spine h26, List.map_append]) (by rw [List.length_map]; exact h27) ?_
    · rw [getD_map_ren ρ _ (by omega)]; exact red h6 H
    · rw [← List.map_take, ← List.map_take]; exact zip_ren fun p hp => defEq (h24 p hp) H
    · rw [← List.map_take, ← List.map_drop]; exact zip_ren fun p hp => defEq (h28 p hp) H
  | .iotaNestedStrict h1 h2 _ _ _ _ _ h8 _ h10 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, _, _, _ => (no_nested hE h1 h2 h8 h10).elim
  | .iotaK (rl := rl) (tM := tM) (I := I) (lsI := lsI) (targs := targs) (tF := tF) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11, ρ, _, H => by
    rw [ren_mkAppN, ren_mkAppN, ren_instL ρ (rhs_closed hE h1 h2 h6), List.map_take]
    refine .iotaK (rl := rl) (tM := ren ρ tM) (I := I) (lsI := lsI) (targs := targs.map (ren ρ)) (tF := ren ρ tF) h1 h2 h3 (by rw [List.length_map]; exact h4) h5 h6 h7 ?_ ?_ ?_ ?_
    · rw [getD_map_ren ρ _ (by omega)]; exact infer h8 H
    · have := red h9 H; rwa [ren_mkAppN] at this
    · have := infer h10 H; rwa [ren_mkAppN, List.map_take] at this
    · have := defEq h11 H; rwa [ren_mkAppN] at this
  | .etaStruct (S := S) (c := c) (ls := ls) (ps := ps) (us := us) (tt := tt) (ss := ss) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14, ρ, _, H => by
    have hct : (S.ctorType c).closedAt 0 = true := (hE _ _ h2.ctor).type
    have hrt : S.recType.closedAt 0 = true := (hE _ _ h2.recursor).type
    rw [ren_expand hct hrt h2.ctors ls ρ ps h5 us (Nat.le_of_eq h6)]
    refine .etaStruct (tt := ren ρ tt) (ss := ss.map (ren (up ρ))) h1 h2 h3 h4 (by rw [List.length_map]; exact h5) h6 h7 h8 h9 (infer h10 H) ?_ (by rw [List.length_map]; exact h12) ?_ ?_
    · have := red h11 H; rwa [ren_typeAt] at this
    · rw [← ren_fieldTypes hct hrt h2.ctors ls ρ ps h5 us (Nat.le_of_eq h6), ← ren_typeAt]
      exact zip_ren (ρ := up ρ) (R := fun x y => Infer env (ren ρ (Struct.typeAt S ls ps) :: _) x y) fun p hp => infer (h13 p hp) (H.keep _)
    · intro q hq
      rw [List.zip_map_left] at hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      rw [← ren_typeAt]
      exact red (h14 p hp) (H.keep _)

theorem defEq {Γ : List Expr} {a b : Expr} : DefEq env Γ a b → ∀ {ρ : Nat → Nat} {Δ : List Expr}, Ren ρ Γ Δ → DefEq env Δ (ren ρ a) (ren ρ b)
  | .refl, _, _, _ => .refl
  | .symm h1, _, _, H => .symm (defEq h1 H)
  | .redL h1 h2, _, _, H => .redL (red h1 H) (defEq h2 H)
  | .sort h1, _, _, _ => .sort h1
  | .const h1, _, _, _ => .const h1
  | .pi h1 h2, _, _, H => .pi (defEq h1 H) (defEq h2 (H.keep _))
  | .lam h1 h2 h3 h4 h5, _, _, H => .lam (defEq h1 H) (defEq h2 (H.keep _)) (infer h3 (H.keep _)) (infer h4 (H.keep _)) (defEq h5 (H.keep _))
  | .lamProp h1 h2 h3 h4 h5, _, _, H => .lamProp (defEq h1 H) (defEq h2 (H.keep _)) (infer h3 H) (red h4 H) h5
  | .lamConst h1 h2 h3 h4, ρ, _, H => .lamConst (defEq h1 H) (defEq h2 (H.keep _)) (by rw [usesVar_up]; exact h3) (by rw [usesVar_up]; exact h4)
  | .etaProp h1 h2 h3 h4 h5 h6 h7, ρ, _, H => .etaProp (infer h1 H) (red h2 H) (defEq h3 H)
      (by have := defEq h4 (H.keep _); rwa [ren, ren_up_lift] at this) (infer h5 H) (red h6 H) h7
  | .appIn h1 h2 h3 h4, _, _, H => .appIn (defEq h1 H) (infer h2 H) (red h3 H) (defEqIn h4 H)
  | .app h1 h2, _, _, H => .app (defEq h1 H) (defEq h2 H)
  | .eta h1 h2 h3 h4 h5 h6, ρ, _, H => .eta (infer h1 H) (red h2 H) (defEq h3 H)
      (by have := defEq h4 (H.keep _); rwa [ren, ren_up_lift] at this) (infer h5 (H.keep _)) (defEq h6 (H.keep _))
  | .proofIrrel h1 h2 h3 h4 h5 h6 h7 h8, _, _, H => .proofIrrel (infer h1 H) (infer h2 H) (red h3 H) h4 (infer h5 H) (infer h6 H) (red h7 H) h8
  | .lams h1, _, _, H => .lams (defEqLams h1 H)

theorem defEqLams {Γ : List Expr} {a b : Expr} : DefEqLams env Γ a b → ∀ {ρ : Nat → Nat} {Δ : List Expr}, Ren ρ Γ Δ → DefEqLams env Δ (ren ρ a) (ren ρ b)
  | .refl, _, _, _ => .refl
  | .inner h1 h2 h3 h4 h5, _, _, H => .inner (defEq h1 H) (defEq h2 (H.keep _)) (infer h3 (H.keep _)) (infer h4 (H.keep _)) (defEq h5 (H.keep _))
  | .outer h1 h2, _, _, H => .outer (defEq h1 H) (defEqLams h2 (H.keep _))

theorem defEqIn {Γ : List Expr} {T a b : Expr} : DefEqIn env Γ T a b → ∀ {ρ : Nat → Nat} {Δ : List Expr}, Ren ρ Γ Δ → DefEqIn env Δ (ren ρ T) (ren ρ a) (ren ρ b)
  | .of h1, _, _, H => .of (defEq h1 H)
  | .symm h1, _, _, H => .symm (defEqIn h1 H)
  | .lam h1 h2, _, _, H => .lam (red h1 H) (defEqIn h2 (H.keep _))
  | .eta h1 h2, ρ, _, H => .eta (red h1 H) (by have := defEqIn h2 (H.keep _); rwa [ren, ren_up_lift] at this)

theorem infer {Γ : List Expr} {a T : Expr} : Infer env Γ a T → ∀ {ρ : Nat → Nat} {Δ : List Expr}, Ren ρ Γ Δ → Infer env Δ (ren ρ a) (ren ρ T)
  | .bvar h1, _, _, H => by obtain ⟨B, h2, h3⟩ := H _ _ h1; rw [← h3]; exact .bvar h2
  | .sort, _, _, _ => .sort
  | .const h1 h2, ρ, _, _ => by rw [ren_instL ρ (hE _ _ h1).type]; exact .const h1 h2
  | .pi h1 h2 h3 h4, _, _, H => .pi (infer h1 H) (red h2 H) (infer h3 (H.keep _)) (red h4 (H.keep _))
  | .lam h1 h2 h3, _, _, H => .lam (infer h1 H) (red h2 H) (infer h3 (H.keep _))
  | .app h1 h2 h3 h4, ρ, _, H => by rw [ren_inst0]; exact .app (infer h1 H) (red h2 H) (infer h3 H) (defEq h4 H)
  | .letE h1 h2 h3 h4 h5, ρ, _, H => .letE (infer h1 H) (red h2 H) (infer h3 H) (defEq h4 H) (by have := infer h5 H; rwa [ren_inst0] at this)

end

end Rename

end ProvedCore
