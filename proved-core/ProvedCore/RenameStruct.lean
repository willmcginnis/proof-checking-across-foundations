/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.19.0 (2026-12-26). New: variables renamed in what structure eta says.
-/
import BoundedFragment.Eta.Projectors
import ProvedCore.Rename

/-!
# Variables renamed in the projections of a structure

`Red.etaStruct` speaks of terms that are made by functions: the type at given parameters, the projectors, the fields' types, the constructor at the projections (`Struct`, bounded-fragment/BoundedFragment/Eta/Projectors.lean). Each is made of
closed terms of the environment and of the parameters, so a renaming of the parameters is one of the whole. One fact about the stored recursor is needed: its premise begins with as many binders as `Struct.premise` takes from it.
-/

namespace ProvedCore

open Fragment BoundedFragment BoundedFragment.Struct

/-- Past `m` binders `T` is a `∀` whose domain begins with `N` binders. -/
def domPis : Expr → Nat → Nat → Bool
  | .pi A _, 0, N => A.hasPis N
  | .pi _ B, m + 1, N => domPis B m N
  | _, _, _ => false

theorem domPis_inst (a : Expr) : ∀ (e : Expr) (k m N : Nat), domPis e m N = true → domPis (e.inst a k) m N = true
  | .pi A B, k, 0, N, h => by simpa [domPis] using Expr.hasPis_inst a A k N h
  | .pi A B, k, m + 1, N, h => by simpa [domPis] using domPis_inst a B (k + 1) m N h
  | .bvar _, _, _, _, h | .sort _, _, _, _, h | .const _ _, _, _, _, h | .app _ _, _, _, _, h | .lam _ _, _, _, _, h
  | .letE _ _ _, _, _, _, h => by simp [domPis] at h

theorem domPis_instL (ps : List Name) (ls : List Level) : ∀ (e : Expr) (m N : Nat), domPis (e.instL ps ls) m N = domPis e m N
  | .pi A B, 0, N => by simp [domPis, Expr.hasPis_instL]
  | .pi A B, m + 1, N => by simp [domPis, domPis_instL ps ls B m N]
  | .bvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .app _ _, _, _ | .lam _ _, _, _ | .letE _ _ _, _, _ => by simp [domPis]

theorem hasPis_domOf : ∀ (as : List Expr) (T : Expr) (N : Nat), domPis T as.length N = true → (domOf (Expr.piResidual T as)).hasPis N = true
  | [], .pi A B, N, h => h
  | a :: as, .pi A B, N, h => by
    rw [Expr.piResidual_pi_cons]
    exact hasPis_domOf as _ N (domPis_inst a B 0 _ _ h)
  | [], .bvar _, _, h | [], .sort _, _, h | [], .const _ _, _, h | [], .app _ _, _, h | [], .lam _ _, _, h | [], .letE _ _ _, _, h
  | _ :: _, .bvar _, _, h | _ :: _, .sort _, _, h | _ :: _, .const _ _, _, h | _ :: _, .app _ _, _, h | _ :: _, .lam _ _, _, h
  | _ :: _, .letE _ _ _, _, h => by simp [domPis] at h

theorem domPis_mkPis (A : Expr) (N : Nat) (h : A.hasPis N = true) (b : Expr) : ∀ (Γ : List Expr) (m : Nat) (T : Expr), domPis T m N = true →
    domPis (Expr.mkPis Γ T) (Γ.length + m) N = true
  | [], m, T, hT => by simpa [Expr.mkPis] using hT
  | B :: Γ, m, T, hT => by
    rw [Expr.mkPis, show (B :: Γ).length + m = Γ.length + (m + 1) by simp; omega]
    exact domPis_mkPis A N h b Γ (m + 1) (.pi B T) hT

theorem hasPis_mkPis' : ∀ (Γ : List Expr) (b : Expr) (k : Nat), b.hasPis k = true → (Expr.mkPis Γ b).hasPis (Γ.length + k) = true
  | [], b, k, h => by simpa [Expr.mkPis] using h
  | A :: Γ, b, k, h => by
    rw [Expr.mkPis, show (A :: Γ).length + k = Γ.length + (k + 1) by simp; omega]
    exact hasPis_mkPis' Γ (.pi A b) (k + 1) h

/-- The recursor's premise for a structure begins with a binder for each field and each induction hypothesis. -/
theorem premise_pis (S : IndSpec) (c : CtorSpec) (hc : S.ctors = [c]) (ls : List Level) (u : Level) (ps : List Expr) (mot : Expr) (hps : ps.length = S.nP) :
    (domOf (Expr.piResidual (S.recType.instL S.recLparams (recLevels S ls u)) (ps ++ [mot]))).hasPis (c.fields.length + c.recFields.length) = true := by
  refine hasPis_domOf _ _ _ ?_
  rw [domPis_instL]
  have hm : (S.minorTy c 0).hasPis (c.fields.length + c.recFields.length) = true := by
    have h := hasPis_mkPis' (IndSpec.ihCtx c 0 ++ S.fieldCtxAt c 1)
      (Expr.mkAppN (.bvar (c.recFields.length + c.fields.length + 0)) (c.idx.map (Expr.atCtx c.fields.length c.fields.length c.recFields.length (0 + 1) 0) ++
        [Expr.mkAppN (.const c.name S.lvls) (Expr.varsAt (c.recFields.length + c.fields.length + 0 + 1) S.nP ++ Expr.varsAt c.recFields.length c.fields.length)])) 0 (Expr.hasPis_zero _)
    have hl : (IndSpec.ihCtx c 0 ++ S.fieldCtxAt c 1).length + 0 = c.fields.length + c.recFields.length := by
      simp [IndSpec.ihCtx, IndSpec.fieldCtxAt, Expr.length_liftCtx, S.length_fieldCtx, Nat.add_comm]
    rw [hl] at h
    exact h
  have hn : S.n = 1 := by simp [IndSpec.n, hc]
  have hr : S.recType = Expr.mkPis ([S.motiveTy] ++ S.params) (.pi (S.minorTy c 0) (Expr.mkPis (S.famVars (S.n + 1) :: S.indicesAt (S.n + 1))
      (Expr.mkAppN (.bvar (1 + S.nI + S.n)) (Expr.varsAt 1 S.nI ++ [.bvar 0])))) := by
    have hmc : S.minorsCtx = [S.minorTy c 0] := by simp [IndSpec.minorsCtx, hn, hc]
    unfold IndSpec.recType
    rw [hmc]
    simp [Expr.mkPis, Expr.mkPis_append]
  have h := domPis_mkPis _ _ hm (.bvar 0) ([S.motiveTy] ++ S.params) 0 (.pi (S.minorTy c 0) (Expr.mkPis (S.famVars (S.n + 1) :: S.indicesAt (S.n + 1))
      (Expr.mkAppN (.bvar (1 + S.nI + S.n)) (Expr.varsAt 1 S.nI ++ [.bvar 0])))) hm
  rw [← hr] at h
  have hl : (ps ++ [mot]).length = ([S.motiveTy] ++ S.params).length + 0 := by simp [hps, IndSpec.nP, Nat.add_comm]
  rw [hl]; exact h

theorem ren_domOf (ρ : Nat → Nat) (o : Option Expr) : domOf (o.map (ren ρ)) = ren ρ (domOf o) := by
  rcases o with _ | t
  · rfl
  · cases t <;> rfl

theorem doms_len : ∀ (N : Nat) (e : Expr), e.hasPis N = true → (doms N e).length = N
  | 0, _, _ => rfl
  | N + 1, .pi A B, h => by rw [doms, List.length_cons, doms_len N B h]
  | _ + 1, .bvar _, h | _ + 1, .sort _, h | _ + 1, .const _ _, h | _ + 1, .app _ _, h | _ + 1, .lam _ _, h | _ + 1, .letE _ _ _, h => by simp [Expr.hasPis] at h

/-- The premise's binders and a variable of theirs. -/
theorem ren_lams (ρ : Nat → Nat) (j : Nat) : ∀ (N k : Nat) (D : Expr), D.hasPis N = true → j < N + k →
    ren (upn k ρ) ((doms N D).foldr Expr.lam (.bvar j)) = (doms N (ren (upn k ρ) D)).foldr Expr.lam (.bvar j)
  | 0, k, D, _, hj => by simp only [doms, List.foldr_nil, ren, upn]; rw [ite_eq_left (by omega)]
  | N + 1, k, .pi A B, h, hj => by
    simp only [doms, List.foldr_cons, ren, up_upn]
    rw [ren_lams ρ j N (k + 1) B h (by omega)]
  | _ + 1, _, .bvar _, h, _ | _ + 1, _, .sort _, h, _ | _ + 1, _, .const _ _, h, _ | _ + 1, _, .app _ _, h, _ | _ + 1, _, .lam _ _, h, _
  | _ + 1, _, .letE _ _ _, h, _ => by simp [Expr.hasPis] at h

variable {S : IndSpec} {c : CtorSpec} (hct : (S.ctorType c).closedAt 0 = true) (hrt : S.recType.closedAt 0 = true) (hc : S.ctors = [c]) (ls : List Level) (ρ : Nat → Nat)

omit hct hrt hc in
theorem ren_typeAt (S : IndSpec) (ls : List Level) (ρ : Nat → Nat) (ps : List Expr) : ren ρ (typeAt S ls ps) = typeAt S ls (ps.map (ren ρ)) := by
  rw [typeAt, ren_mkAppN]; rfl

include hct in
theorem ren_fieldOfVar (ps done : List Expr) : ren (up ρ) (fieldOfVar S c ls ps done) = fieldOfVar S c ls (ps.map (ren ρ)) (done.map (ren ρ)) := by
  have h := map_piResidual (up ρ) (ps.map (Expr.liftN 1 ·) ++ done.map atVar) ((S.ctorType c).instL S.lparams ls)
  rw [ren_instL (up ρ) hct] at h
  rw [fieldOfVar, fieldType, ← ren_domOf, ← h, fieldOfVar, fieldType]
  congr 2
  simp only [List.map_append, List.map_map]
  congr 1
  · exact List.map_congr_left fun a _ => ren_up_lift ρ a
  · refine List.map_congr_left fun q _ => ?_
    simp only [Function.comp, atVar, ren, ren_up_lift, up]

include hct hrt hc in
theorem ren_projector (ps done : List Expr) (u : Level) (hps : ps.length = S.nP) (hk : done.length < c.fields.length) :
    ren ρ (projector S c ls ps u done) = projector S c ls (ps.map (ren ρ)) u (done.map (ren ρ)) := by
  have hm : ren ρ (motive S c ls ps done) = motive S c ls (ps.map (ren ρ)) (done.map (ren ρ)) := by
    rw [motive, ren, ren_typeAt, ren_fieldOfVar hct]; rfl
  have hp : ren ρ (premise S c ls u ps (motive S c ls ps done) done.length) =
      premise S c ls u (ps.map (ren ρ)) (motive S c ls (ps.map (ren ρ)) (done.map (ren ρ))) (done.map (ren ρ)).length := by
    have h1 := premise_pis S c hc ls u ps (motive S c ls ps done) hps
    have h2 := ren_lams ρ (c.fields.length + c.recFields.length - 1 - done.length) _ 0 _ h1 (by omega)
    rw [upn_zero] at h2
    have h3 := map_piResidual ρ (ps ++ [motive S c ls ps done]) (S.recType.instL S.recLparams (recLevels S ls u))
    rw [ren_instL ρ hrt] at h3
    simp only [premise]
    rw [h2, ← ren_domOf, ← h3, List.map_append, List.map_singleton, hm, List.length_map]
  rw [projector, ren_mkAppN, List.map_append, List.map_cons, List.map_singleton, hm, hp]
  rfl

include hct hrt hc in
theorem ren_projectorsFrom (ps : List Expr) (hps : ps.length = S.nP) : ∀ (us : List Level) (done : List Expr), done.length + us.length ≤ c.fields.length →
    (projectorsFrom S c ls ps us done).map (ren ρ) = projectorsFrom S c ls (ps.map (ren ρ)) us (done.map (ren ρ))
  | [], done, _ => rfl
  | u :: us, done, h => by
    simp only [List.length_cons] at h
    rw [projectorsFrom, ren_projectorsFrom ps hps us _ (by simp; omega), List.map_append, List.map_singleton, ren_projector hct hrt hc ls ρ ps done u hps (by omega), projectorsFrom]

include hct hrt hc in
theorem ren_projectors (ps : List Expr) (hps : ps.length = S.nP) (us : List Level) (hus : us.length ≤ c.fields.length) :
    (projectors S c ls ps us).map (ren ρ) = projectors S c ls (ps.map (ren ρ)) us :=
  ren_projectorsFrom hct hrt hc ls ρ ps hps us [] (by simpa using hus)

include hct hrt hc in
theorem ren_fieldTypes (ps : List Expr) (hps : ps.length = S.nP) (us : List Level) (hus : us.length ≤ c.fields.length) :
    (fieldTypes S c ls ps us).map (ren (up ρ)) = fieldTypes S c ls (ps.map (ren ρ)) us := by
  rw [fieldTypes, List.map_map, fieldTypes]
  refine List.map_congr_left fun k _ => ?_
  rw [Function.comp, ren_fieldOfVar hct, List.map_take, ren_projectors hct hrt hc ls ρ ps hps us hus]

include hct hrt hc in
theorem ren_expand (ps : List Expr) (hps : ps.length = S.nP) (us : List Level) (hus : us.length ≤ c.fields.length) (t : Expr) :
    ren ρ (expand S c ls ps us t) = expand S c ls (ps.map (ren ρ)) us (ren ρ t) := by
  rw [expand, ren_mkAppN, List.map_append, List.map_map, expand, ← ren_projectors hct hrt hc ls ρ ps hps us hus, List.map_map]
  rfl

end ProvedCore
