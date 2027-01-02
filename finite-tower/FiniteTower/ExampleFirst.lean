/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of finite-tower 0.4.0.
-/
import FiniteTower.First
import FiniteTower.Relabel

/-!
# The first cut on a small file

A file of four declarations with Lean's own numbers in its sorts, which con-leche's rules accept (`small_checks`); the same file with heights
(`small_relabels`), which these rules accept within 3 levels of types (`small_towerChecks`); and so a model of it in the tower with nothing
assumed (`small_model`). The sorts of the two files differ in one place: `Prop → Prop` lies in `Type`, `Sort 1`, for Lean, and in `Sort 2` here,
strictly above its domain.

Then a file of one definition, `((Prop → Prop) → Prop) → Prop`, that con-leche's rules accept (`high_checks`) and these do not within 3 levels,
whatever numbers its sorts are given (`high_refused`): each arrow to the left costs a level. Within 5 levels they accept it (`high_towerChecks`).
So a number of levels is a real limit.
-/

namespace FiniteTower
open Fragment
open TowerLib

/-- `Prop`. -/
abbrev prop : Expr := .sort .zero

/-- `fun p : Prop => p → p`. -/
abbrev selfImplies : Expr := .lam prop (.pi (.bvar 0) (.bvar 1))

/-- The small file, with the sort `t` of `Prop → Prop` left open: `theorem id_prop : ∀ p : Prop, p → p`; `def Pred : Sort t := Prop → Prop`;
`def Always : Pred → Prop := fun f => ∀ p, f p`; `theorem always_id : Always fun p => p → p`, proved by the first theorem. -/
def smallFile (t : Level) : List Decl :=
  [.thm "id_prop" ⟨[], .pi prop (.pi (.bvar 0) (.bvar 1)), .assumed⟩ (.lam prop (.lam (.bvar 0) (.bvar 0))),
   .defn "Pred" ⟨[], .sort t, .defn (.pi prop prop)⟩,
   .defn "Always" ⟨[], .pi (.const "Pred" []) prop, .defn (.lam (.const "Pred" []) (.pi prop (.app (.bvar 1) (.bvar 0))))⟩,
   .thm "always_id" ⟨[], .app (.const "Always" []) selfImplies, .assumed⟩ (.const "id_prop" [])]

/-- The definition of `High : Sort t := ((Prop → Prop) → Prop) → Prop`. -/
def highFile (t : Level) : List Decl := [.defn "High" ⟨[], .sort t, .defn (.pi (.pi (.pi prop prop) prop) prop)⟩]

/-- **con-leche's rules accept the small file**, with Lean's own number, `Type`. -/
theorem small_checks [LevelOracle] : Fragment.Checks Env.empty (smallFile (num 1)) := by
  let idTy := Expr.pi prop (.pi (.bvar 0) (.bvar 1))
  let idInfo : ConstInfo := ⟨[], idTy, .assumed⟩
  let pred := Expr.const "Pred" []
  let predInfo : ConstInfo := ⟨[], .sort (num 1), .defn (.pi prop prop)⟩
  let body := Expr.pi prop (.app (.bvar 1) (.bvar 0))
  let alwaysInfo : ConstInfo := ⟨[], .pi pred prop, .defn (.lam pred body)⟩
  let E₁ := Env.empty.add "id_prop" idInfo
  let E₂ := E₁.add "Pred" predInfo
  let E₃ := E₂.add "Always" alwaysInfo
  have himp (E : Env) : Fragment.Infer E [prop] (.pi (.bvar 0) (.bvar 1)) (.sort (.imax .zero .zero)) :=
    .pi (.bvar (A := prop) rfl) .refl (.bvar (A := prop) rfl) .refl
  have hId : Fragment.Infer Env.empty [] idTy (.sort (.imax (num 1) (.imax .zero .zero))) :=
    .pi .sort .refl (himp _) .refl
  have hPred : Fragment.Infer E₂ [] pred (.sort (num 1)) :=
    .const (ci := predInfo) rfl rfl
  have hf : Fragment.Infer E₂ [prop, pred] (.app (.bvar 1) (.bvar 0)) prop :=
    .app (A := prop) (B := prop) (.bvar (A := pred) rfl)
      (.delta (ci := predInfo) (v := .pi prop prop) rfl rfl rfl)
      (.bvar (A := prop) rfl) .refl
  have hBody : Fragment.Infer E₂ [pred] body (.sort (.imax (num 1) .zero)) :=
    .pi .sort .refl hf .refl
  have hStmt : Fragment.Infer E₃ [] (.app (.const "Always" []) selfImplies) prop :=
    .app (A := pred) (B := prop) (.const (ci := alwaysInfo) rfl rfl) .refl
      (.lam .sort .refl (himp _))
      (.symm (.redL (.delta (ci := predInfo) (v := .pi prop prop) rfl rfl rfl)
        (.pi .refl (.sort ((LevelOracle.eq_iff _ _).2 fun _ => rfl)))))
  have hProof : Fragment.DefEq E₃ [] idTy (.app (.const "Always" []) selfImplies) :=
    .symm (.redL (.trans (.appFn (.delta (ci := alwaysInfo) (v := .lam pred body) rfl rfl rfl)) .beta)
      (.pi .refl (.redL .beta .refl)))
  refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil)))
  · exact ⟨rfl, ⟨rfl, ⟨_, _, hId, .refl⟩,
      ⟨_, _, rfl, .lam .sort .refl
        (.lam (.bvar (A := prop) rfl) .refl (.bvar (A := .bvar 0) rfl)), .refl, rfl⟩, rfl⟩,
      ⟨_, _, hId, .refl, (LevelOracle.eq_iff _ _).2 fun _ => rfl⟩⟩
  · exact ⟨rfl, ⟨_, _, .sort, .refl⟩,
      ⟨_, _, rfl, .pi .sort .refl .sort .refl,
        .sort ((LevelOracle.eq_iff _ _).2 fun _ => rfl), rfl⟩, rfl⟩
  · exact ⟨rfl, ⟨_, _, .pi hPred .refl .sort .refl, .refl⟩,
      ⟨_, _, rfl, .lam hPred .refl hBody,
        .pi .refl (.sort ((LevelOracle.eq_iff _ _).2 fun _ => rfl)), rfl⟩, rfl⟩
  · exact ⟨rfl, ⟨rfl, ⟨_, _, hStmt, .refl⟩,
      ⟨_, _, rfl, .const (ci := idInfo) rfl rfl, hProof, rfl⟩, rfl⟩,
      ⟨_, _, hStmt, .refl, (LevelOracle.eq_iff _ _).2 fun _ => rfl⟩⟩

/-- The small file with heights is the small file with another number in one sort. -/
theorem small_relabels : Relabels (smallFile (num 1)) (smallFile (num 2)) := by
  let K : Copies := ⟨id, fun _ => [], fun _ => false⟩
  have hp {φ} : ExprCopy K φ prop prop := .sort (fun _ => Iff.rfl)
  have hc {φ} {c : Name} : ExprCopy K φ (.const c []) (.const c []) :=
    .const ⟨rfl, rfl⟩
  refine ⟨K, ?_, ?_⟩
  all_goals
    simp only [smallFile, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨⟨_, Or.inl rfl, ?_⟩, ⟨_, Or.inr (Or.inl rfl), ?_⟩,
      ⟨_, Or.inr (Or.inr (Or.inl rfl)), ?_⟩, ⟨_, Or.inr (Or.inr (Or.inr rfl)), ?_⟩⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, .pi hp (.pi .bvar .bvar), .lam hp (.lam .bvar .bvar)⟩
    · exact ⟨rfl, rfl, rfl, rfl, .sort (by intro ψ; simp [num, Level.eval]),
        _, _, rfl, rfl, .pi hp hp⟩
    · exact ⟨rfl, rfl, rfl, rfl, .pi hc hp, _, _, rfl, rfl,
        .lam hc (.pi hp (.app .bvar .bvar))⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, .app hc (.lam hp (.pi .bvar .bvar)), hc⟩

/-- **The small file with heights is accepted by these rules within 3 levels of types.** -/
theorem small_towerChecks [LevelOracle] : TowerChecks 3 (fun _ _ => False) (smallFile (num 2)) := by
  let idTy := Expr.pi prop (.pi (.bvar 0) (.bvar 1))
  let idInfo : ConstInfo := ⟨[], idTy, .assumed⟩
  let pred := Expr.const "Pred" []
  let predInfo : ConstInfo := ⟨[], .sort (num 2), .defn (.pi prop prop)⟩
  let body := Expr.pi prop (.app (.bvar 1) (.bvar 0))
  let alwaysInfo : ConstInfo := ⟨[], .pi pred prop, .defn (.lam pred body)⟩
  let E₁ := Env.empty.add "id_prop" idInfo
  let E₂ := E₁.add "Pred" predInfo
  let E₃ := E₂.add "Always" alwaysInfo
  let adm := admits fun _ _ => False
  have h1 : LevelLe (num 1) (num 3) := fun _ => by change 1 ≤ 3; decide
  have hp (E : Env) (Γ : List Expr) : Infer 3 adm E Γ prop (.sort (num 1)) :=
    .sort (fun _ => Nat.lt_succ_self 0) h1
  have himp (E : Env) : Infer 3 adm E [prop] (.pi (.bvar 0) (.bvar 1)) prop :=
    .pi (.bvar (A := prop) rfl) .refl (.bvar (A := prop) rfl) .refl
      (fun _ => ⟨Nat.zero_le _, Or.inl ⟨rfl, rfl⟩⟩)
  have hId : Infer 3 adm Env.empty [] idTy prop :=
    .pi (hp _ _) .refl (himp _) .refl (fun φ => ⟨h1 φ, Or.inl ⟨rfl, rfl⟩⟩)
  have hPred : Infer 3 adm E₂ [] pred (.sort (num 2)) :=
    .const (ci := predInfo) rfl rfl (fun _ => Or.inl rfl)
  have hf : Infer 3 adm E₂ [prop, pred] (.app (.bvar 1) (.bvar 0)) prop :=
    .app (A := prop) (B := prop) (.bvar (A := pred) rfl)
      (.delta (ci := predInfo) (v := .pi prop prop) rfl rfl rfl)
      (.bvar (A := prop) rfl) (.of .refl)
  have hBody : Infer 3 adm E₂ [pred] body prop :=
    .pi (hp _ _) .refl hf .refl (fun φ => ⟨h1 φ, Or.inl ⟨rfl, rfl⟩⟩)
  have hStmt : Infer 3 adm E₃ [] (.app (.const "Always" []) selfImplies) prop :=
    .app (A := pred) (B := prop) (.const (ci := alwaysInfo) rfl rfl (fun _ => Or.inl rfl)) .refl
      (.lam (hp _ _) .refl h1 (himp _))
      (.redR (.delta (ci := predInfo) (v := .pi prop prop) rfl rfl rfl) (.of .refl))
  have hProof : SubTy 3 adm E₃ [] idTy (.app (.const "Always" []) selfImplies) :=
    .redR (.trans (.appFn (.delta (ci := alwaysInfo) (v := .lam pred body) rfl rfl rfl)) .beta)
      (.pi .refl (.redR .beta (.of .refl)))
  refine Checks.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil)))
  · exact ⟨rfl, ⟨rfl, rfl, ⟨_, _, hId, .refl⟩,
      ⟨_, _, rfl, .lam (hp _ _) .refl h1
        (.lam (.bvar (A := prop) rfl) .refl (fun _ => Nat.zero_le _) (.bvar (A := .bvar 0) rfl)),
        .of .refl, rfl⟩, rfl⟩,
      ⟨_, _, hId, .refl, (LevelOracle.eq_iff _ _).2 fun _ => rfl⟩⟩
  · exact ⟨rfl, rfl, ⟨_, _, .sort (w := num 3) (fun _ => Nat.lt_succ_self 2) (fun _ => Nat.le_refl _), .refl⟩,
      ⟨_, _, rfl, .pi (w := num 2) (hp _ _) .refl (hp _ _) .refl
        (by intro φ; simp [num, Level.eval]), .of .refl, rfl⟩, rfl⟩
  · exact ⟨rfl, rfl, ⟨_, _, .pi (w := num 3) hPred .refl (hp _ _) .refl
        (by intro φ; simp [num, Level.eval]), .refl⟩,
      ⟨_, _, rfl, .lam hPred .refl (fun _ => Nat.le_succ 2) hBody, .of .refl, rfl⟩, rfl⟩
  · exact ⟨rfl, ⟨rfl, rfl, ⟨_, _, hStmt, .refl⟩,
      ⟨_, _, rfl, .const (ci := idInfo) rfl rfl (fun _ => Or.inl rfl), hProof, rfl⟩, rfl⟩,
      ⟨_, _, hStmt, .refl, (LevelOracle.eq_iff _ _).2 fun _ => rfl⟩⟩

/-- There is a level oracle: classical logic decides. The checker's own procedure is not spoken of. -/
theorem levelOracle_exists : Nonempty LevelOracle := by
  classical
  exact ⟨{
    le := fun u v => decide (∀ φ, u.eval φ ≤ v.eval φ)
    eq := fun u v => decide (∀ φ, u.eval φ = v.eval φ)
    le_iff := fun _ _ => decide_eq_true_iff
    eq_iff := fun _ _ => decide_eq_true_iff
  }⟩

/-- **The small file has a model in the tower with 3 levels of types over the natural numbers.** Nothing is assumed. -/
theorem small_model :
    letI := towerIndLib 3 (by decide)
    ∃ M : Name → List Nat → Tower.V 3, IsModel (Tower.V 3) (admits fun _ _ => False) M (constantsOf (smallFile (num 2))) := by
  letI := towerIndLib 3 (by decide)
  let P : Tower.V 3 := typeU 0
  let D := piV P (fun _ => P)
  let always := lamV D (fun f => piV P (fun p => app f p))
  let self := lamV P (fun p => piV p (fun _ => p))
  let proof := lamV P (fun p => lamV p (fun x => x))
  have hP : P ∈ˢ typeU 1 := typeU_mem_typeU_succ 0 (by change 0 < 3; decide)
  have hD : D ∈ˢ typeU 2 :=
    piV_mem_typeU (u := 1) (v := 1)
      (Or.inr ⟨by decide, by decide, by change 2 ≤ 3; decide⟩) hP (fun _ _ => hP)
  have htop {n : Nat} {X : Tower.V 3} (hn : n ≤ 3) (hx : X ∈ˢ typeU n) :
      X ∈ˢ univ (top (V := Tower.V 3)) :=
    univ_mono hn (Nat.le_refl _) (mem_univ_of_mem_typeU hx)
  have hAlways : always ∈ˢ piV D (fun _ => P) := by
    apply lamV_mem (htop (by decide) hD)
    · intro f hf
      exact piV_mem_typeU (v := 0) (Or.inl ⟨rfl, rfl⟩) hP (fun _ hp => app_mem_piV hf hp)
    · exact fun _ _ => IsTy_of_mem_typeU hP
  have hSelf : self ∈ˢ D := by
    apply lamV_mem (htop (by decide) hP)
    · intro p hp
      exact piV_mem_typeU (v := 0) (Or.inl ⟨rfl, rfl⟩) hp (fun _ _ => hp)
    · exact fun _ _ => IsTy_of_mem_typeU hP
  have hProof : proof ∈ˢ piV P (fun p => piV p (fun _ => p)) := by
    apply lamV_mem (htop (by decide) hP)
    · intro p hp
      exact lamV_mem (htop (Nat.zero_le _) hp) (fun _ hx => hx) (fun _ _ => IsTy_of_mem_typeU hp)
    · exact fun _ _ => IsTy_piV
  have hLast : proof ∈ˢ app always self := by
    unfold always
    rw [app_lamV hSelf]
    have he : piV P (fun p => app self p) = piV P (fun p => piV p (fun _ => p)) :=
      piV_congr fun _ hp => app_lamV hp
    rw [he]
    exact hProof
  refine ⟨fun c _ => if c = "Pred" then D else if c = "Always" then always else proof, ?_⟩
  intro c ci hc
  obtain ⟨d, hd, hc⟩ := hc
  simp [smallFile] at hd
  rcases hd with rfl | rfl | rfl | rfl <;>
    simp [Decl.stores, Decl.apply, Env.add, Env.empty] at hc <;>
    rcases hc with ⟨rfl, rfl⟩ <;> intro vals _ _
  · exact ⟨hProof, trivial⟩
  · exact ⟨hD, rfl⟩
  · exact ⟨hAlways, rfl⟩
  · exact ⟨hLast, trivial⟩

/-- **con-leche's rules accept the file `High`**, with Lean's own number, `Type`. -/
theorem high_checks [LevelOracle] : Fragment.Checks Env.empty (highFile (num 1)) := by
  have arrow : Fragment.Infer Env.empty [] (.pi prop prop)
      (.sort (.imax (num 1) (num 1))) := .pi .sort .refl .sort .refl
  have double := Fragment.Infer.pi arrow .refl (B := prop) .sort .refl
  have triple := Fragment.Infer.pi double .refl (B := prop) .sort .refl
  refine .cons ?_ .nil
  exact ⟨rfl, ⟨_, _, .sort, .refl⟩,
    ⟨_, _, rfl, triple, .sort ((LevelOracle.eq_iff _ _).2 fun _ => rfl), rfl⟩, rfl⟩

/-- No head reduction changes a sort, even through a chain of steps. -/
theorem example_first_red_sort [LevelOracle] {N : Nat} {adm : Name → List Nat → Prop}
    {E : Env} {Γ : List Expr} {u : Level} {e : Expr} (h : Red N adm E Γ (.sort u) e) :
    e = .sort u := by
  have spine (f : Expr) (args : List Expr) (hne : f ≠ .sort u) : f.mkAppN args ≠ .sort u := by
    induction args generalizing f with
    | nil => exact hne
    | cons a args ih => exact ih (.app f a) (by intro he; cases he)
  suffices Expr.sort u = .sort u → e = .sort u from this rfl
  apply Red.recOn h
    (motive_1 := fun _ a b _ => a = .sort u → b = .sort u)
    (motive_2 := fun _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True)
    (motive_5 := fun _ _ _ _ => True)
    (motive_6 := fun _ _ _ _ => True)
    (refl := fun he => he)
    (trans := fun _ _ left right he => right (left he))
  all_goals
    intros
    first
    | exact True.intro
    | rename_i he; cases he
    | rename_i he; exact absurd he (spine _ _ (by intro hc; cases hc))

/-- At any valuation, a copied arrow to Prop has height strictly above its domain. -/
theorem example_first_arrow [LevelOracle] {N : Nat} {adm : Name → List Nat → Prop}
    {E : Env} {Γ : List Expr} {K : Copies} {φ : Name → Nat} {A e T : Expr}
    (hc : ExprCopy K φ (.pi A prop) e) (ht : Infer N adm E Γ e T) (ψ : Name → Nat) :
    ∃ a s u w, ExprCopy K φ A a ∧ Infer N adm E Γ a s ∧ Red N adm E Γ s (.sort u) ∧
      T = .sort w ∧ u.eval ψ < w.eval ψ ∧ w.eval ψ ≤ N := by
  cases hc with
  | pi ha hb =>
    cases hb with
    | sort _ =>
      cases ht with
      | pi hA rA hB rB height =>
        cases hB with
        | sort lt _ =>
          cases example_first_red_sort rB
          obtain ⟨_, hz | hw⟩ := height ψ
          · have hpos := lt ψ
            omega
          · exact ⟨_, _, _, _, ha, hA, rA, rfl, hw.1, hw.2.2⟩

/-- **These rules do not accept it within 3 levels**, whatever numbers its sorts are given. -/
theorem high_refused [LevelOracle] {elims : Name → Nat → Prop} {ds : List Decl} (h : Relabels (highFile (num 1)) ds) : ¬ TowerChecks 3 elims ds := by
  obtain ⟨K, fromOld, toNew⟩ := h
  intro checks
  cases ds with
  | nil =>
    obtain ⟨_, hm, _⟩ := toNew _ (List.mem_cons_self ..)
    cases hm
  | cons d ds =>
    obtain ⟨old, hm, hc⟩ := fromOld d (List.mem_cons_self ..)
    simp only [highFile, List.mem_singleton] at hm
    subst old
    cases checks with
    | cons hd _ =>
      cases d with
      | defn c ci =>
        obtain ⟨_, _, _, _, _, v, v', hv, hv', copy⟩ := hc
        cases hv
        obtain ⟨_, _, _, ⟨value, T, hval, hT, _, _⟩, _⟩ := hd
        rw [hv'] at hval
        cases hval
        let ψ : Name → Nat := fun _ => 0
        obtain ⟨_, _, _, _, c₂, t₂, r₂, _, lt₃, bound⟩ := example_first_arrow copy hT ψ
        obtain ⟨_, _, _, _, c₁, t₁, r₁, rfl, lt₂, _⟩ := example_first_arrow c₂ t₂ ψ
        obtain ⟨_, _, _, _, c₀, t₀, r₀, rfl, lt₁, _⟩ := example_first_arrow c₁ t₁ ψ
        cases example_first_red_sort r₂
        cases example_first_red_sort r₁
        cases c₀ with
        | sort _ =>
          cases t₀ with
          | sort lt _ =>
            cases example_first_red_sort r₀
            have lt₀ := lt ψ
            omega
      | _ => cases hc

/-- Within 5 levels they accept it, in `Sort 4`. -/
theorem high_towerChecks [LevelOracle] : TowerChecks 5 (fun _ _ => False) (highFile (num 4)) := by
  have hp (Γ : List Expr) : Infer 5 (admits fun _ _ => False) Env.empty Γ prop (.sort (num 1)) :=
    .sort (fun _ => Nat.lt_succ_self 0) (fun _ => by change 1 ≤ 5; decide)
  have arrow : Infer 5 (admits fun _ _ => False) Env.empty [] (.pi prop prop) (.sort (num 2)) :=
    .pi (hp _) .refl (hp _) .refl (by intro φ; simp [num, Level.eval])
  have double := Infer.pi (w := num 3) arrow .refl (hp _) .refl (by intro φ; simp [num, Level.eval])
  have triple := Infer.pi (w := num 4) double .refl (hp _) .refl (by intro φ; simp [num, Level.eval])
  refine Checks.cons ?_ .nil
  exact ⟨rfl, rfl, ⟨_, num 5, .sort (w := num 5) (fun _ => Nat.lt_succ_self 4) (fun _ => Nat.le_refl _), .refl⟩,
    ⟨_, _, rfl, triple, .of .refl, rfl⟩, rfl⟩

end FiniteTower
