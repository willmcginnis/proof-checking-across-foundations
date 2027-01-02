/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of finite-tower 0.4.0.
-/
import FiniteTower.Main

/-!
# The whole theorem on a small file with inductive types

A file of five declarations: a proposition with no constructor, a type with `zero` and `succ`, a function on it defined with its recursor, and two theorems
that hold because the recursor computes. con-leche's rules accept it (`num_checks`) and so do these within 3 levels of types (`num_towerChecks`), with the
same numbers in its sorts. So it has a model in the tower with nothing assumed (`num_model`), and no file that begins with it and is accepted within 3
levels proves the empty proposition (`num_no_proof_of_nothing`).
-/

namespace FiniteTower
open Fragment
open TowerLib

/-- `inductive Nothing : Prop`, with no constructor. -/
def nothingSpec : IndSpec :=
  { name := "Nothing", lparams := [], params := [], indices := [], sort := .zero, ctors := [], recName := "Nothing.rec", large := true, elim := "u" }

/-- `inductive Num : Type | zero | succ (n : Num)`. -/
def numSpec : IndSpec :=
  { name := "Num", lparams := [], params := [], indices := [], sort := num 1,
    ctors := [⟨"Num.zero", [], []⟩, ⟨"Num.succ", [.reflexive [] []], []⟩], recName := "Num.rec", large := true, elim := "u" }

/-- `Num.rec.{1} (fun _ => Prop) (∀ p : Prop, p → p) (fun _ _ => Nothing) n`, at a variable `n`. -/
def isZeroBody : Expr :=
  .app (.app (.app (.app (.const "Num.rec" [num 1]) (.lam (.const "Num" []) (.sort .zero)))
    (.pi (.sort .zero) (.pi (.bvar 0) (.bvar 1)))) (.lam (.const "Num" []) (.lam (.sort .zero) (.const "Nothing" [])))) (.bvar 0)

/-- The file: `Nothing`; `Num`; `def IsZero : Num → Prop`, which is `∀ p : Prop, p → p` at `zero` and `Nothing` at a successor;
`theorem isZero_zero : IsZero zero := fun p h => h`; `theorem not_isZero_succ : ∀ n : Num, IsZero (succ n) → Nothing := fun n h => h`. -/
def numFile : List Decl :=
  [.ind nothingSpec,
   .ind numSpec,
   .defn "IsZero" ⟨[], .pi (.const "Num" []) (.sort .zero), .defn (.lam (.const "Num" []) isZeroBody)⟩,
   .thm "isZero_zero" ⟨[], .app (.const "IsZero" []) (.const "Num.zero" []), .assumed⟩ (.lam (.sort .zero) (.lam (.bvar 0) (.bvar 0))),
   .thm "not_isZero_succ" ⟨[], .pi (.const "Num" []) (.pi (.app (.const "IsZero" []) (.app (.const "Num.succ" []) (.bvar 0))) (.const "Nothing" [])), .assumed⟩
     (.lam (.const "Num" []) (.lam (.app (.const "IsZero" []) (.app (.const "Num.succ" []) (.bvar 0))) (.bvar 0)))]

/-- The elimination levels at which the recursors are used: `Prop` for both, as the check of a block asks, and `Sort 1` for that of `Num`. -/
def numElims (c : Name) (k : Nat) : Prop := (c = "Nothing.rec" ∧ k = 0) ∨ (c = "Num.rec" ∧ k ≤ 1)

/-- The generated types of the empty family and its eliminator. -/
theorem example_inductive_empty_types :
    let D := Expr.const "Nothing" []
    nothingSpec.indType = .sort .zero ∧
    nothingSpec.recType = .pi (.pi D (.sort (.param "u"))) (.pi D (.app (.bvar 1) (.bvar 0))) :=
  ⟨rfl, rfl⟩

/-- The recursor and its rules have the same three initial binders, for the motive and the two cases. -/
theorem example_inductive_num_types :
    let N := Expr.const "Num" []
    let z := Expr.const "Num.zero" []
    let s := Expr.const "Num.succ" []
    let M := Expr.pi N (.sort (.param "u"))
    let Z := Expr.app (.bvar 0) z
    let S := Expr.pi N (.pi (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app s (.bvar 1))))
    let bind := fun B => Expr.pi M (.pi Z (.pi S B))
    numSpec.indType = .sort (num 1) ∧
    numSpec.ctorType ⟨"Num.zero", [], []⟩ = N ∧
    numSpec.ctorType ⟨"Num.succ", [.reflexive [] []], []⟩ = .pi N N ∧
    numSpec.recType = bind (.pi N (.app (.bvar 3) (.bvar 0))) ∧
    numSpec.ruleType ⟨"Num.zero", [], []⟩ = bind (.app (.bvar 2) z) ∧
    numSpec.ruleType ⟨"Num.succ", [.reflexive [] []], []⟩ =
      bind (.pi N (.app (.bvar 3) (.app s (.bvar 0)))) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The two blocks have fresh, distinct names and are in scope when installed in this order. -/
theorem example_inductive_scope :
    let E := nothingSpec.install Env.empty
    (nothingSpec.name :: nothingSpec.recName :: nothingSpec.ctors.map (·.name)).Nodup ∧
    nothingSpec.Scoped Env.empty ∧
    (numSpec.name :: numSpec.recName :: numSpec.ctors.map (·.name)).Nodup ∧
    (∀ m ∈ numSpec.name :: numSpec.recName :: numSpec.ctors.map (·.name), E.find? m = none) ∧
    numSpec.Scoped E := by
  refine ⟨by decide, ?_, by decide, ?_, ?_⟩
  · simp [IndSpec.Scoped, IndSpec.NestScoped, nothingSpec]
  · intro m hm
    change m ∈ ["Num", "Num.rec", "Num.zero", "Num.succ"] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> rfl
  · simp [IndSpec.Scoped, IndSpec.NestScoped, numSpec, num, Level.paramsIn, IndSpec.nI]
    constructor
    all_goals
      intro i f hf
      cases i <;> simp at hf
      subst f
      simp [IndSpec.fieldScoped, IndSpec.fieldNoRecDep, IndSpec.nI]

/-- The zero rule computes in both reduction relations. -/
theorem example_inductive_zero_red [LevelOracle] (E : Env) (Γ : List Expr)
    (hd : E.find? "IsZero" = some ⟨[], .pi (.const "Num" []) (.sort .zero),
      .defn (.lam (.const "Num" []) isZeroBody)⟩)
    (hr : E.find? "Num.rec" = some numSpec.recInfo)
    (hi : E.find? "Num" = some numSpec.indInfo)
    (hc : E.find? "Num.zero" = some (numSpec.ctorInfo ⟨"Num.zero", [], []⟩)) :
    let lhs := Expr.app (.const "IsZero" []) (.const "Num.zero" [])
    let rhs := Expr.pi (.sort .zero) (.pi (.bvar 0) (.bvar 1))
    Fragment.Red E Γ lhs rhs ∧ Red 3 (admits numElims) E Γ lhs rhs := by
  let N := Expr.const "Num" []
  let P := Expr.sort .zero
  let M := Expr.lam N P
  let Z := Expr.pi P (.pi (.bvar 0) (.bvar 1))
  let S := Expr.lam N (.lam P (.const "Nothing" []))
  let a := Expr.const "Num.zero" []
  let rule := numSpec.rules.getD 0 ⟨"", 0, P, none, false⟩
  constructor
  all_goals
    refine .trans (.trans (.appFn (.delta hd rfl rfl)) .beta) (.trans
      (.iotaStrict (c := "Num.rec") (us := [num 1]) (ci := numSpec.recInfo)
        (numParams := 0) (numMotives := 1) (numMinors := 2) (numIndices := 0) (rules := numSpec.rules)
        (args := [M, Z, S, a]) (major := a) (cj := "Num.zero") (usj := []) (margs := []) (rl := rule)
        (dM := N) (bM := .app M (.bvar 0)) (I₀ := "Num") (ls₀ := []) (dargs := [])
        (nP₀ := 0) (nI₀ := 0) (cs₀ := ["Num.zero", "Num.succ"]) (S₀ := numSpec)
        (residual := N) (I := "Num") (lsI := []) (rps := []) (ridx := [])
        hr rfl rfl rfl rfl .refl rfl (List.mem_cons_self ..) rfl rfl
        hc rfl rfl rfl rfl rfl hi rfl rfl rfl rfl ((LevelOracle.le_iff _ _).2 fun _ => Nat.le_refl 1)
        rfl (by simp) rfl rfl rfl (by simp)) ?_)
    exact .trans (.appFn (.appFn .beta)) (.trans (.appFn .beta) .beta)

/-- The successor rule computes in both reduction relations, without evaluating the recursive call. -/
theorem example_inductive_succ_red [LevelOracle] (E : Env) (Γ : List Expr)
    (hd : E.find? "IsZero" = some ⟨[], .pi (.const "Num" []) (.sort .zero),
      .defn (.lam (.const "Num" []) isZeroBody)⟩)
    (hr : E.find? "Num.rec" = some numSpec.recInfo)
    (hi : E.find? "Num" = some numSpec.indInfo)
    (hc : E.find? "Num.succ" = some (numSpec.ctorInfo ⟨"Num.succ", [.reflexive [] []], []⟩)) :
    let lhs := Expr.app (.const "IsZero" []) (.app (.const "Num.succ" []) (.bvar 1))
    let rhs := Expr.const "Nothing" []
    Fragment.Red E Γ lhs rhs ∧ Red 3 (admits numElims) E Γ lhs rhs := by
  let N := Expr.const "Num" []
  let P := Expr.sort .zero
  let M := Expr.lam N P
  let Z := Expr.pi P (.pi (.bvar 0) (.bvar 1))
  let S := Expr.lam N (.lam P (.const "Nothing" []))
  let n := Expr.bvar 1
  let a := Expr.app (.const "Num.succ" []) n
  let rule := numSpec.rules.getD 1 ⟨"", 0, P, none, false⟩
  constructor
  all_goals
    refine .trans (.trans (.appFn (.delta hd rfl rfl)) .beta) (.trans
      (.iotaStrict (c := "Num.rec") (us := [num 1]) (ci := numSpec.recInfo)
        (numParams := 0) (numMotives := 1) (numMinors := 2) (numIndices := 0) (rules := numSpec.rules)
        (args := [M, Z, S, a]) (major := a) (cj := "Num.succ") (usj := []) (margs := [n]) (rl := rule)
        (dM := N) (bM := .app M (.bvar 0)) (I₀ := "Num") (ls₀ := []) (dargs := [])
        (nP₀ := 0) (nI₀ := 0) (cs₀ := ["Num.zero", "Num.succ"]) (S₀ := numSpec)
        (residual := N) (I := "Num") (lsI := []) (rps := []) (ridx := [])
        hr rfl rfl rfl rfl .refl rfl (List.mem_cons_of_mem _ (List.mem_cons_self ..)) rfl rfl
        hc rfl rfl rfl rfl rfl hi rfl rfl rfl rfl ((LevelOracle.le_iff _ _).2 fun _ => Nat.le_refl 1)
        rfl (by simp) rfl rfl rfl (by simp)) ?_)
    exact .trans (.appFn (.appFn (.appFn .beta))) (.trans (.appFn (.appFn .beta))
      (.trans (.appFn .beta) (.trans .beta (.trans (.appFn .beta) .beta))))

/-- Type the common prefix once and finish it with the major premise or either constructor. -/
theorem example_inductive_rec [LevelOracle] (E : Env) :
    let C := numSpec.envCtors E
    (∃ T, Fragment.Infer C [] numSpec.recType T) ∧
    ∀ c ∈ numSpec.ctors, ∃ T, Fragment.Infer C [] (numSpec.ruleType c) T := by
  let C := numSpec.envCtors E
  let N := Expr.const "Num" []
  let z := Expr.const "Num.zero" []
  let s := Expr.const "Num.succ" []
  let u := Level.param "u"
  let M := Expr.pi N (.sort u)
  let Z := Expr.app (.bvar 0) z
  let S := Expr.pi N (.pi (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app s (.bvar 1))))
  have hN (Γ) : Fragment.Infer C Γ N (.sort (num 1)) :=
    .const (ci := numSpec.indInfo) rfl rfl
  have hz (Γ) : Fragment.Infer C Γ z N :=
    .const (ci := numSpec.ctorInfo ⟨"Num.zero", [], []⟩) rfl rfl
  have hs {Γ a} (ha : Fragment.Infer C Γ a N) : Fragment.Infer C Γ (.app s a) N :=
    .app (A := N) (B := N)
      (.const (ci := numSpec.ctorInfo ⟨"Num.succ", [.reflexive [] []], []⟩) rfl rfl) .refl ha .refl
  have hm {Γ : List Expr} {i : Nat} {a} (hi : Γ[i]? = some M) (ha : Fragment.Infer C Γ a N) :
      Fragment.Infer C Γ (.app (.bvar i) a) (.sort u) :=
    .app (A := N) (B := .sort u) (.bvar hi) .refl ha .refl
  have hM : Fragment.Infer C [] M (.sort (.imax (num 1) (.succ u))) :=
    .pi (hN _) .refl .sort .refl
  have hZ : Fragment.Infer C [M] Z (.sort u) := hm rfl (hz _)
  have hS : Fragment.Infer C [Z, M] S (.sort (.imax (num 1) (.imax u u))) :=
    .pi (hN _) .refl (.pi (hm rfl (.bvar (A := N) rfl)) .refl
      (hm rfl (hs (.bvar (A := N) rfl))) .refl) .refl
  have bind {B v} (hb : Fragment.Infer C [S, Z, M] B (.sort v)) :
      ∃ T, Fragment.Infer C [] (.pi M (.pi Z (.pi S B))) T :=
    ⟨_, .pi hM .refl (.pi hZ .refl (.pi hS .refl hb .refl) .refl) .refl⟩
  obtain ⟨_, _, _, hrec, hzero, hsucc⟩ := example_inductive_num_types
  constructor
  · rw [hrec]
    exact bind (.pi (hN _) .refl (hm rfl (.bvar (A := N) rfl)) .refl)
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · rw [hzero]
      exact bind (hm rfl (hz _))
    · obtain rfl := List.mem_singleton.mp hc
      rw [hsucc]
      exact bind (.pi (hN _) .refl (hm rfl (hs (.bvar (A := N) rfl))) .refl)

/-- The only field is a direct recursive argument. Its telescope has no binders to check. -/
theorem example_inductive_field (c : CtorSpec) (hc : c ∈ numSpec.ctors) :
    (∀ (i : Nat) (A : Expr), (numSpec.fieldCtx c.fields)[i]? = some A → A = .const "Num" []) ∧
    (∀ (i : Nat) (tele es : List Expr), c.fields[i]? = some (.reflexive tele es) → tele = []) := by
  rcases List.mem_cons.mp hc with rfl | hc
  · simp [IndSpec.fieldCtx]
  · obtain rfl := List.mem_singleton.mp hc
    constructor
    · intro i A hi
      change [Expr.const "Num" []][i]? = some A at hi
      cases i <;> simp at hi
      exact hi.symm
    · intro i tele es hi
      change [Field.reflexive [] []][i]? = some (.reflexive tele es) at hi
      cases i <;> simp at hi
      exact hi.1

/-- The empty eliminator is well typed, and the sole recursive field of Num has the family's sort. -/
theorem example_inductive_blocks [LevelOracle] :
    nothingSpec.Ok Env.empty ∧ numSpec.Ok (nothingSpec.install Env.empty) := by
  obtain ⟨dn, ds, nn, nf, ns⟩ := example_inductive_scope
  obtain ⟨di, dr⟩ := example_inductive_empty_types
  obtain ⟨ni, nz, nsu, _⟩ := example_inductive_num_types
  constructor
  · refine ⟨dn, fun _ _ => rfl, ds, ?_, ?_, fun _ _ => by decide, ?_⟩
    · rw [di]
      exact ⟨_, .sort⟩
    · intro c hc
      cases hc
    · rw [dr]
      let D := Expr.const "Nothing" []
      let M := Expr.pi D (.sort (.param "u"))
      have hD (Γ) : Fragment.Infer (nothingSpec.envCtors Env.empty) Γ D (.sort .zero) :=
        .const (ci := nothingSpec.indInfo) rfl rfl
      have hbody : Fragment.Infer (nothingSpec.envCtors Env.empty) [D, M]
          (.app (.bvar 1) (.bvar 0)) (.sort (.param "u")) :=
        .app (A := D) (B := .sort (.param "u")) (.bvar (A := M) rfl) .refl (.bvar (A := D) rfl) .refl
      exact ⟨_, .pi (.pi (hD _) .refl .sort .refl) .refl (.pi (hD _) .refl hbody .refl) .refl⟩
  · let E := nothingSpec.install Env.empty
    have hN (Γ) : Fragment.Infer (numSpec.envInd E) Γ (.const "Num" []) (.sort (num 1)) :=
      .const (ci := numSpec.indInfo) rfl rfl
    have hpos : numSpec.NeverProp := (LevelOracle.le_iff _ _).2 fun _ => Nat.le_refl 1
    obtain ⟨hrec, hrule⟩ := example_inductive_rec E
    refine ⟨nn, nf, ns, ?_, ?_, fun _ h => False.elim (h hpos), hrec⟩
    · rw [ni]
      exact ⟨_, .sort⟩
    · intro c hc
      refine ⟨?_, ?_, ?_, hrule c hc⟩
      · rcases List.mem_cons.mp hc with rfl | hc
        · rw [nz]
          exact ⟨_, _, hN _, .refl⟩
        · obtain rfl := List.mem_singleton.mp hc
          rw [nsu]
          exact ⟨_, _, .pi (hN _) .refl (hN _) .refl, .refl⟩
      · intro i A hi
        obtain rfl := (example_inductive_field c hc).1 i A hi
        exact ⟨_, _, hN _, .refl, .inr hpos, fun _ h => False.elim (h hpos)⟩
      · intro i tele es hi
        obtain rfl := (example_inductive_field c hc).2 i tele es hi
        simp

/-- Apply the recursor to the constant motive. Both occurrences of the motive in the step reduce to Prop. -/
theorem example_inductive_isZero [LevelOracle] :
    let E := numSpec.install (nothingSpec.install Env.empty)
    let N := Expr.const "Num" []
    Fragment.DefOk E "IsZero" ⟨[], .pi N (.sort .zero), .defn (.lam N isZeroBody)⟩ := by
  let E := numSpec.install (nothingSpec.install Env.empty)
  let N := Expr.const "Num" []
  let P := Expr.sort .zero
  let z := Expr.const "Num.zero" []
  let s := Expr.const "Num.succ" []
  let M := Expr.lam N P
  let Z := Expr.pi P (.pi (.bvar 0) (.bvar 1))
  let S := Expr.lam N (.lam P (.const "Nothing" []))
  let step := Expr.pi N (.pi (.app M (.bvar 0)) (.app M (.app s (.bvar 1))))
  let tailTy := Expr.pi N (.app M (.bvar 0))
  have hN (Γ) : Fragment.Infer E Γ N (.sort (num 1)) :=
    .const (ci := numSpec.indInfo) rfl rfl
  have hM : Fragment.Infer E [N] M (.pi N (.sort (num 1))) := .lam (hN _) .refl .sort
  have hZ : Fragment.Infer E [N] Z (.sort (.imax (num 1) (.imax .zero .zero))) :=
    .pi .sort .refl (.pi (.bvar (A := P) rfl) .refl (.bvar (A := P) rfl) .refl) .refl
  have hS : Fragment.Infer E [N] S (.pi N (.pi P P)) :=
    .lam (hN _) .refl (.lam .sort .refl (.const (ci := nothingSpec.indInfo) rfl rfl))
  have hrec : Fragment.Infer E [N] (.const "Num.rec" [num 1])
      (numSpec.recType.instL numSpec.recLparams [num 1]) :=
    .const (ci := numSpec.recInfo) rfl rfl
  rw [example_inductive_num_types.2.2.2.1] at hrec
  have hm : Fragment.Infer E [N] (.app (.const "Num.rec" [num 1]) M)
      (.pi (.app M z) (.pi step tailTy)) :=
    .app hrec .refl hM .refl
  have hz : Fragment.Infer E [N] (.app (.app (.const "Num.rec" [num 1]) M) Z) (.pi step tailTy) :=
    .app hm .refl hZ (.symm (.redL .beta (.sort ((LevelOracle.eq_iff _ _).2 fun _ => rfl))))
  have hs : Fragment.Infer E [N] (.app (.app (.app (.const "Num.rec" [num 1]) M) Z) S) tailTy :=
    .app hz .refl hS (.pi .refl (.pi (.symm (.redL .beta .refl)) (.symm (.redL .beta .refl))))
  have hbody : Fragment.Infer E [N] isZeroBody (.app M (.bvar 0)) :=
    .app (A := N) (B := .app M (.bvar 0)) hs .refl (.bvar (A := N) rfl) .refl
  exact ⟨rfl, ⟨_, _, .pi (hN _) .refl .sort .refl, .refl⟩,
    ⟨_, _, rfl, .lam (hN _) .refl hbody, .pi .refl (.redL .beta .refl), rfl⟩, rfl⟩

/-- **con-leche's rules accept the file.** -/
theorem num_checks [LevelOracle] : Fragment.Checks Env.empty numFile := by
  let N := Expr.const "Num" []
  let P := Expr.sort .zero
  let D := Expr.const "Nothing" []
  let z := Expr.const "Num.zero" []
  let s := Expr.const "Num.succ" []
  let I := Expr.const "IsZero" []
  let info : ConstInfo := ⟨[], .pi N P, .defn (.lam N isZeroBody)⟩
  let E := (numSpec.install (nothingSpec.install Env.empty)).add "IsZero" info
  let F := E.add "isZero_zero" ⟨[], .app I z, .assumed⟩
  let A := Expr.app I (.app s (.bvar 0))
  have hzero : Fragment.Infer E [] (.app I z) P :=
    .app (A := N) (B := P) (.const (ci := info) rfl rfl) .refl
      (.const (ci := numSpec.ctorInfo ⟨"Num.zero", [], []⟩) rfl rfl) .refl
  have hN : Fragment.Infer F [] N (.sort (num 1)) := .const (ci := numSpec.indInfo) rfl rfl
  have hs : Fragment.Infer F [N] (.app s (.bvar 0)) N :=
    .app (A := N) (B := N)
      (.const (ci := numSpec.ctorInfo ⟨"Num.succ", [.reflexive [] []], []⟩) rfl rfl) .refl
      (.bvar (A := N) rfl) .refl
  have hA : Fragment.Infer F [N] A P :=
    .app (A := N) (B := P) (.const (ci := info) rfl rfl) .refl hs .refl
  have hsucc : Fragment.Infer F [] (.pi N (.pi A D)) (.sort (.imax (num 1) (.imax .zero .zero))) :=
    .pi hN .refl (.pi hA .refl (.const (ci := nothingSpec.indInfo) rfl rfl) .refl) .refl
  have rz := (example_inductive_zero_red E [] rfl rfl rfl rfl).1
  have rs := (example_inductive_succ_red F [A, N] rfl rfl rfl rfl).1
  obtain ⟨hd, hn⟩ := example_inductive_blocks
  refine .cons hd (.cons hn (.cons example_inductive_isZero (.cons ?_ (.cons ?_ .nil))))
  · exact ⟨rfl, ⟨rfl, ⟨_, _, hzero, .refl⟩,
      ⟨_, _, rfl, .lam .sort .refl
        (.lam (.bvar (A := P) rfl) .refl (.bvar (A := .bvar 0) rfl)),
        .symm (.redL rz .refl), rfl⟩, rfl⟩,
      ⟨_, _, hzero, .refl, (LevelOracle.eq_iff _ _).2 fun _ => rfl⟩⟩
  · exact ⟨rfl, ⟨rfl, ⟨_, _, hsucc, .refl⟩,
      ⟨_, _, rfl, .lam hN .refl (.lam hA .refl (.bvar (A := A) rfl)),
        .pi .refl (.pi .refl (.redL rs .refl)), rfl⟩, rfl⟩,
      ⟨_, _, hsucc, .refl, (LevelOracle.eq_iff _ _).2 fun _ => rfl⟩⟩

/-- At either admitted level, the motive and the step fit at height two and the prefix at three. -/
theorem example_inductive_rec_tower [LevelOracle] (E : Env) (u : Level) (hu : LevelLe u (num 1)) :
    let C := numSpec.envCtors E
    let adm := admits numElims
    (∃ T, Infer 3 adm C [] (numSpec.recType.instL numSpec.recLparams [u]) T) ∧
    ∀ c ∈ numSpec.ctors, ∃ T, Infer 3 adm C [] ((numSpec.ruleType c).instL numSpec.recLparams [u]) T := by
  let adm := admits numElims
  let C := numSpec.envCtors E
  let N := Expr.const "Num" []
  let z := Expr.const "Num.zero" []
  let s := Expr.const "Num.succ" []
  let M := Expr.pi N (.sort u)
  let Z := Expr.app (.bvar 0) z
  let S := Expr.pi N (.pi (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app s (.bvar 1))))
  have hN (Γ) : Infer 3 adm C Γ N (.sort (num 1)) :=
    .const (ci := numSpec.indInfo) rfl rfl (fun _ => .inl rfl)
  have hz (Γ) : Infer 3 adm C Γ z N :=
    .const (ci := numSpec.ctorInfo ⟨"Num.zero", [], []⟩) rfl rfl (fun _ => .inl rfl)
  have hs {Γ a} (ha : Infer 3 adm C Γ a N) : Infer 3 adm C Γ (.app s a) N :=
    .app (A := N) (B := N)
      (.const (ci := numSpec.ctorInfo ⟨"Num.succ", [.reflexive [] []], []⟩) rfl rfl (fun _ => .inl rfl)) .refl ha (.of .refl)
  have hm {Γ : List Expr} {i : Nat} {a} (hi : Γ[i]? = some M) (ha : Infer 3 adm C Γ a N) :
      Infer 3 adm C Γ (.app (.bvar i) a) (.sort u) :=
    .app (A := N) (B := .sort u) (.bvar hi) .refl ha (.of .refl)
  have h2 : LevelLe (num 2) (num 3) := fun _ => Nat.le_succ 2
  have h12 : PiHeight 3 (num 1) (num 2) (num 2) := by intro φ; simp [num, Level.eval]
  have hu2 : PiHeight 3 (num 1) u (num 2) := fun φ =>
    ⟨by change 1 ≤ 3; decide, .inr ⟨Nat.lt_succ_self 1, Nat.le_succ_of_le (hu φ), h2 φ⟩⟩
  have hM : Infer 3 adm C [] M (.sort (num 2)) :=
    .pi (hN _) .refl (.sort (w := num 2) (fun φ => Nat.lt_succ_of_le (hu φ)) h2) .refl h12
  have hZ : Infer 3 adm C [M] Z (.sort u) := hm rfl (hz _)
  have hS : Infer 3 adm C [Z, M] S (.sort (num 2)) :=
    .pi (hN _) .refl (.pi (w := num 2) (hm rfl (.bvar (A := N) rfl)) .refl
      (hm rfl (hs (.bvar (A := N) rfl))) .refl
      (fun φ => ⟨Nat.le_trans (hu φ) (by change 1 ≤ 3; decide),
        .inr ⟨Nat.lt_succ_of_le (hu φ), Nat.le_succ_of_le (hu φ), h2 φ⟩⟩)) .refl h12
  have bind {B v} (hv : LevelLe v (num 3)) (hb : Infer 3 adm C [S, Z, M] B (.sort v)) :
      ∃ T, Infer 3 adm C [] (.pi M (.pi Z (.pi S B))) T := by
    have hS' : PiHeight 3 (num 2) v (num 3) :=
      fun φ => ⟨h2 φ, .inr ⟨Nat.lt_succ_self 2, hv φ, Nat.le_refl 3⟩⟩
    have hZ' : PiHeight 3 u (num 3) (num 3) :=
      fun φ => ⟨Nat.le_trans (hu φ) (by change 1 ≤ 3; decide),
        .inr ⟨Nat.lt_succ_of_le (Nat.le_succ_of_le (hu φ)), Nat.le_refl 3, Nat.le_refl 3⟩⟩
    exact ⟨_, .pi (w := num 3) hM .refl (.pi hZ .refl (.pi hS .refl hb .refl hS') .refl hZ')
      .refl (by intro φ; simp [num, Level.eval])⟩
  obtain ⟨_, _, _, hrec, hzero, hsucc⟩ := example_inductive_num_types
  constructor
  · rw [hrec]
    exact bind h2 (.pi (hN _) .refl (hm rfl (.bvar (A := N) rfl)) .refl hu2)
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · rw [hzero]
      exact bind (v := u) (fun φ => Nat.le_trans (hu φ) (by change 1 ≤ 3; decide)) (hm rfl (hz _))
    · obtain rfl := List.mem_singleton.mp hc
      rw [hsucc]
      exact bind h2 (.pi (hN _) .refl (hm rfl (hs (.bvar (A := N) rfl))) .refl hu2)

/-- The admitted lists for the empty recursor and the number recursor have just one entry. -/
theorem example_inductive_blocks_tower [LevelOracle] :
    IndOk 3 (admits numElims) Env.empty nothingSpec ∧
    IndOk 3 (admits numElims) (nothingSpec.install Env.empty) numSpec := by
  let adm := admits numElims
  have h1 : LevelLe (num 1) (num 3) := fun _ => by change 1 ≤ 3; decide
  obtain ⟨dn, ds, nn, nf, ns⟩ := example_inductive_scope
  obtain ⟨di, dr⟩ := example_inductive_empty_types
  obtain ⟨ni, nz, nsu, _⟩ := example_inductive_num_types
  constructor
  · refine ⟨rfl, rfl, dn, fun _ _ => rfl, ds, ?_, ?_, fun _ _ => by decide,
      .inr ⟨0, rfl, .inl ⟨rfl, rfl⟩⟩, ?_⟩
    · rw [di]
      exact ⟨_, .sort (w := num 1) (fun _ => Nat.lt_succ_self 0) h1⟩
    · intro c hc
      cases hc
    · intro vals hl ha
      rcases ha with rfl | ⟨k, rfl, hk⟩
      · cases hl
      change numElims "Nothing.rec" k at hk
      simp [numElims] at hk
      subst k
      refine ⟨?_, fun c hc => by cases hc⟩
      rw [dr]
      let D := Expr.const "Nothing" []
      let M := Expr.pi D (.sort .zero)
      have hD (Γ) : Infer 3 adm (nothingSpec.envCtors Env.empty) Γ D (.sort .zero) :=
        .const (ci := nothingSpec.indInfo) rfl rfl (fun _ => .inl rfl)
      have hM : Infer 3 adm (nothingSpec.envCtors Env.empty) [] M (.sort (num 1)) :=
        .pi (hD _) .refl (.sort (w := num 1) (fun _ => Nat.lt_succ_self 0) h1) .refl
          (by intro φ; simp [num, Level.eval])
      have hbody : Infer 3 adm (nothingSpec.envCtors Env.empty) [D, M]
          (.app (.bvar 1) (.bvar 0)) (.sort .zero) :=
        .app (A := D) (B := .sort .zero) (.bvar (A := M) rfl) .refl
          (.bvar (A := D) rfl) (.of .refl)
      exact ⟨_, .pi (w := .zero) hM .refl
        (.pi (w := .zero) (hD _) .refl hbody .refl (fun _ => ⟨Nat.zero_le _, .inl ⟨rfl, rfl⟩⟩))
        .refl (fun φ => ⟨h1 φ, .inl ⟨rfl, rfl⟩⟩)⟩
  · let E := nothingSpec.install Env.empty
    have hN (Γ) : Infer 3 adm (numSpec.envInd E) Γ (.const "Num" []) (.sort (num 1)) :=
      .const (ci := numSpec.indInfo) rfl rfl (fun _ => .inl rfl)
    have hpos : numSpec.NeverProp := (LevelOracle.le_iff _ _).2 fun _ => Nat.le_refl 1
    refine ⟨rfl, rfl, nn, nf, ns, ?_, ?_, fun _ h => False.elim (h hpos),
      .inr ⟨0, rfl, .inr ⟨rfl, Nat.zero_le _⟩⟩, ?_⟩
    · rw [ni]
      exact ⟨_, .sort (w := num 2) (fun _ => Nat.lt_succ_self 1) (fun _ => Nat.le_succ 2)⟩
    · intro c hc
      refine ⟨?_, ?_, ?_⟩
      · rcases List.mem_cons.mp hc with rfl | hc
        · rw [nz]
          exact ⟨_, _, hN _, .refl⟩
        · obtain rfl := List.mem_singleton.mp hc
          rw [nsu]
          exact ⟨_, _, .pi (w := num 2) (hN _) .refl (hN _) .refl
            (by intro φ; simp [num, Level.eval]), .refl⟩
      · intro i A hi
        obtain rfl := (example_inductive_field c hc).1 i A hi
        exact ⟨_, _, hN _, .refl, .inr hpos, fun _ h => False.elim (h hpos)⟩
      · intro i tele es hi
        obtain rfl := (example_inductive_field c hc).2 i tele es hi
        simp
    · intro vals hl ha
      rcases ha with rfl | ⟨k, rfl, hk⟩
      · cases hl
      change numElims "Num.rec" k at hk
      simp [numElims] at hk
      exact example_inductive_rec_tower E (num k) (by
        intro φ
        rw [Infer.typing_eval_num, Infer.typing_eval_num]
        exact hk)

/-- At level one the motive accepts the zero case and both binders of the step within the tower. -/
theorem example_inductive_isZero_tower [LevelOracle] :
    let E := numSpec.install (nothingSpec.install Env.empty)
    let N := Expr.const "Num" []
    DefOk 3 (admits numElims) E "IsZero" ⟨[], .pi N (.sort .zero), .defn (.lam N isZeroBody)⟩ := by
  let adm := admits numElims
  let E := numSpec.install (nothingSpec.install Env.empty)
  let N := Expr.const "Num" []
  let P := Expr.sort .zero
  let z := Expr.const "Num.zero" []
  let s := Expr.const "Num.succ" []
  let M := Expr.lam N P
  let Z := Expr.pi P (.pi (.bvar 0) (.bvar 1))
  let S := Expr.lam N (.lam P (.const "Nothing" []))
  let step := Expr.pi N (.pi (.app M (.bvar 0)) (.app M (.app s (.bvar 1))))
  let tailTy := Expr.pi N (.app M (.bvar 0))
  have h1 : LevelLe (num 1) (num 3) := fun _ => by change 1 ≤ 3; decide
  have hN (Γ) : Infer 3 adm E Γ N (.sort (num 1)) :=
    .const (ci := numSpec.indInfo) rfl rfl (fun _ => .inl rfl)
  have hP (Γ) : Infer 3 adm E Γ P (.sort (num 1)) :=
    .sort (fun _ => Nat.lt_succ_self 0) h1
  have hM : Infer 3 adm E [N] M (.pi N (.sort (num 1))) := .lam (hN _) .refl h1 (hP _)
  have hZ : Infer 3 adm E [N] Z P :=
    .pi (hP _) .refl (.pi (w := .zero) (.bvar (A := P) rfl) .refl (.bvar (A := P) rfl) .refl
      (fun _ => ⟨Nat.zero_le _, .inl ⟨rfl, rfl⟩⟩)) .refl (fun φ => ⟨h1 φ, .inl ⟨rfl, rfl⟩⟩)
  have hS : Infer 3 adm E [N] S (.pi N (.pi P P)) :=
    .lam (hN _) .refl h1 (.lam (hP _) .refl h1
      (.const (ci := nothingSpec.indInfo) rfl rfl (fun _ => .inl rfl)))
  have hrec : Infer 3 adm E [N] (.const "Num.rec" [num 1])
      (numSpec.recType.instL numSpec.recLparams [num 1]) :=
    .const (ci := numSpec.recInfo) rfl rfl (fun _ => .inr ⟨1, rfl, .inr ⟨rfl, Nat.le_refl _⟩⟩)
  rw [example_inductive_num_types.2.2.2.1] at hrec
  have hm : Infer 3 adm E [N] (.app (.const "Num.rec" [num 1]) M)
      (.pi (.app M z) (.pi step tailTy)) :=
    .app hrec .refl hM (.of .refl)
  have hz : Infer 3 adm E [N] (.app (.app (.const "Num.rec" [num 1]) M) Z) (.pi step tailTy) :=
    .app hm .refl hZ (.redR .beta (.of .refl))
  have hs : Infer 3 adm E [N] (.app (.app (.app (.const "Num.rec" [num 1]) M) Z) S) tailTy :=
    .app hz .refl hS (.pi .refl (.pi (.symm (.redL .beta .refl)) (.redR .beta (.of .refl))))
  have hbody : Infer 3 adm E [N] isZeroBody (.app M (.bvar 0)) :=
    .app (A := N) (B := .app M (.bvar 0)) hs .refl (.bvar (A := N) rfl) (.of .refl)
  exact ⟨rfl, rfl, ⟨_, _, .pi (w := num 2) (hN _) .refl (hP _) .refl
    (by intro φ; simp [num, Level.eval]), .refl⟩,
    ⟨_, _, rfl, .lam (hN _) .refl h1 hbody, .pi .refl (.redL .beta (.of .refl)), rfl⟩, rfl⟩

/-- **These rules accept it within 3 levels of types**, with the same numbers in its sorts. -/
theorem num_towerChecks [LevelOracle] : TowerChecks 3 numElims numFile := by
  let adm := admits numElims
  let N := Expr.const "Num" []
  let P := Expr.sort .zero
  let D := Expr.const "Nothing" []
  let z := Expr.const "Num.zero" []
  let s := Expr.const "Num.succ" []
  let I := Expr.const "IsZero" []
  let info : ConstInfo := ⟨[], .pi N P, .defn (.lam N isZeroBody)⟩
  let E := (numSpec.install (nothingSpec.install Env.empty)).add "IsZero" info
  let F := E.add "isZero_zero" ⟨[], .app I z, .assumed⟩
  let A := Expr.app I (.app s (.bvar 0))
  have h1 : LevelLe (num 1) (num 3) := fun _ => by change 1 ≤ 3; decide
  have hzero : Infer 3 adm E [] (.app I z) P :=
    .app (A := N) (B := P) (.const (ci := info) rfl rfl (fun _ => .inl rfl)) .refl
      (.const (ci := numSpec.ctorInfo ⟨"Num.zero", [], []⟩) rfl rfl (fun _ => .inl rfl)) (.of .refl)
  have hN : Infer 3 adm F [] N (.sort (num 1)) :=
    .const (ci := numSpec.indInfo) rfl rfl (fun _ => .inl rfl)
  have hs : Infer 3 adm F [N] (.app s (.bvar 0)) N :=
    .app (A := N) (B := N)
      (.const (ci := numSpec.ctorInfo ⟨"Num.succ", [.reflexive [] []], []⟩) rfl rfl
        (fun _ => .inl rfl)) .refl (.bvar (A := N) rfl) (.of .refl)
  have hA : Infer 3 adm F [N] A P :=
    .app (A := N) (B := P) (.const (ci := info) rfl rfl (fun _ => .inl rfl)) .refl hs (.of .refl)
  have hsucc : Infer 3 adm F [] (.pi N (.pi A D)) P :=
    .pi hN .refl (.pi (w := .zero) hA .refl
      (.const (ci := nothingSpec.indInfo) rfl rfl (fun _ => .inl rfl)) .refl
      (fun _ => ⟨Nat.zero_le _, .inl ⟨rfl, rfl⟩⟩)) .refl (fun φ => ⟨h1 φ, .inl ⟨rfl, rfl⟩⟩)
  have rz := (example_inductive_zero_red E [] rfl rfl rfl rfl).2
  have rs := (example_inductive_succ_red F [A, N] rfl rfl rfl rfl).2
  obtain ⟨hd, hn⟩ := example_inductive_blocks_tower
  refine Checks.cons hd (.cons hn (.cons example_inductive_isZero_tower (.cons ?_ (.cons ?_ .nil))))
  · exact ⟨rfl, ⟨rfl, rfl, ⟨_, _, hzero, .refl⟩,
      ⟨_, _, rfl, .lam (.sort (w := num 1) (fun _ => Nat.lt_succ_self 0) h1) .refl h1
        (.lam (.bvar (A := P) rfl) .refl (fun _ => Nat.zero_le _) (.bvar (A := .bvar 0) rfl)),
        .redR rz (.of .refl), rfl⟩, rfl⟩,
      ⟨_, _, hzero, .refl, (LevelOracle.eq_iff _ _).2 fun _ => rfl⟩⟩
  · exact ⟨rfl, ⟨rfl, rfl, ⟨_, _, hsucc, .refl⟩,
      ⟨_, _, rfl, .lam hN .refl h1 (.lam hA .refl (fun _ => Nat.zero_le _) (.bvar (A := A) rfl)),
        .pi .refl (.pi .refl (.redL rs (.of .refl))), rfl⟩, rfl⟩,
      ⟨_, _, hsucc, .refl, (LevelOracle.eq_iff _ _).2 fun _ => rfl⟩⟩

/-- **The file has a model in the tower with 3 levels of types over the natural numbers.** Nothing is assumed. -/
theorem num_model :
    letI := towerIndLib 3 (by decide)
    ∃ M : Name → List Nat → Tower.V 3, IsModel (Tower.V 3) (admits numElims) M (constantsOf numFile) := by
  classical
  letI : LevelOracle := {
    le := fun u v => decide (∀ φ, u.eval φ ≤ v.eval φ)
    eq := fun u v => decide (∀ φ, u.eval φ = v.eval φ)
    le_iff := fun _ _ => decide_eq_true_iff
    eq_iff := fun _ _ => decide_eq_true_iff
  }
  exact tower_model (by decide) num_towerChecks

/-- **No proof of `Nothing`** in any file that begins with this one and is accepted within 3 levels, whatever its elimination levels. -/
theorem num_no_proof_of_nothing [LevelOracle] {elims : Name → Nat → Prop} {ds : List Decl} (h : TowerChecks 3 elims (numFile ++ ds)) :
    ∀ c ci v, .thm c ci v ∈ numFile ++ ds → ci.type ≠ .const "Nothing" [] := by
  exact no_proof_of_empty (by decide) h (S := nothingSpec) (List.mem_cons_self ..) rfl rfl rfl

end FiniteTower
