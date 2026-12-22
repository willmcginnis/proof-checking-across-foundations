/- SPDX-License-Identifier: Apache-2.0
Part of zf-stages 0.1.0. New: the shape predicates. Some lemma statements about terms are
adapted from con-leche's whitepaper/Fragment at 4d39834 (Apache-2.0, a copy in zf-stages/LICENSE-con-leche), modified. The order of the lemmas follows
bounded-fragment/BoundedFragment/Below.lean, whose place this file takes. -/
import Fragment.Modular

/-!
# Value position and type position (no set theory)

A stage used here (`univ n`, `n ≥ 1`) holds the function space over one of its members if all the fibres have a
common bound in it; without one it may not. So a `∀` is taken as a *member* of a sort's set only where a bound is plain
to see, and the condition here is the plainest one: its body does not mention its variable. Everywhere a `∀` is not passed
as a value (a binder's type, a constant's declared type) it has to denote a type, but not a member of its sort's set.

* `Val e`, "`e` may stand as a value": every `∀` in value position in `e` has a constant body;
* `Typ e`, "`e` may stand as a type": a spine of `∀`s, each with a `Typ` domain, over a `Val` end.

Both are read off the term alone. This file proves, with no set-theory class in sight: the closure of the two
under lifting, substitution of a `Val` term, level instantiation and spines; that reduction keeps both and that
inference gives a `Typ` type (`infer_typ`), in an environment whose stored terms have the shape (`EnvShape`); the
inversions of `Red` and `Infer` at sorts and `∀`s; and that the two rules of definitional equality that infer the
type of a side (η, proof irrelevance) have a `Val` side there. `valB`, `typB`, `declsShapeB` decide the
predicates, for a check by kernel evaluation.
-/

namespace ZfStages
open Fragment

/-! ## The definitions -/

/-- The two shapes in one recursion: `Shape e true` for type position, `Shape e false` for value position. They
differ at `∀` alone. -/
def Shape : Expr → Bool → Prop
  | .bvar _, _ => True
  | .sort _, _ => True
  | .const _ _, _ => True
  | .app f a, _ => Shape f false ∧ Shape a false
  | .lam A b, _ => Shape A true ∧ Shape b false
  | .pi A B, true => Shape A true ∧ Shape B true
  | .pi A B, false => Shape A false ∧ Shape B false ∧ B.usesVar 0 = false
  | .letE T v b, _ => Shape T true ∧ Shape v false ∧ Shape b false

/-- **May stand as a value.** -/
def Val (e : Expr) : Prop := Shape e false

/-- **May stand as a type.** -/
def Typ (e : Expr) : Prop := Shape e true

/-- Every context entry may stand as a type. -/
def CtxTyp (Γ : List Expr) : Prop := ∀ A ∈ Γ, Typ A

/-- A stored constant's kind: a definition's value is a value; a recursor's rules have values for right-hand
sides and fire on the block's own constructors (no stored instantiation, so no nested ι rule applies). -/
def KindShape : ConstKind → Prop
  | .defn v => Val v
  | .recursor _ _ _ _ rules => ∀ rl ∈ rules, Val rl.rhs ∧ rl.inst = none
  | _ => True

/-- One stored constant: its type is a type, and its kind has the shape. -/
def CIShape (ci : ConstInfo) : Prop := Typ ci.type ∧ KindShape ci.kind

/-- What every field needs, whatever the block's sort: an ordinary field's type and a recursive field's telescope
are types, its index expressions are values, and there is no container field. -/
def FieldTyp : Field → Prop
  | .ordinary A => Typ A
  | .reflexive tele es => CtxTyp tele ∧ ∀ e ∈ es, Val e
  | .container => False

/-- What every constructor needs, whatever the block's sort. -/
def CtorTyp (c : CtorSpec) : Prop := (∀ f ∈ c.fields, FieldTyp f) ∧ ∀ e ∈ c.idx, Val e

/-- A field of a constructor of a block of positive sort, with `k` earlier fields: an ordinary field's type is a
value that mentions no earlier field (the earlier fields are `bvar 0 … bvar (k-1)`), a recursive field has no
telescope, and there is no container field. (A recursive field's index expressions may mention earlier fields:
every fibre of the family lies in one set.) -/
def FieldShape (k : Nat) : Field → Prop
  | .ordinary A => Val A ∧ ∀ j, j < k → A.usesVar j = false
  | .reflexive tele _ => tele = []
  | .container => False

/-- The fields of a constructor, innermost first as the specification stores them: each has the later entries of
the list as its earlier fields. -/
def FieldsShape : List Field → Prop
  | [] => True
  | f :: fs => FieldShape fs.length f ∧ FieldsShape fs

/-- **One inductive block**: it is plain (no container class, no container field); its parameters and indices are
types and its constructors' fields and index expressions have the shape every block needs (`CtorTyp`); and either
its sort is syntactically `Prop`, where size does not matter, or every constructor's fields have the shape a
positive sort needs (`FieldsShape`). -/
def BlockShape (S : IndSpec) : Prop :=
  S.Plain ∧ CtxTyp S.params ∧ CtxTyp S.indices ∧ (∀ c ∈ S.ctors, CtorTyp c) ∧
    (S.sort = .zero ∨ ∀ c ∈ S.ctors, FieldsShape c.fields)

/-- **One declaration**: what it stores has the shape, a theorem's proof is a value, a block has the shape, and
there are no holes. -/
def DeclShape : Decl → Prop
  | .defn _ ci => CIShape ci
  | .thm _ ci v => CIShape ci ∧ Val v
  | .ind S => BlockShape S ∧ CIShape S.indInfo ∧ (∀ c ∈ S.ctors, CIShape (S.ctorInfo c)) ∧ CIShape S.recInfo
  | .hole _ _ _ => False

/-- Every declaration of a list has the shape. -/
def DeclsShape (ds : List Decl) : Prop := ∀ d ∈ ds, DeclShape d

/-- Every constant the environment finds has the shape. -/
def EnvShape (env : Env) : Prop := ∀ c ci, env.find? c = some ci → CIShape ci

/-! ## Unfolding lemmas -/

section Syntax

@[simp] theorem val_bvar {i : Nat} : Val (.bvar i) ↔ True := Iff.rfl
@[simp] theorem val_sort {u : Level} : Val (.sort u) ↔ True := Iff.rfl
@[simp] theorem val_const {c : Name} {ls : List Level} : Val (.const c ls) ↔ True := Iff.rfl
@[simp] theorem val_app {f a : Expr} : Val (.app f a) ↔ Val f ∧ Val a := Iff.rfl
@[simp] theorem val_lam {A b : Expr} : Val (.lam A b) ↔ Typ A ∧ Val b := Iff.rfl
@[simp] theorem val_pi {A B : Expr} : Val (.pi A B) ↔ Val A ∧ Val B ∧ B.usesVar 0 = false := Iff.rfl
@[simp] theorem val_letE {T v b : Expr} : Val (.letE T v b) ↔ Typ T ∧ Val v ∧ Val b := Iff.rfl

@[simp] theorem typ_bvar {i : Nat} : Typ (.bvar i) ↔ True := Iff.rfl
@[simp] theorem typ_sort {u : Level} : Typ (.sort u) ↔ True := Iff.rfl
@[simp] theorem typ_const {c : Name} {ls : List Level} : Typ (.const c ls) ↔ True := Iff.rfl
@[simp] theorem typ_app {f a : Expr} : Typ (.app f a) ↔ Val f ∧ Val a := Iff.rfl
@[simp] theorem typ_lam {A b : Expr} : Typ (.lam A b) ↔ Typ A ∧ Val b := Iff.rfl
@[simp] theorem typ_pi {A B : Expr} : Typ (.pi A B) ↔ Typ A ∧ Typ B := Iff.rfl
@[simp] theorem typ_letE {T v b : Expr} : Typ (.letE T v b) ↔ Typ T ∧ Val v ∧ Val b := Iff.rfl

@[simp] theorem ctxTyp_nil : CtxTyp [] := by simp [CtxTyp]

@[simp] theorem ctxTyp_cons {A : Expr} {Γ : List Expr} : CtxTyp (A :: Γ) ↔ Typ A ∧ CtxTyp Γ := by
  simp [CtxTyp]

theorem ctxTyp_append {Γ Δ : List Expr} : CtxTyp (Γ ++ Δ) ↔ CtxTyp Γ ∧ CtxTyp Δ := by
  simp [CtxTyp, or_imp, forall_and]

/-- A context entry of a `CtxTyp` context is a type. -/
theorem typ_of_ctxTyp {Γ : List Expr} {i : Nat} {A : Expr} (hΓ : CtxTyp Γ) (h : Γ[i]? = some A) : Typ A :=
  hΓ A (List.mem_of_getElem? h)

/-! ## `Val` and `Typ` -/

/-- A value may stand as a type. -/
theorem typ_of_val : ∀ {e : Expr}, Val e → Typ e
  | .bvar _, h => h
  | .sort _, h => h
  | .const _ _, h => h
  | .app _ _, h => h
  | .lam _ _, h => h
  | .pi _ _, h => typ_pi.2 ⟨typ_of_val (val_pi.1 h).1, typ_of_val (val_pi.1 h).2.1⟩
  | .letE _ _ _, h => h

/-- A type is a value or a `∀`. -/
theorem val_or_pi_of_typ : ∀ {e : Expr}, Typ e → Val e ∨ ∃ A B, e = .pi A B
  | .bvar _, h => .inl h
  | .sort _, h => .inl h
  | .const _ _, h => .inl h
  | .app _ _, h => .inl h
  | .lam _ _, h => .inl h
  | .pi A B, _ => .inr ⟨A, B, rfl⟩
  | .letE _ _ _, h => .inl h

/-- A term that is no `∀` is a type exactly when it is a value. -/
theorem typ_iff_val {e : Expr} (hp : ∀ A B, e ≠ .pi A B) : Typ e ↔ Val e :=
  ⟨fun h => (val_or_pi_of_typ h).resolve_right fun ⟨A, B, he⟩ => hp A B he, typ_of_val⟩

/-! ## The bound variable of a constant body -/

/-- Lifting at or above `k` does not change the use of a variable below `k`. -/
theorem usesVar_liftN_lt (n : Nat) : ∀ (e : Expr) (i k : Nat), i < k →
    (e.liftN n k).usesVar i = e.usesVar i
  | .bvar j, i, k, h => by
    simp only [Expr.liftN_bvar, Expr.usesVar_bvar]
    split
    · rfl
    · rw [decide_eq_decide]; omega
  | .sort _, _, _, _ => rfl
  | .const _ _, _, _, _ => rfl
  | .app f a, i, k, h => by simp [usesVar_liftN_lt n f i k h, usesVar_liftN_lt n a i k h]
  | .lam A b, i, k, h => by
    simp [usesVar_liftN_lt n A i k h, usesVar_liftN_lt n b (i + 1) (k + 1) (by omega)]
  | .pi A B, i, k, h => by
    simp [usesVar_liftN_lt n A i k h, usesVar_liftN_lt n B (i + 1) (k + 1) (by omega)]
  | .letE T v b, i, k, h => by
    simp [usesVar_liftN_lt n T i k h, usesVar_liftN_lt n v i k h,
      usesVar_liftN_lt n b (i + 1) (k + 1) (by omega)]

/-- A term lifted over `k` binders uses none of their variables. -/
theorem usesVar_liftN_new {a : Expr} {i k : Nat} (h : i < k) : (a.liftN k 0).usesVar i = false := by
  cases hu : (a.liftN k 0).usesVar i with
  | false => rfl
  | true =>
    rcases Expr.usesVar_liftN hu with ⟨h', -⟩ | ⟨h', -⟩ <;> omega

/-- Instantiating the variable `k` does not change the use of a variable below `k`. -/
theorem usesVar_inst_lt (a : Expr) : ∀ (e : Expr) (i k : Nat), i < k →
    (e.inst a k).usesVar i = e.usesVar i
  | .bvar j, i, k, h => by
    simp only [Expr.inst_bvar]
    by_cases h1 : j < k
    · simp [h1]
    · by_cases h2 : j = k
      · subst h2
        rw [ite_eq_right h1, ite_eq_left rfl, usesVar_liftN_new h, Expr.usesVar_bvar]
        exact (decide_eq_false (by omega)).symm
      · rw [ite_eq_right h1, ite_eq_right h2, Expr.usesVar_bvar, Expr.usesVar_bvar, decide_eq_decide]
        omega
  | .sort _, _, _, _ => rfl
  | .const _ _, _, _, _ => rfl
  | .app f b, i, k, h => by simp [usesVar_inst_lt a f i k h, usesVar_inst_lt a b i k h]
  | .lam A b, i, k, h => by
    simp [usesVar_inst_lt a A i k h, usesVar_inst_lt a b (i + 1) (k + 1) (by omega)]
  | .pi A B, i, k, h => by
    simp [usesVar_inst_lt a A i k h, usesVar_inst_lt a B (i + 1) (k + 1) (by omega)]
  | .letE T v b, i, k, h => by
    simp [usesVar_inst_lt a T i k h, usesVar_inst_lt a v i k h,
      usesVar_inst_lt a b (i + 1) (k + 1) (by omega)]

/-- Level instantiation does not change the use of a variable. -/
theorem usesVar_instL (ps : List Name) (ls : List Level) : ∀ (e : Expr) (i : Nat),
    (e.instL ps ls).usesVar i = e.usesVar i
  | .bvar _, _ => rfl
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .app f a, i => by simp [usesVar_instL ps ls f, usesVar_instL ps ls a]
  | .lam A b, i => by simp [usesVar_instL ps ls A, usesVar_instL ps ls b]
  | .pi A B, i => by simp [usesVar_instL ps ls A, usesVar_instL ps ls B]
  | .letE T v b, i => by simp [usesVar_instL ps ls T, usesVar_instL ps ls v, usesVar_instL ps ls b]

/-! ## Lifting, substitution, level instantiation -/

/-- Lifting changes neither shape. -/
theorem shape_liftN (n : Nat) : ∀ (e : Expr) (k : Nat),
    (Val (e.liftN n k) ↔ Val e) ∧ (Typ (e.liftN n k) ↔ Typ e)
  | .bvar _, _ => by simp
  | .sort _, _ => by simp
  | .const _ _, _ => by simp
  | .app f a, k => by simp [(shape_liftN n f k).1, (shape_liftN n a k).1]
  | .lam A b, k => by simp [(shape_liftN n A k).2, (shape_liftN n b (k + 1)).1]
  | .pi A B, k => by
    simp [(shape_liftN n A k).1, (shape_liftN n A k).2, (shape_liftN n B (k + 1)).1,
      (shape_liftN n B (k + 1)).2, usesVar_liftN_lt n B 0 (k + 1) (Nat.succ_pos k)]
  | .letE T v b, k => by
    simp [(shape_liftN n T k).2, (shape_liftN n v k).1, (shape_liftN n b (k + 1)).1]

theorem val_liftN (n : Nat) (e : Expr) (k : Nat) : Val (e.liftN n k) ↔ Val e := (shape_liftN n e k).1
theorem typ_liftN (n : Nat) (e : Expr) (k : Nat) : Typ (e.liftN n k) ↔ Typ e := (shape_liftN n e k).2

/-- Substituting a value for a variable keeps both shapes. -/
theorem shape_inst {a : Expr} (ha : Val a) : ∀ (e : Expr) (k : Nat),
    (Val e → Val (e.inst a k)) ∧ (Typ e → Typ (e.inst a k))
  | .bvar i, k => by
    have h : Val ((Expr.bvar i).inst a k) := by
      simp only [Expr.inst_bvar]
      split
      · trivial
      · split
        · exact (val_liftN k a 0).2 ha
        · trivial
    exact ⟨fun _ => h, fun _ => typ_of_val h⟩
  | .sort _, _ => ⟨id, id⟩
  | .const _ _, _ => ⟨id, id⟩
  | .app f b, k => by
    have h : Val (.app f b) → Val ((Expr.app f b).inst a k) := fun h =>
      ⟨(shape_inst ha f k).1 (val_app.1 h).1, (shape_inst ha b k).1 (val_app.1 h).2⟩
    exact ⟨h, h⟩
  | .lam A b, k => by
    have h : Val (.lam A b) → Val ((Expr.lam A b).inst a k) := fun h =>
      ⟨(shape_inst ha A k).2 (val_lam.1 h).1, (shape_inst ha b (k + 1)).1 (val_lam.1 h).2⟩
    exact ⟨h, h⟩
  | .pi A B, k => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨hA, hB, hu⟩ := val_pi.1 h
      rw [Expr.inst_pi, val_pi, usesVar_inst_lt a B 0 (k + 1) (Nat.succ_pos k)]
      exact ⟨(shape_inst ha A k).1 hA, (shape_inst ha B (k + 1)).1 hB, hu⟩
    · obtain ⟨hA, hB⟩ := typ_pi.1 h
      rw [Expr.inst_pi, typ_pi]
      exact ⟨(shape_inst ha A k).2 hA, (shape_inst ha B (k + 1)).2 hB⟩
  | .letE T v b, k => by
    have h : Val (.letE T v b) → Val ((Expr.letE T v b).inst a k) := fun h =>
      ⟨(shape_inst ha T k).2 (val_letE.1 h).1, (shape_inst ha v k).1 (val_letE.1 h).2.1,
        (shape_inst ha b (k + 1)).1 (val_letE.1 h).2.2⟩
    exact ⟨h, h⟩

theorem val_inst {a : Expr} (ha : Val a) (e : Expr) (k : Nat) (h : Val e) : Val (e.inst a k) :=
  (shape_inst ha e k).1 h
theorem typ_inst {a : Expr} (ha : Val a) (e : Expr) (k : Nat) (h : Typ e) : Typ (e.inst a k) :=
  (shape_inst ha e k).2 h

/-- The substitution chain of values into a value is a value. -/
theorem val_instChain : ∀ (e : Expr) (as : List Expr), Val e → (∀ a ∈ as, Val a) →
    Val (Expr.instChain e as)
  | _, [], h, _ => h
  | e, a :: as, h, has => by
    rw [Expr.instChain_cons]
    exact val_instChain _ as (val_inst (has a (by simp)) e _ h) (fun x hx => has x (by simp [hx]))

/-- Level instantiation changes neither shape. -/
theorem shape_instL (ps : List Name) (ls : List Level) : ∀ (e : Expr),
    (Val (e.instL ps ls) ↔ Val e) ∧ (Typ (e.instL ps ls) ↔ Typ e)
  | .bvar _ => by simp
  | .sort _ => by simp
  | .const _ _ => by simp
  | .app f a => by simp [(shape_instL ps ls f).1, (shape_instL ps ls a).1]
  | .lam A b => by simp [(shape_instL ps ls A).2, (shape_instL ps ls b).1]
  | .pi A B => by
    simp [(shape_instL ps ls A).1, (shape_instL ps ls A).2, (shape_instL ps ls B).1,
      (shape_instL ps ls B).2, usesVar_instL ps ls B 0]
  | .letE T v b => by simp [(shape_instL ps ls T).2, (shape_instL ps ls v).1, (shape_instL ps ls b).1]

theorem val_instL (ps : List Name) (ls : List Level) (e : Expr) : Val (e.instL ps ls) ↔ Val e :=
  (shape_instL ps ls e).1
theorem typ_instL (ps : List Name) (ls : List Level) (e : Expr) : Typ (e.instL ps ls) ↔ Typ e :=
  (shape_instL ps ls e).2

/-! ## Spines and telescopes -/

/-- An application spine is a value exactly when its head and its arguments are. -/
theorem val_mkAppN : ∀ (f : Expr) (args : List Expr),
    Val (Expr.mkAppN f args) ↔ Val f ∧ ∀ a ∈ args, Val a
  | f, [] => by simp
  | f, a :: as => by
    rw [Expr.mkAppN_cons, val_mkAppN (.app f a) as, val_app]
    simp [and_assoc]

/-- An application spine is its head or an application. -/
theorem mkAppN_shape : ∀ (args : List Expr) (f : Expr),
    Expr.mkAppN f args = f ∨ ∃ g a, Expr.mkAppN f args = .app g a
  | [], f => .inl rfl
  | a :: as, f => by
    rw [Expr.mkAppN_cons]
    rcases mkAppN_shape as (.app f a) with h | ⟨g, b, h⟩
    · exact .inr ⟨f, a, h⟩
    · exact .inr ⟨g, b, h⟩

/-- A constant-headed spine is not a sort. -/
theorem mkAppN_const_ne_sort (c : Name) (us : List Level) (args : List Expr) (u : Level) :
    Expr.mkAppN (.const c us) args ≠ .sort u := by
  rcases mkAppN_shape args (.const c us) with h | ⟨g, a, h⟩ <;> rw [h] <;> intro h' <;> cases h'

/-- A constant-headed spine is not a `∀`. -/
theorem mkAppN_const_ne_pi (c : Name) (us : List Level) (args : List Expr) (A B : Expr) :
    Expr.mkAppN (.const c us) args ≠ .pi A B := by
  rcases mkAppN_shape args (.const c us) with h | ⟨g, a, h⟩ <;> rw [h] <;> intro h' <;> cases h'

/-- A constant-headed spine in type position is a value. -/
theorem val_of_typ_spine {c : Name} {us : List Level} {args : List Expr}
    (h : Typ (Expr.mkAppN (.const c us) args)) : Val (Expr.mkAppN (.const c us) args) :=
  (typ_iff_val (mkAppN_const_ne_pi c us args)).1 h

/-- The arguments of a constant-headed spine in type position are values. -/
theorem args_val_of_spine {c : Name} {us : List Level} {args : List Expr}
    (h : Typ (Expr.mkAppN (.const c us) args)) : ∀ a ∈ args, Val a :=
  ((val_mkAppN _ _).1 (val_of_typ_spine h)).2

/-- A `∀`-telescope over a context, in type position. -/
theorem typ_mkPis : ∀ (Γ : List Expr) (b : Expr), Typ (Expr.mkPis Γ b) ↔ CtxTyp Γ ∧ Typ b
  | [], b => by simp
  | A :: Γ, b => by
    rw [Expr.mkPis_cons, typ_mkPis Γ, typ_pi, ctxTyp_cons]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h2, h1⟩, h3⟩
    · rintro ⟨⟨h2, h1⟩, h3⟩; exact ⟨h1, h2, h3⟩

/-- A `λ`-telescope over a context, in value position. -/
theorem val_mkLams : ∀ (Γ : List Expr) (b : Expr), Val (Expr.mkLams Γ b) ↔ CtxTyp Γ ∧ Val b
  | [], b => by simp
  | A :: Γ, b => by
    rw [Expr.mkLams_cons, val_mkLams Γ, val_lam, ctxTyp_cons]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h2, h1⟩, h3⟩
    · rintro ⟨⟨h2, h1⟩, h3⟩; exact ⟨h1, h2, h3⟩

/-- The domains a type's telescope meets along values are types. -/
theorem typ_piDomains : ∀ (T : Expr) (as ds : List Expr), Typ T →
    (∀ a ∈ as, Val a) → Expr.piDomains T as = some ds → ∀ d ∈ ds, Typ d
  | _, [], ds, _, _, h => by
    simp [Expr.piDomains] at h
    subst h
    simp
  | .pi A B, a :: as, ds, hT, has, h => by
    simp only [Expr.piDomains, Option.map_eq_some_iff] at h
    obtain ⟨ds', hds', rfl⟩ := h
    intro d hd
    rcases List.mem_cons.1 hd with rfl | hd
    · exact (typ_pi.1 hT).1
    · exact typ_piDomains _ as ds' (typ_inst (has a (by simp)) B 0 (typ_pi.1 hT).2)
        (fun x hx => has x (by simp [hx])) hds' d hd
  | .bvar _, _ :: _, _, _, _, h => by simp [Expr.piDomains] at h
  | .sort _, _ :: _, _, _, _, h => by simp [Expr.piDomains] at h
  | .const _ _, _ :: _, _, _, _, h => by simp [Expr.piDomains] at h
  | .app _ _, _ :: _, _, _, _, h => by simp [Expr.piDomains] at h
  | .lam _ _, _ :: _, _, _, _, h => by simp [Expr.piDomains] at h
  | .letE _ _ _, _ :: _, _, _, _, h => by simp [Expr.piDomains] at h

/-- The residual of a type's telescope along values is a type. -/
theorem typ_piResidual : ∀ (T : Expr) (as : List Expr) (R : Expr), Typ T →
    (∀ a ∈ as, Val a) → Expr.piResidual T as = some R → Typ R
  | _, [], R, hT, _, h => by
    simp only [Expr.piResidual_nil, Option.some.injEq] at h
    subst h
    exact hT
  | .pi A B, a :: as, R, hT, has, h => by
    rw [Expr.piResidual_pi_cons] at h
    exact typ_piResidual _ as R (typ_inst (has a (by simp)) B 0 (typ_pi.1 hT).2)
      (fun x hx => has x (by simp [hx])) h
  | .bvar _, _ :: _, _, _, _, h => by simp [Expr.piResidual] at h
  | .sort _, _ :: _, _, _, _, h => by simp [Expr.piResidual] at h
  | .const _ _, _ :: _, _, _, _, h => by simp [Expr.piResidual] at h
  | .app _ _, _ :: _, _, _, _, h => by simp [Expr.piResidual] at h
  | .lam _ _, _ :: _, _, _, _, h => by simp [Expr.piResidual] at h
  | .letE _ _ _, _ :: _, _, _, _, h => by simp [Expr.piResidual] at h

/-! ## List facts in the forms the ι rules use -/

/-- An entry of `l.getD i d` satisfies what every member of `l` and `d` satisfy. -/
theorem getD_of_forall {P : Expr → Prop} {l : List Expr} {d : Expr} (hl : ∀ a ∈ l, P a) (hd : P d)
    (i : Nat) : P (l.getD i d) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => simpa using hd
  | some a => simpa using hl a (List.mem_of_getElem? h)

/-- What holds of every member of `l` holds of every member of `l.take n`. -/
theorem forall_mem_take {P : Expr → Prop} {l : List Expr} (hl : ∀ a ∈ l, P a) (n : Nat) :
    ∀ a ∈ l.take n, P a :=
  fun a ha => hl a (List.mem_of_mem_take ha)

/-- What holds of every member of `l` holds of every member of `l.drop n`. -/
theorem forall_mem_drop {P : Expr → Prop} {l : List Expr} (hl : ∀ a ∈ l, P a) (n : Nat) :
    ∀ a ∈ l.drop n, P a :=
  fun a ha => hl a (List.mem_of_mem_drop ha)

/-- What holds of every member of two lists holds of every member of their concatenation. -/
theorem forall_mem_append {P : Expr → Prop} {l₁ l₂ : List Expr} (h₁ : ∀ a ∈ l₁, P a)
    (h₂ : ∀ a ∈ l₂, P a) : ∀ a ∈ l₁ ++ l₂, P a :=
  fun a ha => (List.mem_append.1 ha).elim (h₁ a) (h₂ a)

/-- The left entries of a zip with `l₁` satisfy what every member of `l₁` satisfies. -/
theorem forall_mem_zip_left {P : Expr → Prop} {l₁ l₂ : List Expr} (h : ∀ a ∈ l₁, P a) :
    ∀ p ∈ l₁.zip l₂, P p.1
  | (a, _), hp => h a (List.of_mem_zip hp).1

/-- The right entries of a zip with `l₂` satisfy what every member of `l₂` satisfies. -/
theorem forall_mem_zip_right {P : Expr → Prop} {l₁ l₂ : List Expr} (h : ∀ a ∈ l₂, P a) :
    ∀ p ∈ l₁.zip l₂, P p.2
  | (_, b), hp => h b (List.of_mem_zip hp).2

/-- Every member of the right list of a zip of equal lengths has a partner on the left. -/
theorem exists_mem_zip_right {α β : Type} :
    ∀ {as : List α} {bs : List β}, as.length = bs.length →
      ∀ b ∈ bs, ∃ a, (a, b) ∈ as.zip bs
  | [], [], _, _, hb => by simp at hb
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | a :: as, b :: bs, h, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨a, by simp⟩
    · obtain ⟨y, hy⟩ := exists_mem_zip_right (by simpa using h) x hx
      exact ⟨y, List.mem_cons_of_mem _ hy⟩

/-! ## The environment -/

/-- A found constant's instantiated type is a type. -/
theorem type_typ_of_find {env : Env} (hE : EnvShape env) {c : Name} {ci : ConstInfo} {ls : List Level}
    (hfind : env.find? c = some ci) : Typ (ci.type.instL ci.lparams ls) :=
  (typ_instL _ _ _).2 (hE c ci hfind).1

/-- A found definition's instantiated value is a value. -/
theorem value_val_of_find {env : Env} (hE : EnvShape env) {c : Name} {ci : ConstInfo} {ls : List Level}
    {v : Expr} (hfind : env.find? c = some ci) (hv : ci.value? = some v) :
    Val (v.instL ci.lparams ls) := by
  refine (val_instL _ _ _).2 ?_
  have h := (hE c ci hfind).2
  unfold ConstInfo.value? at hv
  cases hk : ci.kind with
  | defn w =>
    rw [hk] at hv h
    simp only [ConstKind.value?, Option.some.injEq] at hv
    subst hv
    exact h
  | _ => rw [hk] at hv; simp [ConstKind.value?] at hv

/-- A found recursor's rules: the right-hand side is a value, and there is no stored instantiation. -/
theorem rule_of_find {env : Env} (hE : EnvShape env) {c : Name} {ci : ConstInfo}
    {nP nM nm nI : Nat} {rules : List RecRule} {rl : RecRule}
    (hfind : env.find? c = some ci) (hkind : ci.kind = .recursor nP nM nm nI rules) (hrl : rl ∈ rules) :
    Val rl.rhs ∧ rl.inst = none := by
  have h := (hE c ci hfind).2
  rw [hkind] at h
  exact h rl hrl

/-- A found recursor's instantiated right-hand sides are values. -/
theorem rule_val_of_find {env : Env} (hE : EnvShape env) {c : Name} {ci : ConstInfo} {ls : List Level}
    {nP nM nm nI : Nat} {rules : List RecRule} {rl : RecRule}
    (hfind : env.find? c = some ci) (hkind : ci.kind = .recursor nP nM nm nI rules) (hrl : rl ∈ rules) :
    Val (rl.rhs.instL ci.lparams ls) :=
  (val_instL _ _ _).2 (rule_of_find hE hfind hkind hrl).1

/-- **No nested rule fires**: a stored rule with an instantiation is refused by the shape. -/
theorem no_nested_rule {env : Env} (hE : EnvShape env) {c : Name} {ci : ConstInfo}
    {nP nM nm nI : Nat} {rules : List RecRule} {rl : RecRule} {p : List Level × List Expr}
    (hfind : env.find? c = some ci) (hkind : ci.kind = .recursor nP nM nm nI rules) (hrl : rl ∈ rules)
    (hinst : rl.inst = some p) : False := by
  rw [(rule_of_find hE hfind hkind hrl).2] at hinst; exact nomatch hinst

/-- The empty environment has the shape. -/
theorem envShape_empty : EnvShape Env.empty := by
  intro c ci h
  simp at h

/-- Storing one more constant of the shape keeps it. -/
theorem envShape_add {E : Env} {n : Name} {ci : ConstInfo} (hE : EnvShape E) (h : CIShape ci) :
    EnvShape (E.add n ci) := by
  intro m ci' hf
  rw [Env.find?_add] at hf
  split at hf
  · cases hf; exact h
  · exact hE m ci' hf

/-- The environment with a block's former stored. -/
theorem envShape_envInd {E : Env} {S : IndSpec} (hE : EnvShape E) (h : CIShape S.indInfo) :
    EnvShape (S.envInd E) := envShape_add hE h

/-- The environment with a block's former and constructors stored. -/
theorem envShape_envCtors {E : Env} {S : IndSpec} (hE : EnvShape E) (h : CIShape S.indInfo)
    (hc : ∀ c ∈ S.ctors, CIShape (S.ctorInfo c)) : EnvShape (S.envCtors E) := by
  have key : ∀ (cs : List CtorSpec) (E' : Env), EnvShape E' → (∀ c ∈ cs, CIShape (S.ctorInfo c)) →
      EnvShape (cs.foldl (fun e c => e.add c.name (S.ctorInfo c)) E') := by
    intro cs
    induction cs with
    | nil => intro E' hE' _; exact hE'
    | cons c cs ih =>
      intro E' hE' hcs
      exact ih _ (envShape_add hE' (hcs c (by simp))) fun c' hc' => hcs c' (by simp [hc'])
  exact key S.ctors _ (envShape_envInd hE h) hc

/-- Storing a declaration of the shape keeps the environment's. -/
theorem envShape_apply {E : Env} {d : Decl} (hE : EnvShape E) (hd : DeclShape d) :
    EnvShape (d.apply E) := by
  cases d with
  | defn c ci => exact envShape_add hE hd
  | thm c ci v => exact envShape_add hE hd.1
  | ind S =>
    obtain ⟨hB, hi, hc, hr⟩ := hd
    have hn : S.nest = none := hB.1.1
    simp only [Decl.apply, IndSpec.install, hn]
    exact envShape_add (envShape_envCtors hE hi hc) hr
  | hole c ps T => exact hd.elim

/-- Storing declarations of the shape keeps the environment's. -/
theorem envShape_applyAll : ∀ {ds : List Decl} {E : Env}, EnvShape E → DeclsShape ds →
    EnvShape (Fragment.applyAll ds E)
  | [], _, hE, _ => hE
  | d :: ds, _, hE, hds =>
    envShape_applyAll (ds := ds) (envShape_apply hE (hds d (by simp))) (fun d' h => hds d' (by simp [h]))

/-- The environment of declarations of the shape has it. -/
theorem envShape_applyAll_empty {ds : List Decl} (hds : DeclsShape ds) :
    EnvShape (Fragment.applyAll ds Env.empty) :=
  envShape_applyAll envShape_empty hds

/-! ## A block's fields -/

/-- The fields' shape, by position: the entry `i` (innermost first) has `length - 1 - i` earlier fields. -/
theorem fieldShape_of_getElem? : ∀ {fs : List Field}, FieldsShape fs → ∀ {i : Nat} {f : Field},
    fs[i]? = some f → FieldShape (fs.length - 1 - i) f
  | [], _, _, _, h => by simp at h
  | g :: fs, hfs, 0, f, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simpa using hfs.1
  | g :: fs, hfs, i + 1, f, h => by
    simp only [List.getElem?_cons_succ] at h
    have := fieldShape_of_getElem? hfs.2 h
    have hlen : (g :: fs).length - 1 - (i + 1) = fs.length - 1 - i := by simp; omega
    rw [hlen]; exact this

/-! ## ι reducts -/

/-- The arguments of a reduced major that is a value are values. -/
theorem margs_val_of_major {major : Expr} {cj : Name} {usj : List Level} {margs : List Expr}
    (hmeq : major = Expr.mkAppN (.const cj usj) margs) (h : Val major) : ∀ a ∈ margs, Val a := by
  subst hmeq
  exact ((val_mkAppN _ _).1 h).2

/-- Any argument slot of a constant-headed spine of values is a value (the default is a variable). -/
theorem argD_val_of_spine {c : Name} {us : List Level} {args : List Expr}
    (h : Val (Expr.mkAppN (.const c us) args)) (i : Nat) : Val (args.getD i (.bvar 0)) :=
  getD_of_forall (P := Val) ((val_mkAppN _ _).1 h).2 (val_bvar.2 trivial) i

/-- The ι reduct: a stored right-hand side at values. -/
theorem iota_reduct_val {env : Env} (hE : EnvShape env) {c : Name} {us : List Level}
    {ci : ConstInfo} {nP nM nm nI : Nat} {rules : List RecRule} {rl : RecRule} {as : List Expr}
    (hfind : env.find? c = some ci) (hkind : ci.kind = .recursor nP nM nm nI rules) (hrl : rl ∈ rules)
    (has : ∀ a ∈ as, Val a) : Val (Expr.mkAppN (rl.rhs.instL ci.lparams us) as) :=
  (val_mkAppN _ _).2 ⟨rule_val_of_find hE hfind hkind hrl, has⟩

/-- The domain a recursor's telescope leaves for the major is a type. -/
theorem dom_typ_of_residual {env : Env} (hE : EnvShape env) {c : Name} {us : List Level}
    {ci : ConstInfo} {args : List Expr} {n : Nat} {dM bM : Expr} (hfind : env.find? c = some ci)
    (h : Val (Expr.mkAppN (.const c us) args))
    (hresM : Expr.piResidual (ci.type.instL ci.lparams us) (args.take n) = some (.pi dM bM)) : Typ dM :=
  (typ_pi.1 (typ_piResidual _ _ _ (type_typ_of_find hE hfind)
    (forall_mem_take ((val_mkAppN _ _).1 h).2 n) hresM)).1

/-- The residual of a constructor's type along values, a family applied to parameters and indices: the indices
are values. -/
theorem ridx_val_of_residual {env : Env} (hE : EnvShape env) {cj : Name} {usj : List Level}
    {cij : ConstInfo} {margs : List Expr} {residual : Expr} {I : Name} {lsI : List Level}
    {rps ridx : List Expr} (hcij : env.find? cj = some cij) (hmargs : ∀ a ∈ margs, Val a)
    (hres : Expr.piResidual (cij.type.instL cij.lparams usj) margs = some residual)
    (hshape : residual = Expr.mkAppN (.const I lsI) (rps ++ ridx)) : ∀ x ∈ ridx, Val x := by
  have h := typ_piResidual _ _ _ (type_typ_of_find hE hcij) hmargs hres
  rw [hshape] at h
  exact fun x hx => args_val_of_spine h x (List.mem_append_right _ hx)

/-- The domains a constructor's type meets along values are types. -/
theorem doms_typ {env : Env} (hE : EnvShape env) {cj : Name} {usj : List Level}
    {cij : ConstInfo} {margs doms : List Expr} (hcij : env.find? cj = some cij)
    (hmargs : ∀ a ∈ margs, Val a)
    (hdoms : Expr.piDomains (cij.type.instL cij.lparams usj) margs = some doms) : ∀ d ∈ doms, Typ d :=
  typ_piDomains _ _ _ (type_typ_of_find hE hcij) hmargs hdoms

/-- η's applied body `b x` is a value when `b` is. -/
theorem val_etaApp {b : Expr} (hb : Val b) : Val (.app (b.liftN 1) (.bvar 0)) :=
  val_app.2 ⟨(val_liftN 1 b 0).2 hb, val_bvar.2 trivial⟩

end Syntax

/-! ## Inversions and preservation -/

section Judgments

variable [LevelOracle] {env : Env}

/-- A reduction from a sort stays at that sort (general form). -/
theorem red_sort_inv_aux : ∀ {Γ : List Expr} {e e' : Expr}, Red env Γ e e' →
    ∀ u, e = .sort u → e' = .sort u
  | _, _, _, .refl => fun _ h => h
  | _, _, _, .trans h₁ h₂ => fun u h => red_sort_inv_aux h₂ u (red_sort_inv_aux h₁ u h)
  | _, _, _, .appFn _ => fun _ h => by cases h
  | _, _, _, .beta => fun _ h => by cases h
  | _, _, _, .zeta => fun _ h => by cases h
  | _, _, _, .delta .. => fun _ h => by cases h
  | _, _, _, .iota .. => fun u h => (mkAppN_const_ne_sort _ _ _ u h).elim
  | _, _, _, .iotaProp .. => fun u h => (mkAppN_const_ne_sort _ _ _ u h).elim
  | _, _, _, .iotaNested .. => fun u h => (mkAppN_const_ne_sort _ _ _ u h).elim
  | _, _, _, .iotaSlot .. => fun u h => (mkAppN_const_ne_sort _ _ _ u h).elim
  | _, _, _, .iotaNestedSlot .. => fun u h => (mkAppN_const_ne_sort _ _ _ u h).elim
  | _, _, _, .iotaStrict .. => fun u h => (mkAppN_const_ne_sort _ _ _ u h).elim
  | _, _, _, .iotaNestedStrict .. => fun u h => (mkAppN_const_ne_sort _ _ _ u h).elim
  | _, _, _, .iotaK .. => fun u h => (mkAppN_const_ne_sort _ _ _ u h).elim

/-- A sort does not reduce: `Red env Γ (.sort u) e → e = .sort u`. -/
theorem red_sort_inv {Γ : List Expr} {u : Level} {e : Expr} (h : Red env Γ (.sort u) e) :
    e = .sort u :=
  red_sort_inv_aux h u rfl

/-- A reduction from a `∀` stays at that `∀` (general form). -/
theorem red_pi_inv_aux : ∀ {Γ : List Expr} {e e' : Expr}, Red env Γ e e' →
    ∀ A B, e = .pi A B → e' = .pi A B
  | _, _, _, .refl => fun _ _ h => h
  | _, _, _, .trans h₁ h₂ => fun A B h => red_pi_inv_aux h₂ A B (red_pi_inv_aux h₁ A B h)
  | _, _, _, .appFn _ => fun _ _ h => by cases h
  | _, _, _, .beta => fun _ _ h => by cases h
  | _, _, _, .zeta => fun _ _ h => by cases h
  | _, _, _, .delta .. => fun _ _ h => by cases h
  | _, _, _, .iota .. => fun A B h => (mkAppN_const_ne_pi _ _ _ A B h).elim
  | _, _, _, .iotaProp .. => fun A B h => (mkAppN_const_ne_pi _ _ _ A B h).elim
  | _, _, _, .iotaNested .. => fun A B h => (mkAppN_const_ne_pi _ _ _ A B h).elim
  | _, _, _, .iotaSlot .. => fun A B h => (mkAppN_const_ne_pi _ _ _ A B h).elim
  | _, _, _, .iotaNestedSlot .. => fun A B h => (mkAppN_const_ne_pi _ _ _ A B h).elim
  | _, _, _, .iotaStrict .. => fun A B h => (mkAppN_const_ne_pi _ _ _ A B h).elim
  | _, _, _, .iotaNestedStrict .. => fun A B h => (mkAppN_const_ne_pi _ _ _ A B h).elim
  | _, _, _, .iotaK .. => fun A B h => (mkAppN_const_ne_pi _ _ _ A B h).elim

/-- A `∀` does not reduce: `Red env Γ (.pi A B) e → e = .pi A B`. -/
theorem red_pi_inv {Γ : List Expr} {A B e : Expr} (h : Red env Γ (.pi A B) e) : e = .pi A B :=
  red_pi_inv_aux h A B rfl

/-- The type inferred for a sort is the next sort. -/
theorem infer_sort_inv {Γ : List Expr} {u : Level} {T : Expr} (h : Infer env Γ (.sort u) T) :
    T = .sort (.succ u) := by
  cases h
  rfl

/-- The inversion of `Infer.pi`: the type inferred for a `∀` is **literally** a sort. -/
theorem infer_pi_inv {Γ : List Expr} {A B T : Expr} (h : Infer env Γ (.pi A B) T) :
    ∃ s t u v, T = .sort (.imax u v) ∧ Infer env Γ A s ∧ Red env Γ s (.sort u) ∧
      Infer env (A :: Γ) B t ∧ Red env (A :: Γ) t (.sort v) := by
  cases h with
  | pi hA hu hB hv => exact ⟨_, _, _, _, rfl, hA, hu, hB, hv⟩

/-- Reduction keeps `Val`. -/
theorem red_val (hE : EnvShape env) : ∀ {Γ : List Expr} {e e' : Expr}, Red env Γ e e' → Val e → Val e'
  | _, _, _, .refl => id
  | _, _, _, .trans h₁ h₂ => fun h => red_val hE h₂ (red_val hE h₁ h)
  | _, _, _, .appFn h => fun hb => val_app.2 ⟨red_val hE h (val_app.1 hb).1, (val_app.1 hb).2⟩
  | _, _, _, .beta => fun hb => val_inst (val_app.1 hb).2 _ 0 (val_lam.1 (val_app.1 hb).1).2
  | _, _, _, .zeta => fun hb => val_inst (val_letE.1 hb).2.1 _ 0 (val_letE.1 hb).2.2
  | _, _, _, .delta hfind hv _ => fun _ => value_val_of_find hE hfind hv
  | _, _, _, .iota hfind hkind _ _ _ hmaj hmeq hrl .. => fun hb =>
    iota_reduct_val hE hfind hkind hrl (forall_mem_append
      (forall_mem_take ((val_mkAppN _ _).1 hb).2 _)
      (forall_mem_drop (margs_val_of_major hmeq (red_val hE hmaj (argD_val_of_spine hb _))) _))
  | _, _, _, .iotaProp hfind hkind _ _ _ hmaj hmeq hrl .. => fun hb =>
    iota_reduct_val hE hfind hkind hrl (forall_mem_append
      (forall_mem_take ((val_mkAppN _ _).1 hb).2 _)
      (forall_mem_drop (margs_val_of_major hmeq (red_val hE hmaj (argD_val_of_spine hb _))) _))
  | _, _, _, .iotaSlot hfind hkind _ _ _ hmaj hmeq hrl .. => fun hb =>
    iota_reduct_val hE hfind hkind hrl (forall_mem_append
      (forall_mem_take ((val_mkAppN _ _).1 hb).2 _)
      (forall_mem_drop (margs_val_of_major hmeq (red_val hE hmaj (argD_val_of_spine hb _))) _))
  | _, _, _, .iotaStrict hfind hkind _ _ _ hmaj hmeq hrl .. => fun hb =>
    iota_reduct_val hE hfind hkind hrl (forall_mem_append
      (forall_mem_take ((val_mkAppN _ _).1 hb).2 _)
      (forall_mem_drop (margs_val_of_major hmeq (red_val hE hmaj (argD_val_of_spine hb _))) _))
  | _, _, _, .iotaK hfind hkind _ _ _ hrl .. => fun hb =>
    iota_reduct_val hE hfind hkind hrl (forall_mem_take ((val_mkAppN _ _).1 hb).2 _)
  | _, _, _, .iotaNested hfind hkind _ _ _ _ _ hrl _ hinst .. => fun _ =>
    (no_nested_rule hE hfind hkind hrl hinst).elim
  | _, _, _, .iotaNestedSlot hfind hkind _ _ _ _ _ hrl _ hinst .. => fun _ =>
    (no_nested_rule hE hfind hkind hrl hinst).elim
  | _, _, _, .iotaNestedStrict hfind hkind _ _ _ _ _ hrl _ hinst .. => fun _ =>
    (no_nested_rule hE hfind hkind hrl hinst).elim

/-- Reduction keeps `Typ`: a `∀` does not reduce, anything else is a value. -/
theorem red_typ (hE : EnvShape env) {Γ : List Expr} {e e' : Expr} (h : Red env Γ e e') (hb : Typ e) :
    Typ e' := by
  rcases val_or_pi_of_typ hb with hv | ⟨A, B, rfl⟩
  · exact typ_of_val (red_val hE h hv)
  · rw [red_pi_inv h]; exact hb

/-- Inference from a type or a value in a context of types gives a type. -/
theorem infer_typ (hE : EnvShape env) : ∀ {Γ : List Expr} {e T : Expr},
    Infer env Γ e T → CtxTyp Γ → Typ e → Typ T
  | _, _, _, .bvar h => fun hΓ _ => (typ_liftN _ _ 0).2 (typ_of_ctxTyp hΓ h)
  | _, _, _, .sort => fun _ _ => typ_sort.2 trivial
  | _, _, _, .const hfind _ => fun _ _ => type_typ_of_find hE hfind
  | _, _, _, .pi _ _ _ _ => fun _ _ => typ_sort.2 trivial
  | _, _, _, .lam _ _ hb => fun hΓ h =>
    typ_pi.2 ⟨(typ_lam.1 h).1,
      infer_typ hE hb (ctxTyp_cons.2 ⟨(typ_lam.1 h).1, hΓ⟩) (typ_of_val (typ_lam.1 h).2)⟩
  | _, _, _, .app hf hr _ _ => fun hΓ hb =>
    typ_inst (typ_app.1 hb).2 _ 0
      (typ_pi.1 (red_typ hE hr (infer_typ hE hf hΓ (typ_of_val (typ_app.1 hb).1)))).2
  | _, _, _, .letE _ _ _ _ hb => fun hΓ h =>
    infer_typ hE hb hΓ (typ_of_val (val_inst (typ_letE.1 h).2.1 _ 0 (typ_letE.1 h).2.2))

/-- The types inferred for values, one per domain, are types. -/
theorem tys_typ (hE : EnvShape env) {Γ : List Expr} (hΓ : CtxTyp Γ) {T : Expr} {as ts doms : List Expr}
    (hdoms : Expr.piDomains T as = some doms) (htys : ts.length = doms.length)
    (has : ∀ a ∈ as, Val a) (hI : ∀ p ∈ as.zip ts, Infer env Γ p.1 p.2) : ∀ t ∈ ts, Typ t := by
  intro t ht
  have hl : as.length = ts.length := by rw [htys, Expr.length_of_piDomains hdoms]
  obtain ⟨a, hat⟩ := exists_mem_zip_right hl t ht
  exact infer_typ hE (hI (a, t) hat) hΓ (typ_of_val (has a (List.of_mem_zip hat).1))

/-! ## The sides whose type a rule infers are values -/

/-- **η**: a side in type position whose inferred type reduces to a `∀` is a value (a `∀` has a sort for its
type, and a sort does not reduce to a `∀`). -/
theorem val_of_type_red_pi {Γ : List Expr} {b tb A B : Expr} (hb : Typ b) (htb : Infer env Γ b tb)
    (hr : Red env Γ tb (.pi A B)) : Val b := by
  rcases val_or_pi_of_typ hb with hv | ⟨A', B', rfl⟩
  · exact hv
  · obtain ⟨_, _, _, _, rfl, -⟩ := infer_pi_inv htb
    exact absurd (red_sort_inv hr) (by simp)

/-- **Proof irrelevance**: a side in type position whose type's type reduces to a sort the oracle calls zero is
a value (the type of a `∀`'s type is a successor sort). -/
theorem val_of_proofIrrel {Γ : List Expr} {a ta tta : Expr} {u : Level} (ha : Typ a)
    (hta : Infer env Γ a ta) (htta : Infer env Γ ta tta) (hu : Red env Γ tta (.sort u))
    (hu0 : LevelOracle.eq u .zero = true) : Val a := by
  rcases val_or_pi_of_typ ha with hv | ⟨A', B', rfl⟩
  · exact hv
  · obtain ⟨_, _, _, _, rfl, -⟩ := infer_pi_inv hta
    rw [infer_sort_inv htta] at hu
    have h := red_sort_inv hu
    cases h
    have := (LevelOracle.eq_iff _ _).1 hu0 (fun _ => 0)
    simp at this

end Judgments

/-! ## Deciding the shapes -/

section Decide

/-- `Shape`, computed. -/
def shapeB : Expr → Bool → Bool
  | .bvar _, _ => true
  | .sort _, _ => true
  | .const _ _, _ => true
  | .app f a, _ => shapeB f false && shapeB a false
  | .lam A b, _ => shapeB A true && shapeB b false
  | .pi A B, true => shapeB A true && shapeB B true
  | .pi A B, false => shapeB A false && (shapeB B false && !B.usesVar 0)
  | .letE T v b, _ => shapeB T true && (shapeB v false && shapeB b false)

theorem shapeB_iff : ∀ (e : Expr) (t : Bool), shapeB e t = true ↔ Shape e t
  | .bvar _, _ => by simp [shapeB, Shape]
  | .sort _, _ => by simp [shapeB, Shape]
  | .const _ _, _ => by simp [shapeB, Shape]
  | .app f a, _ => by simp [shapeB, Shape, shapeB_iff f, shapeB_iff a]
  | .lam A b, _ => by simp [shapeB, Shape, shapeB_iff A, shapeB_iff b]
  | .pi A B, true => by simp [shapeB, Shape, shapeB_iff A, shapeB_iff B]
  | .pi A B, false => by simp [shapeB, Shape, shapeB_iff A, shapeB_iff B]
  | .letE T v b, _ => by simp [shapeB, Shape, shapeB_iff T, shapeB_iff v, shapeB_iff b]

/-- `Val`, computed. -/
def valB (e : Expr) : Bool := shapeB e false
/-- `Typ`, computed. -/
def typB (e : Expr) : Bool := shapeB e true

theorem valB_iff {e : Expr} : valB e = true ↔ Val e := shapeB_iff e false
theorem typB_iff {e : Expr} : typB e = true ↔ Typ e := shapeB_iff e true

/-- `CIShape`, computed. -/
def ciShapeB (ci : ConstInfo) : Bool :=
  typB ci.type && match ci.kind with
    | .defn v => valB v
    | .recursor _ _ _ _ rules => rules.all fun rl => valB rl.rhs && rl.inst.isNone
    | _ => true

theorem ciShapeB_iff {ci : ConstInfo} : ciShapeB ci = true ↔ CIShape ci := by
  unfold ciShapeB CIShape
  rw [Bool.and_eq_true, typB_iff]
  refine and_congr Iff.rfl ?_
  cases ci.kind <;> simp [KindShape, valB_iff]

/-- `FieldShape`, computed. -/
def fieldShapeB (k : Nat) : Field → Bool
  | .ordinary A => valB A && (List.range k).all fun j => !A.usesVar j
  | .reflexive tele _ => tele.isEmpty
  | .container => false

theorem fieldShapeB_iff {k : Nat} {f : Field} : fieldShapeB k f = true ↔ FieldShape k f := by
  cases f <;> simp [fieldShapeB, FieldShape, valB_iff]

/-- `FieldsShape`, computed. -/
def fieldsShapeB : List Field → Bool
  | [] => true
  | f :: fs => fieldShapeB fs.length f && fieldsShapeB fs

theorem fieldsShapeB_iff : ∀ {fs : List Field}, fieldsShapeB fs = true ↔ FieldsShape fs
  | [] => by simp [fieldsShapeB, FieldsShape]
  | f :: fs => by simp [fieldsShapeB, FieldsShape, fieldShapeB_iff, fieldsShapeB_iff (fs := fs)]

/-- `CtxTyp`, computed. -/
def ctxTypB (Γ : List Expr) : Bool := Γ.all typB

theorem ctxTypB_iff {Γ : List Expr} : ctxTypB Γ = true ↔ CtxTyp Γ := by
  simp [ctxTypB, CtxTyp, typB_iff]

/-- `FieldTyp`, computed. -/
def fieldTypB : Field → Bool
  | .ordinary A => typB A
  | .reflexive tele es => ctxTypB tele && es.all valB
  | .container => false

theorem fieldTypB_iff {f : Field} : fieldTypB f = true ↔ FieldTyp f := by
  cases f <;> simp [fieldTypB, FieldTyp, typB_iff, ctxTypB_iff, valB_iff]

/-- `CtorTyp`, computed. -/
def ctorTypB (c : CtorSpec) : Bool := c.fields.all fieldTypB && c.idx.all valB

theorem ctorTypB_iff {c : CtorSpec} : ctorTypB c = true ↔ CtorTyp c := by
  simp [ctorTypB, CtorTyp, fieldTypB_iff, valB_iff]

/-- `IndSpec.Plain`, computed. -/
def plainB (S : IndSpec) : Bool :=
  S.nest.isNone && S.ctors.all fun c => c.fields.all fun f => !f.isCont

theorem plainB_iff {S : IndSpec} : plainB S = true ↔ S.Plain := by
  simp [plainB, IndSpec.Plain]

/-- `BlockShape`, computed. -/
def blockShapeB (S : IndSpec) : Bool :=
  plainB S && (ctxTypB S.params && (ctxTypB S.indices && (S.ctors.all ctorTypB &&
    (decide (S.sort = .zero) || S.ctors.all fun c => fieldsShapeB c.fields))))

theorem blockShapeB_iff {S : IndSpec} : blockShapeB S = true ↔ BlockShape S := by
  simp [blockShapeB, BlockShape, plainB_iff, ctxTypB_iff, ctorTypB_iff, fieldsShapeB_iff]

/-- `DeclShape`, computed. -/
def declShapeB : Decl → Bool
  | .defn _ ci => ciShapeB ci
  | .thm _ ci v => ciShapeB ci && valB v
  | .ind S => blockShapeB S && (ciShapeB S.indInfo &&
      ((S.ctors.all fun c => ciShapeB (S.ctorInfo c)) && ciShapeB S.recInfo))
  | .hole _ _ _ => false

theorem declShapeB_iff {d : Decl} : declShapeB d = true ↔ DeclShape d := by
  cases d <;> simp [declShapeB, DeclShape, ciShapeB_iff, valB_iff, blockShapeB_iff]

/-- `DeclsShape`, computed: the check on a whole input. -/
def declsShapeB (ds : List Decl) : Bool := ds.all declShapeB

theorem declsShapeB_iff {ds : List Decl} : declsShapeB ds = true ↔ DeclsShape ds := by
  simp [declsShapeB, DeclsShape, declShapeB_iff]

instance (e : Expr) : Decidable (Val e) := decidable_of_iff _ valB_iff
instance (e : Expr) : Decidable (Typ e) := decidable_of_iff _ typB_iff
instance (ci : ConstInfo) : Decidable (CIShape ci) := decidable_of_iff _ ciShapeB_iff
instance (S : IndSpec) : Decidable (BlockShape S) := decidable_of_iff _ blockShapeB_iff
instance (d : Decl) : Decidable (DeclShape d) := decidable_of_iff _ declShapeB_iff
instance (ds : List Decl) : Decidable (DeclsShape ds) := decidable_of_iff _ declsShapeB_iff

end Decide

end ZfStages
