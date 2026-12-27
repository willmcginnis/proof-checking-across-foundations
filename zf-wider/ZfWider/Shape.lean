/-
SPDX-License-Identifier: Apache-2.0
Part of zf-wider 0.2.0. The lemmas of zf-stages' Shape.lean for the wider condition. What does not speak of the condition is used from there; that
the condition is kept by lifting, substitution, level instances, reduction and inference is `syntax_kept` (Syntax/Proof.lean).
-/
import ZfWider.Defs
import ZfWider.Syntax.Proof

/-!
# Declarations and environments of the wider condition

`Shape`, `Val`, `Typ`, `CIShape`, `EnvShape` are in Defs.lean. Here: what is asked of a block's fields (`FieldShape`: a datum's type speaks of no earlier
field, **or is a proposition by its form**), of a declaration (`DeclShape`), and of a list of declarations (`DeclsShape`), in which the list `one` may grow: a
family all of whose fields are proofs may be put on it once its block is installed, not before. While a block is being installed its family stands in the
models for any family whatever, and there one bound for all arguments need not be.
-/

namespace ZfStages.Wider
open Fragment
open ZfStages

variable {H : Heads}

/-- What the lists say of a constant that is being stored: its type has the binders and the sort that the list of propositions names, and it is not yet on the
list `one`. -/
def NewConst (H : Heads) (c : Name) (ci : ConstInfo) : Prop :=
  (∀ n, H.prop c n = true → ci.type.piCount = n ∧ ci.type.piConcl = .sort .zero) ∧ ∀ n, H.one c n = false

/-- What every field needs, whatever the block's sort: an ordinary field's type and a recursive field's telescope
are types, its index expressions are values, and there is no container field. -/
def FieldTyp (H : Heads) : Field → Prop
  | .ordinary A => Typ H A
  | .reflexive tele es => CtxTyp H tele ∧ ∀ e ∈ es, Val H e
  | .container => False

/-- What every constructor needs, whatever the block's sort. -/
def CtorTyp (H : Heads) (c : CtorSpec) : Prop := (∀ f ∈ c.fields, FieldTyp H f) ∧ ∀ e ∈ c.idx, Val H e

/-- A field of a constructor of a block of positive sort, with `k` earlier fields: an ordinary field's type is a
value that mentions no earlier field (the earlier fields are `bvar 0 … bvar (k-1)`) or is a proposition by its form, a recursive field has no
telescope, and there is no container field. (A recursive field's index expressions may mention earlier fields:
every fibre of the family lies in one set.) -/
def FieldShape (H : Heads) (k : Nat) : Field → Prop
  | .ordinary A => Val H A ∧ ((∀ j, j < k → A.usesVar j = false) ∨ isProp H A = true)
  | .reflexive tele _ => tele = []
  | .container => False

/-- The fields of a constructor, innermost first as the specification stores them: each has the later entries of
the list as its earlier fields. -/
def FieldsShape (H : Heads) : List Field → Prop
  | [] => True
  | f :: fs => FieldShape H fs.length f ∧ FieldsShape H fs

/-- **One inductive block**: it is plain (no container class, no container field); its parameters and indices are
types and its constructors' fields and index expressions have the shape every block needs (`CtorTyp`); and either
its sort is syntactically `Prop`, where size does not matter, or every constructor's fields have the shape a
positive sort needs (`FieldsShape`). -/
def BlockShape (H : Heads) (S : IndSpec) : Prop :=
  S.Plain ∧ CtxTyp H S.params ∧ CtxTyp H S.indices ∧ (∀ c ∈ S.ctors, CtorTyp H c) ∧
    (S.sort = .zero ∨ ∀ c ∈ S.ctors, FieldsShape H c.fields)

/-- **One declaration**: what it stores has the shape, a theorem's proof is a value, a block has the shape, and
there are no holes. -/
def DeclShape (H : Heads) : Decl → Prop
  | .defn c ci => CIShape H ci ∧ NewConst H c ci
  | .thm c ci v => (CIShape H ci ∧ NewConst H c ci) ∧ Val H v
  | .ind S => BlockShape H S ∧ (CIShape H S.indInfo ∧ NewConst H S.name S.indInfo) ∧
      (∀ c ∈ S.ctors, CIShape H (S.ctorInfo c) ∧ NewConst H c.name (S.ctorInfo c)) ∧ CIShape H S.recInfo ∧ NewConst H S.recName S.recInfo
  | .hole _ _ _ => False

/-- The type of a field with `k` earlier fields is a parameter of the block that is a proposition: `h : p` in `Decidable (p : Prop)`. -/
def isPropParam (S : IndSpec) (k : Nat) : Expr → Bool
  | .bvar j => decide (k ≤ j) && (match S.params[j - k]? with
    | some (.sort .zero) => true
    | _ => false)
  | _ => false

/-- A field with `k` earlier fields that is a proof by its form. -/
def IsProofField (H : Heads) (S : IndSpec) (k : Nat) : Field → Prop
  | .ordinary A => isProp H A = true ∨ isPropParam S k A = true
  | _ => False

/-- All fields are proofs; the later entries of the list are a field's earlier fields. -/
def ProofFields (H : Heads) (S : IndSpec) : List Field → Prop
  | [] => True
  | f :: fs => IsProofField H S fs.length f ∧ ProofFields H S fs

/-- **A family that may go on the list `one`**: every field of every constructor is a proof, by its form. -/
def ProofBlock (H : Heads) (S : IndSpec) : Prop := ∀ c ∈ S.ctors, ProofFields H S c.fields

/-- The lists with a family put on the list `one`. -/
def Heads.addOne (H : Heads) (c : Name) (n : Nat) : Heads := ⟨H.prop, fun c' n' => (c' == c && n' == n) || H.one c' n'⟩

/-- **The condition on a file**, `DeclsShape H ds H'`: with the lists `H` at the beginning, each declaration has the shape for the lists as they stand; a family of
proofs may go on the list `one` after its block; and the lists end as `H'`. -/
inductive DeclsShape : Heads → List Decl → Heads → Prop
  | nil {H : Heads} : DeclsShape H [] H
  | cons {H H' : Heads} {d : Decl} {ds : List Decl} : DeclShape H d → DeclsShape H ds H' → DeclsShape H (d :: ds) H'
  | grow {H H' : Heads} {S : IndSpec} {ds : List Decl} :
      DeclShape H (.ind S) → ProofBlock H S → DeclsShape (H.addOne S.name (S.nP + S.nI)) ds H' → DeclsShape H (.ind S :: ds) H'

/-! ## Unfolding lemmas -/

section Syntax

@[simp] theorem val_bvar {i : Nat} : Val H (.bvar i) ↔ True := Iff.rfl
@[simp] theorem val_sort {u : Level} : Val H (.sort u) ↔ True := Iff.rfl
@[simp] theorem val_const {c : Name} {ls : List Level} : Val H (.const c ls) ↔ True := Iff.rfl
@[simp] theorem val_app {f a : Expr} : Val H (.app f a) ↔ Val H f ∧ Val H a := Iff.rfl
@[simp] theorem val_lam {A b : Expr} : Val H (.lam A b) ↔ Typ H A ∧ Val H b := Iff.rfl
@[simp] theorem val_pi {A B : Expr} : Val H (.pi A B) ↔ Val H A ∧ Val H B ∧ (isProp H A = true ∨ oneBound H B [true] = true) := Iff.rfl
@[simp] theorem val_letE {T v b : Expr} : Val H (.letE T v b) ↔ Typ H T ∧ Val H v ∧ Val H b := Iff.rfl

@[simp] theorem typ_bvar {i : Nat} : Typ H (.bvar i) ↔ True := Iff.rfl
@[simp] theorem typ_sort {u : Level} : Typ H (.sort u) ↔ True := Iff.rfl
@[simp] theorem typ_const {c : Name} {ls : List Level} : Typ H (.const c ls) ↔ True := Iff.rfl
@[simp] theorem typ_app {f a : Expr} : Typ H (.app f a) ↔ Val H f ∧ Val H a := Iff.rfl
@[simp] theorem typ_lam {A b : Expr} : Typ H (.lam A b) ↔ Typ H A ∧ Val H b := Iff.rfl
@[simp] theorem typ_pi {A B : Expr} : Typ H (.pi A B) ↔ Typ H A ∧ Typ H B := Iff.rfl
@[simp] theorem typ_letE {T v b : Expr} : Typ H (.letE T v b) ↔ Typ H T ∧ Val H v ∧ Val H b := Iff.rfl

@[simp] theorem ctxTyp_nil : CtxTyp H [] := by simp [CtxTyp]

@[simp] theorem ctxTyp_cons {A : Expr} {Γ : List Expr} : CtxTyp H (A :: Γ) ↔ Typ H A ∧ CtxTyp H Γ := by
  simp [CtxTyp]

theorem ctxTyp_append {Γ Δ : List Expr} : CtxTyp H (Γ ++ Δ) ↔ CtxTyp H Γ ∧ CtxTyp H Δ := by
  simp [CtxTyp, or_imp, forall_and]

/-- A context entry of a `CtxTyp` context is a type. -/
theorem typ_of_ctxTyp {Γ : List Expr} {i : Nat} {A : Expr} (hΓ : CtxTyp H Γ) (h : Γ[i]? = some A) : Typ H A :=
  hΓ A (List.mem_of_getElem? h)

/-! ## `Val` and `Typ` -/

/-- A value may stand as a type. -/
theorem typ_of_val : ∀ {e : Expr}, Val H e → Typ H e
  | .bvar _, h => h
  | .sort _, h => h
  | .const _ _, h => h
  | .app _ _, h => h
  | .lam _ _, h => h
  | .pi _ _, h => typ_pi.2 ⟨typ_of_val (val_pi.1 h).1, typ_of_val (val_pi.1 h).2.1⟩
  | .letE _ _ _, h => h

/-- A type is a value or a `∀`. -/
theorem val_or_pi_of_typ : ∀ {e : Expr}, Typ H e → Val H e ∨ ∃ A B, e = .pi A B
  | .bvar _, h => .inl h
  | .sort _, h => .inl h
  | .const _ _, h => .inl h
  | .app _ _, h => .inl h
  | .lam _ _, h => .inl h
  | .pi A B, _ => .inr ⟨A, B, rfl⟩
  | .letE _ _ _, h => .inl h

/-- A term that is no `∀` is a type exactly when it is a value. -/
theorem typ_iff_val {e : Expr} (hp : ∀ A B, e ≠ .pi A B) : Typ H e ↔ Val H e :=
  ⟨fun h => (val_or_pi_of_typ h).resolve_right fun ⟨A, B, he⟩ => hp A B he, typ_of_val⟩

/-! ## Lifting, substitution, level instantiation: `syntax_kept` -/

theorem val_liftN (n : Nat) (e : Expr) (k : Nat) (h : Val H e) : Val H (e.liftN n k) := (syntax_kept H).1 e false n k h
theorem typ_liftN (n : Nat) (e : Expr) (k : Nat) (h : Typ H e) : Typ H (e.liftN n k) := (syntax_kept H).1 e true n k h
theorem val_inst {a : Expr} (ha : Val H a) (e : Expr) (k : Nat) (h : Val H e) : Val H (e.inst a k) := (syntax_kept H).2.1 e a false k ha h
theorem typ_inst {a : Expr} (ha : Val H a) (e : Expr) (k : Nat) (h : Typ H e) : Typ H (e.inst a k) := (syntax_kept H).2.1 e a true k ha h

/-- The substitution chain of values into a value is a value. -/
theorem val_instChain : ∀ (e : Expr) (as : List Expr), Val H e → (∀ a ∈ as, Val H a) →
    Val H (Expr.instChain e as)
  | _, [], h, _ => h
  | e, a :: as, h, has => by
    rw [Expr.instChain_cons]
    exact val_instChain _ as (val_inst (has a (by simp)) e _ h) (fun x hx => has x (by simp [hx]))

theorem val_instL (ps : List Name) (ls : List Level) (e : Expr) (h : Val H e) : Val H (e.instL ps ls) := (syntax_kept H).2.2.1 e false ps ls h
theorem typ_instL (ps : List Name) (ls : List Level) (e : Expr) (h : Typ H e) : Typ H (e.instL ps ls) := (syntax_kept H).2.2.1 e true ps ls h

/-! ## Spines and telescopes -/

/-- An application spine is a value exactly when its head and its arguments are. -/
theorem val_mkAppN : ∀ (f : Expr) (args : List Expr),
    Val H (Expr.mkAppN f args) ↔ Val H f ∧ ∀ a ∈ args, Val H a
  | f, [] => by simp
  | f, a :: as => by
    rw [Expr.mkAppN_cons, val_mkAppN (.app f a) as, val_app]
    simp [and_assoc]

/-- A constant-headed spine in type position is a value. -/
theorem val_of_typ_spine {c : Name} {us : List Level} {args : List Expr}
    (h : Typ H (Expr.mkAppN (.const c us) args)) : Val H (Expr.mkAppN (.const c us) args) :=
  (typ_iff_val (mkAppN_const_ne_pi c us args)).1 h

/-- The arguments of a constant-headed spine in type position are values. -/
theorem args_val_of_spine {c : Name} {us : List Level} {args : List Expr}
    (h : Typ H (Expr.mkAppN (.const c us) args)) : ∀ a ∈ args, Val H a :=
  ((val_mkAppN _ _).1 (val_of_typ_spine h)).2

/-- A `∀`-telescope over a context, in type position. -/
theorem typ_mkPis : ∀ (Γ : List Expr) (b : Expr), Typ H (Expr.mkPis Γ b) ↔ CtxTyp H Γ ∧ Typ H b
  | [], b => by simp
  | A :: Γ, b => by
    rw [Expr.mkPis_cons, typ_mkPis Γ, typ_pi, ctxTyp_cons]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h2, h1⟩, h3⟩
    · rintro ⟨⟨h2, h1⟩, h3⟩; exact ⟨h1, h2, h3⟩

/-- A `λ`-telescope over a context, in value position. -/
theorem val_mkLams : ∀ (Γ : List Expr) (b : Expr), Val H (Expr.mkLams Γ b) ↔ CtxTyp H Γ ∧ Val H b
  | [], b => by simp
  | A :: Γ, b => by
    rw [Expr.mkLams_cons, val_mkLams Γ, val_lam, ctxTyp_cons]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h2, h1⟩, h3⟩
    · rintro ⟨⟨h2, h1⟩, h3⟩; exact ⟨h1, h2, h3⟩

/-- The domains a type's telescope meets along values are types. -/
theorem typ_piDomains : ∀ (T : Expr) (as ds : List Expr), Typ H T →
    (∀ a ∈ as, Val H a) → Expr.piDomains T as = some ds → ∀ d ∈ ds, Typ H d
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
theorem typ_piResidual : ∀ (T : Expr) (as : List Expr) (R : Expr), Typ H T →
    (∀ a ∈ as, Val H a) → Expr.piResidual T as = some R → Typ H R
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

/-! ## The environment -/

/-- A found constant's instantiated type is a type. -/
theorem type_typ_of_find {env : Env} (hE : EnvShape H env) {c : Name} {ci : ConstInfo} {ls : List Level}
    (hfind : env.find? c = some ci) : Typ H (ci.type.instL ci.lparams ls) :=
  typ_instL _ _ _ (hE.1 c ci hfind).1

/-- A found definition's instantiated value is a value. -/
theorem value_val_of_find {env : Env} (hE : EnvShape H env) {c : Name} {ci : ConstInfo} {ls : List Level}
    {v : Expr} (hfind : env.find? c = some ci) (hv : ci.value? = some v) :
    Val H (v.instL ci.lparams ls) := by
  refine val_instL _ _ _ ?_
  have h := (hE.1 c ci hfind).2
  unfold ConstInfo.value? at hv
  cases hk : ci.kind with
  | defn w =>
    rw [hk] at hv h
    simp only [ConstKind.value?, Option.some.injEq] at hv
    subst hv
    exact h
  | _ => rw [hk] at hv; simp [ConstKind.value?] at hv

/-- A found recursor's rules: the right-hand side is a value, and there is no stored instantiation. -/
theorem rule_of_find {env : Env} (hE : EnvShape H env) {c : Name} {ci : ConstInfo}
    {nP nM nm nI : Nat} {rules : List RecRule} {rl : RecRule}
    (hfind : env.find? c = some ci) (hkind : ci.kind = .recursor nP nM nm nI rules) (hrl : rl ∈ rules) :
    Val H rl.rhs ∧ rl.inst = none := by
  have h := (hE.1 c ci hfind).2
  rw [hkind] at h
  exact h rl hrl

/-- A found recursor's instantiated right-hand sides are values. -/
theorem rule_val_of_find {env : Env} (hE : EnvShape H env) {c : Name} {ci : ConstInfo} {ls : List Level}
    {nP nM nm nI : Nat} {rules : List RecRule} {rl : RecRule}
    (hfind : env.find? c = some ci) (hkind : ci.kind = .recursor nP nM nm nI rules) (hrl : rl ∈ rules) :
    Val H (rl.rhs.instL ci.lparams ls) :=
  val_instL _ _ _ (rule_of_find hE hfind hkind hrl).1

/-- **No nested rule fires**: a stored rule with an instantiation is refused by the shape. -/
theorem no_nested_rule {env : Env} (hE : EnvShape H env) {c : Name} {ci : ConstInfo}
    {nP nM nm nI : Nat} {rules : List RecRule} {rl : RecRule} {p : List Level × List Expr}
    (hfind : env.find? c = some ci) (hkind : ci.kind = .recursor nP nM nm nI rules) (hrl : rl ∈ rules)
    (hinst : rl.inst = some p) : False := by
  rw [(rule_of_find hE hfind hkind hrl).2] at hinst; exact nomatch hinst

/-- The empty environment has the shape. -/
theorem envShape_empty : EnvShape H Env.empty := ⟨fun c ci h => by simp at h, fun c ci _ h => by simp at h⟩

/-- Storing one more constant of the shape keeps it. -/
theorem envShape_add {E : Env} {n : Name} {ci : ConstInfo} (hE : EnvShape H E) (h : CIShape H ci) (hn : NewConst H n ci) :
    EnvShape H (E.add n ci) := by
  constructor
  · intro m ci' hf
    rw [Env.find?_add] at hf
    split at hf
    · cases hf; exact h
    · exact hE.1 m ci' hf
  · intro m ci' k hf
    rw [Env.find?_add] at hf
    split at hf
    · rename_i hm
      cases hf
      subst hm
      exact ⟨hn.1 k, fun h1 => by rw [hn.2 k] at h1; cases h1⟩
    · exact hE.2 m ci' k hf

/-- The environment with a block's former stored. -/
theorem envShape_envInd {E : Env} {S : IndSpec} (hE : EnvShape H E) (h : CIShape H S.indInfo ∧ NewConst H S.name S.indInfo) :
    EnvShape H (S.envInd E) := envShape_add hE h.1 h.2

/-- The environment with a block's former and constructors stored. -/
theorem envShape_envCtors {E : Env} {S : IndSpec} (hE : EnvShape H E) (h : CIShape H S.indInfo ∧ NewConst H S.name S.indInfo)
    (hc : ∀ c ∈ S.ctors, CIShape H (S.ctorInfo c) ∧ NewConst H c.name (S.ctorInfo c)) : EnvShape H (S.envCtors E) := by
  have key : ∀ (cs : List CtorSpec) (E' : Env), EnvShape H E' →
      (∀ c ∈ cs, CIShape H (S.ctorInfo c) ∧ NewConst H c.name (S.ctorInfo c)) →
      EnvShape H (cs.foldl (fun e c => e.add c.name (S.ctorInfo c)) E') := by
    intro cs
    induction cs with
    | nil => intro E' hE' _; exact hE'
    | cons c cs ih =>
      intro E' hE' hcs
      have h := hcs c (by simp)
      exact ih _ (envShape_add hE' h.1 h.2) fun c' hc' => hcs c' (by simp [hc'])
  exact key S.ctors _ (envShape_envInd hE h) hc

/-- Storing a declaration of the shape keeps the environment's. -/
theorem envShape_apply {E : Env} {d : Decl} (hE : EnvShape H E) (hd : DeclShape H d) :
    EnvShape H (d.apply E) := by
  cases d with
  | defn c ci => exact envShape_add hE hd.1 hd.2
  | thm c ci v => exact envShape_add hE hd.1.1 hd.1.2
  | ind S =>
    obtain ⟨hB, hi, hc, hr⟩ := hd
    have hn : S.nest = none := hB.1.1
    simp only [Decl.apply, IndSpec.install, hn]
    exact envShape_add (envShape_envCtors hE hi hc) hr.1 hr.2
  | hole c ps T => exact hd.elim

/-! ## A block's fields -/

/-- The fields' shape, by position: the entry `i` (innermost first) has `length - 1 - i` earlier fields. -/
theorem fieldShape_of_getElem? : ∀ {fs : List Field}, FieldsShape H fs → ∀ {i : Nat} {f : Field},
    fs[i]? = some f → FieldShape H (fs.length - 1 - i) f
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

/-- The fields that are proofs, by position. -/
theorem proofField_of_getElem? {S : IndSpec} : ∀ {fs : List Field}, ProofFields H S fs → ∀ {i : Nat} {f : Field},
    fs[i]? = some f → IsProofField H S (fs.length - 1 - i) f
  | [], _, _, _, h => by simp at h
  | g :: fs, hfs, 0, f, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simpa using hfs.1
  | g :: fs, hfs, i + 1, f, h => by
    simp only [List.getElem?_cons_succ] at h
    have := proofField_of_getElem? hfs.2 h
    have hlen : (g :: fs).length - 1 - (i + 1) = fs.length - 1 - i := by simp; omega
    rw [hlen]; exact this

/-! ## ι reducts -/

/-- The arguments of a reduced major that is a value are values. -/
theorem margs_val_of_major {major : Expr} {cj : Name} {usj : List Level} {margs : List Expr}
    (hmeq : major = Expr.mkAppN (.const cj usj) margs) (h : Val H major) : ∀ a ∈ margs, Val H a := by
  subst hmeq
  exact ((val_mkAppN _ _).1 h).2

/-- Any argument slot of a constant-headed spine of values is a value (the default is a variable). -/
theorem argD_val_of_spine {c : Name} {us : List Level} {args : List Expr}
    (h : Val H (Expr.mkAppN (.const c us) args)) (i : Nat) : Val H (args.getD i (.bvar 0)) :=
  getD_of_forall (P := Val H) ((val_mkAppN _ _).1 h).2 (val_bvar.2 trivial) i

/-- The ι reduct: a stored right-hand side at values. -/
theorem iota_reduct_val {env : Env} (hE : EnvShape H env) {c : Name} {us : List Level}
    {ci : ConstInfo} {nP nM nm nI : Nat} {rules : List RecRule} {rl : RecRule} {as : List Expr}
    (hfind : env.find? c = some ci) (hkind : ci.kind = .recursor nP nM nm nI rules) (hrl : rl ∈ rules)
    (has : ∀ a ∈ as, Val H a) : Val H (Expr.mkAppN (rl.rhs.instL ci.lparams us) as) :=
  (val_mkAppN _ _).2 ⟨rule_val_of_find hE hfind hkind hrl, has⟩

/-- The domain a recursor's telescope leaves for the major is a type. -/
theorem dom_typ_of_residual {env : Env} (hE : EnvShape H env) {c : Name} {us : List Level}
    {ci : ConstInfo} {args : List Expr} {n : Nat} {dM bM : Expr} (hfind : env.find? c = some ci)
    (h : Val H (Expr.mkAppN (.const c us) args))
    (hresM : Expr.piResidual (ci.type.instL ci.lparams us) (args.take n) = some (.pi dM bM)) : Typ H dM :=
  (typ_pi.1 (typ_piResidual _ _ _ (type_typ_of_find hE hfind)
    (forall_mem_take ((val_mkAppN _ _).1 h).2 n) hresM)).1

/-- The residual of a constructor's type along values, a family applied to parameters and indices: the indices
are values. -/
theorem ridx_val_of_residual {env : Env} (hE : EnvShape H env) {cj : Name} {usj : List Level}
    {cij : ConstInfo} {margs : List Expr} {residual : Expr} {I : Name} {lsI : List Level}
    {rps ridx : List Expr} (hcij : env.find? cj = some cij) (hmargs : ∀ a ∈ margs, Val H a)
    (hres : Expr.piResidual (cij.type.instL cij.lparams usj) margs = some residual)
    (hshape : residual = Expr.mkAppN (.const I lsI) (rps ++ ridx)) : ∀ x ∈ ridx, Val H x := by
  have h := typ_piResidual _ _ _ (type_typ_of_find hE hcij) hmargs hres
  rw [hshape] at h
  exact fun x hx => args_val_of_spine h x (List.mem_append_right _ hx)

/-- The domains a constructor's type meets along values are types. -/
theorem doms_typ {env : Env} (hE : EnvShape H env) {cj : Name} {usj : List Level}
    {cij : ConstInfo} {margs doms : List Expr} (hcij : env.find? cj = some cij)
    (hmargs : ∀ a ∈ margs, Val H a)
    (hdoms : Expr.piDomains (cij.type.instL cij.lparams usj) margs = some doms) : ∀ d ∈ doms, Typ H d :=
  typ_piDomains _ _ _ (type_typ_of_find hE hcij) hmargs hdoms

/-- η's applied body `b x` is a value when `b` is. -/
theorem val_etaApp {b : Expr} (hb : Val H b) : Val H (.app (b.liftN 1) (.bvar 0)) :=
  val_app.2 ⟨val_liftN 1 b 0 hb, val_bvar.2 trivial⟩

end Syntax

/-! ## Inversions and preservation -/

section Judgments

variable [LevelOracle] {env : Env}

/-- Reduction keeps `Val`: `syntax_kept`. -/
theorem red_val (hE : EnvShape H env) {Γ : List Expr} {e e' : Expr} (h : Red env Γ e e') (hv : Val H e) : Val H e' :=
  ((syntax_kept H).2.2.2 env hE).1 Γ e e' h hv

/-- Reduction keeps `Typ`: a `∀` does not reduce, anything else is a value. -/
theorem red_typ (hE : EnvShape H env) {Γ : List Expr} {e e' : Expr} (h : Red env Γ e e') (hb : Typ H e) :
    Typ H e' := by
  rcases val_or_pi_of_typ hb with hv | ⟨A, B, rfl⟩
  · exact typ_of_val (red_val hE h hv)
  · rw [red_pi_inv h]; exact hb

/-- Inference from a type or a value in a context of types gives a type: `syntax_kept`. -/
theorem infer_typ (hE : EnvShape H env) {Γ : List Expr} {e T : Expr} (h : Infer env Γ e T) (hΓ : CtxTyp H Γ) (he : Typ H e) : Typ H T :=
  ((syntax_kept H).2.2.2 env hE).2.1 Γ e T h hΓ he

/-- What the list calls a proposition has sort zero: `syntax_kept`. -/
theorem zero_of_isProp (hE : EnvShape H env) {Γ : List Expr} {A T : Expr} {u : Level} (h : Infer env Γ A T) (hr : Red env Γ T (.sort u))
    (hp : isProp H A = true) (φ : Name → Nat) : Level.eval φ u = 0 := by
  obtain ⟨w, rfl, hw⟩ := ((syntax_kept H).2.2.2 env hE).2.2 Γ A T h hp
  cases red_sort_inv hr
  exact hw φ

/-- A variable whose type in the context is `Prop` has sort zero. -/
theorem zero_of_propVar {Γ : List Expr} {j : Nat} {T : Expr} {u : Level} (h : Infer env Γ (.bvar j) T) (hr : Red env Γ T (.sort u))
    (hΓ : Γ[j]? = some (.sort .zero)) (φ : Name → Nat) : Level.eval φ u = 0 := by
  cases h with
  | bvar hg =>
    rw [hΓ] at hg
    cases hg
    cases red_sort_inv hr
    rfl

/-- The types inferred for values, one per domain, are types. -/
theorem tys_typ (hE : EnvShape H env) {Γ : List Expr} (hΓ : CtxTyp H Γ) {T : Expr} {as ts doms : List Expr}
    (hdoms : Expr.piDomains T as = some doms) (htys : ts.length = doms.length)
    (has : ∀ a ∈ as, Val H a) (hI : ∀ p ∈ as.zip ts, Infer env Γ p.1 p.2) : ∀ t ∈ ts, Typ H t := by
  intro t ht
  have hl : as.length = ts.length := by rw [htys, Expr.length_of_piDomains hdoms]
  obtain ⟨a, hat⟩ := exists_mem_zip_right hl t ht
  exact infer_typ hE (hI (a, t) hat) hΓ (typ_of_val (has a (List.of_mem_zip hat).1))

/-! ## The sides whose type a rule infers are values -/

/-- **η**: a side in type position whose inferred type reduces to a `∀` is a value (a `∀` has a sort for its
type, and a sort does not reduce to a `∀`). -/
theorem val_of_type_red_pi {Γ : List Expr} {b tb A B : Expr} (hb : Typ H b) (htb : Infer env Γ b tb)
    (hr : Red env Γ tb (.pi A B)) : Val H b := by
  rcases val_or_pi_of_typ hb with hv | ⟨A', B', rfl⟩
  · exact hv
  · obtain ⟨_, _, _, _, rfl, -⟩ := infer_pi_inv htb
    exact absurd (red_sort_inv hr) (by simp)

/-- **Proof irrelevance**: a side in type position whose type's type reduces to a sort the oracle calls zero is
a value (the type of a `∀`'s type is a successor sort). -/
theorem val_of_proofIrrel {Γ : List Expr} {a ta tta : Expr} {u : Level} (ha : Typ H a)
    (hta : Infer env Γ a ta) (htta : Infer env Γ ta tta) (hu : Red env Γ tta (.sort u))
    (hu0 : LevelOracle.eq u .zero = true) : Val H a := by
  rcases val_or_pi_of_typ ha with hv | ⟨A', B', rfl⟩
  · exact hv
  · obtain ⟨_, _, _, _, rfl, -⟩ := infer_pi_inv hta
    rw [infer_sort_inv htta] at hu
    have h := red_sort_inv hu
    cases h
    have := (LevelOracle.eq_iff _ _).1 hu0 (fun _ => 0)
    simp at this

end Judgments

/-! ## zf-stages' condition implies this one -/

/-- A body that does not mention its variable has one bound. -/
theorem oneBound_of_const {B : Expr} (h : B.usesVar 0 = false) : oneBound H B [true] = true := by
  have ha : avoids B [true] = true := by simp [avoids, h]
  cases B <;> simp [oneBound, ha]

theorem shape_of_old : ∀ {e : Expr} {t : Bool}, ZfStages.Shape e t → Shape H e t
  | .bvar _, _, _ => trivial
  | .sort _, _, _ => trivial
  | .const _ _, _, _ => trivial
  | .app _ _, _, h => ⟨shape_of_old h.1, shape_of_old h.2⟩
  | .lam _ _, _, h => ⟨shape_of_old h.1, shape_of_old h.2⟩
  | .pi _ _, true, h => ⟨shape_of_old h.1, shape_of_old h.2⟩
  | .pi _ _, false, h => ⟨shape_of_old h.1, shape_of_old h.2.1, .inr (oneBound_of_const h.2.2)⟩
  | .letE _ _ _, _, h => ⟨shape_of_old h.1, shape_of_old h.2.1, shape_of_old h.2.2⟩

theorem val_of_old {e : Expr} (h : ZfStages.Val e) : Val H e := shape_of_old h

end ZfStages.Wider
