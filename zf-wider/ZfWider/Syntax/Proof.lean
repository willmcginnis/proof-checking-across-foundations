/-
SPDX-License-Identifier: Apache-2.0
Part of zf-wider 0.1.0. The proof of Statement.lean beside it.
-/
import ZfWider.Syntax.Statement

namespace ZfStages.Wider
open Fragment

namespace SyntaxProof

variable {H : Heads}

/-- At a binder in type position the additional condition on the body drops out. -/
theorem typ_of_val {e : Expr} (h : Val H e) : Typ H e := by
  induction e with
  | pi A B ihA ihB => exact ⟨ihA h.1, ihB h.2.1⟩
  | _ => exact h

/-! Lifting and both substitutions act alike on the terms inspected by the tests.
The index k counts the variables protected from the operation. -/

structure MapsTerms (H : Heads) (F : Nat → Expr → Expr) : Prop where
  bvar : ∀ k i, Val H (F k (.bvar i))
  sort : ∀ k u, Val H (F k (.sort u))
  const : ∀ k c us, ∃ vs, F k (.const c us) = .const c vs
  app : ∀ k f a, F k (.app f a) = .app (F k f) (F k a)
  lam : ∀ k A b, F k (.lam A b) = .lam (F k A) (F (k+1) b)
  pi : ∀ k A B, F k (.pi A B) = .pi (F k A) (F (k+1) B)
  letE : ∀ k T v b, F k (.letE T v b) = .letE (F k T) (F k v) (F (k+1) b)
  uses : ∀ e i k, i < k → (F k e).usesVar i = e.usesVar i

variable {F : Nat → Expr → Expr}

theorem MapsTerms.map_headed (m : MapsTerms H F) (p : Name → Nat → Bool)
    (e : Expr) (n k : Nat) (h : headed p e n = true) : headed p (F k e) n = true := by
  induction e generalizing n with
  | const c us =>
    obtain ⟨vs, he⟩ := m.const k c us
    rw [he]
    exact h
  | app f a ih _ =>
    rw [m.app, headed]
    exact ih (n+1) h
  | _ => simp [headed] at h

theorem MapsTerms.map_isProp (m : MapsTerms H F) (e : Expr) (k : Nat)
    (h : isProp H e = true) : isProp H (F k e) = true := by
  induction e generalizing k with
  | pi A B _ ih =>
    rw [m.pi, isProp]
    exact ih (k+1) h
  | const c us =>
    obtain ⟨vs, he⟩ := m.const k c us
    rw [he]
    exact h
  | app f a _ _ =>
    rw [m.app]
    exact m.map_headed H.prop f 1 k h
  | _ => simp [isProp, headed] at h

/-- The new marks are a subset of the original marks at the same depth. -/
def Fewer (D' D : List Bool) : Prop :=
  D'.length = D.length ∧ ∀ i, D'.getD i false = true → D.getD i false = true

theorem Fewer.cons {D' D : List Bool} (h : Fewer D' D) {p q : Bool}
    (hp : p = true → q = true) : Fewer ((!q) :: D') ((!p) :: D) := by
  refine ⟨congrArg Nat.succ h.1, ?_⟩
  intro i
  cases i with
  | zero => change (!q) = true → (!p) = true
            cases p <;> cases q <;> simp_all
  | succ i => exact h.2 i

theorem avoids_iff (e : Expr) (D : List Bool) :
    avoids e D = true ↔ ∀ i, i < D.length → D.getD i false = true → e.usesVar i = false := by
  simp only [avoids, List.all_eq_true, List.mem_range, Bool.or_eq_true]
  constructor
  · intro h i hi hd
    have hh := h i hi
    rw [hd] at hh
    simpa using hh
  · intro h i hi
    cases hd : D.getD i false with
    | false => exact .inl rfl
    | true => exact .inr (by rw [h i hi hd]; rfl)

theorem MapsTerms.map_avoids (m : MapsTerms H F) (e : Expr) {k : Nat} {D D' : List Bool}
    (hk : D.length ≤ k) (hd : Fewer D' D) (h : avoids e D = true) :
    avoids (F k e) D' = true := by
  rw [avoids_iff] at h ⊢
  intro i hi hm
  rw [hd.1] at hi
  rw [m.uses e i k (Nat.lt_of_lt_of_le hi hk)]
  exact h i hi (hd.2 i hm)

/-- The three tests for terms other than a pi also suffice for an arbitrary
output term. In particular a variable can be replaced by a pi. -/
theorem oneBound_of_tests {e : Expr} {D : List Bool}
    (h : (avoids e D || headed H.prop e 0 || headed H.one e 0) = true) :
    oneBound H e D = true := by
  cases e with
  | pi A B =>
    simp only [headed, Bool.or_false] at h
    simp [oneBound, h]
  | _ => exact h

theorem MapsTerms.map_tests (m : MapsTerms H F) (e : Expr) {k : Nat} {D D' : List Bool}
    (hk : D.length ≤ k) (hd : Fewer D' D)
    (h : (avoids e D || headed H.prop e 0 || headed H.one e 0) = true) :
    oneBound H (F k e) D' = true := by
  apply oneBound_of_tests
  simp only [Bool.or_eq_true] at h ⊢
  exact h.imp (Or.imp (m.map_avoids e hk hd) (m.map_headed H.prop e 0 k))
    (m.map_headed H.one e 0 k)

theorem MapsTerms.map_oneBound (m : MapsTerms H F) (e : Expr) {k : Nat} {D D' : List Bool}
    (hk : D.length ≤ k) (hd : Fewer D' D) (h : oneBound H e D = true) :
    oneBound H (F k e) D' = true := by
  induction e generalizing k D D' with
  | pi A B _ ih =>
    rw [m.pi]
    simp only [oneBound, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
    rcases h with (ha | hp) | ⟨hA, hB⟩
    · left
      left
      rw [← m.pi]
      exact m.map_avoids _ hk hd ha
    · exact .inl (.inr (m.map_isProp B (k+1) hp))
    · exact .inr ⟨hA.imp (m.map_isProp A k) (m.map_avoids A hk hd),
        ih (D := (!isProp H A) :: D) (D' := (!isProp H (F k A)) :: D')
          (Nat.succ_le_succ hk) (hd.cons (m.map_isProp A k)) hB⟩
  | _ => exact m.map_tests _ hk hd h

theorem shape_of_val {e : Expr} (t : Bool) (h : Val H e) : Shape H e t := by
  cases t
  · exact h
  · exact typ_of_val h

theorem MapsTerms.map_shape (m : MapsTerms H F) (e : Expr) (t : Bool) (k : Nat)
    (h : Shape H e t) : Shape H (F k e) t := by
  induction e generalizing t k with
  | bvar i => exact shape_of_val t (m.bvar k i)
  | sort u => exact shape_of_val t (m.sort k u)
  | const c us =>
    obtain ⟨vs, he⟩ := m.const k c us
    rw [he]
    trivial
  | app f a ihf iha =>
    rw [m.app]
    exact ⟨ihf false k h.1, iha false k h.2⟩
  | lam A b ihA ihb =>
    rw [m.lam]
    exact ⟨ihA true k h.1, ihb false (k+1) h.2⟩
  | letE T v b ihT ihv ihb =>
    rw [m.letE]
    exact ⟨ihT true k h.1, ihv false k h.2.1, ihb false (k+1) h.2.2⟩
  | pi A B ihA ihB =>
    rw [m.pi]
    cases t with
    | true => exact ⟨ihA true k h.1, ihB true (k+1) h.2⟩
    | false =>
      have hd : Fewer [true] [true] := ⟨rfl, fun _ => id⟩
      exact ⟨ihA false k h.1, ihB false (k+1) h.2.1,
        h.2.2.imp (m.map_isProp A k) (m.map_oneBound B (k := k+1) (by simp) hd)⟩

theorem lift_maps (H : Heads) (n : Nat) : MapsTerms H (fun k e => e.liftN n k) where
  bvar := fun _ _ => True.intro
  sort := fun _ _ => True.intro
  const := fun _ _ us => ⟨us, rfl⟩
  app := fun _ _ _ => rfl
  lam := fun _ _ _ => rfl
  pi := fun _ _ _ => rfl
  letE := fun _ _ _ _ => rfl
  uses := usesVar_liftN_lt n

theorem inst_maps {a : Expr} (ha : Val H a) : MapsTerms H (fun k e => e.inst a k) where
  bvar := by
    intro k i
    rw [Expr.inst_bvar]
    split
    · trivial
    · split
      · exact (lift_maps H k).map_shape a false 0 ha
      · trivial
  sort := fun _ _ => True.intro
  const := fun _ _ us => ⟨us, rfl⟩
  app := fun _ _ _ => rfl
  lam := fun _ _ _ => rfl
  pi := fun _ _ _ => rfl
  letE := fun _ _ _ _ => rfl
  uses := usesVar_inst_lt a

theorem levels_map (H : Heads) (ps : List Name) (ls : List Level) :
    MapsTerms H (fun _ e => e.instL ps ls) where
  bvar := fun _ _ => True.intro
  sort := fun _ _ => True.intro
  const := fun _ _ us => ⟨us.map (Level.subst ps ls), rfl⟩
  app := fun _ _ _ => rfl
  lam := fun _ _ _ => rfl
  pi := fun _ _ _ => rfl
  letE := fun _ _ _ _ => rfl
  uses := fun e i _ _ => usesVar_instL ps ls e i

/-! Spines, reduction and inference, adapted from ZfStages.Shape. -/

theorem val_inst {a e : Expr} (ha : Val H a) (he : Val H e) : Val H (e.inst a) :=
  (inst_maps ha).map_shape e false 0 he

theorem val_mkAppN (f : Expr) (args : List Expr) :
    Val H (Expr.mkAppN f args) ↔ Val H f ∧ ∀ a ∈ args, Val H a := by
  induction args generalizing f with
  | nil => simp
  | cons a args ih =>
    rw [Expr.mkAppN_cons, ih]
    have happ : Val H (.app f a) ↔ Val H f ∧ Val H a := Iff.rfl
    simp [happ, and_assoc]

variable {env : Env}

theorem value_val_of_find (hE : EnvShape H env) {c : Name} {ci : ConstInfo} {ls : List Level}
    {v : Expr} (hfind : env.find? c = some ci) (hv : ci.value? = some v) :
    Val H (v.instL ci.lparams ls) := by
  refine (levels_map H ci.lparams ls).map_shape v false 0 ?_
  have h := (hE.1 c ci hfind).2
  unfold ConstInfo.value? at hv
  cases hk : ci.kind with
  | defn w =>
    rw [hk] at hv h
    simp only [ConstKind.value?, Option.some.injEq] at hv
    subst hv
    exact h
  | _ => rw [hk] at hv; simp [ConstKind.value?] at hv

theorem rule_of_find (hE : EnvShape H env) {c : Name} {ci : ConstInfo}
    {nP nM nm nI : Nat} {rules : List RecRule} {rl : RecRule}
    (hfind : env.find? c = some ci) (hkind : ci.kind = .recursor nP nM nm nI rules) (hrl : rl ∈ rules) :
    Val H rl.rhs ∧ rl.inst = none := by
  have h := (hE.1 c ci hfind).2
  rw [hkind] at h
  exact h rl hrl

theorem no_nested_rule (hE : EnvShape H env) {c : Name} {ci : ConstInfo}
    {nP nM nm nI : Nat} {rules : List RecRule} {rl : RecRule} {p : List Level × List Expr}
    (hfind : env.find? c = some ci) (hkind : ci.kind = .recursor nP nM nm nI rules) (hrl : rl ∈ rules)
    (hinst : rl.inst = some p) : False := by
  rw [(rule_of_find hE hfind hkind hrl).2] at hinst
  exact nomatch hinst

theorem iota_reduct_val (hE : EnvShape H env) {c : Name} {us : List Level}
    {ci : ConstInfo} {nP nM nm nI : Nat} {rules : List RecRule} {rl : RecRule} {as : List Expr}
    (hfind : env.find? c = some ci) (hkind : ci.kind = .recursor nP nM nm nI rules) (hrl : rl ∈ rules)
    (has : ∀ a ∈ as, Val H a) : Val H (Expr.mkAppN (rl.rhs.instL ci.lparams us) as) :=
  (val_mkAppN _ _).2 ⟨(levels_map H ci.lparams us).map_shape rl.rhs false 0
    (rule_of_find hE hfind hkind hrl).1, has⟩

/-- The redex supplies the initial arguments. The reduced major supplies the fields. -/
theorem iota_args_val {c cj : Name} {us usj : List Level} {args margs : List Expr}
    {i : Nat} {major : Expr} (h : Val H (Expr.mkAppN (.const c us) args))
    (ih : Val H (args.getD i (.bvar 0)) → Val H major)
    (hmeq : major = Expr.mkAppN (.const cj usj) margs) (n p : Nat) :
    ∀ a ∈ args.take n ++ margs.drop p, Val H a := by
  have ha := ((val_mkAppN _ _).1 h).2
  have hm := ih (getD_of_forall (P := Val H) (d := .bvar 0) ha True.intro i)
  rw [hmeq] at hm
  exact forall_mem_append (forall_mem_take ha n) (forall_mem_drop ((val_mkAppN _ _).1 hm).2 p)

theorem ctx_cons {Γ : List Expr} {A : Expr} (hA : Typ H A) (hΓ : CtxTyp H Γ) :
    CtxTyp H (A :: Γ) := by
  intro B hB
  rcases List.mem_cons.mp hB with rfl | hB
  · exact hA
  · exact hΓ B hB

variable [LevelOracle]

theorem red_val (hE : EnvShape H env) : ∀ {Γ : List Expr} {e e' : Expr},
    Red env Γ e e' → Val H e → Val H e'
  | _, _, _, .refl => id
  | _, _, _, .trans h₁ h₂ => fun h => red_val hE h₂ (red_val hE h₁ h)
  | _, _, _, .appFn h => fun hb => ⟨red_val hE h hb.1, hb.2⟩
  | _, _, _, .beta => fun hb => val_inst hb.2 hb.1.2
  | _, _, _, .zeta => fun hb => val_inst hb.2.1 hb.2.2
  | _, _, _, .delta hfind hv _ => fun _ => value_val_of_find hE hfind hv
  | _, _, _, .iota hfind hkind _ _ _ hmaj hmeq hrl .. => fun hb =>
    iota_reduct_val hE hfind hkind hrl (iota_args_val hb (red_val hE hmaj) hmeq _ _)
  | _, _, _, .iotaProp hfind hkind _ _ _ hmaj hmeq hrl .. => fun hb =>
    iota_reduct_val hE hfind hkind hrl (iota_args_val hb (red_val hE hmaj) hmeq _ _)
  | _, _, _, .iotaSlot hfind hkind _ _ _ hmaj hmeq hrl .. => fun hb =>
    iota_reduct_val hE hfind hkind hrl (iota_args_val hb (red_val hE hmaj) hmeq _ _)
  | _, _, _, .iotaStrict hfind hkind _ _ _ hmaj hmeq hrl .. => fun hb =>
    iota_reduct_val hE hfind hkind hrl (iota_args_val hb (red_val hE hmaj) hmeq _ _)
  | _, _, _, .iotaK hfind hkind _ _ _ hrl .. => fun hb =>
    iota_reduct_val hE hfind hkind hrl (forall_mem_take ((val_mkAppN _ _).1 hb).2 _)
  | _, _, _, .iotaNested hfind hkind _ _ _ _ _ hrl _ hinst .. => fun _ =>
    (no_nested_rule hE hfind hkind hrl hinst).elim
  | _, _, _, .iotaNestedSlot hfind hkind _ _ _ _ _ hrl _ hinst .. => fun _ =>
    (no_nested_rule hE hfind hkind hrl hinst).elim
  | _, _, _, .iotaNestedStrict hfind hkind _ _ _ _ _ hrl _ hinst .. => fun _ =>
    (no_nested_rule hE hfind hkind hrl hinst).elim

theorem red_typ (hE : EnvShape H env) {Γ : List Expr} {e e' : Expr}
    (h : Red env Γ e e') (hb : Typ H e) : Typ H e' := by
  cases e with
  | pi A B => rw [red_pi_inv h]; exact hb
  | _ => exact typ_of_val (red_val hE h hb)

theorem infer_typ (hE : EnvShape H env) : ∀ {Γ : List Expr} {e T : Expr},
    Infer env Γ e T → CtxTyp H Γ → Typ H e → Typ H T
  | _, _, _, .bvar h => fun hΓ _ =>
    (lift_maps H _).map_shape _ true 0 (hΓ _ (List.mem_of_getElem? h))
  | _, _, _, .sort => fun _ _ => True.intro
  | _, _, _, .const hfind _ => fun _ _ =>
    (levels_map H _ _).map_shape _ true 0 (hE.1 _ _ hfind).1
  | _, _, _, .pi _ _ _ _ => fun _ _ => True.intro
  | _, _, _, .lam _ _ hb => fun hΓ h =>
    ⟨h.1, infer_typ hE hb (ctx_cons h.1 hΓ) (typ_of_val h.2)⟩
  | _, _, _, .app hf hr _ _ => fun hΓ h =>
    (inst_maps h.2).map_shape _ true 0
      (red_typ hE hr (infer_typ hE hf hΓ (typ_of_val h.1))).2
  | _, _, _, .letE _ _ _ _ hb => fun hΓ h =>
    infer_typ hE hb hΓ (typ_of_val (val_inst h.2.1 h.2.2))

/-! Types of the heads in the proposition list. -/

def PropTele (T : Expr) (n : Nat) : Prop :=
  T.piCount = n ∧ T.piConcl = .sort .zero

omit [LevelOracle] in
/-- Substitution down a telescope ending in Prop only changes its domains.
The argument substituted for a variable need not have any particular shape. -/
theorem PropTele.map (G : Nat → Expr → Expr)
    (hpi : ∀ k A B, G k (.pi A B) = .pi (G k A) (G (k+1) B))
    (hz : ∀ k, G k (.sort .zero) = .sort .zero)
    {T : Expr} {n : Nat} (h : PropTele T n) (k : Nat) : PropTele (G k T) n := by
  obtain ⟨rfl, hc⟩ := h
  revert k
  induction T with
  | pi A B _ ih =>
    intro k
    rw [hpi]
    have hb := ih hc (k+1)
    exact ⟨congrArg Nat.succ hb.1, hb.2⟩
  | sort u =>
    change Expr.sort u = .sort .zero at hc
    cases hc
    intro k
    rw [hz]
    exact ⟨rfl, rfl⟩
  | _ => simp [Expr.piConcl] at hc

/-- With a binder left, the inferred type is already a pi. -/
theorem PropTele.step {Γ : List Expr} {T A B : Expr} {n : Nat}
    (h : PropTele T (n+1)) (hr : Red env Γ T (.pi A B)) (a : Expr) :
    PropTele (B.inst a) n := by
  have heq : Expr.pi A B = T := by
    cases T with
    | pi _ _ => exact red_pi_inv hr
    | _ => simp [PropTele, Expr.piCount] at h
  rw [← heq] at h
  have hb : PropTele B n := ⟨Nat.succ.inj h.1, h.2⟩
  exact PropTele.map (fun k e => e.inst a k) (fun _ _ _ => rfl) (fun _ => rfl) hb 0

theorem infer_headed (hE : HeadsOk H env) {Γ : List Expr} {e T : Expr} {n : Nat}
    (hi : Infer env Γ e T) (hp : headed H.prop e n = true) : PropTele T n := by
  induction e generalizing T n with
  | const c ls =>
    cases hi with
    | const hf hlen =>
      rename_i ci
      exact PropTele.map (fun _ e => e.instL ci.lparams ls) (fun _ _ _ => rfl)
        (fun _ => rfl) ((hE c ci n hf).1 hp) 0
  | app f a ih _ =>
    cases hi with
    | app hf hr _ _ => exact (ih (n := n+1) hf hp).step hr a
  | _ => simp [headed] at hp

theorem infer_headed_sort (hE : HeadsOk H env) {Γ : List Expr} {e T : Expr}
    (hi : Infer env Γ e T) (hp : headed H.prop e 0 = true) : T = .sort .zero := by
  have h := infer_headed hE hi hp
  cases T with
  | pi _ _ => simp [PropTele, Expr.piCount] at h
  | _ => exact h.2

theorem infer_isProp (hE : HeadsOk H env) {Γ : List Expr} {e T : Expr}
    (hi : Infer env Γ e T) (hp : isProp H e = true) :
    ∃ w, T = .sort w ∧ ∀ φ, Level.eval φ w = 0 := by
  induction e generalizing Γ T with
  | pi A B _ ih =>
    obtain ⟨_, _, u, v, rfl, _, _, hB, hr⟩ := infer_pi_inv hi
    obtain ⟨w, rfl, hw⟩ := ih hB hp
    cases red_sort_inv hr
    exact ⟨_, rfl, fun φ => (Level.imaxNat_eq_zero_iff _ _).2 (hw φ)⟩
  | _ => exact ⟨.zero, infer_headed_sort hE hi hp, fun _ => rfl⟩

end SyntaxProof

open SyntaxProof in
theorem syntax_kept : SyntaxStatement := by
  intro H
  refine ⟨fun e t n k => (lift_maps H n).map_shape e t k,
    fun e a t k ha => (inst_maps ha).map_shape e t k,
    fun e t ps ls => (levels_map H ps ls).map_shape e t 0, ?_⟩
  intro _ env hE
  refine ⟨fun _ _ _ => SyntaxProof.red_val hE, fun _ _ _ => SyntaxProof.infer_typ hE, ?_⟩
  exact fun _ _ _ => infer_isProp hE.2

end ZfStages.Wider
