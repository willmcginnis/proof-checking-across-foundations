/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment. A test, not part of the proof: a small checker of con-leche's judgments, for `ChoicePins.lean`.
-/
import BoundedFragment.Choice.All

/-!
# A small checker for test lists

`checksB n q E gs = true` gives `ChecksGiven q E` of the list (`checksB_sound`), so a test list's derivations are found by evaluation in Lean's kernel. It
knows β, δ, ι for a constructor in sight (`Red.iotaSlot`, which is what makes `Quot.lift` compute), congruence, and equality of levels that are equal as
written or have no parameters. It says no to much that con-leche's judgments allow; a no means nothing.
-/

namespace BoundedFragmentTests.ChoiceChecker
open Fragment BoundedFragment

/-! ## Levels -/

def noParams : Level → Bool
  | .zero => true
  | .succ l => noParams l
  | .max a b => noParams a && noParams b
  | .imax a b => noParams a && noParams b
  | .param _ => false

theorem eval_of_noParams (φ ψ : Name → Nat) : ∀ l : Level, noParams l = true → l.eval φ = l.eval ψ
  | .zero, _ => rfl
  | .succ l, h => by simp only [Level.eval_succ, eval_of_noParams φ ψ l h]
  | .max a b, h => by
    simp only [noParams, Bool.and_eq_true] at h
    simp only [Level.eval_max, eval_of_noParams φ ψ a h.1, eval_of_noParams φ ψ b h.2]
  | .imax a b, h => by
    simp only [noParams, Bool.and_eq_true] at h
    simp only [Level.eval_imax, eval_of_noParams φ ψ a h.1, eval_of_noParams φ ψ b h.2]

def lvlEq (a b : Level) : Bool := decide (a = b) || noParams a && noParams b && decide (a.eval (fun _ => 0) = b.eval fun _ => 0)
def lvlLe (a b : Level) : Bool := noParams a && noParams b && decide (a.eval (fun _ => 0) ≤ b.eval fun _ => 0)
def lvlsEq : List Level → List Level → Bool
  | [], [] => true
  | a :: as, b :: bs => lvlEq a b && lvlsEq as bs
  | _, _ => false

section
variable [LevelOracle]

theorem lvlEq_sound {a b : Level} (h : lvlEq a b = true) : LevelOracle.eq a b = true := by
  refine (LevelOracle.eq_iff _ _).2 fun φ => ?_
  simp only [lvlEq, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
  rcases h with rfl | ⟨⟨h1, h2⟩, h3⟩
  · rfl
  · rw [eval_of_noParams φ (fun _ => 0) a h1, eval_of_noParams φ (fun _ => 0) b h2, h3]

theorem lvlLe_sound {a b : Level} (h : lvlLe a b = true) : LevelOracle.le a b = true := by
  refine (LevelOracle.le_iff _ _).2 fun φ => ?_
  simp only [lvlLe, decide_eq_true_eq, Bool.and_eq_true] at h
  rw [eval_of_noParams φ (fun _ => 0) a h.1.1, eval_of_noParams φ (fun _ => 0) b h.1.2]
  exact h.2

theorem lvlsEq_sound : ∀ {as bs : List Level}, lvlsEq as bs = true → Level.eqList as bs = true
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [lvlsEq, Bool.and_eq_true] at h
    simp only [Level.eqList, Bool.and_eq_true]
    exact ⟨lvlEq_sound h.1, lvlsEq_sound h.2⟩
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
end

/-! ## Terms -/

/-- The head and the arguments of a term. -/
def spine : Expr → List Expr → Expr × List Expr
  | .app f a, as => spine f (a :: as)
  | e, as => (e, as)

theorem spine_eq : ∀ (e : Expr) (as : List Expr), Expr.mkAppN (spine e as).1 (spine e as).2 = Expr.mkAppN e as
  | .app f a, as => spine_eq f (a :: as)
  | .bvar _, _ => rfl
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .lam _ _, _ => rfl
  | .pi _ _, _ => rfl
  | .letE _ _ _, _ => rfl

/-- What an ι step at a recursor needs, apart from the comparisons. -/
structure Iota where
  major : Expr
  margs : List Expr
  doms : List Expr
  pars : List (Expr × Expr)
  idx : List (Expr × Expr)
  reduct : Expr

/-- The step at the application `args` of the recursor `c.{us}` whose major premise reduces to `major`. -/
def iotaAt (E : Env) (c : Name) (us : List Level) (args : List Expr) (major : Expr) : Option Iota :=
  match E.find? c with
  | some ⟨lps, T, .recursor nP nM nm nI rules⟩ =>
    match spine major [] with
    | (.const cj usj, margs) =>
      match rules.find? fun r => decide (r.ctor = cj), E.find? cj with
      | some rl, some cij =>
        if us.length = lps.length ∧ args.length = nP + nM + nm + nI + 1 ∧ T.hasPis (nP + nM + nm + nI + 1) = true ∧ rl.inst = none ∧
            usj.length = cij.lparams.length ∧ margs.length = nP + rl.nfields ∧ cij.type.hasPis (nP + rl.nfields) = true ∧
            lvlsEq usj (us.drop (us.length - usj.length)) = true then
          match (T.instL lps us).piResidual (args.take (nP + nM + nm + nI)), (cij.type.instL cij.lparams usj).piDomains margs,
            (cij.type.instL cij.lparams usj).piResidual margs with
          | some (.pi _ _), some doms, some residual =>
            match spine residual [] with
            | (.const _ _, rs) =>
              if nP ≤ rs.length then
                some ⟨major, margs, doms, (margs.take nP).zip (args.take nP),
                  (rs.drop nP).zip ((args.take (nP + nM + nm + nI)).drop (nP + nM + nm)),
                  .mkAppN (rl.rhs.instL lps us) (args.take (nP + nM + nm) ++ margs.drop nP)⟩
              else none
            | _ => none
          | _, _, _ => none
        else none
      | _, _ => none
    | _ => none
  | _ => none

/-- The major premise's place. -/
def majorOf (E : Env) (c : Name) (args : List Expr) : Expr := match E.find? c with
  | some ⟨_, _, .recursor nP nM nm nI _⟩ => args.getD (nP + nM + nm + nI) (.bvar 0)
  | _ => .bvar 0

theorem iotaAt_sound [LevelOracle] {E : Env} {Γ : List Expr} {c : Name} {us : List Level} {args : List Expr} {major : Expr} {r : Iota}
    (h : iotaAt E c us args major = some r) (hm : Red E Γ (majorOf E c args) major) {tys : List Expr} (hl : tys.length = r.doms.length)
    (hi : ∀ p ∈ r.margs.zip tys, Infer E Γ p.1 p.2) (hd : ∀ p ∈ tys.zip r.doms, DefEq E Γ p.1 p.2)
    (hp : ∀ p ∈ r.pars, DefEq E Γ p.1 p.2) (hx : ∀ p ∈ r.idx, DefEq E Γ p.1 p.2) :
    Red E Γ (.mkAppN (.const c us) args) r.reduct := by
  unfold iotaAt at h
  split at h
  · rename_i lps T nP nM nm nI rules hc
    split at h
    · rename_i cj usj margs hs
      split at h
      · rename_i rl cij hr hcj
        split at h
        · rename_i hg
          obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hg
          split at h
          · rename_i dM bM doms residual q1 q2 q3
            split at h
            · rename_i I lsI rs hres
              split at h
              · rename_i hn
                cases h
                have hmaj : major = .mkAppN (.const cj usj) margs := by
                  have := spine_eq major []
                  rw [hs] at this
                  exact this.symm
                have hre : residual = .mkAppN (.const I lsI) (rs.take nP ++ rs.drop nP) := by
                  have := spine_eq residual []
                  rw [hres] at this
                  rw [List.take_append_drop]
                  exact this.symm
                have hm' : Red E Γ (args.getD (nP + nM + nm + nI) (.bvar 0)) major := by simpa [majorOf, hc] using hm
                exact Red.iotaSlot hc rfl g1 g2 g3 hm' hmaj (List.mem_of_find?_eq_some hr) (by simpa using List.find?_some hr) g4 hcj g5 g6 g7
                  q1 q2 hl hi hd (lvlsEq_sound g8) hp q3 hre (by rw [List.length_take]; exact Nat.min_eq_left hn) hx
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

mutual
/-- Reduce the head. -/
def whnf : Nat → Env → List Expr → Expr → Expr
  | 0, _, _, e => e
  | n + 1, E, Γ, .app f a =>
    match whnf n E Γ f with
    | .lam _ b => whnf n E Γ (b.inst a)
    | f' => match iota n E Γ (.app f' a) with
      | some e' => whnf n E Γ e'
      | none => .app f' a
  | n + 1, E, Γ, .const c ls => match E.find? c with
    | some ci => match ci.value? with
      | some v => if ls.length = ci.lparams.length then whnf n E Γ (v.instL ci.lparams ls) else .const c ls
      | none => .const c ls
    | none => .const c ls
  | _ + 1, _, _, e => e
/-- An ι step at the head. -/
def iota : Nat → Env → List Expr → Expr → Option Expr
  | 0, _, _, _ => none
  | n + 1, E, Γ, e => match spine e [] with
    | (.const c us, args) => match iotaAt E c us args (whnf n E Γ (majorOf E c args)) with
      | some r => match r.margs.mapM fun a => infer n E Γ a with
        | some tys => if tys.length = r.doms.length ∧ ((tys.zip r.doms).all fun p => conv n E Γ p.1 p.2) = true ∧
            (r.pars.all fun p => conv n E Γ p.1 p.2) = true ∧ (r.idx.all fun p => conv n E Γ p.1 p.2) = true then some r.reduct else none
        | none => none
      | none => none
    | _ => none
/-- Definitional equality. -/
def conv : Nat → Env → List Expr → Expr → Expr → Bool
  | 0, _, _, a, b => decide (a = b)
  | n + 1, E, Γ, a, b => decide (a = b) || match whnf n E Γ a, whnf n E Γ b with
    | .sort u, .sort v => lvlEq u v
    | .const c ls, .const c' ls' => decide (c = c') && lvlsEq ls ls'
    | .bvar i, .bvar j => decide (i = j)
    | .pi A B, .pi A' B' => conv n E Γ A A' && conv n E (A' :: Γ) B B'
    | .app f x, .app g y => conv n E Γ f g && conv n E Γ x y
    | .lam A b, .lam A' b' => conv n E Γ A A' && conv n E (A' :: Γ) b b' && match infer n E (A' :: Γ) b, infer n E (A' :: Γ) b' with
      | some t, some t' => conv n E (A' :: Γ) t t'
      | _, _ => false
    | _, _ => false
/-- The type of a term. -/
def infer : Nat → Env → List Expr → Expr → Option Expr
  | 0, _, _, _ => none
  | n + 1, E, Γ, e => match e with
    | .bvar i => (Γ[i]?).map (·.liftN (i + 1))
    | .sort u => some (.sort (.succ u))
    | .const c ls => match E.find? c with
      | some ci => if ls.length = ci.lparams.length then some (ci.type.instL ci.lparams ls) else none
      | none => none
    | .pi A B => match infer n E Γ A, infer n E (A :: Γ) B with
      | some s, some t => match whnf n E Γ s, whnf n E (A :: Γ) t with
        | .sort u, .sort v => some (.sort (.imax u v))
        | _, _ => none
      | _, _ => none
    | .lam A b => match infer n E Γ A, infer n E (A :: Γ) b with
      | some s, some B => match whnf n E Γ s with
        | .sort _ => some (.pi A B)
        | _ => none
      | _, _ => none
    | .app f a => match infer n E Γ f, infer n E Γ a with
      | some tf, some ta => match whnf n E Γ tf with
        | .pi A B => if conv n E Γ ta A then some (B.inst a) else none
        | _ => none
      | _, _ => none
    | .letE _ _ _ => none
end

section
variable [LevelOracle]

theorem mapM_infer {E : Env} {Γ : List Expr} {f : Expr → Option Expr} (hf : ∀ e T, f e = some T → Infer E Γ e T) :
    ∀ {as tys : List Expr}, as.mapM f = some tys → ∀ p ∈ as.zip tys, Infer E Γ p.1 p.2
  | [], tys, _, p, hp => by simp at hp
  | a :: as, tys, h, p, hp => by
    rw [List.mapM_cons] at h
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨T, h1, Ts, h2, rfl⟩ := h
    rw [List.zip_cons_cons] at hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hf _ _ h1
    · exact mapM_infer hf h2 p hp

/-- **The checker is right**, whatever its budget. -/
theorem sound (E : Env) : ∀ n : Nat, (∀ Γ e, Red E Γ e (whnf n E Γ e)) ∧ (∀ Γ e e', iota n E Γ e = some e' → Red E Γ e e') ∧
    (∀ Γ a b, conv n E Γ a b = true → DefEq E Γ a b) ∧ (∀ Γ e T, infer n E Γ e = some T → Infer E Γ e T) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun Γ e => ?_, fun Γ e e' h => ?_, fun Γ a b h => ?_, fun Γ e T h => ?_⟩
    · simp only [whnf]; exact .refl
    · simp [iota] at h
    · simp only [conv, decide_eq_true_eq] at h; subst h; exact .refl
    · simp [infer] at h
  | succ n ih =>
    obtain ⟨hw, hi, hc, hf⟩ := ih
    refine ⟨fun Γ e => ?_, fun Γ e e' h => ?_, fun Γ a b h => ?_, fun Γ e T h => ?_⟩
    · cases e with
      | app f a =>
        simp only [whnf]
        have h1 : Red E Γ (.app f a) (.app (whnf n E Γ f) a) := .appFn (hw Γ f)
        split
        · rename_i A b hb
          rw [hb] at h1
          exact .trans h1 (.trans .beta (hw Γ _))
        · split
          · rename_i e' he
            exact .trans h1 (.trans (hi Γ _ _ he) (hw Γ _))
          · exact h1
      | const c ls =>
        simp only [whnf]
        split
        · rename_i ci hci
          split
          · rename_i v hv
            split
            · rename_i hl; exact .trans (.delta hci hv hl) (hw Γ _)
            · exact .refl
          · exact .refl
        · exact .refl
      | _ => simp only [whnf]; exact .refl
    · simp only [iota] at h
      split at h
      · rename_i c us args hs
        split at h
        · rename_i r hr
          split at h
          · rename_i tys ht
            split at h
            · rename_i hg
              cases h
              obtain ⟨g1, g2, g3, g4⟩ := hg
              have he : e = .mkAppN (.const c us) args := by
                have := spine_eq e []
                rw [hs] at this
                exact this.symm
              rw [he]
              exact iotaAt_sound hr (hw Γ _) g1 (mapM_infer (hf Γ) ht) (fun p hp => hc Γ _ _ (List.all_eq_true.1 g2 p hp))
                (fun p hp => hc Γ _ _ (List.all_eq_true.1 g3 p hp)) (fun p hp => hc Γ _ _ (List.all_eq_true.1 g4 p hp))
            · cases h
          · cases h
        · cases h
      · cases h
    · simp only [conv, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with rfl | h
      · exact .refl
      · have h1 := hw Γ a
        have h2 := hw Γ b
        refine .redL h1 (.symm (.redL h2 (.symm ?_)))
        split at h
        · rename_i u v ha hb; rw [ha, hb]; exact .sort (lvlEq_sound h)
        · rename_i c ls c' ls' ha hb
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          rw [ha, hb, h.1]; exact .const (lvlsEq_sound h.2)
        · rename_i i j ha hb
          simp only [decide_eq_true_eq] at h
          rw [ha, hb, h]; exact .refl
        · rename_i A B A' B' ha hb
          simp only [Bool.and_eq_true] at h
          rw [ha, hb]; exact .pi (hc _ _ _ h.1) (hc _ _ _ h.2)
        · rename_i f x g y ha hb
          simp only [Bool.and_eq_true] at h
          rw [ha, hb]; exact .app (hc _ _ _ h.1) (hc _ _ _ h.2)
        · rename_i A b A' b' ha hb
          simp only [Bool.and_eq_true] at h
          obtain ⟨⟨g1, g2⟩, g3⟩ := h
          rw [ha, hb]
          split at g3
          · rename_i t t' h3 h4
            exact .lam (hc _ _ _ g1) (hc _ _ _ g2) (hf _ _ _ h3) (hf _ _ _ h4) (hc _ _ _ g3)
          · cases g3
        · cases h
    · cases e with
      | bvar i =>
        simp only [infer, Option.map_eq_some_iff] at h
        obtain ⟨A, hA, rfl⟩ := h
        exact .bvar hA
      | sort u => simp only [infer, Option.some.injEq] at h; subst h; exact .sort
      | const c ls =>
        simp only [infer] at h
        split at h
        · rename_i ci hci
          split at h
          · rename_i hl; cases h; exact .const hci hl
          · cases h
        · cases h
      | pi A B =>
        simp only [infer] at h
        split at h
        · rename_i s t h1 h2
          split at h
          · rename_i u v h3 h4
            cases h
            exact .pi (hf _ _ _ h1) (h3 ▸ hw Γ s) (hf _ _ _ h2) (h4 ▸ hw (A :: Γ) t)
          · cases h
        · cases h
      | lam A b =>
        simp only [infer] at h
        split at h
        · rename_i s B h1 h2
          split at h
          · rename_i u h3
            cases h
            exact .lam (hf _ _ _ h1) (h3 ▸ hw Γ s) (hf _ _ _ h2)
          · cases h
        · cases h
      | app f a =>
        simp only [infer] at h
        split at h
        · rename_i tf ta h1 h2
          split at h
          · rename_i A B h3
            split at h
            · rename_i h4
              cases h
              exact .app (hf _ _ _ h1) (h3 ▸ hw Γ tf) (hf _ _ _ h2) (hc _ _ _ h4)
            · cases h
          · cases h
        · cases h
      | letE _ _ _ => simp [infer] at h

/-! ## Declarations -/

/-- Has the term a type? -/
def typed (n : Nat) (E : Env) (e : Expr) : Bool := (infer n E [] e).isSome

theorem typed_sound {n : Nat} {E : Env} {e : Expr} (h : typed n E e = true) : ∃ T, Infer E [] e T := by
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 h
  exact ⟨T, (sound E n).2.2.2 _ _ _ hT⟩

/-- The sort a term has, if it is a type. -/
def sortOf (n : Nat) (E : Env) (Γ : List Expr) (e : Expr) : Option Level := match infer n E Γ e with
  | some s => match whnf n E Γ s with
    | .sort u => some u
    | _ => none
  | none => none

theorem sortOf_sound {n : Nat} {E : Env} {Γ : List Expr} {e : Expr} {u : Level} (h : sortOf n E Γ e = some u) :
    ∃ s, Infer E Γ e s ∧ Red E Γ s (.sort u) := by
  unfold sortOf at h
  split at h
  · rename_i s hs
    split at h
    · rename_i v hv
      cases h
      exact ⟨s, (sound E n).2.2.2 _ _ _ hs, hv ▸ (sound E n).1 Γ s⟩
    · cases h
  · cases h

def defOkB (n : Nat) (E : Env) (c : Name) (ci : ConstInfo) : Bool :=
  (E.find? c).isNone && (sortOf n E [] ci.type).isSome && ci.type.lparamsIn ci.lparams && match ci.kind with
    | .defn v => v.lparamsIn ci.lparams && match infer n E [] v with
      | some T => conv n E [] T ci.type
      | none => false
    | _ => false

theorem defOkB_sound {n : Nat} {E : Env} {c : Name} {ci : ConstInfo} (h : defOkB n E c ci = true) : DefOk E c ci := by
  simp only [defOkB, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 h2
  obtain ⟨s, hs⟩ := sortOf_sound hu
  refine ⟨h1, ⟨s, u, hs⟩, ?_, h3⟩
  split at h4
  · rename_i v hv
    simp only [Bool.and_eq_true] at h4
    obtain ⟨h5, h6⟩ := h4
    split at h6
    · rename_i T hT
      exact ⟨v, T, hv, (sound E n).2.2.2 _ _ _ hT, (sound E n).2.2.1 _ _ _ h6, h5⟩
    · cases h6
  · cases h4

def thmOkB (n : Nat) (E : Env) (c : Name) (ci : ConstInfo) (v : Expr) : Bool :=
  decide (ci.kind = .assumed) && defOkB n E c { ci with kind := .defn v } && match sortOf n E [] ci.type with
    | some u => lvlEq u .zero
    | none => false

theorem thmOkB_sound {n : Nat} {E : Env} {c : Name} {ci : ConstInfo} {v : Expr} (h : thmOkB n E c ci v = true) : ThmOk E c ci v := by
  simp only [thmOkB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, defOkB_sound h2, ?_⟩
  split at h3
  · rename_i u hu
    obtain ⟨s, h4, h5⟩ := sortOf_sound hu
    exact ⟨s, u, h4, h5, lvlEq_sound h3⟩
  · cases h3

/-! ### Inductive types: plain ones, without a field over a telescope -/

/-- `p` holds of every element with its place. -/
def allIdx {α : Type} (p : Nat → α → Bool) : Nat → List α → Bool
  | _, [] => true
  | i, a :: as => p i a && allIdx p (i + 1) as

omit [LevelOracle] in
theorem allIdx_sound {α : Type} {p : Nat → α → Bool} : ∀ {l : List α} {k : Nat}, allIdx p k l = true → ∀ i a, l[i]? = some a → p (k + i) a = true
  | [], _, _, i, a, h => by simp at h
  | b :: l, k, h, i, a, ha => by
    simp only [allIdx, Bool.and_eq_true] at h
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at ha; subst ha; exact h.1
    | succ i =>
      have := allIdx_sound h.2 i a (by simpa using ha)
      rwa [Nat.add_assoc, Nat.add_comm 1] at this

def scopedB (E : Env) (ps : List Name) (k : Nat) (e : Expr) : Bool := e.closedAt k && (e.consts.all fun c => (E.find? c).isSome) && e.lparamsIn ps

omit [LevelOracle] in
theorem scopedB_sound {E : Env} {ps : List Name} {k : Nat} {e : Expr} (h : scopedB E ps k e = true) : Expr.Scoped E ps k e := by
  simp only [scopedB, Bool.and_eq_true] at h
  exact ⟨h.1.1, fun c hc => List.all_eq_true.1 h.1.2 c hc, h.2⟩

def ordinaryB : Field → Bool
  | .ordinary _ => true
  | _ => false

def indOkB (n : Nat) (E : Env) (S : IndSpec) : Bool :=
  decide (S.nest = none) && decide (S.name :: S.recName :: S.ctors.map (·.name)).Nodup &&
  ((S.name :: S.recName :: S.ctors.map (·.name)).all fun m => (E.find? m).isNone) &&
  allIdx (fun i A => scopedB E S.lparams (S.nP - 1 - i) A) 0 S.params &&
  allIdx (fun t T => scopedB E S.lparams (S.nP + (S.nI - 1 - t)) T) 0 S.indices &&
  S.sort.paramsIn S.lparams &&
  (S.ctors.all fun c =>
    allIdx (fun i f => match f with
      | .ordinary A => scopedB E S.lparams (S.nP + (c.fields.length - 1 - i)) A
      | _ => false) 0 c.fields && decide (c.idx.length = S.nI) &&
    (c.idx.all fun e => scopedB E S.lparams (S.nP + c.fields.length) e)) &&
  (!S.large || decide (S.elim ∉ S.lparams)) && decide S.lparams.Nodup &&
  typed n E S.indType &&
  (S.ctors.all fun c => (sortOf n (S.envInd E) [] (S.ctorType c)).isSome &&
    allIdx (fun i A => match sortOf n (S.envInd E) ((S.fieldCtx c.fields).drop (i + 1) ++ S.params) A with
      | some v => (lvlEq S.sort .zero || lvlLe v S.sort) &&
          (!S.large || lvlLe (.succ .zero) S.sort || lvlEq v .zero || decide (Expr.bvar i ∈ c.idx))
      | none => false) 0 (S.fieldCtx c.fields) &&
    typed n (S.envCtors E) (S.ruleType c)) &&
  (!S.large || lvlLe (.succ .zero) S.sort || decide (S.ctors.length ≤ 1)) &&
  typed n (S.envCtors E) S.recType

theorem indOkB_sound {n : Nat} {E : Env} {S : IndSpec} (h : indOkB n E S = true) : IndOk E S := by
  simp only [indOkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Option.isNone_iff_eq_none, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, a10⟩, a11⟩, a12⟩, a13⟩ := h
  have ord : ∀ c ∈ S.ctors, ∀ (i : Nat) (f : Field), c.fields[i]? = some f →
      ∃ A, f = .ordinary A ∧ Expr.Scoped E S.lparams (S.nP + (c.fields.length - 1 - i)) A := by
    intro c hc i f hf
    have h1 := allIdx_sound (a7 c hc).1.1 i f hf
    rw [Nat.zero_add] at h1
    cases f with
    | ordinary A => exact ⟨A, rfl, scopedB_sound h1⟩
    | _ => cases h1
  have never : lvlLe (.succ .zero) S.sort = true → S.NeverProp := fun h => lvlLe_sound h
  unfold IndOk
  rw [a1]
  refine ⟨a2, a3, ⟨fun i A hA => ?_, fun t T hT => ?_, a6, fun c hc => ⟨?_, ?_, (a7 c hc).1.2, fun e he => scopedB_sound ((a7 c hc).2 e he)⟩, ?_, a9, ?_⟩,
    typed_sound a10, fun c hc => ?_, fun hl hn => ?_, typed_sound a13⟩
  · have := allIdx_sound a4 i A hA; rw [Nat.zero_add] at this; exact scopedB_sound this
  · have := allIdx_sound a5 t T hT; rw [Nat.zero_add] at this; exact scopedB_sound this
  · intro i f hf
    obtain ⟨A, rfl, hA⟩ := ord c hc i f hf
    exact hA
  · intro i f hf
    obtain ⟨A, rfl, -⟩ := ord c hc i f hf
    intro j g hg hr
    obtain ⟨B, rfl, -⟩ := ord c hc (i + 1 + j) g (by rwa [List.getElem?_drop] at hg)
    cases hr
  · intro hl
    rcases a8 with h | h
    · rw [hl] at h; cases h
    · exact h
  · intro N hN; rw [a1] at hN; cases hN
  · obtain ⟨⟨b1, b2⟩, b3⟩ := a11 c hc
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 b1
    obtain ⟨T, hT⟩ := sortOf_sound hu
    refine ⟨⟨T, u, hT⟩, fun i A hA => ?_, fun i tele es hf => ?_, typed_sound b3⟩
    · have h1 := allIdx_sound b2 i A hA
      rw [Nat.zero_add] at h1
      split at h1
      · rename_i v hv
        obtain ⟨s, h2, h3⟩ := sortOf_sound hv
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h1
        refine ⟨s, v, h2, h3, h1.1.imp lvlEq_sound lvlLe_sound, fun hl hn => ?_⟩
        rcases h1.2 with ((h | h) | h) | h
        · rw [hl] at h; cases h
        · exact absurd (never h) hn
        · exact .inl (lvlEq_sound h)
        · exact .inr h
      · cases h1
    · obtain ⟨A, h, -⟩ := ord c hc i _ hf
      cases h
  · rcases a12 with (h | h) | h
    · rw [hl] at h; cases h
    · exact absurd (never h) hn
    · exact h

def okB (n : Nat) (E : Env) : Decl → Bool
  | .defn c ci => defOkB n E c ci
  | .thm c ci v => thmOkB n E c ci v
  | .ind S => indOkB n E S
  | .hole _ _ _ => false

theorem okB_sound {n : Nat} {E : Env} : ∀ {d : Decl}, okB n E d = true → d.Ok E
  | .defn _ _, h => defOkB_sound h
  | .thm _ _ _, h => thmOkB_sound h
  | .ind _, h => indOkB_sound h
  | .hole _ _ _, h => by cases h

/-- An entry of a test list: a declaration to check, or a chunk that is given. -/
inductive Item where
  | decl (d : Decl)
  | given (gs : List Decl)

def Item.decls : Item → List Decl
  | .decl d => [d]
  | .given gs => gs

/-- The list the entries make. -/
def listOf (xs : List Item) : List Decl := xs.flatMap Item.decls

def checksB (n : Nat) : Bool → Env → List Item → Bool
  | _, _, [] => true
  | q, E, .decl d :: xs => okB n E d && (!q || auxFree d) && checksB n q (d.apply E) xs
  | q, E, .given gs :: xs => givenB q E gs && checksB n (q || isQuotBlock gs) (applyAll gs E) xs

/-- **A yes of the test checker gives `ChecksGiven`.** -/
theorem checksB_sound {n : Nat} : ∀ {xs : List Item} {q : Bool} {E : Env}, checksB n q E xs = true → ChecksGiven q E (listOf xs)
  | [], _, _, _ => .nil
  | .decl d :: xs, q, E, h => by
    simp only [checksB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    exact .ok (okB_sound h.1.1) (fun hq => h.1.2.resolve_left (by simp [hq])) (checksB_sound h.2)
  | .given gs :: xs, q, E, h => by
    simp only [checksB, Bool.and_eq_true] at h
    exact .given (givenB_iff.1 h.1) (checksB_sound h.2)

end

end BoundedFragmentTests.ChoiceChecker
