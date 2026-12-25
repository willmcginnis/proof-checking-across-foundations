/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance.
-/
import KernelAcceptance.Rules
import ProvedCore.Numbers.Strings

/-!
# Numbers and η in the form the producer uses

proved-core's theorems on arithmetic (`ProvedCore/Numbers/`) hold for numbers of any size: a sum, a product, a comparison of two terms that
stand for numbers, in one step, from what the theorem asks of the environment. Here they are restated as the lemmas of `Rules.lean` are: at every
level oracle and in every context, a computation on numbers as an equation that Lean's kernel evaluates with its own arithmetic. Nothing new is assumed.
-/

namespace KernelAcceptance

open Fragment ProvedCore.Numbers

/-! ## What the environment stores, from a look-up -/

theorem IsDef.of (E : Env) (c : Name) (ps : List Name) (v : Expr) (ci : ConstInfo) (h : Look E c ci) (h1 : ci.lparams = ps)
    (h2 : ci.value? = some v) : IsDef E c ps v := ⟨ci, h, h1, h2⟩
theorem IsConst.of (E : Env) (c : Name) (ps : List Name) (T : Expr) (ci : ConstInfo) (h : Look E c ci) (h1 : ci.lparams = ps)
    (h2 : ci.type = T) : IsConst E c ps T := ⟨ci, h, h1, h2⟩
theorem IsInd.of (E : Env) (c : Name) (ps : List Name) (nP : Nat) (s : Level) (ci : ConstInfo) (cs : List Name) (S : IndSpec)
    (h : Look E c ci) (h1 : ci.lparams = ps) (h2 : ci.type.hasPis nP = true) (h3 : ci.kind = .induct nP 0 cs S) (h4 : S.sort = s) :
    IsInd E c ps nP s := ⟨ci, cs, S, h, h1, h2, h3, h4⟩
theorem IsRec.of (E : Env) (c : Name) (ps : List Name) (T : Expr) (nP nMin : Nat) (rs : List (Name × Nat × Expr)) (ci : ConstInfo)
    (rules : List RecRule) (h : Look E c ci) (h1 : ci.lparams = ps) (h2 : ci.type = T) (h3 : ci.kind = .recursor nP 1 nMin 0 rules)
    (h4 : rules.map (fun r => (r.ctor, r.nfields, r.rhs)) = rs) (h5 : rules.all (fun r => r.inst.isNone) = true) :
    IsRec E c ps T nP nMin rs := by
  refine ⟨ci, rules, h, h1, h2, h3, fun r hr => ?_⟩
  subst h4
  obtain ⟨rl, hm, rfl⟩ := List.mem_map.1 hr
  exact ⟨rl, hm, rfl, rfl, rfl, by simpa using List.all_eq_true.1 h5 rl hm⟩

/-! ## A term that stands for a number, in every context -/

/-! (0.4.1) Since proved-core 0.15.0 its lemmas on numbers are said of the rules that the core works with, those with a switch; where no switch is named it is off, and then these rules are con-leche's
(`Switch/Contains.lean`). The three below go from one to the other. -/

theorem R.toSwitch {E : Env} {Γ : List Expr} {a b : Expr} (h : ∀ o : LevelOracle, @Fragment.Red o E Γ a b) : ERed E Γ a b := fun o => ProvedCore.Sw.red_of_fragment (h o)
theorem R.ofSwitch {E : Env} {Γ : List Expr} {a b : Expr} (h : ERed E Γ a b) : ∀ o : LevelOracle, @Fragment.Red o E Γ a b := fun o => ProvedCore.Sw.red_to_fragment rfl (h o)
theorem Q.ofSwitch {E : Env} {Γ : List Expr} {a b : Expr} (h : EEq E Γ a b) : Q E Γ a b := fun o => ProvedCore.Sw.defEq_to_fragment rfl (h o)

/-- `e` stands for the number `n`, in every context. -/
def N (E : Env) (e : Expr) (n : Nat) : Prop := ∀ Γ, IsNum E Γ e n

theorem N.zero (E : Env) : N E (.const "Nat.zero" []) 0 := fun _ => .zero .refl
theorem N.succ (E : Env) (a : Expr) (n n' : Nat) (h : N E a n) (hn : Nat.succ n = n') : N E (.app (.const "Nat.succ" []) a) n' := by
  subst hn; exact fun Γ => .succ .refl (h Γ)
/-- A chain of `Nat.succ` over `Nat.zero`, whole. -/
theorem N.chain (E : Env) (n : Nat) (e : Expr) (h : succChain n = e) : N E e n := by
  subst h; exact fun _ => succChain_num n
theorem N.red (E : Env) (a b : Expr) (n : Nat) (h : C E a b) (hn : N E b n) : N E a n := fun Γ => .red (R.toSwitch (h Γ)) (hn Γ)
theorem N.add (E : Env) (H : AddOk E) (a b : Expr) (m n r : Nat) (ha : N E a m) (hb : N E b n) (hr : Nat.add m n = r) :
    N E (.app (.app (.const "Nat.add" []) a) b) r := by subst hr; exact fun Γ => add_num H (ha Γ) (hb Γ)
theorem N.mul (E : Env) (H : MulOk E) (a b : Expr) (m n r : Nat) (ha : N E a m) (hb : N E b n) (hr : Nat.mul m n = r) :
    N E (.app (.app (.const "Nat.mul" []) a) b) r := by subst hr; exact fun Γ => mul_num H (ha Γ) (hb Γ)
theorem N.sub (E : Env) (H : SubOk E) (a b : Expr) (m n r : Nat) (ha : N E a m) (hb : N E b n) (hr : Nat.sub m n = r) :
    N E (.app (.app (.const "Nat.sub" []) a) b) r := by subst hr; exact fun Γ => sub_num H (ha Γ) (hb Γ)
theorem N.pow (E : Env) (H : PowOk E) (a b : Expr) (m n r : Nat) (ha : N E a m) (hb : N E b n) (hr : Nat.pow m n = r) :
    N E (.app (.app (.const "Nat.pow" []) a) b) r := by subst hr; exact fun Γ => pow_num H (ha Γ) (hb Γ)
theorem N.pred (E : Env) (H : PredOk E) (a : Expr) (m r : Nat) (ha : N E a m) (hr : Nat.sub m 1 = r) :
    N E (.app (.const "Nat.pred" []) a) r := by subst hr; exact fun Γ => pred_num H (ha Γ)
/-- `OfNat.ofNat Nat a (instOfNatNat b)`: how the library writes a numeral. -/
theorem N.ofNat (E : Env) (H : OfNatOk E) (a b : Expr) (n : Nat) (ha : N E a n) (hb : N E b n) :
    N E (.app (.app (.app (.const "OfNat.ofNat" [.zero]) (.const "Nat" [])) a) (.app (.const "instOfNatNat" []) b)) n :=
  fun Γ => ofNat_num H (ha Γ) (hb Γ)

/-- Two terms that stand for one number are definitionally equal. -/
theorem Q.num (E : Env) (Γ : List Expr) (a b : Expr) (n : Nat) (ha : N E a n) (hb : N E b n) : Q E Γ a b := Q.ofSwitch ((ha Γ).defEq (hb Γ))

theorem C.ble (E : Env) (H : BleOk E) (a b : Expr) (m n : Nat) (r : Expr) (ha : N E a m) (hb : N E b n) (hr : boolE (Nat.ble m n) = r) :
    C E (.app (.app (.const "Nat.ble" []) a) b) r := by subst hr; exact fun Γ => R.ofSwitch (ble_red H (ha Γ) (hb Γ))
theorem C.beq (E : Env) (H : BeqOk E) (a b : Expr) (m n : Nat) (r : Expr) (ha : N E a m) (hb : N E b n) (hr : boolE (Nat.beq m n) = r) :
    C E (.app (.app (.const "Nat.beq" []) a) b) r := by subst hr; exact fun Γ => R.ofSwitch (beq_red H (ha Γ) (hb Γ))

/-- `Char.ofNat a` at a valid code, in one step. -/
theorem C.char (E : Env) (H : CharOk E) (a : Expr) (n : Nat) (r : Expr) (ha : N E a n)
    (hv : (Nat.blt n 55296 || (Nat.blt 57343 n && Nat.blt n 1114112)) = true) (hr : charE a (validProof a n) = r) :
    C E (.app (.const "Char.ofNat" []) a) r := by
  subst hr
  refine fun Γ => R.ofSwitch (charOfNat_red H (ha Γ) ?_)
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq] at hv
  exact hv

/-! ## What the operations ask of the environment stays true in a larger one -/

theorem AddOk.ext (E E' : Env) (h : Ext E E') (H : AddOk E) : AddOk E' := H.mono h
theorem MulOk.ext (E E' : Env) (h : Ext E E') (H : MulOk E) : MulOk E' := H.mono h
theorem SubOk.ext (E E' : Env) (h : Ext E E') (H : SubOk E) : SubOk E' := H.mono h
theorem PowOk.ext (E E' : Env) (h : Ext E E') (H : PowOk E) : PowOk E' := H.mono h
theorem PredOk.ext (E E' : Env) (h : Ext E E') (H : PredOk E) : PredOk E' := H.mono h
theorem OfNatOk.ext (E E' : Env) (h : Ext E E') (H : OfNatOk E) : OfNatOk E' := H.mono h
theorem BleOk.ext (E E' : Env) (h : Ext E E') (H : BleOk E) : BleOk E' := H.mono h
theorem BeqOk.ext (E E' : Env) (h : Ext E E') (H : BeqOk E) : BeqOk E' := H.mono h
theorem CharOk.ext (E E' : Env) (h : Ext E E') (H : CharOk E) : CharOk E' := H.mono h

/-! ## η -/

theorem Q.eta (E : Env) (Γ : List Expr) (A b f tb A' B f' t : Expr) (h1 : J E Γ f tb) (h2 : R E Γ tb (.pi A' B)) (h3 : Q E Γ A' A)
    (hf : LiftEq 1 f 0 f') (h4 : Q E (A :: Γ) b (.app f' (.bvar 0))) (h5 : J E (A :: Γ) b t) (h6 : Q E (A :: Γ) t B) :
    Q E Γ (.lam A b) f := by
  unfold LiftEq at hf; subst hf; exact fun o => .eta (h1 o) (h2 o) (h3 o) (h4 o) (h5 o) (h6 o)

/-! ## A new name, by a number for each name

Every name of the file has a number: its place among the stored constants. `T` is a search tree from the names' keys (`nkey`) to these numbers, and Lean's kernel
evaluates one look-up in it for each constant. So a name is new because its number is not below the number of constants stored so far. It takes the place of
`Cov`, whose number grew with the square of the count of names. -/

inductive NTree where
  | leaf
  | node (k v : Nat) (l r : NTree)

/-- The number at the key `n` (0 when there is none: the comparison with what is wanted then fails). -/
noncomputable def NTree.find (n : Nat) (t : NTree) : Nat :=
  NTree.rec (motive := fun _ => Nat) 0 (fun k v _ _ fl fr => bif Nat.beq n k then v else bif Nat.blt n k then fl else fr) t

/-- Every stored name has a number below `k`. -/
def Upto (b p : Nat) (T : NTree) (E : Env) (k : Nat) : Prop := ∀ c, E.find? c ≠ none → T.find (nkey b p c) < k

theorem Upto.empty (b p : Nat) (T : NTree) : Upto b p T Env.empty 0 := by intro c h; exact absurd rfl h
theorem Upto.add (b p : Nat) (T : NTree) (E : Env) (k : Nat) (c : Name) (ci : ConstInfo) (n : Nat) (h : Upto b p T E k)
    (hn : nkey b p c = n) (hk : T.find n = k) : Upto b p T (E.add c ci) (Nat.succ k) := by
  intro x hx
  rw [Env.find?_add] at hx
  by_cases hxc : x = c
  · subst hxc; rw [hn, hk]; exact Nat.lt_succ_self k
  · simp only [hxc, ↓reduceIte] at hx
    exact Nat.lt_succ_of_lt (h x hx)
theorem Upto.fresh (b p : Nat) (T : NTree) (E : Env) (k : Nat) (c : Name) (n m : Nat) (h : Upto b p T E k)
    (hn : nkey b p c = n) (hm : T.find n = m) (hk : Nat.ble k m = true) : Fresh E c := by
  unfold Fresh
  cases hx : E.find? c with
  | none => rfl
  | some ci =>
    have := h c (by simp [hx])
    rw [hn, hm] at this
    exact absurd (Nat.le_of_ble_eq_true hk) (Nat.not_le.mpr this)

end KernelAcceptance
