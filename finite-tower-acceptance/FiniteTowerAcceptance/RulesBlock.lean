/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of finite-tower-acceptance 0.3.1. Most are the lemmas of kernel-acceptance
(`RulesIota.lean`, `RulesK.lean`, `RulesInd.lean`, `Link.lean`), said of the rules with heights; what is new is marked.
-/
import FiniteTowerAcceptance.Rules
import KernelAcceptance.RulesK
import KernelAcceptance.RulesInd
import KernelAcceptance.Link

/-!
# ι, inductive blocks and the whole list, in the form the producer uses

As in kernel-acceptance. Changed: the certificates of ι compare by `P`; `Red.iotaSlot` asks that the constructor's use is admitted; a block has no level
parameters, its recursor and rules are typed at every elimination level that the setting lists, and a function-valued field's binders lie strictly below the block.
-/

set_option autoImplicit false

namespace FiniteTowerAcceptance

open Fragment KernelAcceptance ProvedCore

/-! ## ι in every context -/

/-- Pairwise `DefEq`, at every oracle and in every context. -/
def QL (W : Setting) (E : Env) (as bs : List Expr) : Prop :=
  ∀ (Γ : List Expr) (o : LevelOracle), ∀ p ∈ as.zip bs, @FiniteTower.DefEq o W.N W.adm E Γ p.1 p.2
theorem QL.nil (W : Setting) (E : Env) : QL W E [] [] := by
  intro Γ o p hp
  simp at hp
theorem QL.cons (W : Setting) (E : Env) (a b : Expr) (as bs : List Expr) (h : ∀ Γ, Q W E Γ a b) (hs : QL W E as bs) :
    QL W E (a :: as) (b :: bs) := by
  intro Γ o p hp
  rw [List.zip_cons_cons, List.mem_cons] at hp
  rcases hp with rfl | hp
  · exact h Γ o
  · exact hs Γ o p hp
theorem QL.same (W : Setting) (E : Env) (as : List Expr) : QL W E as as := by
  induction as with
  | nil => exact QL.nil W E
  | cons a as ih => exact QL.cons W E a a as as (fun _ _ => .refl) ih
/-- The constructor's telescope certificate of `Red.iotaSlot`. Changed: by `P`. -/
def Tele (W : Setting) (E : Env) (Γ : List Expr) (T : Expr) (as : List Expr) : Prop :=
  ∃ doms tys : List Expr, Expr.piDomains T as = some doms ∧ tys.length = doms.length ∧
    (∀ o : LevelOracle, ∀ p ∈ as.zip tys, @FiniteTower.Infer o W.N W.adm E Γ p.1 p.2) ∧
    (∀ o : LevelOracle, ∀ p ∈ tys.zip doms, @FiniteTower.SubTy o W.N W.adm E Γ p.1 p.2)
theorem Tele.nil (W : Setting) (E : Env) (Γ : List Expr) (T : Expr) : Tele W E Γ T [] := by
  exact ⟨[], [], by simp [Expr.piDomains], rfl, fun _ p hp => by simp at hp, fun _ p hp => by simp at hp⟩
theorem Tele.cons (W : Setting) (E : Env) (Γ : List Expr) (A B a ta B' : Expr) (as : List Expr) (h : J W E Γ a ta)
    (hd : P W E Γ ta A) (hB : InstEq B a 0 B') (hs : Tele W E Γ B' as) : Tele W E Γ (.pi A B) (a :: as) := by
  unfold InstEq at hB; subst hB
  obtain ⟨doms, tys, h1, h2, h3, h4⟩ := hs
  refine ⟨A :: doms, ta :: tys, by simp [Expr.piDomains, h1], by simp [h2], ?_, ?_⟩
  · intro o p hp
    rw [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact h o
    · exact h3 o p hp
  · intro o p hp
    rw [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hd o
    · exact h4 o p hp

/-- What both rules ask before their case: the recursor, its rule, the major's reduct and the three
comparisons. -/
structure IotaPre (W : Setting) (E : Env) (c : Name) (us : List Level) (ps : List Name) (Tc : Expr)
    (nP nMot nMin nI : Nat) (rules : List RecRule) (pars mm idx : List Expr) (maj : Expr)
    (cj : Name) (usj : List Level) (psj : List Name) (Tj : Expr) (kj : ConstKind)
    (mpars fields : List Expr) (rl : RecRule) (Tc' dM bM Tj' : Expr) : Prop where
  hc : Look E c ⟨ps, Tc, .recursor nP nMot nMin nI rules⟩
  hl : us.length = ps.length
  hP : pars.length = nP
  hM : mm.length = nMot + nMin
  hI : idx.length = nI
  hpis : Tc.hasPis (nP + nMot + nMin + nI + 1) = true
  hred : C W E maj (Expr.mkAppN (.const cj usj) (mpars ++ fields))
  hrl : ∃ i : Nat, rules[i]? = some rl
  hctor : rl.ctor = cj
  hinst : rl.inst = none
  hcj : Look E cj ⟨psj, Tj, kj⟩
  hlj : usj.length = psj.length
  hmp : mpars.length = nP
  hf : fields.length = rl.nfields
  hpisj : Tj.hasPis (nP + rl.nfields) = true
  hTc : InstLEq ps us Tc Tc'
  hslot : PiRes Tc' (pars ++ (mm ++ idx)) (.pi dM bM)
  hlev : ProvedCore.Level.eqList usj (us.drop (us.length - usj.length)) = true
  hpar : QL W E mpars pars
  hTj : InstLEq psj usj Tj Tj'
  hres : ∃ (I : Name) (lsI : List Level) (rps ridx : List Expr),
    PiRes Tj' (mpars ++ fields) (Expr.mkAppN (.const I lsI) (rps ++ ridx)) ∧ rps.length = nP ∧ QL W E ridx idx

section
variable {W : Setting} {E : Env} {c : Name} {us : List Level} {ps : List Name} {Tc : Expr} {nP nMot nMin nI : Nat}
  {rules : List RecRule} {pars mm idx : List Expr} {maj : Expr} {cj : Name} {usj : List Level}
  {psj : List Name} {Tj : Expr} {kj : ConstKind} {mpars fields : List Expr} {rl : RecRule}
  {Tc' dM bM Tj' : Expr}

/-- `Red.iotaSlot`: the constructor's arguments fit its telescope. Changed: the constructor's use is admitted. -/
theorem C.iotaSlot (p : IotaPre W E c us ps Tc nP nMot nMin nI rules pars mm idx maj cj usj psj Tj kj mpars
      fields rl Tc' dM bM Tj')
    (hs : ∀ Γ, Tele W E Γ Tj' (mpars ++ fields)) (ha : Adm W cj usj) (rhs' e r : Expr) (hrhs : InstLEq ps us rl.rhs rhs')
    (he : Expr.mkAppN (.const c us) (pars ++ (mm ++ (idx ++ [maj]))) = e)
    (hr : Expr.mkAppN rhs' ((pars ++ mm) ++ fields) = r) : C W E e r := by
  subst he hr
  unfold InstLEq at hrhs
  subst hrhs
  intro Γ o
  obtain ⟨hc, hl, hP, hM, hI, hpis, hred, ⟨i, hi⟩, hctor, hinst, hcj, hlj, hmp, hf, hpisj, hTc, hslot, hlev, hpar,
    hTj, I, lsI, rps, ridx, hres, hrps, hidx⟩ := p
  obtain ⟨doms, tys, h1, h2, h3, h4⟩ := hs Γ
  unfold InstLEq at hTc hTj
  subst hTc hTj
  have a1 := args_getD pars mm idx maj (.bvar 0) nP (nMot + nMin) nI hP hM hI
  have a2 := args_take_all pars mm idx maj nP (nMot + nMin) nI hP hM hI
  have a3 := args_take_mm pars mm idx maj nP (nMot + nMin) hP hM
  have a4 := args_take_pars pars mm idx maj nP hP
  have a5 := args_drop_idx pars mm idx nP (nMot + nMin) hP hM
  rw [← Nat.add_assoc] at a1 a2 a3 a5
  have key := @FiniteTower.Red.iotaSlot o W.N W.adm E Γ c us _ nP nMot nMin nI rules (pars ++ (mm ++ (idx ++ [maj]))) _ cj usj _
    (mpars ++ fields) rl dM bM doms tys _ I lsI rps ridx hc rfl hl
    (by simp [hP, hM, hI]; omega) hpis (by rw [a1]; exact hred Γ o) rfl
    (List.mem_of_getElem? hi) hctor hinst hcj hlj ha (by simp [hmp, hf]) hpisj (by rw [a2]; exact hslot)
    h1 h2 (h3 o) (h4 o) (ProvedCore.LevelFacts.eqList_oracle hlev)
    (by rw [List.take_left' hmp, a4]; exact hpar Γ o) hres rfl hrps (by rw [a2, a5]; exact hidx Γ o)
  rw [a3, List.drop_left' hmp] at key
  exact key
/-- `Red.iotaStrict`: the major's domain is a stored family that is never a proposition. -/
theorem C.iotaStrict (p : IotaPre W E c us ps Tc nP nMot nMin nI rules pars mm idx maj cj usj psj Tj kj mpars
      fields rl Tc' dM bM Tj')
    (I₀ : Name) (ls₀ : List Level) (dargs : List Expr) (ps₀ : List Name) (T₀ : Expr) (nP₀ nI₀ : Nat)
    (cs₀ : List Name) (S₀ : IndSpec) (hdM : Expr.mkAppN (.const I₀ ls₀) dargs = dM)
    (h₀ : Look E I₀ ⟨ps₀, T₀, .induct nP₀ nI₀ cs₀ S₀⟩) (hl₀ : ls₀.length = ps₀.length)
    (hd₀ : dargs.length = nP₀ + nI₀) (hp₀ : T₀.hasPis (nP₀ + nI₀) = true)
    (hle : ProvedCore.Level.le (.succ .zero) (S₀.sort.subst ps₀ ls₀) = true)
    (rhs' e r : Expr) (hrhs : InstLEq ps us rl.rhs rhs')
    (he : Expr.mkAppN (.const c us) (pars ++ (mm ++ (idx ++ [maj]))) = e)
    (hr : Expr.mkAppN rhs' ((pars ++ mm) ++ fields) = r) : C W E e r := by
  subst he hr
  unfold InstLEq at hrhs
  subst hrhs
  intro Γ o
  obtain ⟨hc, hl, hP, hM, hI, hpis, hred, ⟨i, hi⟩, hctor, hinst, hcj, hlj, hmp, hf, hpisj, hTc, hslot, hlev, hpar,
    hTj, I, lsI, rps, ridx, hres, hrps, hidx⟩ := p
  unfold InstLEq at hTc hTj
  subst hTc hTj
  have a1 := args_getD pars mm idx maj (.bvar 0) nP (nMot + nMin) nI hP hM hI
  have a2 := args_take_all pars mm idx maj nP (nMot + nMin) nI hP hM hI
  have a3 := args_take_mm pars mm idx maj nP (nMot + nMin) hP hM
  have a4 := args_take_pars pars mm idx maj nP hP
  have a5 := args_drop_idx pars mm idx nP (nMot + nMin) hP hM
  rw [← Nat.add_assoc] at a1 a2 a3 a5
  have key := @FiniteTower.Red.iotaStrict o W.N W.adm E Γ c us _ nP nMot nMin nI rules (pars ++ (mm ++ (idx ++ [maj]))) _ cj usj _
    (mpars ++ fields) rl dM bM I₀ ls₀ dargs _ nP₀ nI₀ cs₀ S₀ _ I lsI rps ridx hc rfl hl
    (by simp [hP, hM, hI]; omega) hpis (by rw [a1]; exact hred Γ o) rfl
    (List.mem_of_getElem? hi) hctor hinst hcj hlj (by simp [hmp, hf]) hpisj (by rw [a2]; exact hslot)
    hdM.symm h₀ rfl hl₀ hd₀ hp₀ (ProvedCore.LevelFacts.oracle_le hle)
    (ProvedCore.LevelFacts.eqList_oracle hlev)
    (by rw [List.take_left' hmp, a4]; exact hpar Γ o) hres rfl hrps (by rw [a2, a5]; exact hidx Γ o)
  rw [a3, List.drop_left' hmp] at key
  exact key
end

theorem iotaRes (W : Setting) (E : Env) (T : Expr) (margs : List Expr) (nP : Nat) (idx : List Expr) (r : Expr) (I : Name)
    (lsI : List Level) (rps ridx : List Expr) (h : PiRes T margs r)
    (he : Expr.mkAppN (.const I lsI) (rps ++ ridx) = r) (hn : rps.length = nP) (hq : QL W E ridx idx) :
    ∃ (I : Name) (lsI : List Level) (rps ridx : List Expr),
      PiRes T margs (Expr.mkAppN (.const I lsI) (rps ++ ridx)) ∧ rps.length = nP ∧ QL W E ridx idx := by
  exact ⟨I, lsI, rps, ridx, by rw [he]; exact h, hn, hq⟩

/-! ## ι in one context, and ι by K -/

/-- Pairwise `DefEq` in the context `Γ`, at every oracle. -/
def QLG (W : Setting) (E : Env) (Γ : List Expr) (as bs : List Expr) : Prop :=
  ∀ (o : LevelOracle), ∀ p ∈ as.zip bs, @FiniteTower.DefEq o W.N W.adm E Γ p.1 p.2
theorem QLG.same (W : Setting) (E : Env) (Γ : List Expr) (as : List Expr) : QLG W E Γ as as := by
  exact QL.same W E as Γ
theorem QLG.cons (W : Setting) (E : Env) (Γ : List Expr) (a b : Expr) (as bs : List Expr) (h : Q W E Γ a b) (hs : QLG W E Γ as bs) :
    QLG W E Γ (a :: as) (b :: bs) := by
  intro o p hp
  rw [List.zip_cons_cons, List.mem_cons] at hp
  rcases hp with rfl | hp
  · exact h o
  · exact hs o p hp

/-- `IotaPre` in the context `Γ`. -/
structure IotaPreG (W : Setting) (E : Env) (Γ : List Expr) (c : Name) (us : List Level) (ps : List Name) (Tc : Expr)
    (nP nMot nMin nI : Nat) (rules : List RecRule) (pars mm idx : List Expr) (maj : Expr)
    (cj : Name) (usj : List Level) (psj : List Name) (Tj : Expr) (kj : ConstKind)
    (mpars fields : List Expr) (rl : RecRule) (Tc' dM bM Tj' : Expr) : Prop where
  hc : Look E c ⟨ps, Tc, .recursor nP nMot nMin nI rules⟩
  hl : us.length = ps.length
  hP : pars.length = nP
  hM : mm.length = nMot + nMin
  hI : idx.length = nI
  hpis : Tc.hasPis (nP + nMot + nMin + nI + 1) = true
  hred : R W E Γ maj (Expr.mkAppN (.const cj usj) (mpars ++ fields))
  hrl : ∃ i : Nat, rules[i]? = some rl
  hctor : rl.ctor = cj
  hinst : rl.inst = none
  hcj : Look E cj ⟨psj, Tj, kj⟩
  hlj : usj.length = psj.length
  hmp : mpars.length = nP
  hf : fields.length = rl.nfields
  hpisj : Tj.hasPis (nP + rl.nfields) = true
  hTc : InstLEq ps us Tc Tc'
  hslot : PiRes Tc' (pars ++ (mm ++ idx)) (.pi dM bM)
  hlev : ProvedCore.Level.eqList usj (us.drop (us.length - usj.length)) = true
  hpar : QLG W E Γ mpars pars
  hTj : InstLEq psj usj Tj Tj'
  hres : ∃ (I : Name) (lsI : List Level) (rps ridx : List Expr),
    PiRes Tj' (mpars ++ fields) (Expr.mkAppN (.const I lsI) (rps ++ ridx)) ∧ rps.length = nP ∧ QLG W E Γ ridx idx

section
variable {W : Setting} {E : Env} {Γ : List Expr} {c : Name} {us : List Level} {ps : List Name} {Tc : Expr} {nP nMot nMin nI : Nat}
  {rules : List RecRule} {pars mm idx : List Expr} {maj : Expr} {cj : Name} {usj : List Level}
  {psj : List Name} {Tj : Expr} {kj : ConstKind} {mpars fields : List Expr} {rl : RecRule}
  {Tc' dM bM Tj' : Expr}

/-- `Red.iotaSlot` in the context `Γ`. -/
theorem R.iotaSlot (p : IotaPreG W E Γ c us ps Tc nP nMot nMin nI rules pars mm idx maj cj usj psj Tj kj mpars
      fields rl Tc' dM bM Tj')
    (hs : Tele W E Γ Tj' (mpars ++ fields)) (ha : Adm W cj usj) (rhs' e r : Expr) (hrhs : InstLEq ps us rl.rhs rhs')
    (he : Expr.mkAppN (.const c us) (pars ++ (mm ++ (idx ++ [maj]))) = e)
    (hr : Expr.mkAppN rhs' ((pars ++ mm) ++ fields) = r) : R W E Γ e r := by
  subst he hr
  unfold InstLEq at hrhs
  subst hrhs
  intro o
  obtain ⟨hc, hl, hP, hM, hI, hpis, hred, ⟨i, hi⟩, hctor, hinst, hcj, hlj, hmp, hf, hpisj, hTc, hslot, hlev, hpar,
    hTj, I, lsI, rps, ridx, hres, hrps, hidx⟩ := p
  obtain ⟨doms, tys, h1, h2, h3, h4⟩ := hs
  unfold InstLEq at hTc hTj
  subst hTc hTj
  have a1 := args_getD pars mm idx maj (.bvar 0) nP (nMot + nMin) nI hP hM hI
  have a2 := args_take_all pars mm idx maj nP (nMot + nMin) nI hP hM hI
  have a3 := args_take_mm pars mm idx maj nP (nMot + nMin) hP hM
  have a4 := args_take_pars pars mm idx maj nP hP
  have a5 := args_drop_idx pars mm idx nP (nMot + nMin) hP hM
  rw [← Nat.add_assoc] at a1 a2 a3 a5
  have key := @FiniteTower.Red.iotaSlot o W.N W.adm E Γ c us _ nP nMot nMin nI rules (pars ++ (mm ++ (idx ++ [maj]))) _ cj usj _
    (mpars ++ fields) rl dM bM doms tys _ I lsI rps ridx hc rfl hl
    (by simp [hP, hM, hI]; omega) hpis (by rw [a1]; exact hred o) rfl
    (List.mem_of_getElem? hi) hctor hinst hcj hlj ha (by simp [hmp, hf]) hpisj (by rw [a2]; exact hslot)
    h1 h2 (h3 o) (h4 o) (ProvedCore.LevelFacts.eqList_oracle hlev)
    (by rw [List.take_left' hmp, a4]; exact hpar o) hres rfl hrps (by rw [a2, a5]; exact hidx o)
  rw [a3, List.drop_left' hmp] at key
  exact key
/-- `Red.iotaStrict` in the context `Γ`. -/
theorem R.iotaStrict (p : IotaPreG W E Γ c us ps Tc nP nMot nMin nI rules pars mm idx maj cj usj psj Tj kj mpars
      fields rl Tc' dM bM Tj')
    (I₀ : Name) (ls₀ : List Level) (dargs : List Expr) (ps₀ : List Name) (T₀ : Expr) (nP₀ nI₀ : Nat)
    (cs₀ : List Name) (S₀ : IndSpec) (hdM : Expr.mkAppN (.const I₀ ls₀) dargs = dM)
    (h₀ : Look E I₀ ⟨ps₀, T₀, .induct nP₀ nI₀ cs₀ S₀⟩) (hl₀ : ls₀.length = ps₀.length)
    (hd₀ : dargs.length = nP₀ + nI₀) (hp₀ : T₀.hasPis (nP₀ + nI₀) = true)
    (hle : ProvedCore.Level.le (.succ .zero) (S₀.sort.subst ps₀ ls₀) = true)
    (rhs' e r : Expr) (hrhs : InstLEq ps us rl.rhs rhs')
    (he : Expr.mkAppN (.const c us) (pars ++ (mm ++ (idx ++ [maj]))) = e)
    (hr : Expr.mkAppN rhs' ((pars ++ mm) ++ fields) = r) : R W E Γ e r := by
  subst he hr
  unfold InstLEq at hrhs
  subst hrhs
  intro o
  obtain ⟨hc, hl, hP, hM, hI, hpis, hred, ⟨i, hi⟩, hctor, hinst, hcj, hlj, hmp, hf, hpisj, hTc, hslot, hlev, hpar,
    hTj, I, lsI, rps, ridx, hres, hrps, hidx⟩ := p
  unfold InstLEq at hTc hTj
  subst hTc hTj
  have a1 := args_getD pars mm idx maj (.bvar 0) nP (nMot + nMin) nI hP hM hI
  have a2 := args_take_all pars mm idx maj nP (nMot + nMin) nI hP hM hI
  have a3 := args_take_mm pars mm idx maj nP (nMot + nMin) hP hM
  have a4 := args_take_pars pars mm idx maj nP hP
  have a5 := args_drop_idx pars mm idx nP (nMot + nMin) hP hM
  rw [← Nat.add_assoc] at a1 a2 a3 a5
  have key := @FiniteTower.Red.iotaStrict o W.N W.adm E Γ c us _ nP nMot nMin nI rules (pars ++ (mm ++ (idx ++ [maj]))) _ cj usj _
    (mpars ++ fields) rl dM bM I₀ ls₀ dargs _ nP₀ nI₀ cs₀ S₀ _ I lsI rps ridx hc rfl hl
    (by simp [hP, hM, hI]; omega) hpis (by rw [a1]; exact hred o) rfl
    (List.mem_of_getElem? hi) hctor hinst hcj hlj (by simp [hmp, hf]) hpisj (by rw [a2]; exact hslot)
    hdM.symm h₀ rfl hl₀ hd₀ hp₀ (ProvedCore.LevelFacts.oracle_le hle)
    (ProvedCore.LevelFacts.eqList_oracle hlev)
    (by rw [List.take_left' hmp, a4]; exact hpar o) hres rfl hrps (by rw [a2, a5]; exact hidx o)
  rw [a3, List.drop_left' hmp] at key
  exact key
end

theorem iotaResG (W : Setting) (E : Env) (Γ : List Expr) (T : Expr) (margs : List Expr) (nP : Nat) (idx : List Expr) (r : Expr)
    (I : Name) (lsI : List Level) (rps ridx : List Expr) (h : PiRes T margs r)
    (he : Expr.mkAppN (.const I lsI) (rps ++ ridx) = r) (hn : rps.length = nP) (hq : QLG W E Γ ridx idx) :
    ∃ (I : Name) (lsI : List Level) (rps ridx : List Expr),
      PiRes T margs (Expr.mkAppN (.const I lsI) (rps ++ ridx)) ∧ rps.length = nP ∧ QLG W E Γ ridx idx := by
  exact ⟨I, lsI, rps, ridx, by rw [he]; exact h, hn, hq⟩

/-- `Red.iotaK`: the major as it stands, of type `tM`, which reduces to the family application `tM'`; the constructor at that type's parameters,
`F`, has a type equal to `tM'`. -/
theorem R.iotaK (W : Setting) (E : Env) (Γ : List Expr) (c : Name) (us : List Level) (ps : List Name) (Tc : Expr)
    (nP nMot nMin nI : Nat) (rules : List RecRule) (pars mm idx : List Expr) (maj : Expr) (rl : RecRule)
    (tM tM' : Expr) (I : Name) (lsI : List Level) (targs : List Expr) (F tF rhs' e r : Expr)
    (hc : Look E c ⟨ps, Tc, .recursor nP nMot nMin nI rules⟩) (hl : us.length = ps.length) (hP : pars.length = nP)
    (hM : mm.length = nMot + nMin) (hI : idx.length = nI) (hpis : Tc.hasPis (nP + nMot + nMin + nI + 1) = true)
    (hrl : ∃ i : Nat, rules[i]? = some rl) (hk : rl.k = true) (hinf : J W E Γ maj tM) (hred : R W E Γ tM tM')
    (htM : Expr.mkAppN (.const I lsI) targs = tM') (hF : Expr.mkAppN (.const rl.ctor lsI) (targs.take nP) = F)
    (hinfF : J W E Γ F tF) (hq : Q W E Γ tF tM') (hrhs : InstLEq ps us rl.rhs rhs')
    (he : Expr.mkAppN (.const c us) (pars ++ (mm ++ (idx ++ [maj]))) = e)
    (hr : Expr.mkAppN rhs' (pars ++ mm) = r) : R W E Γ e r := by
  subst he hr htM hF
  unfold InstLEq at hrhs
  subst hrhs
  intro o
  obtain ⟨i, hi⟩ := hrl
  have a1 := args_getD pars mm idx maj (.bvar 0) nP (nMot + nMin) nI hP hM hI
  have a3 := args_take_mm pars mm idx maj nP (nMot + nMin) hP hM
  rw [← Nat.add_assoc] at a1 a3
  have key := @FiniteTower.Red.iotaK o W.N W.adm E Γ c us _ nP nMot nMin nI rules (pars ++ (mm ++ (idx ++ [maj]))) rl tM I lsI targs tF
    hc rfl hl (by simp [hP, hM, hI]; omega) hpis (List.mem_of_getElem? hi) hk (by rw [a1]; exact hinf o) (hred o)
    (hinfF o) (hq o)
  rw [a3] at key
  exact key

/-! ## An inductive block

The conditions that speak of no judgment (`sideB`, `boundB`, `AllSt`, `AllFr`) are kernel-acceptance's. -/

/-- The bound on a binder of a function-valued field. Changed: strictly below the block's sort, or the block is a proposition. -/
def teleB (N : Nat) (S : IndSpec) (_ : Nat) (v : Level) : Bool := ProvedCore.Level.eq S.sort .zero || sortB N v S.sort

theorem teleB_sound {N : Nat} {S : IndSpec} {i : Nat} {v : Level} (h : teleB N S i v = true) (o : LevelOracle) :
    @FiniteTower.BinderBound o S v := by
  simp only [teleB, Bool.or_eq_true] at h
  exact h.imp LevelFacts.oracle_eq (fun hs => (sortB_sound N v S.sort hs).1)

/-- Every entry of the context `l` (over `tail`) has a sort that passes `B` at its position. -/
def CtxTy (W : Setting) (E : Env) (B : Nat → Level → Bool) (tail : List Expr) : List Expr → Nat → Prop
  | [], _ => True
  | A :: l, i => (∃ s v, J W E (l ++ tail) A s ∧ R W E (l ++ tail) s (.sort v) ∧ B i v = true) ∧ CtxTy W E B tail l (i + 1)
theorem CtxTy.nil (W : Setting) (E : Env) (B : Nat → Level → Bool) (tail : List Expr) (i : Nat) : CtxTy W E B tail [] i := by
  trivial
theorem CtxTy.cons (W : Setting) (E : Env) (B : Nat → Level → Bool) (tail : List Expr) (A : Expr) (l : List Expr) (i : Nat)
    (s : Expr) (v : Level) (h : J W E (l ++ tail) A s) (h' : R W E (l ++ tail) s (.sort v)) (hB : B i v = true)
    (hs : CtxTy W E B tail l (Nat.succ i)) : CtxTy W E B tail (A :: l) i := by
  exact ⟨⟨s, v, h, h', hB⟩, hs⟩
theorem CtxTy.get {W : Setting} {E : Env} {B : Nat → Level → Bool} {tail : List Expr} :
    ∀ {l : List Expr} {j : Nat}, CtxTy W E B tail l j → ∀ i A, l[i]? = some A →
      ∃ s v, J W E (l.drop (i + 1) ++ tail) A s ∧ R W E (l.drop (i + 1) ++ tail) s (.sort v) ∧ B (j + i) v = true := by
  intro l
  induction l with
  | nil => intro j h i A hA; simp at hA
  | cons B' l ih =>
    intro j h i A hA
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hA
      subst hA
      simpa using h.1
    | succ i =>
      have := ih (j := j + 1) h.2 i A (by simpa using hA)
      rw [show j + (i + 1) = j + 1 + i by omega]
      simpa using this

/-- Every function-valued field's telescope. -/
def TelesTy (W : Setting) (E : Env) (S : IndSpec) (ctx : List Expr) : List Field → Nat → Prop
  | [], _ => True
  | .reflexive tele _ :: fs, i => CtxTy W E (teleB W.N S) (ctx.drop (i + 1) ++ S.params) tele 0 ∧ TelesTy W E S ctx fs (i + 1)
  | .ordinary _ :: fs, i => TelesTy W E S ctx fs (i + 1)
  | .container :: _, _ => False
theorem TelesTy.nil (W : Setting) (E : Env) (S : IndSpec) (ctx : List Expr) (i : Nat) : TelesTy W E S ctx [] i := by
  trivial
theorem TelesTy.ord (W : Setting) (E : Env) (S : IndSpec) (ctx : List Expr) (A : Expr) (fs : List Field) (i : Nat)
    (h : TelesTy W E S ctx fs (Nat.succ i)) : TelesTy W E S ctx (.ordinary A :: fs) i := by
  exact h
theorem TelesTy.refl (W : Setting) (E : Env) (S : IndSpec) (ctx tele es : List Expr) (fs : List Field) (i : Nat)
    (ht : CtxTy W E (teleB W.N S) (ctx.drop (Nat.succ i) ++ S.params) tele 0)
    (h : TelesTy W E S ctx fs (Nat.succ i)) : TelesTy W E S ctx (.reflexive tele es :: fs) i := by
  exact ⟨ht, h⟩
theorem TelesTy.get {W : Setting} {E : Env} {S : IndSpec} {ctx : List Expr} :
    ∀ {fs : List Field} {j : Nat}, TelesTy W E S ctx fs j → ∀ i tele es, fs[i]? = some (.reflexive tele es) →
      CtxTy W E (teleB W.N S) (ctx.drop (j + i + 1) ++ S.params) tele 0 := by
  intro fs
  induction fs with
  | nil => intro j h i tele es hf; simp at hf
  | cons f fs ih =>
    intro j h i tele es hf
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hf
      subst hf
      exact h.1
    | succ i =>
      have h' : TelesTy W E S ctx fs (j + 1) := by
        cases f with
        | ordinary _ => exact h
        | reflexive _ _ => exact h.2
        | container => exact h.elim
      rw [show j + (i + 1) + 1 = j + 1 + i + 1 by omega]
      exact ih h' i tele es (by simpa using hf)

/-- The typing conjuncts of a list of constructors, `E` holding the former. Changed: the rules are typed in `RecTy`. -/
def CtorsTy (W : Setting) (E : Env) (S : IndSpec) (cs : List CtorSpec) : Prop := ∀ c ∈ cs,
  (∃ T u, J W E [] (S.ctorType c) T ∧ R W E [] T (.sort u)) ∧ CtxTy W E (boundB S c) S.params (S.fieldCtx c.fields) 0 ∧
    TelesTy W E S (S.fieldCtx c.fields) c.fields 0
theorem CtorsTy.nil (W : Setting) (E : Env) (S : IndSpec) : CtorsTy W E S [] := by
  intro x hx
  simp at hx
theorem CtorsTy.cons (W : Setting) (E : Env) (S : IndSpec) (c : CtorSpec) (cs : List CtorSpec) (T : Expr) (u : Level)
    (h1 : J W E [] (S.ctorType c) T) (h1' : R W E [] T (.sort u))
    (h2 : CtxTy W E (boundB S c) S.params (S.fieldCtx c.fields) 0)
    (h3 : TelesTy W E S (S.fieldCtx c.fields) c.fields 0) (hs : CtorsTy W E S cs) : CtorsTy W E S (c :: cs) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨⟨T, u, h1, h1'⟩, h2, h3⟩
  · exact hs x hx

/-- The elimination levels that the list `t` holds for the recursor `c`. New, as all that follows on recursors. -/
def levelsFor (t : List (Name × List Nat)) (c : Name) : List Nat := (t.filter fun p => p.1 == c).flatMap (·.2)
theorem mem_levelsFor {t : List (Name × List Nat)} {c : Name} {k : Nat} : k ∈ levelsFor t c ↔ elimsOf t c k := by
  simp only [levelsFor, List.mem_flatMap, List.mem_filter, beq_iff_eq, and_assoc, elimsOf]

/-- The rules of the constructors `cs` have types, at the values `vals` of the recursor's level parameter. -/
def RulesTy (W : Setting) (E : Env) (S : IndSpec) (vals : List Nat) (cs : List CtorSpec) : Prop :=
  ∀ c ∈ cs, ∃ T, J W E [] ((S.ruleType c).instL S.recLparams (vals.map FiniteTower.num)) T
theorem RulesTy.nil (W : Setting) (E : Env) (S : IndSpec) (vals : List Nat) : RulesTy W E S vals [] := by
  intro x hx
  simp at hx
theorem RulesTy.cons (W : Setting) (E : Env) (S : IndSpec) (vals : List Nat) (c : CtorSpec) (cs : List CtorSpec) (T : Expr)
    (h : J W E [] ((S.ruleType c).instL S.recLparams (vals.map FiniteTower.num)) T) (hs : RulesTy W E S vals cs) :
    RulesTy W E S vals (c :: cs) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨T, h⟩
  · exact hs x hx

/-- The recursor and its rules have types at each of the lists of values `vs`; `E` holds the former and the constructors. -/
def RecTy (W : Setting) (E : Env) (S : IndSpec) (vs : List (List Nat)) : Prop := ∀ vals ∈ vs,
  (∃ T, J W E [] (S.recType.instL S.recLparams (vals.map FiniteTower.num)) T) ∧ RulesTy W E S vals S.ctors
theorem RecTy.nil (W : Setting) (E : Env) (S : IndSpec) : RecTy W E S [] := by
  intro x hx
  simp at hx
theorem RecTy.cons (W : Setting) (E : Env) (S : IndSpec) (vals : List Nat) (vs : List (List Nat)) (T : Expr)
    (h : J W E [] (S.recType.instL S.recLparams (vals.map FiniteTower.num)) T) (hr : RulesTy W E S vals S.ctors)
    (hs : RecTy W E S vs) : RecTy W E S (vals :: vs) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨⟨T, h⟩, hr⟩
  · exact hs x hx

/-- The lists of values at which the recursor of `S` has to be typed: each listed level when it eliminates into any sort, else the empty list. -/
def recVals (W : Setting) (S : IndSpec) : List (List Nat) := if S.large then (levelsFor W.elims S.recName).map (fun k => [k]) else [[]]
/-- 0 is listed, when the recursor eliminates into any sort. -/
def zeroB (W : Setting) (S : IndSpec) : Bool := !S.large || (levelsFor W.elims S.recName).contains 0

/-- **The block's check**, from the parts. `E₁` holds the former, `E₂` the constructors too. -/
theorem blockOk (W : Setting) (E E₁ E₂ : Env) (S : IndSpec) (cs : List Name) (T : Expr) (vs : List (List Nat)) (hE₁ : S.envInd E = E₁)
    (hE₂ : S.envCtors E = E₂) (hlp : S.lparams = []) (hside : sideB S cs = true) (hst : AllSt E cs)
    (hfr : AllFr E (S.name :: S.recName :: S.ctors.map (·.name))) (hT : J W E [] S.indType T)
    (hcs : CtorsTy W E₁ S S.ctors) (hz : zeroB W S = true) (hvs : recVals W S = vs) (hrec : RecTy W E₂ S vs) :
    ∀ o : LevelOracle, @FiniteTower.IndOk o W.N W.adm E S := by
  intro o
  subst hE₁ hE₂ hvs
  simp only [sideB, Bool.and_eq_true] at hside
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩, s7⟩, s8⟩, s9⟩ := hside
  have hn : S.nest = none := by simpa using s1
  refine ⟨hn, hlp, distinct_nodup s2, hfr,
    Induct.scoped_of hn (fun i A hA => ?_) (fun t A hA => ?_) s5
      (fun c hc => ctorB_sound hst (List.all_eq_true.mp s6 c hc)) (fun hl he => ?_) (distinct_nodup s8),
    ⟨T, hT o⟩, fun c hc => ?_, fun hl hn' => ?_, ?_, fun vals hlen ha => ?_⟩
  · have := Induct.idxAllB_sound s3 i A hA
    rw [Nat.zero_add] at this
    exact scB_sound hst this
  · have := Induct.idxAllB_sound s4 t A hA
    rw [Nat.zero_add] at this
    exact scB_sound hst this
  · simp [hl, he] at s7
  · obtain ⟨⟨U, u, h1, h1'⟩, h2, h3⟩ := hcs c hc
    refine ⟨⟨U, u, h1 o, h1' o⟩, fun i A hA => ?_, fun i tele es hf t A hA => ?_⟩
    · obtain ⟨s, v, a, b, d⟩ := h2.get i A hA
      rw [Nat.zero_add] at d
      exact ⟨s, v, a o, b o, boundB_sound d o⟩
    · obtain ⟨s, v, a, b, d⟩ := (h3.get i tele es hf).get t A hA
      rw [Nat.zero_add, ← List.append_assoc] at a b
      exact ⟨s, v, a o, b o, teleB_sound d o⟩
  · simp only [hl, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at s9
    exact s9.elim (fun h => absurd (LevelFacts.oracle_le h) hn') id
  · rw [IndSpec.recLparams, hlp]
    split
    · rename_i hl
      exact Or.inr ⟨0, rfl, mem_levelsFor.mp (by simpa [zeroB, hl] using hz)⟩
    · exact Or.inl rfl
  · have hm : vals ∈ recVals W S := by
      by_cases hl : S.large = true
      · rcases ha with rfl | ⟨k, rfl, hk⟩
        · simp [IndSpec.recLparams, hl, hlp] at hlen
        · rw [recVals, ite_eq_left hl]
          exact List.mem_map.mpr ⟨k, mem_levelsFor.mpr hk, rfl⟩
      · simpa [recVals, IndSpec.recLparams, hl, hlp] using hlen
    obtain ⟨⟨U, hu⟩, rules⟩ := hrec vals hm
    refine ⟨⟨U, hu o⟩, fun c hc => ?_⟩
    obtain ⟨V, hv⟩ := rules c hc
    exact ⟨V, hv o⟩

/-! ## From one declaration to the list -/

/-- The declaration `d`, read as con-leche's, passes its check in `E`, at every level oracle. -/
def DeclOk (W : Setting) (E : Env) (d : Checker.Translate.FDecl) : Prop :=
  ∀ o : LevelOracle, ∃ x, toDecls d .accepted = [x] ∧ @FiniteTower.DeclOk o W.N W.adm E x
theorem DeclOk.thm (W : Setting) (E : Env) (d : Checker.Translate.FDecl) (c : Name) (ci : ConstInfo) (v : Expr)
    (hd : toDecls d .accepted = [.thm c ci v]) (h : ∀ o : LevelOracle, @FiniteTower.ThmOk o W.N W.adm E c ci v) : DeclOk W E d := by
  exact fun o => ⟨_, hd, h o⟩
theorem DeclOk.defn (W : Setting) (E : Env) (d : Checker.Translate.FDecl) (c : Name) (ci : ConstInfo)
    (hd : toDecls d .accepted = [.defn c ci]) (h : ∀ o : LevelOracle, @FiniteTower.DefOk o W.N W.adm E c ci) : DeclOk W E d := by
  exact fun o => ⟨_, hd, h o⟩
theorem DeclOk.ind (W : Setting) (E : Env) (d : Checker.Translate.FDecl) (S : IndSpec)
    (hd : toDecls d .accepted = [.ind S]) (h : ∀ o : LevelOracle, @FiniteTower.IndOk o W.N W.adm E S) : DeclOk W E d := by
  exact fun o => ⟨_, hd, h o⟩

/-- The records `ds`, read as con-leche's declarations. -/
def fileOf (ds : List Checker.Translate.FDecl) : List Decl := ds.flatMap fun d => toDecls d .accepted
/-- The list `ds` passes the checks with heights from `E`, at every level oracle. -/
def ListOk (W : Setting) (E : Env) (ds : List Checker.Translate.FDecl) : Prop :=
  ∀ o : LevelOracle, @FiniteTower.Checks o W.N W.adm E (fileOf ds)
theorem ListOk.nil (W : Setting) (E : Env) : ListOk W E [] := by
  exact fun _ => .nil
theorem ListOk.cons (W : Setting) (E E' : Env) (d : Checker.Translate.FDecl) (ds : List Checker.Translate.FDecl)
    (h : DeclOk W E d) (hE : applyAll (toDecls d .accepted) E = E') (hs : ListOk W E' ds) : ListOk W E (d :: ds) := by
  intro o
  obtain ⟨x, hx, hok⟩ := h o
  unfold fileOf
  rw [List.flatMap_cons, hx, List.singleton_append]
  rw [hx] at hE
  subst hE
  exact .cons hok (hs o)
/-- **A file whose list is derived from the empty environment is accepted within `N` levels.** -/
theorem ListOk.tower (N : Nat) (elims : List (Name × List Nat)) (ds : List Checker.Translate.FDecl) (h : ListOk ⟨N, elims⟩ Env.empty ds) :
    ∀ o : LevelOracle, @FiniteTower.TowerChecks o N (elimsOf elims) (fileOf ds) := by
  exact h

end FiniteTowerAcceptance

