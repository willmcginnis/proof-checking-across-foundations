/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance.
-/
import KernelAcceptance.RulesIota

/-!
# ι in one context, and ι by K

`Red.iotaK` asks the major's inferred type, and an open major has a type only in its context. So here the
reduction is an `R E Γ`, at the context at hand; and the two other ι rules are restated the same way, for a
major that reaches its constructor only by such a step.
-/

namespace KernelAcceptance

open Fragment

/-- Pairwise `DefEq` in the context `Γ`, at every oracle. -/
def QLG (E : Env) (Γ : List Expr) (as bs : List Expr) : Prop :=
  ∀ (o : LevelOracle), ∀ p ∈ as.zip bs, @DefEq o E Γ p.1 p.2
theorem QLG.same (E : Env) (Γ : List Expr) (as : List Expr) : QLG E Γ as as := QL.same E as Γ
theorem QLG.cons (E : Env) (Γ : List Expr) (a b : Expr) (as bs : List Expr) (h : Q E Γ a b) (hs : QLG E Γ as bs) :
    QLG E Γ (a :: as) (b :: bs) := by
  intro o p hp
  rw [List.zip_cons_cons, List.mem_cons] at hp
  rcases hp with rfl | hp
  · exact h o
  · exact hs o p hp

/-- `IotaPre` in the context `Γ`. -/
structure IotaPreG (E : Env) (Γ : List Expr) (c : Name) (us : List Level) (ps : List Name) (Tc : Expr)
    (nP nMot nMin nI : Nat) (rules : List RecRule) (pars mm idx : List Expr) (maj : Expr)
    (cj : Name) (usj : List Level) (psj : List Name) (Tj : Expr) (kj : ConstKind)
    (mpars fields : List Expr) (rl : RecRule) (Tc' dM bM Tj' : Expr) : Prop where
  hc : Look E c ⟨ps, Tc, .recursor nP nMot nMin nI rules⟩
  hl : us.length = ps.length
  hP : pars.length = nP
  hM : mm.length = nMot + nMin
  hI : idx.length = nI
  hpis : Tc.hasPis (nP + nMot + nMin + nI + 1) = true
  hred : R E Γ maj (Expr.mkAppN (.const cj usj) (mpars ++ fields))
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
  hpar : QLG E Γ mpars pars
  hTj : InstLEq psj usj Tj Tj'
  hres : ∃ (I : Name) (lsI : List Level) (rps ridx : List Expr),
    PiRes Tj' (mpars ++ fields) (Expr.mkAppN (.const I lsI) (rps ++ ridx)) ∧ rps.length = nP ∧ QLG E Γ ridx idx

section
variable {E : Env} {Γ : List Expr} {c : Name} {us : List Level} {ps : List Name} {Tc : Expr} {nP nMot nMin nI : Nat}
  {rules : List RecRule} {pars mm idx : List Expr} {maj : Expr} {cj : Name} {usj : List Level}
  {psj : List Name} {Tj : Expr} {kj : ConstKind} {mpars fields : List Expr} {rl : RecRule}
  {Tc' dM bM Tj' : Expr}

/-- `Red.iotaSlot` in the context `Γ`. -/
theorem R.iotaSlot (p : IotaPreG E Γ c us ps Tc nP nMot nMin nI rules pars mm idx maj cj usj psj Tj kj mpars
      fields rl Tc' dM bM Tj')
    (hs : Tele E Γ Tj' (mpars ++ fields)) (rhs' e r : Expr) (hrhs : InstLEq ps us rl.rhs rhs')
    (he : Expr.mkAppN (.const c us) (pars ++ (mm ++ (idx ++ [maj]))) = e)
    (hr : Expr.mkAppN rhs' ((pars ++ mm) ++ fields) = r) : R E Γ e r := by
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
  have key := @Red.iotaSlot o E Γ c us _ nP nMot nMin nI rules (pars ++ (mm ++ (idx ++ [maj]))) _ cj usj _
    (mpars ++ fields) rl dM bM doms tys _ I lsI rps ridx hc rfl hl
    (by simp [hP, hM, hI]; omega) hpis (by rw [a1]; exact hred o) rfl
    (List.mem_of_getElem? hi) hctor hinst hcj hlj (by simp [hmp, hf]) hpisj (by rw [a2]; exact hslot)
    h1 h2 (h3 o) (h4 o) (ProvedCore.LevelFacts.eqList_oracle hlev)
    (by rw [List.take_left' hmp, a4]; exact hpar o) hres rfl hrps (by rw [a2, a5]; exact hidx o)
  rw [a3, List.drop_left' hmp] at key
  exact key

/-- `Red.iotaStrict` in the context `Γ`. -/
theorem R.iotaStrict (p : IotaPreG E Γ c us ps Tc nP nMot nMin nI rules pars mm idx maj cj usj psj Tj kj mpars
      fields rl Tc' dM bM Tj')
    (I₀ : Name) (ls₀ : List Level) (dargs : List Expr) (ps₀ : List Name) (T₀ : Expr) (nP₀ nI₀ : Nat)
    (cs₀ : List Name) (S₀ : IndSpec) (hdM : Expr.mkAppN (.const I₀ ls₀) dargs = dM)
    (h₀ : Look E I₀ ⟨ps₀, T₀, .induct nP₀ nI₀ cs₀ S₀⟩) (hl₀ : ls₀.length = ps₀.length)
    (hd₀ : dargs.length = nP₀ + nI₀) (hp₀ : T₀.hasPis (nP₀ + nI₀) = true)
    (hle : ProvedCore.Level.le (.succ .zero) (S₀.sort.subst ps₀ ls₀) = true)
    (rhs' e r : Expr) (hrhs : InstLEq ps us rl.rhs rhs')
    (he : Expr.mkAppN (.const c us) (pars ++ (mm ++ (idx ++ [maj]))) = e)
    (hr : Expr.mkAppN rhs' ((pars ++ mm) ++ fields) = r) : R E Γ e r := by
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
  have key := @Red.iotaStrict o E Γ c us _ nP nMot nMin nI rules (pars ++ (mm ++ (idx ++ [maj]))) _ cj usj _
    (mpars ++ fields) rl dM bM I₀ ls₀ dargs _ nP₀ nI₀ cs₀ S₀ _ I lsI rps ridx hc rfl hl
    (by simp [hP, hM, hI]; omega) hpis (by rw [a1]; exact hred o) rfl
    (List.mem_of_getElem? hi) hctor hinst hcj hlj (by simp [hmp, hf]) hpisj (by rw [a2]; exact hslot)
    hdM.symm h₀ rfl hl₀ hd₀ hp₀ (ProvedCore.LevelFacts.oracle_le hle)
    (ProvedCore.LevelFacts.eqList_oracle hlev)
    (by rw [List.take_left' hmp, a4]; exact hpar o) hres rfl hrps (by rw [a2, a5]; exact hidx o)
  rw [a3, List.drop_left' hmp] at key
  exact key
end

theorem iotaResG (E : Env) (Γ : List Expr) (T : Expr) (margs : List Expr) (nP : Nat) (idx : List Expr) (r : Expr)
    (I : Name) (lsI : List Level) (rps ridx : List Expr) (h : PiRes T margs r)
    (he : Expr.mkAppN (.const I lsI) (rps ++ ridx) = r) (hn : rps.length = nP) (hq : QLG E Γ ridx idx) :
    ∃ (I : Name) (lsI : List Level) (rps ridx : List Expr),
      PiRes T margs (Expr.mkAppN (.const I lsI) (rps ++ ridx)) ∧ rps.length = nP ∧ QLG E Γ ridx idx :=
  ⟨I, lsI, rps, ridx, by rw [he]; exact h, hn, hq⟩

/-- `Red.iotaK`: the major as it stands, of type `tM`, which reduces to the family application `tM'`; the
constructor at that type's parameters, `F`, has a type equal to `tM'`. -/
theorem R.iotaK (E : Env) (Γ : List Expr) (c : Name) (us : List Level) (ps : List Name) (Tc : Expr)
    (nP nMot nMin nI : Nat) (rules : List RecRule) (pars mm idx : List Expr) (maj : Expr) (rl : RecRule)
    (tM tM' : Expr) (I : Name) (lsI : List Level) (targs : List Expr) (F tF rhs' e r : Expr)
    (hc : Look E c ⟨ps, Tc, .recursor nP nMot nMin nI rules⟩) (hl : us.length = ps.length) (hP : pars.length = nP)
    (hM : mm.length = nMot + nMin) (hI : idx.length = nI) (hpis : Tc.hasPis (nP + nMot + nMin + nI + 1) = true)
    (hrl : ∃ i : Nat, rules[i]? = some rl) (hk : rl.k = true) (hinf : J E Γ maj tM) (hred : R E Γ tM tM')
    (htM : Expr.mkAppN (.const I lsI) targs = tM') (hF : Expr.mkAppN (.const rl.ctor lsI) (targs.take nP) = F)
    (hinfF : J E Γ F tF) (hq : Q E Γ tF tM') (hrhs : InstLEq ps us rl.rhs rhs')
    (he : Expr.mkAppN (.const c us) (pars ++ (mm ++ (idx ++ [maj]))) = e)
    (hr : Expr.mkAppN rhs' (pars ++ mm) = r) : R E Γ e r := by
  subst he hr htM hF
  unfold InstLEq at hrhs
  subst hrhs
  intro o
  obtain ⟨i, hi⟩ := hrl
  have a1 := args_getD pars mm idx maj (.bvar 0) nP (nMot + nMin) nI hP hM hI
  have a3 := args_take_mm pars mm idx maj nP (nMot + nMin) hP hM
  rw [← Nat.add_assoc] at a1 a3
  have key := @Red.iotaK o E Γ c us _ nP nMot nMin nI rules (pars ++ (mm ++ (idx ++ [maj]))) rl tM I lsI targs tF
    hc rfl hl (by simp [hP, hM, hI]; omega) hpis (List.mem_of_getElem? hi) hk (by rw [a1]; exact hinf o) (hred o)
    (hinfF o) (hq o)
  rw [a3] at key
  exact key

end KernelAcceptance
