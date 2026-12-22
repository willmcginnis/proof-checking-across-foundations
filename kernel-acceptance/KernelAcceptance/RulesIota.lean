/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance.
-/
import KernelAcceptance.Rules

/-!
# ι in the form the producer uses

`Red.iotaStrict` and `Red.iotaSlot` with the recursor's arguments split into parameters, motives and
minors, indices and major, and each computed premise an equation or a small certificate built step by
step. Both give a `C` (every context), so their comparisons are asked in every context.
-/

namespace KernelAcceptance

open Fragment

/-- `piResidual T as = some r`. -/
def PiRes (T : Expr) (as : List Expr) (r : Expr) : Prop := Expr.piResidual T as = some r
theorem PiRes.nil (T : Expr) : PiRes T [] T := rfl
theorem PiRes.cons (A B a B' : Expr) (as : List Expr) (r : Expr) (h : InstEq B a 0 B') (h' : PiRes B' as r) :
    PiRes (.pi A B) (a :: as) r := by
  unfold InstEq at h; subst h; exact h'

/-- Pairwise `DefEq`, at every oracle and in every context. -/
def QL (E : Env) (as bs : List Expr) : Prop :=
  ∀ (Γ : List Expr) (o : LevelOracle), ∀ p ∈ as.zip bs, @DefEq o E Γ p.1 p.2
theorem QL.nil (E : Env) : QL E [] [] := fun _ _ p hp => by simp at hp
theorem QL.cons (E : Env) (a b : Expr) (as bs : List Expr) (h : ∀ Γ, Q E Γ a b) (hs : QL E as bs) :
    QL E (a :: as) (b :: bs) := by
  intro Γ o p hp
  rw [List.zip_cons_cons, List.mem_cons] at hp
  rcases hp with rfl | hp
  · exact h Γ o
  · exact hs Γ o p hp
theorem QL.same (E : Env) (as : List Expr) : QL E as as := by
  intro Γ o p hp
  have : p.1 = p.2 := by
    induction as with
    | nil => simp at hp
    | cons a as ih =>
      rw [List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · rfl
      · exact ih hp
  rw [this]; exact .refl

/-- The constructor's telescope certificate of `Red.iotaSlot`. -/
def Tele (E : Env) (Γ : List Expr) (T : Expr) (as : List Expr) : Prop :=
  ∃ doms tys : List Expr, Expr.piDomains T as = some doms ∧ tys.length = doms.length ∧
    (∀ o : LevelOracle, ∀ p ∈ as.zip tys, @Infer o E Γ p.1 p.2) ∧
    (∀ o : LevelOracle, ∀ p ∈ tys.zip doms, @DefEq o E Γ p.1 p.2)
theorem Tele.nil (E : Env) (Γ : List Expr) (T : Expr) : Tele E Γ T [] :=
  ⟨[], [], by simp [Expr.piDomains], rfl, fun _ p hp => by simp at hp, fun _ p hp => by simp at hp⟩
theorem Tele.cons (E : Env) (Γ : List Expr) (A B a ta B' : Expr) (as : List Expr) (h : J E Γ a ta)
    (hd : Q E Γ ta A) (hB : InstEq B a 0 B') (hs : Tele E Γ B' as) : Tele E Γ (.pi A B) (a :: as) := by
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

section Lists
variable {α : Type} (pars mm idx : List α) (x d : α) (nP m nI : Nat)
theorem args_getD (h1 : pars.length = nP) (h2 : mm.length = m) (h3 : idx.length = nI) :
    (pars ++ (mm ++ (idx ++ [x]))).getD (nP + m + nI) d = x := by
  subst h1 h2 h3
  rw [← List.append_assoc, ← List.append_assoc, List.getD_eq_getElem?_getD]
  have hl : (pars ++ mm ++ idx).length = pars.length + mm.length + idx.length := by simp [Nat.add_assoc]
  rw [← hl, List.getElem?_append_right (Nat.le_refl _)]
  simp
theorem args_take_all (h1 : pars.length = nP) (h2 : mm.length = m) (h3 : idx.length = nI) :
    (pars ++ (mm ++ (idx ++ [x]))).take (nP + m + nI) = pars ++ (mm ++ idx) := by
  subst h1 h2 h3
  have : pars ++ (mm ++ (idx ++ [x])) = (pars ++ (mm ++ idx)) ++ [x] := by simp [List.append_assoc]
  rw [this]
  exact List.take_left' (by simp [Nat.add_assoc])
theorem args_take_mm (h1 : pars.length = nP) (h2 : mm.length = m) :
    (pars ++ (mm ++ (idx ++ [x]))).take (nP + m) = pars ++ mm := by
  subst h1 h2
  rw [← List.append_assoc]
  exact List.take_left' (by simp)
theorem args_take_pars (h1 : pars.length = nP) : (pars ++ (mm ++ (idx ++ [x]))).take nP = pars :=
  List.take_left' h1
theorem args_drop_idx (h1 : pars.length = nP) (h2 : mm.length = m) : (pars ++ (mm ++ idx)).drop (nP + m) = idx := by
  subst h1 h2
  rw [← List.append_assoc]
  exact List.drop_left' (by simp)
end Lists

/-- What both rules ask before their case: the recursor, its rule, the major's reduct and the three
comparisons. -/
structure IotaPre (E : Env) (c : Name) (us : List Level) (ps : List Name) (Tc : Expr)
    (nP nMot nMin nI : Nat) (rules : List RecRule) (pars mm idx : List Expr) (maj : Expr)
    (cj : Name) (usj : List Level) (psj : List Name) (Tj : Expr) (kj : ConstKind)
    (mpars fields : List Expr) (rl : RecRule) (Tc' dM bM Tj' : Expr) : Prop where
  hc : Look E c ⟨ps, Tc, .recursor nP nMot nMin nI rules⟩
  hl : us.length = ps.length
  hP : pars.length = nP
  hM : mm.length = nMot + nMin
  hI : idx.length = nI
  hpis : Tc.hasPis (nP + nMot + nMin + nI + 1) = true
  hred : C E maj (Expr.mkAppN (.const cj usj) (mpars ++ fields))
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
  hpar : QL E mpars pars
  hTj : InstLEq psj usj Tj Tj'
  hres : ∃ (I : Name) (lsI : List Level) (rps ridx : List Expr),
    PiRes Tj' (mpars ++ fields) (Expr.mkAppN (.const I lsI) (rps ++ ridx)) ∧ rps.length = nP ∧ QL E ridx idx

section
variable {E : Env} {c : Name} {us : List Level} {ps : List Name} {Tc : Expr} {nP nMot nMin nI : Nat}
  {rules : List RecRule} {pars mm idx : List Expr} {maj : Expr} {cj : Name} {usj : List Level}
  {psj : List Name} {Tj : Expr} {kj : ConstKind} {mpars fields : List Expr} {rl : RecRule}
  {Tc' dM bM Tj' : Expr}

/-- `Red.iotaSlot`: the constructor's arguments fit its telescope. -/
theorem C.iotaSlot (p : IotaPre E c us ps Tc nP nMot nMin nI rules pars mm idx maj cj usj psj Tj kj mpars
      fields rl Tc' dM bM Tj')
    (hs : ∀ Γ, Tele E Γ Tj' (mpars ++ fields)) (rhs' e r : Expr) (hrhs : InstLEq ps us rl.rhs rhs')
    (he : Expr.mkAppN (.const c us) (pars ++ (mm ++ (idx ++ [maj]))) = e)
    (hr : Expr.mkAppN rhs' ((pars ++ mm) ++ fields) = r) : C E e r := by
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
  have key := @Red.iotaSlot o E Γ c us _ nP nMot nMin nI rules (pars ++ (mm ++ (idx ++ [maj]))) _ cj usj _
    (mpars ++ fields) rl dM bM doms tys _ I lsI rps ridx hc rfl hl
    (by simp [hP, hM, hI]; omega) hpis (by rw [a1]; exact hred Γ o) rfl
    (List.mem_of_getElem? hi) hctor hinst hcj hlj (by simp [hmp, hf]) hpisj (by rw [a2]; exact hslot)
    h1 h2 (h3 o) (h4 o) (ProvedCore.LevelFacts.eqList_oracle hlev)
    (by rw [List.take_left' hmp, a4]; exact hpar Γ o) hres rfl hrps (by rw [a2, a5]; exact hidx Γ o)
  rw [a3, List.drop_left' hmp] at key
  exact key

/-- `Red.iotaStrict`: the major's domain is a stored family that is never a proposition. -/
theorem C.iotaStrict (p : IotaPre E c us ps Tc nP nMot nMin nI rules pars mm idx maj cj usj psj Tj kj mpars
      fields rl Tc' dM bM Tj')
    (I₀ : Name) (ls₀ : List Level) (dargs : List Expr) (ps₀ : List Name) (T₀ : Expr) (nP₀ nI₀ : Nat)
    (cs₀ : List Name) (S₀ : IndSpec) (hdM : Expr.mkAppN (.const I₀ ls₀) dargs = dM)
    (h₀ : Look E I₀ ⟨ps₀, T₀, .induct nP₀ nI₀ cs₀ S₀⟩) (hl₀ : ls₀.length = ps₀.length)
    (hd₀ : dargs.length = nP₀ + nI₀) (hp₀ : T₀.hasPis (nP₀ + nI₀) = true)
    (hle : ProvedCore.Level.le (.succ .zero) (S₀.sort.subst ps₀ ls₀) = true)
    (rhs' e r : Expr) (hrhs : InstLEq ps us rl.rhs rhs')
    (he : Expr.mkAppN (.const c us) (pars ++ (mm ++ (idx ++ [maj]))) = e)
    (hr : Expr.mkAppN rhs' ((pars ++ mm) ++ fields) = r) : C E e r := by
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
  have key := @Red.iotaStrict o E Γ c us _ nP nMot nMin nI rules (pars ++ (mm ++ (idx ++ [maj]))) _ cj usj _
    (mpars ++ fields) rl dM bM I₀ ls₀ dargs _ nP₀ nI₀ cs₀ S₀ _ I lsI rps ridx hc rfl hl
    (by simp [hP, hM, hI]; omega) hpis (by rw [a1]; exact hred Γ o) rfl
    (List.mem_of_getElem? hi) hctor hinst hcj hlj (by simp [hmp, hf]) hpisj (by rw [a2]; exact hslot)
    hdM.symm h₀ rfl hl₀ hd₀ hp₀ (ProvedCore.LevelFacts.oracle_le hle)
    (ProvedCore.LevelFacts.eqList_oracle hlev)
    (by rw [List.take_left' hmp, a4]; exact hpar Γ o) hres rfl hrps (by rw [a2, a5]; exact hidx Γ o)
  rw [a3, List.drop_left' hmp] at key
  exact key
end


theorem iotaRule (rules : List RecRule) (i : Nat) (rl : RecRule) (h : rules[i]? = some rl) :
    ∃ i : Nat, rules[i]? = some rl := ⟨i, h⟩
theorem iotaRes (E : Env) (T : Expr) (margs : List Expr) (nP : Nat) (idx : List Expr) (r : Expr) (I : Name)
    (lsI : List Level) (rps ridx : List Expr) (h : PiRes T margs r)
    (he : Expr.mkAppN (.const I lsI) (rps ++ ridx) = r) (hn : rps.length = nP) (hq : QL E ridx idx) :
    ∃ (I : Name) (lsI : List Level) (rps ridx : List Expr),
      PiRes T margs (Expr.mkAppN (.const I lsI) (rps ++ ridx)) ∧ rps.length = nP ∧ QL E ridx idx :=
  ⟨I, lsI, rps, ridx, by rw [he]; exact h, hn, hq⟩

end KernelAcceptance
