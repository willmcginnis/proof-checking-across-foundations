/-
SPDX-License-Identifier: Apache-2.0
Changed copy, by way of zf-stages/ZfStages/IndSem.lean, of con-leche's whitepaper/Fragment/IndSem.lean (github.com/leanprover/con-leche at 4d39834,
Apache License 2.0). Part of finite-tower 0.4.0.
-/
import FiniteTower.Model.IndCommon
import FiniteTower.Model.Lfp
import FiniteTower.Model.Hygiene
import Fragment.IndSem

/-!
# The model of an inductive block: the family

What the type former and the constructors of a plain block (`IndSpec`, `Decl.lean`) denote, and the laws about it that are pure set theory: no
derivation, no environment. Everything here is at a fixed list of levels `ls` for the block's parameters and at fixed parameter values `ps`.

**The operator.** A *family* is a function `W : List V → V` from index values (innermost first) to sets, its fibres. The block's operator `famOp`
says of a family `W`, index values `is` and a value `x` that `x` is a **constructor instance** over `W` at `is` (`Inst`): the constructor value
`ctorVal j fs`, which is the tagged tuple of its fields above a proposition and the point at one, of a field list `fs` that *fits* constructor `j`
relative to `W` (`FitsFields`). An *ordinary* field ranges over its domain; a *reflexive* one over the function space over its telescope into the
fibres of `W`, which with an empty telescope is the fibre itself.

**The family** `Fam` is the least fixed point of the operator inside the set theory (`lfpFamSet`, `Lfp.lean`). It holds every instance over it
because there is a **closed family in the universe** (`closedFam`), and here sizes matter:

* at a proposition the constant family `{pt}` is closed, whatever the fields are;
* above one, in level `n`, the law `carrier` gives one member `Y` of `univ n` that includes every member of `univ n` and is closed under tuples
  and tags. An ordinary field's domain is a member of `univ n`, so its values are in `Y`. A reflexive field's telescope lies in levels strictly
  below `n` (`DomsBounded`), so its function space into the fibres is a member of `univ n` (`piCtx_mem_univ`), and its values are in `Y` too.
  So the constant family `Y` is closed.

con-leche bounds the operator by its accessibility, along well-founded trees, and asks only that the telescopes lie in level `n`; that is the
strength of its universes, and the tower does not have it.

`DomsBounded` is what the installation derives from the checker's sorts for the fields, read in a model in which the former denotes the one-fibre
family (`oneSet`); `domsBounded_of_fam` carries it to every family, because no field reads an earlier recursive one (`NoRecDep`).
-/

namespace FiniteTower
open Fragment
open TowerLib TowerIndLib

universe u

variable {V : Type u} [TowerIndLib V]

/-! ## η over a context, and re-typing a member of a function space -/

/-- A member of a function space over a context whose body is a type is the
abstraction of its applications (η, iterated). -/
theorem lamCtx_eta (M : Name → List Nat → V) (φ : Name → Nat) {ρ : Nat → V} :
    ∀ {Γ : List Expr} {G : (Nat → V) → V} {f : V}, f ∈ˢ piCtx M φ ρ Γ G →
      (Γ ≠ [] → ∀ ws, FitsVals M φ ρ Γ ws → IsTy (G (consList ws ρ))) →
      lamCtx M φ ρ Γ (fun ρ' => appList f (readEnv Γ.length ρ').reverse) = f
  | [], _, f, _, _ => rfl
  | A :: Γ, G, f, hf, hG => by
    rw [piCtx_cons] at hf
    rw [lamCtx_cons]
    refine Eq.trans ?_ (lamCtx_eta M φ hf fun _ _ _ => IsTy_piV)
    refine lamCtx_congr M φ fun ys hys => ?_
    have hl := FitsVals_length M φ hys
    rw [readEnv_consList hl]
    have hmem := appList_mem_of_piCtx M φ hf hys
    rw [← lamV_eta hmem fun x hx =>
      hG (List.cons_ne_nil A Γ) (x :: ys) ((FitsVals_cons M φ ρ A Γ x ys).symm ▸ ⟨hys, hx⟩)]
    refine lamV_congr fun x _ => ?_
    rw [show cons x (consList ys ρ) = consList (x :: ys) ρ from rfl, List.length_cons,
      readEnv_consList (by simp [hl]), List.reverse_cons, appList_append, appList_cons, appList_nil]

/-- A product of inhabited truth values is inhabited by the point, even over large domains. -/
theorem family_piCtx_one (M : Name → List Nat → V) (φ : Name → Nat) {ρ : Nat → V}
    {Γ : List Expr} {G : (Nat → V) → V}
    (h : ∀ ys, FitsVals M φ ρ Γ ys → G (consList ys ρ) = one) :
    piCtx M φ ρ Γ G = one := by
  induction Γ generalizing G with
  | nil => exact h [] trivial
  | cons A Γ ih =>
    rw [piCtx_cons]
    refine ih fun ys hys => ?_
    have hx : ∀ x, x ∈ˢ interp M φ (consList ys ρ) A → G (cons x (consList ys ρ)) = one :=
      fun x hx => h (x :: ys) ⟨hys, hx⟩
    unfold piV
    rw [propB_eq_true.mpr (fun x hmem => by rw [hx x hmem]; exact one_mem_univ_zero), piR_true]
    exact eq_one_of_mem_univ_zero (truthVal_mem_univ_zero _) (pt_mem_truthVal hx)

/-- **Re-typing**: a member of a function space over a context whose applications at every fitting argument list land in other fibres is a member
of the function space into those fibres, both bodies types, if the context's domains are small or the new fibres are truth values. -/
theorem piCtx_retype (M : Name → List Nat → V) (φ : Name → Nat) {ρ : Nat → V}
    {Γ : List Expr} {G G' : (Nat → V) → V} {f : V}
    (hsm : CtxSmall M φ ρ Γ ∨ ∀ ys, FitsVals M φ ρ Γ ys → G' (consList ys ρ) ∈ˢ (univ 0 : V))
    (hf : f ∈ˢ piCtx M φ ρ Γ G)
    (hG : Γ ≠ [] → ∀ ys, FitsVals M φ ρ Γ ys → IsTy (G (consList ys ρ)))
    (h : ∀ ys, FitsVals M φ ρ Γ ys → appList f ys.reverse ∈ˢ G' (consList ys ρ))
    (hG' : Γ ≠ [] → ∀ ys, FitsVals M φ ρ Γ ys → IsTy (G' (consList ys ρ))) :
    f ∈ˢ piCtx M φ ρ Γ G' := by
  rcases hsm with hsm | hprop
  · cases Γ with
    | nil => exact h [] trivial
    | cons A Γ =>
      rw [← lamCtx_eta M φ hf hG]
      refine lamCtx_mem_piCtx M φ hsm (fun ys hys => ?_) (hG' (List.cons_ne_nil A Γ))
      rw [readEnv_consList (FitsVals_length M φ hys)]
      exact h ys hys
  · rw [family_piCtx_one M φ (fun ys hys => eq_one_of_mem_univ_zero (hprop ys hys) (h ys hys)),
      ← lamCtx_eta M φ hf hG]
    refine mem_one.mpr (lamCtx_eq_pt M φ fun ys hys => ?_)
    rw [readEnv_consList (FitsVals_length M φ hys)]
    exact eq_pt_of_mem_univ_zero (hprop ys hys) (h ys hys)

namespace IndSpec
open Fragment.IndSpec

variable (S : IndSpec) (M : Name → List Nat → V) (ls : List Nat)

/-! ## Fields over a family -/

/-- **The set a field ranges over**, relative to a family `W` (index
values to sets), at parameters `ps` and the earlier field values `fs`
(innermost first): an ordinary field's domain; for a reflexive field
the function space over its telescope into the fibres of `W` at the field's
index expressions read under the telescope's values — the fibre
itself when the telescope is empty. A plain block has no container field, and the clause is empty. -/
noncomputable def fieldSet (W : List V → V) (ps fs : List V) : Field → V
  | .ordinary A => interp M (S.ψ ls) (consList fs (envP ps)) A
  | .reflexive tele es =>
    piCtx M (S.ψ ls) (consList fs (envP ps)) tele fun ρ' => IndSpec.reflBody S ls tele (W (IndSpec.idxVals S M ls ρ' es))
  | .container => empty

/-- A container field ranges over nothing. -/
theorem not_mem_container (W : List V → V) (ps fs : List V) (v : V) :
    ¬ v ∈ˢ IndSpec.fieldSet S M ls W ps fs .container := not_mem_empty v

/-- **Field values fitting a constructor's fields** (both innermost
first) relative to a family: each value a member of its field's set
at the earlier values.  Con-leche: `SpineFit` at the hole frame. -/
def FitsFields (W : List V → V) (ps : List V) : List Field → List V → Prop
  | [], [] => True
  | f :: fs, v :: vs => FitsFields W ps fs vs ∧ v ∈ˢ IndSpec.fieldSet S M ls W ps vs f
  | _, _ => False

theorem FitsFields_length {W : List V → V} {ps : List V} :
    ∀ {fields : List Field} {fs : List V}, IndSpec.FitsFields S M ls W ps fields fs → fs.length = fields.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [FitsFields_length h.1]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-- Each field of a fitting list is a member of its set at the
earlier fields. -/
theorem FitsFields_get {W : List V → V} {ps : List V} :
    ∀ {fields : List Field} {fs : List V}, IndSpec.FitsFields S M ls W ps fields fs →
      ∀ {k : Nat} {f : Field}, fields[fields.length - 1 - k]? = some f → k < fields.length →
        fieldVal fs k ∈ˢ IndSpec.fieldSet S M ls W ps (earlier fs k) f
  | [], [], _, k, _, _, hk => by simp at hk
  | f' :: fields, v :: fs, hf, k, f, h, hk => by
    have hlen := IndSpec.FitsFields_length S M ls hf.1
    by_cases hkl : k = fields.length
    · subst hkl
      simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_self, List.getElem?_cons_zero,
        Option.some.injEq] at h
      subst h
      simp only [fieldVal, earlier, List.length_cons, hlen, Nat.add_sub_cancel, Nat.sub_self,
        List.getD_cons_zero]
      rw [show fields.length + 1 - fields.length = 1 by omega, List.drop_succ_cons, List.drop_zero]
      exact hf.2
    · have hk' : k < fields.length := by simp at hk; omega
      have : fields.length + 1 - 1 - k = (fields.length - 1 - k) + 1 := by omega
      simp only [List.length_cons, this, List.getElem?_cons_succ] at h
      rw [fieldVal_cons (by omega), earlier_cons (by omega)]
      exact FitsFields_get hf.1 h hk'
  | [], _ :: _, hf, _, _, _, _ => hf.elim
  | _ :: _, [], hf, _, _, _, _ => hf.elim

/-- The earlier fields of a fitting list fit the earlier fields. -/
theorem FitsFields_earlier {W : List V → V} {ps : List V} :
    ∀ {fields : List Field} {fs : List V}, IndSpec.FitsFields S M ls W ps fields fs →
      ∀ k, k ≤ fields.length →
        IndSpec.FitsFields S M ls W ps (fields.drop (fields.length - k)) (earlier fs k)
  | [], [], _, _, _ => by simp [earlier, FitsFields]
  | f' :: fields, v :: fs, hf, k, hk => by
    have hlen := IndSpec.FitsFields_length S M ls hf.1
    by_cases hkl : k = fields.length + 1
    · subst hkl
      simp only [earlier, List.length_cons, hlen, Nat.sub_self, List.drop_zero]
      exact hf
    · have hk' : k ≤ fields.length := by simp at hk; omega
      rw [earlier_cons (by omega), List.length_cons,
        show fields.length + 1 - k = (fields.length - k) + 1 by omega, List.drop_succ_cons]
      exact FitsFields_earlier hf.1 k hk'
  | [], _ :: _, hf, _, _ => hf.elim
  | _ :: _, [], hf, _, _ => hf.elim

/-- **A reflexive field's value, applied**: at arguments fitting the telescope it lands in the family's fibre at the
field's index expressions there. -/
theorem app_mem_of_reflexive {W : List V → V} {ps fs : List V} {tele es : List Expr}
    {v : V} (hv : v ∈ˢ IndSpec.fieldSet S M ls W ps fs (.reflexive tele es)) {ys : List V}
    (hys : FitsVals M (S.ψ ls) (consList fs (envP ps)) tele ys) :
    appList v ys.reverse ∈ˢ W (IndSpec.idxVals S M ls (consList ys (consList fs (envP ps))) es) := by
  simp only [fieldSet] at hv
  exact IndSpec.reflBody_sub S ls _ _ _
    (appList_mem_of_piCtx M (S.ψ ls) hv hys)

/-! ## The operator -/

/-- **A constructor instance over a family** at `is`: `x` is the
constructor value of fields fitting some constructor at `W`, with
`is` that constructor's index expressions read under the fields.
Con-leche: `HFits` with the injection, the right-hand side of
`LfpClause.fibre`. -/
def Inst (W : List V → V) (ps is : List V) (x : V) : Prop :=
  ∃ j c fs, S.ctors[j]? = some c ∧ IndSpec.FitsFields S M ls W ps c.fields fs ∧
    is = IndSpec.idxVals S M ls (consList fs (envP ps)) c.idx ∧ x = IndSpec.ctorVal S ls j fs

/-- **The block's operator** on families, a predicate: what it produces at `is` from `W` are the constructor instances
over `W` at `is`. -/
def famOp (ps : List V) (W : List V → V) (is : List V) (x : V) : Prop := IndSpec.Inst S M ls W ps is x

/-- A fibre of a family in the universe at a proposition is a truth
value. -/
theorem fibre_mem_univ_zero {W : List V → V} (hW : InUniv (S.u₀ ls) W) (hz : S.z ls = true) (is : List V) :
    W is ∈ˢ (univ 0 : V) := by
  have := hW is
  rwa [(S.z_iff ls).mp hz] at this

/-! ## The universe bound on the fields -/

/-- **The universe bound on the fields, at every family in the universe**: above a proposition, along any list fitting the fields before a
position relative to a family of members of the result universe, an ordinary field's domain is a member of the result universe, and every entry of
a reflexive field's telescope is, at every fitting prefix of the telescope, a member of a **strictly lower** universe. (con-leche: of the result
universe.) The installation derives it from the checker's sorts for the fields, read in a model in which the former denotes the one-fibre
family, whence every family by `domsBounded_of_fam`. -/
def DomsBounded (ps : List V) : Prop :=
  S.z ls = false → ∀ W, InUniv (S.u₀ ls) W → ∀ c ∈ S.ctors, ∀ k f,
    c.fields[c.fields.length - 1 - k]? = some f → k < c.fields.length →
    ∀ fs, IndSpec.FitsFields S M ls W ps (c.fields.drop (c.fields.length - k)) fs →
      match f with
      | .ordinary A => interp M (S.ψ ls) (consList fs (envP ps)) A ∈ˢ (univ (S.u₀ ls) : V)
      | .reflexive tele _ => ∀ t T, tele[t]? = some T → ∀ ys,
          FitsVals M (S.ψ ls) (consList fs (envP ps)) (tele.drop (t + 1)) ys →
          ∃ k, k < S.u₀ ls ∧ interp M (S.ψ ls) (consList ys (consList fs (envP ps))) T ∈ˢ (univ k : V)
      | .container => True

/-- **The telescopes of the reflexive fields are small**: at every list fitting the fields before a position relative to the block's own reading `W`,
each domain lies in the highest universe. Above a proposition this follows from `DomsBounded`; at one the domains may be large, and an inductive
hypothesis is an abstraction over them, so it is asked by itself. The installation reads it off the typing of the constructors. -/
def TelesSmall (W : List V → V) (ps : List V) : Prop :=
  ∀ c ∈ S.ctors, ∀ k tele es, c.fields[c.fields.length - 1 - k]? = some (.reflexive tele es) → k < c.fields.length →
    ∀ fs, IndSpec.FitsFields S M ls W ps (c.fields.drop (c.fields.length - k)) fs →
      CtxSmall M (S.ψ ls) (consList fs (envP ps)) tele

/-- Domains bounded strictly below a level of the tower are small enough for abstraction. -/
theorem family_ctxSmall {ρ : Nat → V} {Γ : List Expr} {n : Nat} (hbd : n ≤ top (V := V))
    (hdom : ∀ i A, Γ[i]? = some A → ∀ vs, FitsVals M (S.ψ ls) ρ (Γ.drop (i + 1)) vs →
      ∃ k, k < n ∧ interp M (S.ψ ls) (consList vs ρ) A ∈ˢ (univ k : V)) :
    CtxSmall M (S.ψ ls) ρ Γ := by
  induction Γ with
  | nil => trivial
  | cons A Γ ih =>
    refine ⟨ih (fun i B hB vs hvs => hdom (i + 1) B hB vs hvs), fun vs hvs => ?_⟩
    obtain ⟨k, hk, hA⟩ := hdom 0 A rfl vs hvs
    exact univ_mono (Nat.le_trans (Nat.le_of_lt hk) hbd) (Nat.le_refl _) hA

/-- Above a proposition the telescopes are small at every family in the universe. -/
theorem telesSmall_of_domsBounded {ps : List V} (hbd : S.u₀ ls ≤ top (V := V)) (hz : S.z ls = false) (hb : IndSpec.DomsBounded S M ls ps)
    {W : List V → V} (hW : InUniv (S.u₀ ls) W) : IndSpec.TelesSmall S M ls W ps := by
  intro c hc k tele es hf hk fs hfs
  exact IndSpec.family_ctxSmall S M ls hbd (hb hz W hW c hc k _ hf hk fs hfs)

/-! Class-free, so not copied: `u₀_ne_zero` is imported from the unchanged `Fragment.IndSem`. -/

/-! ### The bound reads the levels through the valuation only -/

theorem adm_congr_ls {ls' : List Nat} (h : S.ψ ls = S.ψ ls') : IndSpec.adm S ls = (IndSpec.adm S ls' : V → V) := by
  funext X
  have hz : S.z ls = S.z ls' := by unfold z u₀; rw [h]
  unfold adm
  rw [hz]

theorem fieldSet_congr_ls {ls' : List Nat} (h : S.ψ ls = S.ψ ls') (W : List V → V) (ps fs : List V) :
    ∀ f : Field, IndSpec.fieldSet S M ls W ps fs f = IndSpec.fieldSet S M ls' W ps fs f
  | .ordinary _ => by simp only [fieldSet, h]
  | .reflexive _ _ => by simp only [fieldSet, idxVals, reflBody, IndSpec.adm_congr_ls S ls h, h]
  | .container => rfl

theorem FitsFields_congr_ls {ls' : List Nat} (h : S.ψ ls = S.ψ ls') {W : List V → V} {ps : List V} :
    ∀ {fields : List Field} {fs : List V},
      IndSpec.FitsFields S M ls W ps fields fs ↔ IndSpec.FitsFields S M ls' W ps fields fs
  | [], [] => Iff.rfl
  | [], _ :: _ => Iff.rfl
  | _ :: _, [] => Iff.rfl
  | f :: fields, v :: fs => by
    show (_ ∧ _) ↔ (_ ∧ _)
    rw [FitsFields_congr_ls h (fields := fields) (fs := fs), IndSpec.fieldSet_congr_ls S M ls h W ps fs f]

/-- The universe bound on the fields depends on the levels only
through the block's valuation. -/
theorem DomsBounded_congr_ls {ls' : List Nat} (h : S.ψ ls = S.ψ ls') {ps : List V}
    (hd : IndSpec.DomsBounded S M ls ps) : IndSpec.DomsBounded S M ls' ps := by
  intro hz W hW c hc k f hf hk fs hfs
  have hz' : S.z ls = false := by unfold z u₀; rw [h]; exact hz
  have hW' : InUniv (S.u₀ ls) W := by
    show InUniv (S.sort.eval (S.ψ ls)) W
    rw [h]; exact hW
  have := hd hz' W hW' c hc k f hf hk fs ((IndSpec.FitsFields_congr_ls S M ls h).mpr hfs)
  cases f with
  | ordinary A =>
    unfold u₀ at this ⊢
    rw [h] at this
    exact this
  | reflexive tele es =>
    intro t T hT ys hys
    rw [← h] at hys
    have := this t T hT ys hys
    unfold u₀ at this ⊢
    rw [h] at this
    exact this
  | container => trivial

/-! ## The one-fibre family: reading the fields off the family

No field reads an earlier recursive field (`NoRecDep`), so the ordinary domains met along an instance of any family
are those met along an instance of a **constant family** (`constFam Y`) at the same ordinary values, with the
recursive values replaced by a canonical member of the field's set there (a member `y` of `Y` abstracted over the
telescope; `toFam`). At the **one-fibre set** (`oneSet`: `{pt}` at a proposition, a singleton of a tagged value above
it, a type either way, so the former may denote it in a model) this is how the universe bound on the fields at every
family follows from the bound at that one family (`domsBounded_of_fam`). -/

/-! Class-free, so not copied: `constFam` is imported from the unchanged `Fragment.IndSem`. -/

/-- **The one-fibre set**: `{pt}` at a proposition; above it a
singleton of a tagged value — a type of the result universe either
way, with an admissible member (`oneVal`). The interface has no singleton, so it is separated from `univ 1`. -/
def oneSet : V := if S.z ls then one else sep (univ 1) fun x => x = tag 0 empty

/-- The one-fibre set's member. -/
def oneVal : V := if S.z ls then pt else tag 0 empty

/-- Every positive universe has a member that holds the tagged empty set. -/
theorem exists_mem_tag_empty {n : Nat} (hn : n ≠ 0) (hbd : n ≤ top (V := V)) : ∃ Y : V, Y ∈ˢ univ n ∧ tag 0 empty ∈ˢ Y := by
  obtain ⟨Y, hY, hsub, -, htag⟩ := carrier hn hbd
  have h0 : (univ 0 : V) ∈ˢ univ n :=
    univ_mono (Nat.pos_of_ne_zero hn) hbd (univ_mem_succ (Nat.pos_of_ne_zero top_ne_zero))
  exact ⟨Y, hY, htag _ _ (hsub _ h0 _ (empty_mem_univ (Nat.zero_le _)))⟩

/-- The members of the one-fibre set, above a proposition. -/
theorem mem_oneSet (hz : S.z ls = false) {x : V} : x ∈ˢ (IndSpec.oneSet S ls : V) ↔ x = tag 0 empty := by
  unfold oneSet
  simp only [hz, Bool.false_eq_true, ite_false]
  rw [mem_sep]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have hbd : 1 ≤ top (V := V) := Nat.pos_of_ne_zero top_ne_zero
  obtain ⟨Y, hY, ht⟩ := IndSpec.exists_mem_tag_empty (V := V) Nat.one_ne_zero hbd
  rw [h]; exact univ_trans Nat.one_ne_zero hbd hY ht

theorem oneVal_mem_adm : (IndSpec.oneVal S ls : V) ∈ˢ IndSpec.adm S ls (IndSpec.oneSet S ls) := by
  rw [mem_adm]
  cases hz : S.z ls with
  | false =>
    have ho : (IndSpec.oneVal S ls : V) = tag 0 empty := by
      unfold oneVal; rw [hz]; rfl
    rw [ho]
    exact ⟨(IndSpec.mem_oneSet S ls hz).mpr rfl, fun _ => ⟨tag_ne_pt, tag_not_mem_pt⟩⟩
  | true =>
    have ho : (IndSpec.oneVal S ls : V) = pt := by unfold oneVal; rw [hz]; rfl
    have hs : (IndSpec.oneSet S ls : V) = one := by unfold oneSet; rw [hz]; rfl
    rw [ho, hs]
    exact ⟨mem_one.mpr rfl, fun h => nomatch h⟩

theorem oneVal_mem : (IndSpec.oneVal S ls : V) ∈ˢ IndSpec.oneSet S ls := IndSpec.adm_sub S ls _ _ (IndSpec.oneVal_mem_adm S ls)

theorem oneSet_zero (hz : S.z ls = true) : (IndSpec.oneSet S ls : V) ∈ˢ (univ 0 : V) := by
  unfold oneSet; simp only [hz, ite_true]; exact one_mem_univ_zero

/-- **The one-fibre set is a type** of the result universe. -/
theorem oneSet_mem_typeU (hbd : S.u₀ ls ≤ top (V := V)) : (IndSpec.oneSet S ls : V) ∈ˢ (typeU (S.u₀ ls) : V) := by
  cases hz : S.z ls with
  | true =>
    rw [(S.z_iff ls).mp hz, mem_typeU_zero]; exact IndSpec.oneSet_zero S ls hz
  | false =>
    have h0 := S.u₀_ne_zero ls hz
    rw [mem_typeU_pos h0]
    refine ⟨?_, Or.inr ⟨fun he => ?_, fun h => tag_ne_pt ((IndSpec.mem_oneSet S ls hz).mp h).symm⟩⟩
    · obtain ⟨Y, hY, ht⟩ := IndSpec.exists_mem_tag_empty (V := V) h0 hbd
      exact mem_univ_of_sub hbd hY fun x hx => by rw [(IndSpec.mem_oneSet S ls hz).mp hx]; exact ht
    · obtain ⟨z, hz'⟩ := exists_mem_pt (V := V)
      have h1 := hz'
      rw [← he] at h1
      rw [(IndSpec.mem_oneSet S ls hz).mp h1] at hz'
      exact tag_not_mem_pt hz'

/-- The one-fibre set is admissible. -/
theorem adm_oneSet : IndSpec.adm S ls (IndSpec.oneSet S ls : V) = IndSpec.oneSet S ls := by
  cases hz : S.z ls with
  | true => exact IndSpec.adm_true S ls hz _
  | false =>
    refine IndSpec.adm_eq_self S ls fun x hx => ?_
    rw [(IndSpec.mem_oneSet S ls hz).mp hx]
    exact ⟨tag_ne_pt, tag_not_mem_pt⟩

theorem oneSet_mem_univ (hbd : S.u₀ ls ≤ top (V := V)) : (IndSpec.oneSet S ls : V) ∈ˢ (univ (S.u₀ ls) : V) :=
  mem_univ_of_mem_typeU (IndSpec.oneSet_mem_typeU S ls hbd)

/-- An instance's values with every recursive value replaced by the
constant family `Y`'s canonical member of its field's set (the value
`y` abstracted over the telescope). -/
noncomputable def toFam (Y y : V) (ps : List V) : List Field → List V → List V
  | f :: fields, v :: vs =>
    (match f with
      | .reflexive tele _ =>
        lamCtx M (S.ψ ls) (consList (toFam Y y ps fields vs) (envP ps)) tele fun _ => y
      | _ => v) :: toFam Y y ps fields vs
  | _, vs => vs

/-- The replaced values agree with the values at every non-recursive
position. -/
theorem consList_toFam_eq (Y y : V) (ps : List V) (ρ : Nat → V) :
    ∀ (fields : List Field) (fs : List V) (i : Nat),
      (∀ f, fields[i]? = some f → f.isRec = false) →
      consList (IndSpec.toFam S M ls Y y ps fields fs) ρ i = consList fs ρ i
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | f :: _, _ :: _, 0, h => by
    have := h f rfl
    cases f with
    | ordinary _ => rfl
    | reflexive _ _ => simp [Field.isRec] at this
    | container => simp [Field.isRec] at this
  | _ :: fields, _ :: fs, i + 1, h => by
    simp only [toFam, consList_cons, cons_succ]
    exact consList_toFam_eq Y y ps ρ fields fs i fun f' hf' => h f' hf'

/-- An expression that reads no recursive earlier field reads alike
under the values and under the replaced values (`d` own binders on
top). -/
theorem interp_toFam (Y y : V) (ps : List V) {fields : List Field} {fs ys : List V} {d : Nat}
    (ρ : Nat → V)
    (e : Expr) (hy : ys.length = d)
    (h : ∀ i f, fields[i]? = some f → f.isRec = true → e.usesVar (d + i) = false) :
    interp M (S.ψ ls) (consList ys (consList (IndSpec.toFam S M ls Y y ps fields fs) ρ)) e
      = interp M (S.ψ ls) (consList ys (consList fs ρ)) e := by
  apply interp_usesVar
  intro j hj
  by_cases hjd : j < d
  · rw [consList_lt (by omega), consList_lt (by omega)]
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + d := ⟨j - d, by omega⟩
    rw [← hy, consList_ge, consList_ge]
    apply IndSpec.consList_toFam_eq S M ls Y y
    intro f hf
    cases hr : f.isRec with
    | false => rfl
    | true =>
      exfalso
      have := h i f hf hr
      rw [Nat.add_comm] at hj
      simp [this] at hj

/-! Class-free, so not copied: `ListNoRecDep`, `ListNoRecDep.tail`, `ListNoRecDep.head` and
`noRecDep_drop` are imported from the unchanged `Fragment.IndSem` (bounded-fragment's design, § 5.2). -/

/-- **A fitting list fits a constant family once its recursive values are replaced**: the family `Y` inhabited by an admissible `y`, a truth value
at a proposition, if the telescopes of the recursive fields are small along the lists that fit the constant family. -/
theorem FitsFields_toFam {ps : List V} {W : List V → V} {Y y : V} (hy : y ∈ˢ IndSpec.adm S ls Y)
    (hY0 : S.z ls = true → Y ∈ˢ (univ 0 : V)) {L : List Field} {fs : List V} (hnr : ListNoRecDep L)
    (hsm : ∀ k tele es, L[L.length - 1 - k]? = some (.reflexive tele es) → k < L.length →
      ∀ fs', IndSpec.FitsFields S M ls (constFam Y) ps (L.drop (L.length - k)) fs' → CtxSmall M (S.ψ ls) (consList fs' (envP ps)) tele)
    (hf : IndSpec.FitsFields S M ls W ps L fs) :
    IndSpec.FitsFields S M ls (constFam Y) ps L (IndSpec.toFam S M ls Y y ps L fs) := by
  induction L generalizing fs with
  | nil => cases fs with
    | nil => trivial
    | cons => exact hf.elim
  | cons f L ih =>
    cases fs with
    | nil => exact hf.elim
    | cons v fs =>
      have htail := ih hnr.tail (fun k tele es hk hkl fs' hfs' => by
        refine hsm k tele es ?_ (by simp; omega) fs' ?_
        · rw [show (f :: L).length - 1 - k = (L.length - 1 - k) + 1 by simp; omega]
          simpa using hk
        · rw [show (f :: L).length - k = (L.length - k) + 1 by simp; omega, List.drop_succ_cons]
          exact hfs') hf.1
      refine ⟨htail, ?_⟩
      have hhead := hnr.head
      cases f with
      | ordinary A =>
        show v ∈ˢ interp M (S.ψ ls) (consList (IndSpec.toFam S M ls Y y ps L fs) (envP ps)) A
        have := IndSpec.interp_toFam S M ls Y y ps (fs := fs) (ys := []) (d := 0) (envP ps) A rfl
          fun i f' hf' hr => by simpa using hhead i f' hf' hr
        simp only [consList_nil] at this
        rw [this]
        exact hf.2
      | reflexive tele es =>
        have hsmall := hsm L.length tele es (by simp) (by simp) (IndSpec.toFam S M ls Y y ps L fs) (by
          rw [List.length_cons, show L.length + 1 - L.length = 1 by omega, List.drop_succ_cons, List.drop_zero]
          exact htail)
        show lamCtx M (S.ψ ls) _ tele (fun _ => y) ∈ˢ piCtx M (S.ψ ls) _ tele fun _ => IndSpec.reflBody S ls tele Y
        cases tele with
        | nil => exact IndSpec.adm_sub S ls _ _ hy
        | cons T tele =>
          refine lamCtx_mem_piCtx M _ hsmall (fun _ _ => ?_)
            fun _ _ => IndSpec.IsTy_reflBody S ls (List.cons_ne_nil T tele) hY0
          unfold reflBody
          rw [ite_eq_right (List.cons_ne_nil T tele)]
          exact hy
      | container => exact absurd hf.2 (IndSpec.not_mem_container S M ls W ps fs v)

/-- Fitting values still fit when the domains agree under every fitting prefix. -/
theorem family_fitsVals {ρ ρ' : Nat → V} {Γ : List Expr}
    (h : ∀ i A, Γ[i]? = some A → ∀ vs, FitsVals M (S.ψ ls) ρ (Γ.drop (i + 1)) vs →
      interp M (S.ψ ls) (consList vs ρ) A = interp M (S.ψ ls) (consList vs ρ') A)
    {ys : List V} (hys : FitsVals M (S.ψ ls) ρ Γ ys) : FitsVals M (S.ψ ls) ρ' Γ ys := by
  induction Γ generalizing ys with
  | nil => cases ys <;> exact hys
  | cons A Γ ih =>
    cases ys with
    | nil => exact hys.elim
    | cons y ys =>
      refine ⟨ih (fun i B hB vs hvs => h (i + 1) B hB vs hvs) hys.1, ?_⟩
      rw [← h 0 A rfl ys hys.1]
      exact hys.2

/-- **The universe bound on the fields, from one constant family**: no field reads an earlier recursive field, so the domains met along an instance
of any family are those met along the instance with its recursive values replaced (`toFam`), which fits the constant family `Y`. So the bound at
every family of the universe follows from the bound at `Y` alone, which the installation reads off the checker's typing in a model whose former is
that family. -/
theorem domsBounded_of_fam {ps : List V} (hbd : S.u₀ ls ≤ top (V := V)) (hnr : S.NoRecDep) {Y y : V} (hy : y ∈ˢ IndSpec.adm S ls Y)
    (h : S.z ls = false → ∀ c ∈ S.ctors, ∀ k f,
      c.fields[c.fields.length - 1 - k]? = some f → k < c.fields.length →
      ∀ fs, IndSpec.FitsFields S M ls (constFam Y) ps (c.fields.drop (c.fields.length - k)) fs →
      match f with
      | .ordinary A => interp M (S.ψ ls) (consList fs (envP ps)) A ∈ˢ (univ (S.u₀ ls) : V)
      | .reflexive tele _ => ∀ t T, tele[t]? = some T → ∀ ys,
          FitsVals M (S.ψ ls) (consList fs (envP ps)) (tele.drop (t + 1)) ys →
          ∃ k, k < S.u₀ ls ∧ interp M (S.ψ ls) (consList ys (consList fs (envP ps))) T ∈ˢ (univ k : V)
      | .container => True) :
    IndSpec.DomsBounded S M ls ps := by
  intro hz W hW c hc k f hf hk fs hfs
  have hnrL := S.noRecDep_drop hnr hc (c.fields.length - k)
  have hfs' := IndSpec.FitsFields_toFam S M ls hy (fun h => by rw [hz] at h; cases h) hnrL
    (fun j tele es hj hjk vs hvs => by
      rw [List.length_drop] at hj hjk hvs
      rw [List.getElem?_drop] at hj
      rw [List.drop_drop] at hvs
      rw [show c.fields.length - k + (c.fields.length - (c.fields.length - k) - 1 - j) =
        c.fields.length - 1 - j by omega] at hj
      rw [show c.fields.length - k + (c.fields.length - (c.fields.length - k) - j) =
        c.fields.length - j by omega] at hvs
      exact IndSpec.family_ctxSmall S M ls hbd (h hz c hc j _ hj (by omega) vs hvs)) hfs
  have hb := h hz c hc k f hf hk _ hfs'
  have hnrf : fieldNoRecDep (c.fields.drop (c.fields.length - k)) f := by
    have := hnr c hc _ _ hf
    rwa [show c.fields.length - 1 - k + 1 = c.fields.length - k by omega] at this
  cases f with
  | ordinary A =>
    have := IndSpec.interp_toFam S M ls Y y ps (fs := fs) (ys := []) (d := 0) (envP ps) A rfl
      fun i f' hf' hr => by simpa using hnrf i f' hf' hr
    simp only [consList_nil] at this
    simp only at hb ⊢
    rwa [← this]
  | reflexive tele es =>
    simp only at hb ⊢
    intro t T hT ys hys
    have ht : t < tele.length := (List.getElem?_eq_some_iff.mp hT).1
    -- the telescope's suffix reads alike under the values and the replaced values
    have hys' := IndSpec.family_fitsVals S M ls (Γ := tele.drop (t + 1))
      (ρ := consList fs (envP ps))
      (ρ' := consList (IndSpec.toFam S M ls Y y ps (c.fields.drop (c.fields.length - k)) fs) (envP ps))
      (fun i A hA vs hvs => by
        have hl := FitsVals_length M _ hvs
        rw [List.getElem?_drop] at hA
        have hd : vs.length = tele.length - 1 - (t + 1 + i) := by
          rw [hl, List.length_drop, List.length_drop]; omega
        rw [IndSpec.interp_toFam S M ls Y y ps (envP ps) A hd
          fun i' f' hf' hr => (hnrf i' f' hf' hr).1 (t + 1 + i) A hA]) hys
    have hd : ys.length = tele.length - 1 - t := by
      have := FitsVals_length M _ hys; rw [this, List.length_drop]; omega
    rw [← IndSpec.interp_toFam S M ls Y y ps (envP ps) T hd
      fun i' f' hf' hr => (hnrf i' f' hf' hr).1 t T hT]
    exact hb t T hT ys hys'
  | container => trivial

/-! ## The operator is monotone -/

/-- **A fitting list fits every family that holds its recursive values' applications**: the re-typing of each reflexive field's value. Above a
proposition the telescopes are small. -/
theorem FitsFields_retype {ps : List V} {W W' : List V → V}
    (hW : InUniv (S.u₀ ls) W) (hW' : InUniv (S.u₀ ls) W') {fields : List Field} {fs : List V}
    (hf : IndSpec.FitsFields S M ls W ps fields fs)
    (hsm : S.z ls = false → ∀ k tele es, fields[fields.length - 1 - k]? = some (.reflexive tele es) → k < fields.length →
      CtxSmall M (S.ψ ls) (consList (earlier fs k) (envP ps)) tele)
    (h : ∀ k tele es, fields[fields.length - 1 - k]? = some (.reflexive tele es) → k < fields.length →
      ∀ ys, FitsVals M (S.ψ ls) (consList (earlier fs k) (envP ps)) tele ys →
        appList (fieldVal fs k) ys.reverse ∈ˢ
          W' (IndSpec.idxVals S M ls (consList ys (consList (earlier fs k) (envP ps))) es)) :
    IndSpec.FitsFields S M ls W' ps fields fs := by
  induction fields generalizing fs with
  | nil => cases fs <;> exact hf
  | cons f fields ih =>
    cases fs with
    | nil => exact hf.elim
    | cons v fs =>
      have hlen := IndSpec.FitsFields_length S M ls hf.1
      have hpos : ∀ k, k < fields.length →
          (f :: fields).length - 1 - k = (fields.length - 1 - k) + 1 := by
        intro k hk
        simp only [List.length_cons]
        omega
      refine ⟨ih hf.1 (fun hz k tele es hk hkl => ?_) (fun k tele es hk hkl ys hys => ?_), ?_⟩
      · have := hsm hz k tele es (by rw [hpos k hkl]; simpa using hk) (by simp; omega)
        rwa [earlier_cons (by omega)] at this
      · have := h k tele es (by rw [hpos k hkl]; simpa using hk) (by simp; omega) ys
          (by rwa [earlier_cons (by omega)])
        rwa [fieldVal_cons (by omega), earlier_cons (by omega)] at this
      · cases f with
        | ordinary _ => exact hf.2
        | container => exact absurd hf.2 (IndSpec.not_mem_container S M ls W ps fs v)
        | reflexive tele es =>
          have hk := h fields.length tele es (by simp) (by simp)
          have hfv : fieldVal (v :: fs) fields.length = v := by
            simp [fieldVal, hlen]
          have hea : earlier (v :: fs) fields.length = fs := by
            simp only [earlier, List.length_cons, hlen]
            rw [show fields.length + 1 - fields.length = 1 by omega]; rfl
          rw [hfv, hea] at hk
          have hv := hf.2
          simp only [fieldSet] at hv ⊢
          refine piCtx_retype M _ ?_ hv
            (fun ht _ _ => IndSpec.IsTy_reflBody S ls ht fun hz => IndSpec.fibre_mem_univ_zero S ls hW hz _)
            (fun ys hys => IndSpec.mem_reflBody_of S ls (appList_mem_of_piCtx M _ hv hys) (hk ys hys))
            (fun ht _ _ => IndSpec.IsTy_reflBody S ls ht fun hz => IndSpec.fibre_mem_univ_zero S ls hW' hz _)
          cases hz : S.z ls with
          | false =>
            left
            have := hsm hz fields.length tele es (by simp) (by simp)
            rwa [hea] at this
          | true =>
            right
            intro ys _
            rw [IndSpec.reflBody_eq_self S ls tele (IndSpec.adm_true S ls hz _)]
            exact IndSpec.fibre_mem_univ_zero S ls hW' hz _

/-- **A fitting list fits at every larger family of the universe**: each reflexive field's applications lie in the smaller family's fibres. -/
theorem FitsFields_mono {ps : List V} (hbd : S.u₀ ls ≤ top (V := V)) (hb : IndSpec.DomsBounded S M ls ps) {W W' : List V → V}
    (hW : InUniv (S.u₀ ls) W) (hW' : InUniv (S.u₀ ls) W') (hle : FamLe W W')
    {c : CtorSpec} (hc : c ∈ S.ctors) {fs : List V} (hfit : IndSpec.FitsFields S M ls W ps c.fields fs) :
    IndSpec.FitsFields S M ls W' ps c.fields fs := by
  refine IndSpec.FitsFields_retype S M ls hW hW' hfit ?_ ?_
  · intro hz k tele es hf hk
    exact IndSpec.telesSmall_of_domsBounded S M ls hbd hz hb hW c hc k tele es hf hk _
      (IndSpec.FitsFields_earlier S M ls hfit k (Nat.le_of_lt hk))
  · intro k tele es hf hk ys hys
    exact hle _ _ (IndSpec.app_mem_of_reflexive S M ls (IndSpec.FitsFields_get S M ls hfit hf hk) hys)

/-- **The operator is monotone** on families in the result universe. (The restriction to the universe matters at a proposition: there a reflexive
field's set is a truth value, `{pt}` exactly when every fibre it reads is `{pt}`, and a fibre grown past `{pt}` would falsify it; in `univ 0` no
fibre grows past `{pt}`.) -/
theorem famOp_mono {ps : List V} (hbd : S.u₀ ls ≤ top (V := V)) (hb : IndSpec.DomsBounded S M ls ps) :
    MonoFam (S.u₀ ls) (IndSpec.famOp S M ls ps) := by
  rintro W W' hW hW' hle is x ⟨j, c, fs, hc, hfit, his, hx⟩
  exact ⟨j, c, fs, hc, IndSpec.FitsFields_mono S M ls hbd hb hW hW' hle (List.mem_of_getElem? hc) hfit, his, hx⟩

/-! ## A closed family -/

/-- **A field's set is small**: above a proposition, at a family of members of the result universe, the set that a field ranges over at a fitting
list of earlier values is a member of the result universe. -/
theorem fieldSet_mem_univ {ps : List V} (hz : S.z ls = false) (hbd : S.u₀ ls ≤ top (V := V)) (hb : IndSpec.DomsBounded S M ls ps) {W : List V → V}
    (hW : InUniv (S.u₀ ls) W) {c : CtorSpec} (hc : c ∈ S.ctors) {k : Nat} {f : Field}
    (hf : c.fields[c.fields.length - 1 - k]? = some f) (hk : k < c.fields.length) {fs : List V}
    (hfs : IndSpec.FitsFields S M ls W ps (c.fields.drop (c.fields.length - k)) fs) :
    IndSpec.fieldSet S M ls W ps fs f ∈ˢ (univ (S.u₀ ls) : V) := by
  have hdom := hb hz W hW c hc k f hf hk fs hfs
  cases f with
  | ordinary A => exact hdom
  | reflexive tele es =>
    simp only [fieldSet]
    exact piCtx_mem_univ M _ (S.u₀_ne_zero ls hz) hbd hdom fun _ _ =>
      IndSpec.reflBody_mem_univ S ls tele hbd (hW _)
  | container => exact empty_mem_univ hbd

/-- **A closed family in the universe**: at a proposition the family of truth values `{pt}` (`closedFam_zero`); above one, the constant family at
the level's `carrier`. -/
theorem closedFam {ps : List V} (hbd : S.u₀ ls ≤ top (V := V)) (hb : IndSpec.DomsBounded S M ls ps) :
    ∃ L, IsClosedFam (S.u₀ ls) (IndSpec.famOp S M ls ps) L := by
  cases hz : S.z ls with
  | true =>
    rw [(S.z_iff ls).mp hz]
    refine closedFam_zero ?_
    rintro W is x ⟨j, c, fs, -, -, -, rfl⟩
    simp [ctorVal, hz]
  | false =>
    obtain ⟨Y, hY, hsub, htup, htag⟩ := carrier (S.u₀_ne_zero ls hz) hbd
    refine ⟨constFam Y, fun _ => hY, ?_⟩
    rintro is x ⟨j, c, fs, hc, hfit, -, rfl⟩
    have hcm : c ∈ S.ctors := List.mem_of_getElem? hc
    have hlen := IndSpec.FitsFields_length S M ls hfit
    unfold ctorVal
    simp only [hz, Bool.false_eq_true, ite_false]
    refine htag _ _ (htup _ fun v hv => ?_)
    -- the value `v` of the field with `k` earlier fields
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem (List.mem_reverse.mp hv)
    obtain ⟨k, hk, hkp⟩ : ∃ k, k < c.fields.length ∧ c.fields.length - 1 - k = p :=
      ⟨c.fields.length - 1 - p, by omega, by omega⟩
    obtain ⟨f, hf⟩ : ∃ f, c.fields[c.fields.length - 1 - k]? = some f :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hget := IndSpec.FitsFields_get S M ls hfit hf hk
    have hfv : fieldVal fs k = fs[p] := by
      unfold fieldVal
      rw [show fs.length - 1 - k = p by omega]
      exact (List.getElem_eq_getD pt).symm
    rw [hfv] at hget
    have hfs := IndSpec.FitsFields_earlier S M ls hfit k (Nat.le_of_lt hk)
    have hfield := IndSpec.fieldSet_mem_univ S M ls hz hbd hb
      (W := constFam Y) (fun _ => hY) hcm hf hk hfs
    exact hsub _ hfield _ hget

/-! ## The family -/

/-- **The family**: the fibre at the index values `is` is the least
fixed point of the block's operator inside the set theory. -/
noncomputable def Fam (ps is : List V) : V := lfpFamSet (S.u₀ ls) (IndSpec.famOp S M ls ps) is

/-- **The fibre is a member of the result universe**:
by the definition of the least fixed point inside the set theory. -/
theorem Fam_mem_univ (hbd : S.u₀ ls ≤ top (V := V)) (ps is : List V) : IndSpec.Fam S M ls ps is ∈ˢ (univ (S.u₀ ls) : V) := by
  by_cases h : ∃ L, IsClosedFam (S.u₀ ls) (IndSpec.famOp S M ls ps) L
  · obtain ⟨L, hL⟩ := h
    exact mem_univ_of_sub hbd (hL.1 is) fun _ hx => (mem_sep.mp hx).2.2 L hL
  · exact mem_univ_of_sub hbd (empty_mem_univ hbd) fun _ hx =>
      False.elim (h (exists_closed_of_mem hx))

theorem Fam_inUniv (hbd : S.u₀ ls ≤ top (V := V)) (ps : List V) : InUniv (S.u₀ ls) (IndSpec.Fam S M ls ps) := by
  exact IndSpec.Fam_mem_univ S M ls hbd ps

/-- The family contains its constructor instances because each closed family contains them. -/
theorem family_closed {ps : List V} (hbd : S.u₀ ls ≤ top (V := V)) (hb : IndSpec.DomsBounded S M ls ps) :
    IsClosedFam (S.u₀ ls) (IndSpec.famOp S M ls ps) (IndSpec.Fam S M ls ps) := by
  have hF := IndSpec.Fam_inUniv S M ls hbd ps
  refine ⟨hF, ?_⟩
  intro is x hx
  have hall : ∀ X, IsClosedFam (S.u₀ ls) (IndSpec.famOp S M ls ps) X → x ∈ˢ X is := by
    intro X hX
    have hle : FamLe (IndSpec.Fam S M ls ps) X := fun _ _ hy => (mem_sep.mp hy).2.2 X hX
    exact hX.2 is x (IndSpec.famOp_mono S M ls hbd hb _ _ hF hX.1 hle is x hx)
  obtain ⟨L, hL⟩ := IndSpec.closedFam S M ls hbd hb
  have htop := univ_mono hbd (Nat.le_refl _) (hL.1 is)
  exact mem_sep.mpr ⟨univ_trans top_ne_zero (Nat.le_refl _) htop (hall L hL), ⟨L, hL⟩, hall⟩

/-- Separating a closed family by a property preserved by constructors gives a closed family. -/
theorem family_closed_sep {ps : List V} (hbd : S.u₀ ls ≤ top (V := V)) (hb : IndSpec.DomsBounded S M ls ps)
    {W : List V → V} (hW : IsClosedFam (S.u₀ ls) (IndSpec.famOp S M ls ps) W) (P : List V → V → Prop)
    (h : ∀ is x, IndSpec.Inst S M ls (fun i => sep (W i) (P i)) ps is x → P is x) :
    IsClosedFam (S.u₀ ls) (IndSpec.famOp S M ls ps) (fun i => sep (W i) (P i)) := by
  have hS : InUniv (S.u₀ ls) (fun i => sep (W i) (P i)) := fun i => sep_mem_univ hbd (hW.1 i)
  refine ⟨hS, fun is x hx => mem_sep.mpr ⟨hW.2 is x ?_, h is x hx⟩⟩
  exact IndSpec.famOp_mono S M ls hbd hb _ _ hS hW.1 (fun _ => sep_sub) is x hx

/-- **Inversion**: a member of the fibre at `is` is a constructor instance over the family at `is`. -/
theorem inst_of_mem_Fam {ps is : List V} (hbd : S.u₀ ls ≤ top (V := V)) (hb : IndSpec.DomsBounded S M ls ps) {t : V} (ht : t ∈ˢ IndSpec.Fam S M ls ps is) :
    IndSpec.Inst S M ls (IndSpec.Fam S M ls ps) ps is t := by
  have hF := IndSpec.family_closed S M ls hbd hb
  have hS := IndSpec.family_closed_sep S M ls hbd hb hF (IndSpec.Inst S M ls (IndSpec.Fam S M ls ps) ps)
    (fun i x hx => IndSpec.famOp_mono S M ls hbd hb _ _
      (fun j => sep_mem_univ hbd (hF.1 j)) hF.1 (fun _ => sep_sub) i x hx)
  exact (mem_sep.mp ((mem_sep.mp ht).2.2 _ hS)).2

/-- **The family's case analysis** (the fixed-point equation): a member of the fibre at `is` is
a constructor instance over the family at `is`, and conversely. -/
theorem mem_Fam {ps : List V} (hbd : S.u₀ ls ≤ top (V := V)) (hb : IndSpec.DomsBounded S M ls ps) {is : List V} {t : V} :
    t ∈ˢ IndSpec.Fam S M ls ps is ↔ IndSpec.Inst S M ls (IndSpec.Fam S M ls ps) ps is t := by
  exact ⟨IndSpec.inst_of_mem_Fam S M ls hbd hb, (IndSpec.family_closed S M ls hbd hb).2 is t⟩

/-- **A constructor's value is in the fibre** at its index expressions
when its fields fit the family. -/
theorem ctorVal_mem_Fam {ps : List V} (hbd : S.u₀ ls ≤ top (V := V)) (hb : IndSpec.DomsBounded S M ls ps) {j : Nat}
    {c : CtorSpec} (hc : S.ctors[j]? = some c) {fs : List V}
    (hfit : IndSpec.FitsFields S M ls (IndSpec.Fam S M ls ps) ps c.fields fs) :
    IndSpec.ctorVal S ls j fs ∈ˢ IndSpec.Fam S M ls ps (IndSpec.idxVals S M ls (consList fs (envP ps)) c.idx) :=
  (IndSpec.mem_Fam S M ls hbd hb).mpr ⟨j, c, fs, hc, hfit, rfl, rfl⟩

/-- **Induction over the family**: a property that holds of every
constructor instance over the family's separation by it holds on the
family. -/
theorem Fam_induction {ps : List V} (hbd : S.u₀ ls ≤ top (V := V)) (hb : IndSpec.DomsBounded S M ls ps) (P : List V → V → Prop)
    (h : ∀ is x, IndSpec.Inst S M ls (fun is' => sep (IndSpec.Fam S M ls ps is') (P is')) ps is x → P is x) :
    ∀ is x, x ∈ˢ IndSpec.Fam S M ls ps is → P is x := by
  have hS := IndSpec.family_closed_sep S M ls hbd hb (IndSpec.family_closed S M ls hbd hb) P h
  intro is x hx
  exact (mem_sep.mp ((mem_sep.mp hx).2.2 _ hS)).2

/-- The family's separation by a property is in the universe. -/
theorem sepFam_inUniv (hbd : S.u₀ ls ≤ top (V := V)) (ps : List V) (P : List V → V → Prop) :
    InUniv (S.u₀ ls) fun is' => sep (IndSpec.Fam S M ls ps is') (P is') := by
  exact fun is => sep_mem_univ hbd (IndSpec.Fam_mem_univ S M ls hbd ps is)

/-- A fitting list at the family's separation fits the family. -/
theorem FitsFields_of_sep {ps : List V} (hbd : S.u₀ ls ≤ top (V := V)) (hb : IndSpec.DomsBounded S M ls ps) (P : List V → V → Prop) {c : CtorSpec}
    (hc : c ∈ S.ctors) {fs : List V}
    (hfit : IndSpec.FitsFields S M ls (fun is' => sep (IndSpec.Fam S M ls ps is') (P is')) ps c.fields fs) :
    IndSpec.FitsFields S M ls (IndSpec.Fam S M ls ps) ps c.fields fs := by
  exact IndSpec.FitsFields_mono S M ls hbd hb (IndSpec.sepFam_inUniv S M ls hbd ps P)
    (IndSpec.Fam_inUniv S M ls hbd ps) (fun _ => sep_sub) hc hfit

/-! ### The two regimes, and the decoding of a member

Above a proposition a member of the fibre is the tagged tuple of its
fields, which decode it uniquely (tags and tuples are injective); at
a proposition it is the point, and a fibre is `{pt}` exactly when some
instance exists.  The recursor (`IndRec.lean`) reads a member through
its decodings (`Mem`), one at a type, any at a proposition — where the
subsingleton criterion makes them agree (`Uniq`, `Uniq.lean`). -/

/-- **A decoding** of a member: a tagged tuple of fields fitting a
constructor at the family, with its index expressions reading as
`is` — what a member of a type-valued fibre is, and what the point of
a propositional fibre stands for.  Con-leche: `Dec`, the major's
decoding as a datum (`GraphRecKit`, `ConLeche/SetModel/GraphRec.lean`). -/
def Mem (ps is : List V) (x : V) : Prop :=
  ∃ j c fs, S.ctors[j]? = some c ∧ IndSpec.FitsFields S M ls (IndSpec.Fam S M ls ps) ps c.fields fs ∧
    is = IndSpec.idxVals S M ls (consList fs (envP ps)) c.idx ∧ x = tag (S.tagOf j) (tuple fs.reverse)

/-- At a proposition a member of the fibre is the point and some
decoding exists. -/
theorem mem_Fam_true {ps : List V} (hbd : S.u₀ ls ≤ top (V := V)) (hb : IndSpec.DomsBounded S M ls ps)
    (hz : S.z ls = true) {is : List V} {t : V} :
    t ∈ˢ IndSpec.Fam S M ls ps is ↔ t = pt ∧ ∃ x, IndSpec.Mem S M ls ps is x := by
  rw [IndSpec.mem_Fam S M ls hbd hb]
  unfold Inst Mem ctorVal
  simp only [hz, ite_true]
  constructor
  · rintro ⟨j, c, fs, hc, hfit, his, rfl⟩
    exact ⟨rfl, _, j, c, fs, hc, hfit, his, rfl⟩
  · rintro ⟨rfl, -, j, c, fs, hc, hfit, his, -⟩
    exact ⟨j, c, fs, hc, hfit, his, rfl⟩

/-- Above a proposition a member of the fibre decodes itself (one half of `mem_Fam_false`). -/
theorem Mem_of_mem_Fam {ps : List V} (hbd : S.u₀ ls ≤ top (V := V)) (hb : IndSpec.DomsBounded S M ls ps) (hz : S.z ls = false) {is : List V} {t : V}
    (ht : t ∈ˢ IndSpec.Fam S M ls ps is) : IndSpec.Mem S M ls ps is t := by
  have h := IndSpec.inst_of_mem_Fam S M ls hbd hb ht
  unfold Inst ctorVal at h
  unfold Mem
  simpa only [hz, Bool.false_eq_true, ite_false] using h

/-- Above a proposition a member of the fibre is its own decoding. -/
theorem mem_Fam_false {ps : List V} (hbd : S.u₀ ls ≤ top (V := V)) (hb : IndSpec.DomsBounded S M ls ps)
    (hz : S.z ls = false) {is : List V} {t : V} :
    t ∈ˢ IndSpec.Fam S M ls ps is ↔ IndSpec.Mem S M ls ps is t := by
  rw [IndSpec.mem_Fam S M ls hbd hb]
  unfold Inst Mem ctorVal
  simp only [hz, Bool.false_eq_true, ite_false]

/-- Above a proposition the members of the fibres are tagged values. -/
theorem tag_of_mem_Fam {ps : List V} (hbd : S.u₀ ls ≤ top (V := V)) (hb : IndSpec.DomsBounded S M ls ps) (hz : S.z ls = false) {is : List V} {t : V}
    (ht : t ∈ˢ IndSpec.Fam S M ls ps is) : ∃ i x, t = tag i x := by
  obtain ⟨j, c, fs, -, -, -, rfl⟩ := IndSpec.Mem_of_mem_Fam S M ls hbd hb hz ht
  exact ⟨_, _, rfl⟩

/-- **The fibre is a type of the result sort** (`typeU`): at a
proposition a truth value; above it a set of tagged values, which is
strict (no tagged value is the point or a member of it). -/
theorem Fam_mem_typeU {ps : List V} (hbd : S.u₀ ls ≤ top (V := V)) (hb : IndSpec.DomsBounded S M ls ps) (is : List V)
    : IndSpec.Fam S M ls ps is ∈ˢ (typeU (S.u₀ ls) : V) := by
  cases hz : S.z ls with
  | true =>
    have h := IndSpec.Fam_mem_univ S M ls hbd ps is
    rw [(S.z_iff ls).mp hz] at h ⊢
    exact mem_typeU_zero.mpr h
  | false =>
    rw [mem_typeU_pos (S.u₀_ne_zero ls hz)]
    refine ⟨IndSpec.Fam_mem_univ S M ls hbd ps is, Or.inr ⟨fun he => ?_, fun hpt => ?_⟩⟩
    · obtain ⟨z, hz'⟩ := exists_mem_pt (V := V)
      rw [← he] at hz'
      obtain ⟨i, x, rfl⟩ := IndSpec.tag_of_mem_Fam S M ls hbd hb hz hz'
      rw [he] at hz'
      exact tag_not_mem_pt hz'
    · obtain ⟨i, x, hx⟩ := IndSpec.tag_of_mem_Fam S M ls hbd hb hz hpt
      exact tag_ne_pt hx.symm

/-- **The fibres are admissible** (`adm`): at a proposition by
definition, above it as sets of tagged values. -/
theorem adm_Fam {ps : List V} (hbd : S.u₀ ls ≤ top (V := V)) (hb : IndSpec.DomsBounded S M ls ps) (is : List V)
    : IndSpec.adm S ls (IndSpec.Fam S M ls ps is) = IndSpec.Fam S M ls ps is := by
  cases hz : S.z ls with
  | true => exact IndSpec.adm_true S ls hz _
  | false =>
    refine IndSpec.adm_eq_self S ls fun x hx => ?_
    obtain ⟨i, y, rfl⟩ := IndSpec.tag_of_mem_Fam S M ls hbd hb hz hx
    exact ⟨tag_ne_pt, tag_not_mem_pt⟩

/-! ## The sets of the former and the constructors

The former and the constructors as sets: graphs over the generated
contexts (`Decl.lean`), read in the model as it grows — the
constructors' contexts mention the former. -/

/-- **A former's set over any family** `F` (levels, parameters, index
values to sets): the graph over the index and parameter contexts
whose value is `F`'s fibre.  The block's former is the graph of its
family (`famSet`); a reader of the block (`Read.lean`) may assign the
former the graph of any family in the universe, which is how the
universe bound on the fields is read off the checker's sort facts at
every family (`InstallInd.lean`). -/
noncomputable def famSetF (F : List Nat → List V → List V → V) : V :=
  lamCtx M (S.ψ ls) base (S.indices ++ S.params) fun ρ' =>
    F ls (readEnv S.nP (shiftE S.nI 0 ρ')) (readEnv S.nI ρ')

/-- **The type former's set** at `ls`: the graph over the index and
parameter contexts whose value is the fibre. -/
noncomputable def famSet : V := IndSpec.famSetF S M ls (IndSpec.Fam S M)

theorem famSet_eq_famSetF : IndSpec.famSet S M ls = IndSpec.famSetF S M ls (IndSpec.Fam S M) := rfl

/-- The model with the former assigned the graph of a family `F`. -/
noncomputable def M₁F (F : List Nat → List V → List V → V) : Name → List Nat → V :=
  fun n ls' => if n = S.name then IndSpec.famSetF S M ls' F else M n ls'

/-- The model with the type former added. -/
noncomputable def M₁ : Name → List Nat → V := IndSpec.M₁F S M (IndSpec.Fam S M)

theorem M₁_eq_M₁F : IndSpec.M₁ S M = IndSpec.M₁F S M (IndSpec.Fam S M) := rfl

/-- **A constructor's set**: the abstraction over the parameters and
fields (read in the model with the former) of the constructor's
value. -/
noncomputable def ctorSet (j : Nat) (c : CtorSpec) : V :=
  lamCtx (IndSpec.M₁ S M) (S.ψ ls) base (S.fieldCtx c.fields ++ S.params) fun ρ' =>
    IndSpec.ctorVal S ls j (readEnv c.fields.length ρ')

/-- The model with the former and the constructors added. -/
noncomputable def M₂ : Name → List Nat → V :=
  fun n ls' =>
    match S.ctorOf? n with
    | some (j, c) => IndSpec.ctorSet S M ls' j c
    | none => IndSpec.M₁ S M n ls'

end IndSpec

end FiniteTower
