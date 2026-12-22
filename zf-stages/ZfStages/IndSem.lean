/-
SPDX-License-Identifier: Apache-2.0
Copied from con-leche (github.com/leanprover/con-leche), whitepaper/Fragment/IndSem.lean at commit
4d3983423b57b7aa127118e1677517e5b40b959e,
Apache License 2.0, a copy in zf-stages/LICENSE-con-leche;
by way of bounded-fragment 0.1.0 (bounded-fragment/BoundedFragment/IndSem.lean); part of zf-stages 0.1.0.
CHANGED: classic file in namespace ZfStages, over the stage interface. The operator is a PREDICATE (`famOp`, which is
`Inst`), so nothing is built by replacement and union: `untuple`, `listUnion`, `ctxSet`, `fitsSet`, `ctorFibre` and
the numerals are gone. A closed family comes from the block's shape and the interface's `hull` (`closedFam`), not from
accessibility: the support bound, the codes and `famOp_acc` are gone, and monotonicity is proved directly. A container
field ranges over nothing (`fieldSet`): every block is plain, so `ContClause`, `ContOk` and every premise `hco`/`hpl`
are gone. `DomsBounded` speaks of ordinary fields only. The premises `hnr : S.NoRecDep` and `hbd` are gone, except
`hnr` in `domsBounded_of_fam`; `hsh : BlockShape S` (`Shape.lean`) with `DomsBounded` is asked exactly where the family
must hold its constructors' values, and inversion, induction and formation ask nothing. `lamCtx_eta` and `piCtx_retype`
ask that the fibres lie in one stage. New: `reflFibre_bdd`, `app_mem_of_reflexive`, `famSetF_bdd`, `fam_bdd`,
`ctorBody_bdd`.
-/

import ZfStages.IndCommon
import ZfStages.Lfp
import ZfStages.Shape
import Fragment.IndSem

/-!
# The model of an inductive block: the family

What the type former and the constructors of a plain block (`IndSpec`, `Decl.lean`) denote, and the laws about it that
are pure set theory: no derivation, no environment. Everything here is at a fixed list of concrete levels `ls` for the
block's parameters (the valuation is `valOf S.lparams ls`, `IndSpec.ψ`) and at fixed parameter values `ps`.

**The operator.** A *family* is a function `W : List V → V` from index values (innermost first) to sets, its fibres.
The block's operator `famOp` says of a family `W`, index values `is` and a value `x` that `x` is a **constructor
instance** over `W` at `is` (`Inst`): the constructor value `ctorVal j fs`, which is the tagged tuple
`tag j (tuple fs)` above a proposition and the point at one, of some field list `fs` *fitting* some constructor `j`
relative to `W`, with `is` that constructor's index expressions read under the fields. A field list fits
(`FitsFields`) when each value is a member of its field's set at the earlier values (`fieldSet`): an *ordinary*
field's set is its domain's denotation; a *reflexive* field's set is the function space over the field's telescope into
the fibres of `W` at the field's index expressions, which with an empty telescope (a *recursive* field) is the fibre
itself. Fitting lists stay lists and the operator stays a predicate: the interface forms no image and no union.

**The family** `Fam` is the least fixed point of the operator inside the set theory (`lfpFamSet`, `Lfp.lean`). Its
fibres are members of the result universe, a member of a fibre is an instance over the family, and induction holds,
with no premise. That the family holds every instance over it (`ctorVal_mem_Fam`) needs a **closed family in the
universe** (`closedFam`), and this is the one place where size matters:

* at a proposition the constant family `{pt}` is closed, whatever the fields are, telescopes included;
* above one, the block's shape (`BlockShape`, `Shape.lean`) says that an ordinary field's domain mentions no earlier
  field and that a recursive field has no telescope. So at fixed parameters each ordinary field has ONE domain, a
  member of the universe by the universe bound on the fields (`DomsBounded`). There are finitely many; `hull` gives a
  member `Y` of the universe that includes them all and is closed under tuples and tags; and the constant family `Y`
  is closed under the operator.

con-leche allows a field's domain to vary with the earlier fields and a recursive field to be a function, bounds the
operator by its accessibility, and iterates along well-founded trees; that is the strength of its universes, and it
is what the interface here does not have.

`DomsBounded` is what the installation derives from the checker's field-sort check (`Ok`, `Decl.lean`), read in a
model in which the former denotes the one-fibre family (`oneSet`); `domsBounded_of_fam` carries it to every family,
because no field reads an earlier recursive field (`NoRecDep`).
-/

namespace ZfStages
open Fragment
open ZfStages.SetLib ZfStages.IndLib

universe u

variable {V : Type u} [IndLib V]

/-! ## η over a context, and re-typing a member of a function space -/

/-- A member of a function space over a context whose body is a type, in one stage, is the
abstraction of its applications (η, iterated). -/
theorem lamCtx_eta (M : Name → List Nat → V) (φ : Name → Nat) {ρ : Nat → V} :
    ∀ {Γ : List Expr} {G : (Nat → V) → V} {f : V}, BddCtx M φ ρ Γ G → f ∈ˢ piCtx M φ ρ Γ G →
      (Γ ≠ [] → ∀ ws, FitsVals M φ ρ Γ ws → IsTy (G (consList ws ρ))) →
      lamCtx M φ ρ Γ (fun ρ' => appList f (readEnv Γ.length ρ').reverse) = f
  | [], _, f, _, _, _ => rfl
  | A :: Γ, G, f, hb, hf, hG => by
    rw [piCtx_cons] at hf
    rw [lamCtx_cons]
    refine Eq.trans ?_ (lamCtx_eta M φ hb.pi hf fun _ _ _ => IsTy_piV)
    refine lamCtx_congr M φ fun ys hys => ?_
    have hl := FitsVals_length M φ hys
    rw [readEnv_consList hl]
    have hmem := appList_mem_of_piCtx M φ hb.pi hf hys
    rw [← lamV_eta (hb.bdd hys) hmem fun x hx =>
      hG (List.cons_ne_nil A Γ) (x :: ys) (fits_cons M φ hys hx)]
    refine lamV_congr fun x _ => ?_
    rw [show cons x (consList ys ρ) = consList (x :: ys) ρ from rfl, List.length_cons,
      readEnv_consList (by simp [hl]), List.reverse_cons, appList_append, appList_cons, appList_nil]

/-- **Re-typing**: a member of a function space over a context whose
applications at every fitting argument list land in other fibres is a
member of the function space into those fibres — both bodies types, each in one stage. -/
theorem piCtx_retype (M : Name → List Nat → V) (φ : Name → Nat) {ρ : Nat → V}
    {Γ : List Expr} {G G' : (Nat → V) → V} {f : V} (hb : BddCtx M φ ρ Γ G) (hb' : BddCtx M φ ρ Γ G')
    (hf : f ∈ˢ piCtx M φ ρ Γ G)
    (hG : Γ ≠ [] → ∀ ys, FitsVals M φ ρ Γ ys → IsTy (G (consList ys ρ)))
    (h : ∀ ys, FitsVals M φ ρ Γ ys → appList f ys.reverse ∈ˢ G' (consList ys ρ))
    (hG' : Γ ≠ [] → ∀ ys, FitsVals M φ ρ Γ ys → IsTy (G' (consList ys ρ))) :
    f ∈ˢ piCtx M φ ρ Γ G' := by
  cases Γ with
  | nil => exact h [] trivial
  | cons A Γ =>
    rw [← lamCtx_eta M φ hb hf hG]
    refine lamCtx_mem_piCtx M φ hb' (fun ys hys => ?_) (hG' (List.cons_ne_nil A Γ))
    rw [readEnv_consList (FitsVals_length M φ hys)]
    exact h ys hys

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

/-- The fibres a reflexive field's function space reads lie in the result universe. -/
theorem reflFibre_bdd {W : List V → V} (hW : InUniv (S.u₀ ls) W) (ρ : Nat → V) (tele es : List Expr) :
    BddCtx M (S.ψ ls) ρ tele fun ρ' => IndSpec.reflBody S ls tele (W (IndSpec.idxVals S M ls ρ' es)) :=
  .of_univ fun _ _ => IndSpec.reflBody_mem_univ S ls _ (hW _)

/-- **A reflexive field's value, applied**: at arguments fitting the telescope it lands in the family's fibre at the
field's index expressions there. -/
theorem app_mem_of_reflexive {W : List V → V} (hW : InUniv (S.u₀ ls) W) {ps fs : List V} {tele es : List Expr}
    {v : V} (hv : v ∈ˢ IndSpec.fieldSet S M ls W ps fs (.reflexive tele es)) {ys : List V}
    (hys : FitsVals M (S.ψ ls) (consList fs (envP ps)) tele ys) :
    appList v ys.reverse ∈ˢ W (IndSpec.idxVals S M ls (consList ys (consList fs (envP ps))) es) := by
  simp only [fieldSet] at hv
  exact IndSpec.reflBody_sub S ls _ _ _
    (appList_mem_of_piCtx M (S.ψ ls) (IndSpec.reflFibre_bdd S M ls hW _ tele es) hv hys)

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

/-- **The universe bound on the fields, at every family in the
universe**: above a proposition, along any list fitting the fields
before a position relative to a family of members of the result
universe, an ordinary field's domain is a member of the result
universe. (con-leche asks the same of a reflexive field's telescope; above a proposition a field has none here.) The
installation derives it from the checker's field-sort check read in a model in which the former denotes the
one-fibre family, whence every family by `domsBounded_of_fam`. -/
def DomsBounded (ps : List V) : Prop :=
  S.z ls = false → ∀ W, InUniv (S.u₀ ls) W → ∀ c ∈ S.ctors, ∀ k A,
    c.fields[c.fields.length - 1 - k]? = some (.ordinary A) → k < c.fields.length →
    ∀ fs, IndSpec.FitsFields S M ls W ps (c.fields.drop (c.fields.length - k)) fs →
      interp M (S.ψ ls) (consList fs (envP ps)) A ∈ˢ (univ (S.u₀ ls) : V)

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
  intro hz W hW c hc k A hf hk fs hfs
  have hz' : S.z ls = false := by unfold z u₀; rw [h]; exact hz
  have hW' : InUniv (S.u₀ ls) W := by
    show InUniv (S.sort.eval (S.ψ ls)) W
    rw [h]; exact hW
  have := hd hz' W hW' c hc k A hf hk fs ((IndSpec.FitsFields_congr_ls S M ls h).mpr hfs)
  unfold u₀ at this ⊢
  rw [h] at this
  exact this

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
way, with an admissible member (`oneVal`). The interface has no singleton, so it is separated from the first
positive stage. -/
def oneSet : V := if S.z ls then one else sep (univ 1) fun x => x = tag 0 empty

/-- The one-fibre set's member. -/
def oneVal : V := if S.z ls then pt else tag 0 empty

/-- Every positive stage has a member that holds the tagged empty set. -/
theorem exists_mem_tag_empty {n : Nat} (hn : n ≠ 0) : ∃ Y : V, Y ∈ˢ univ n ∧ tag 0 empty ∈ˢ Y := by
  obtain ⟨Y, hY, hsub, -, htag⟩ := hull [(univ 0 : V)] hn
    fun X hX => by rw [List.mem_singleton.mp hX]; exact univ_mem_univ (Nat.pos_of_ne_zero hn)
  exact ⟨Y, hY, htag _ _ (hsub _ (List.mem_singleton.mpr rfl) _ (empty_mem_univ 0))⟩

/-- The members of the one-fibre set, above a proposition. -/
theorem mem_oneSet (hz : S.z ls = false) {x : V} : x ∈ˢ (IndSpec.oneSet S ls : V) ↔ x = tag 0 empty := by
  unfold oneSet
  simp only [hz, Bool.false_eq_true, ite_false]
  rw [mem_sep]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨Y, hY, ht⟩ := IndSpec.exists_mem_tag_empty (V := V) Nat.one_ne_zero
  rw [h]; exact univ_trans Nat.one_ne_zero hY ht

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
theorem oneSet_mem_typeU : (IndSpec.oneSet S ls : V) ∈ˢ (typeU (S.u₀ ls) : V) := by
  cases hz : S.z ls with
  | true =>
    rw [(S.z_iff ls).mp hz, mem_typeU_zero]; exact IndSpec.oneSet_zero S ls hz
  | false =>
    have h0 := S.u₀_ne_zero ls hz
    rw [mem_typeU_pos h0]
    refine ⟨?_, Or.inr ⟨fun he => ?_, fun h => tag_ne_pt ((IndSpec.mem_oneSet S ls hz).mp h).symm⟩⟩
    · obtain ⟨Y, hY, ht⟩ := IndSpec.exists_mem_tag_empty (V := V) h0
      exact mem_univ_of_sub hY fun x hx => by rw [(IndSpec.mem_oneSet S ls hz).mp hx]; exact ht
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

theorem oneSet_mem_univ : (IndSpec.oneSet S ls : V) ∈ˢ (univ (S.u₀ ls) : V) :=
  mem_univ_of_mem_typeU (IndSpec.oneSet_mem_typeU S ls)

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
`noRecDep_drop` are imported from the unchanged `Fragment.IndSem`. -/

/-- **A fitting list fits a constant family once its recursive values are replaced** — the family `Y` inhabited by an
admissible `y`, a truth value at a proposition. -/
theorem FitsFields_toFam {ps : List V} {W : List V → V} {Y y : V} (hy : y ∈ˢ IndSpec.adm S ls Y)
    (hY0 : S.z ls = true → Y ∈ˢ (univ 0 : V)) :
    ∀ {L : List Field} {fs : List V}, ListNoRecDep L → IndSpec.FitsFields S M ls W ps L fs →
      IndSpec.FitsFields S M ls (constFam Y) ps L (IndSpec.toFam S M ls Y y ps L fs)
  | [], [], _, _ => trivial
  | f :: L, v :: fs, hnr, hf => by
    refine ⟨FitsFields_toFam hy hY0 hnr.tail hf.1, ?_⟩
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
      show lamCtx M (S.ψ ls) _ tele (fun _ => y) ∈ˢ piCtx M (S.ψ ls) _ tele fun _ => IndSpec.reflBody S ls tele Y
      cases tele with
      | nil => exact IndSpec.adm_sub S ls _ _ hy
      | cons T tele =>
        refine lamCtx_mem_piCtx M _ (.const _) (fun _ _ => ?_)
          fun _ _ => IndSpec.IsTy_reflBody S ls (List.cons_ne_nil T tele) hY0
        unfold reflBody; rw [ite_eq_right (List.cons_ne_nil T tele)]; exact hy
    | container => exact absurd hf.2 (IndSpec.not_mem_container S M ls W ps fs v)
  | [], _ :: _, _, hf => hf.elim
  | _ :: _, [], _, hf => hf.elim

/-- **The universe bound on the fields, from one constant family**:
no field reads an earlier recursive field, so the
domains met along an instance of any family are those met along the
instance with its recursive values replaced
(`toFam`), which fits the constant family `Y`.  So the bound at
every family of the universe follows from the bound at `Y` alone —
which the installation reads off the checker's typing in a model
whose former is that family. -/
theorem domsBounded_of_fam {ps : List V} (hnr : S.NoRecDep) {Y y : V} (hy : y ∈ˢ IndSpec.adm S ls Y)
    (h : S.z ls = false → ∀ c ∈ S.ctors, ∀ k A,
      c.fields[c.fields.length - 1 - k]? = some (.ordinary A) → k < c.fields.length →
      ∀ fs, IndSpec.FitsFields S M ls (constFam Y) ps (c.fields.drop (c.fields.length - k)) fs →
        interp M (S.ψ ls) (consList fs (envP ps)) A ∈ˢ (univ (S.u₀ ls) : V)) :
    IndSpec.DomsBounded S M ls ps := by
  intro hz W _ c hc k A hf hk fs hfs
  have hnrL := S.noRecDep_drop hnr hc (c.fields.length - k)
  have hfs' := IndSpec.FitsFields_toFam S M ls hy (fun h => by rw [hz] at h; cases h) hnrL hfs
  have hb := h hz c hc k A hf hk _ hfs'
  have hnrf : fieldNoRecDep (c.fields.drop (c.fields.length - k)) (.ordinary A) := by
    have := hnr c hc _ _ hf
    rwa [show c.fields.length - 1 - k + 1 = c.fields.length - k by omega] at this
  have := IndSpec.interp_toFam S M ls Y y ps (fs := fs) (ys := []) (d := 0) (envP ps) A rfl
    fun i f' hf' hr => by simpa using hnrf i f' hf' hr
  simp only [consList_nil] at this
  rw [← this]
  exact hb

/-! ## The operator is monotone -/

/-- **A fitting list fits every family that holds its recursive values' applications** — the re-typing of each
reflexive field's value. -/
theorem FitsFields_retype {ps : List V} {W W' : List V → V}
    (hW : InUniv (S.u₀ ls) W) (hW' : InUniv (S.u₀ ls) W') :
    ∀ {fields : List Field} {fs : List V}, IndSpec.FitsFields S M ls W ps fields fs →
      (∀ k tele es, fields[fields.length - 1 - k]? = some (.reflexive tele es) → k < fields.length →
        ∀ ys, FitsVals M (S.ψ ls) (consList (earlier fs k) (envP ps)) tele ys →
          appList (fieldVal fs k) ys.reverse ∈ˢ
            W' (IndSpec.idxVals S M ls (consList ys (consList (earlier fs k) (envP ps))) es)) →
      IndSpec.FitsFields S M ls W' ps fields fs
  | [], [], _, _ => trivial
  | f :: fields, v :: fs, hf, h => by
    have hlen := IndSpec.FitsFields_length S M ls hf.1
    refine ⟨FitsFields_retype hW hW' hf.1 (fun k tele es hk hkl ys hys => ?_), ?_⟩
    · have := h k tele es (by
          rw [show (f :: fields).length - 1 - k = (fields.length - 1 - k) + 1 by simp; omega]
          simpa using hk) (by simp; omega) ys (by rwa [earlier_cons (by omega)])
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
        have hb := IndSpec.reflFibre_bdd S M ls hW (consList fs (envP ps)) tele es
        have hb' := IndSpec.reflFibre_bdd S M ls hW' (consList fs (envP ps)) tele es
        have hv := hf.2
        simp only [fieldSet] at hv ⊢
        exact piCtx_retype M _ hb hb' hv
          (fun ht _ _ => IndSpec.IsTy_reflBody S ls ht fun hz => IndSpec.fibre_mem_univ_zero S ls hW hz _)
          (fun ys hys => IndSpec.mem_reflBody_of S ls (appList_mem_of_piCtx M _ hb hv hys) (hk ys hys))
          (fun ht _ _ => IndSpec.IsTy_reflBody S ls ht fun hz => IndSpec.fibre_mem_univ_zero S ls hW' hz _)
  | [], _ :: _, hf, _ => hf.elim
  | _ :: _, [], hf, _ => hf.elim

/-- **A fitting list fits at every larger family of the universe**: each reflexive field's
applications lie in the smaller family's fibres. -/
theorem FitsFields_mono {ps : List V} {W W' : List V → V}
    (hW : InUniv (S.u₀ ls) W) (hW' : InUniv (S.u₀ ls) W') (hle : FamLe W W')
    {fields : List Field} {fs : List V} (hfit : IndSpec.FitsFields S M ls W ps fields fs) :
    IndSpec.FitsFields S M ls W' ps fields fs :=
  IndSpec.FitsFields_retype S M ls hW hW' hfit fun _ _ _ hf hk _ hys =>
    hle _ _ (IndSpec.app_mem_of_reflexive S M ls hW (IndSpec.FitsFields_get S M ls hfit hf hk) hys)

/-- **The operator is monotone** on families in the result universe. (The restriction to the universe matters at a
proposition: there a reflexive field's set is a truth value, `{pt}` exactly when every fibre it reads is `{pt}`, and a
fibre grown past `{pt}` would falsify it; in `univ 0` no fibre grows past `{pt}`.) -/
theorem famOp_mono (ps : List V) : MonoFam (S.u₀ ls) (IndSpec.famOp S M ls ps) := by
  rintro W W' hW hW' hle is x ⟨j, c, fs, hc, hfit, his, hx⟩
  exact ⟨j, c, fs, hc, IndSpec.FitsFields_mono S M ls hW hW' hle hfit, his, hx⟩

/-! ## A closed family, from the shape -/

/-- Above a proposition the block's sort is not syntactically `Prop`, so its fields have the shape a positive sort
needs. -/
theorem fieldsShape_of (hsh : BlockShape S) (hz : S.z ls = false) {c : CtorSpec} (hc : c ∈ S.ctors) :
    FieldsShape c.fields :=
  hsh.2.2.2.2.resolve_left (fun h => S.u₀_ne_zero ls hz (by unfold u₀; simp only [h, Level.eval_zero])) c hc

/-- An expression that uses none of the first `k` variables reads alike under any `k` values. -/
theorem interp_indep {A : Expr} {k : Nat} (h : ∀ j, j < k → A.usesVar j = false) {fs fs' : List V}
    (hl : fs.length = k) (hl' : fs'.length = k) (ρ : Nat → V) :
    interp M (S.ψ ls) (consList fs ρ) A = interp M (S.ψ ls) (consList fs' ρ) A := by
  apply interp_usesVar
  intro j hj
  by_cases hjk : j < k
  · rw [h j hjk] at hj; cases hj
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + k := ⟨j - k, by omega⟩
    have e₁ := consList_ge fs ρ i
    have e₂ := consList_ge fs' ρ i
    rw [hl] at e₁
    rw [hl'] at e₂
    rw [e₁, e₂]

/-- **The one domain** of the ordinary field with `k` earlier fields, where it reads none of them: read with the point
for every earlier field. -/
noncomputable def domAt (ps : List V) (c : CtorSpec) (k : Nat) : V :=
  match c.fields[c.fields.length - 1 - k]? with
  | some (.ordinary A) => interp M (S.ψ ls) (consList (List.replicate k pt) (envP ps)) A
  | _ => empty

/-- A set if it is a member of `univ n`, and the empty set if not. (A field after one that no value fits need not have
a domain in the universe; no instance reaches it.) -/
def inStage (n : Nat) (A : V) : V := sep A fun _ => A ∈ˢ univ n

theorem inStage_mem_univ (n : Nat) (A : V) : IndSpec.inStage n A ∈ˢ (univ n : V) := by
  by_cases h : A ∈ˢ (univ n : V)
  · exact sep_mem_univ h
  · exact mem_univ_of_sub (empty_mem_univ n) fun _ hz => absurd (mem_sep.mp hz).2 h

/-- **A closed family in the universe**: at a proposition the family
of truth values `{pt}` (`closedFam_zero`); above one, the constant family at a member of the universe that includes
every ordinary field's one domain and is closed under tuples and tags (`hull`). -/
theorem closedFam {ps : List V} (hsh : BlockShape S) (hb : IndSpec.DomsBounded S M ls ps) :
    ∃ L, IsClosedFam (S.u₀ ls) (IndSpec.famOp S M ls ps) L := by
  cases hz : S.z ls with
  | true =>
    rw [(S.z_iff ls).mp hz]
    refine closedFam_zero ?_
    rintro W is x ⟨j, c, fs, -, -, -, rfl⟩
    simp [ctorVal, hz]
  | false =>
    obtain ⟨Y, hY, hsub, htup, htag⟩ := hull
      (S.ctors.flatMap fun c => (List.range c.fields.length).map fun k =>
        IndSpec.inStage (S.u₀ ls) (IndSpec.domAt S M ls ps c k))
      (S.u₀_ne_zero ls hz) (by
        intro X hX
        obtain ⟨c, -, hX⟩ := List.mem_flatMap.mp hX
        obtain ⟨k, -, rfl⟩ := List.mem_map.mp hX
        exact IndSpec.inStage_mem_univ _ _)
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
    have hfs := fieldShape_of_getElem? (IndSpec.fieldsShape_of S ls hsh hz hcm) hf
    rw [show c.fields.length - 1 - (c.fields.length - 1 - k) = k by omega] at hfs
    cases f with
    | container => exact absurd hget (IndSpec.not_mem_container S M ls _ ps _ _)
    | reflexive tele es =>
      have ht : tele = [] := hfs
      subst ht
      exact hget
    | ordinary A =>
      have hel : (earlier fs k).length = k := by simp [earlier, hlen]; omega
      have hdom := hb hz (constFam Y) (fun _ => hY) c hcm k A hf hk _
        (IndSpec.FitsFields_earlier S M ls hfit k (Nat.le_of_lt hk))
      have hmem : fs[p] ∈ˢ interp M (S.ψ ls) (consList (earlier fs k) (envP ps)) A := hget
      have hd : IndSpec.domAt S M ls ps c k = interp M (S.ψ ls) (consList (earlier fs k) (envP ps)) A := by
        unfold domAt
        rw [hf]
        exact IndSpec.interp_indep S M ls hfs.2 List.length_replicate hel _
      refine hsub (IndSpec.inStage (S.u₀ ls) (IndSpec.domAt S M ls ps c k))
        (List.mem_flatMap.mpr ⟨c, hcm, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩⟩) _ ?_
      rw [hd]
      exact mem_sep.mpr ⟨hmem, hdom⟩

/-! ## The family -/

/-- **The family**: the fibre at the index values `is` is the least
fixed point of the block's operator inside the set theory. -/
noncomputable def Fam (ps is : List V) : V := lfpFamSet (S.u₀ ls) (IndSpec.famOp S M ls ps) is

/-- **The fibre is a member of the result universe** — unconditionally,
by the definition of the least fixed point inside the set theory. -/
theorem Fam_mem_univ (ps is : List V) : IndSpec.Fam S M ls ps is ∈ˢ (univ (S.u₀ ls) : V) :=
  lfpFamSet_mem _ _ is

theorem Fam_inUniv (ps : List V) : InUniv (S.u₀ ls) (IndSpec.Fam S M ls ps) := lfpFamSet_mem _ _

/-- **Inversion**, unconditional: a member of the fibre at `is` is a constructor instance over the family at `is`. -/
theorem inst_of_mem_Fam {ps is : List V} {t : V} (ht : t ∈ˢ IndSpec.Fam S M ls ps is) :
    IndSpec.Inst S M ls (IndSpec.Fam S M ls ps) ps is t :=
  lfpFamSet_fixed (IndSpec.famOp_mono S M ls ps) ht

/-- **The family's case analysis** (the fixed-point equation): a member of the fibre at `is` is
a constructor instance over the family at `is`, and conversely. -/
theorem mem_Fam {ps : List V} (hsh : BlockShape S) (hb : IndSpec.DomsBounded S M ls ps) {is : List V} {t : V} :
    t ∈ˢ IndSpec.Fam S M ls ps is ↔ IndSpec.Inst S M ls (IndSpec.Fam S M ls ps) ps is t :=
  lfpFamSet_iff (IndSpec.closedFam S M ls hsh hb) (IndSpec.famOp_mono S M ls ps)

/-- **A constructor's value is in the fibre** at its index expressions
when its fields fit the family. -/
theorem ctorVal_mem_Fam {ps : List V} (hsh : BlockShape S) (hb : IndSpec.DomsBounded S M ls ps) {j : Nat}
    {c : CtorSpec} (hc : S.ctors[j]? = some c) {fs : List V}
    (hfit : IndSpec.FitsFields S M ls (IndSpec.Fam S M ls ps) ps c.fields fs) :
    IndSpec.ctorVal S ls j fs ∈ˢ IndSpec.Fam S M ls ps (IndSpec.idxVals S M ls (consList fs (envP ps)) c.idx) :=
  (IndSpec.mem_Fam S M ls hsh hb).mpr ⟨j, c, fs, hc, hfit, rfl, rfl⟩

/-- **Induction over the family**, unconditional: a property that holds of every
constructor instance over the family's separation by it holds on the
family. -/
theorem Fam_induction {ps : List V} (P : List V → V → Prop)
    (h : ∀ is x, IndSpec.Inst S M ls (fun is' => sep (IndSpec.Fam S M ls ps is') (P is')) ps is x → P is x) :
    ∀ is x, x ∈ˢ IndSpec.Fam S M ls ps is → P is x :=
  lfpFamSet_induction (IndSpec.famOp_mono S M ls ps) P h

/-- The family's separation by a property is in the universe. -/
theorem sepFam_inUniv (ps : List V) (P : List V → V → Prop) :
    InUniv (S.u₀ ls) fun is' => sep (IndSpec.Fam S M ls ps is') (P is') :=
  fun is => sep_mem_univ (IndSpec.Fam_mem_univ S M ls ps is)

/-- A fitting list at the family's separation fits the family. -/
theorem FitsFields_of_sep {ps : List V} (P : List V → V → Prop)
    {fields : List Field} {fs : List V}
    (hfit : IndSpec.FitsFields S M ls (fun is' => sep (IndSpec.Fam S M ls ps is') (P is')) ps fields fs) :
    IndSpec.FitsFields S M ls (IndSpec.Fam S M ls ps) ps fields fs :=
  IndSpec.FitsFields_mono S M ls (IndSpec.sepFam_inUniv S M ls ps P) (IndSpec.Fam_inUniv S M ls ps)
    (fun _ => sep_sub) hfit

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
theorem mem_Fam_true {ps : List V} (hsh : BlockShape S) (hb : IndSpec.DomsBounded S M ls ps)
    (hz : S.z ls = true) {is : List V} {t : V} :
    t ∈ˢ IndSpec.Fam S M ls ps is ↔ t = pt ∧ ∃ x, IndSpec.Mem S M ls ps is x := by
  rw [IndSpec.mem_Fam S M ls hsh hb]
  unfold Inst Mem ctorVal
  simp only [hz, ite_true]
  constructor
  · rintro ⟨j, c, fs, hc, hfit, his, rfl⟩
    exact ⟨rfl, _, j, c, fs, hc, hfit, his, rfl⟩
  · rintro ⟨rfl, -, j, c, fs, hc, hfit, his, -⟩
    exact ⟨j, c, fs, hc, hfit, his, rfl⟩

/-- Above a proposition a member of the fibre decodes itself (one half of `mem_Fam_false`, unconditional). -/
theorem Mem_of_mem_Fam {ps : List V} (hz : S.z ls = false) {is : List V} {t : V}
    (ht : t ∈ˢ IndSpec.Fam S M ls ps is) : IndSpec.Mem S M ls ps is t := by
  have h := IndSpec.inst_of_mem_Fam S M ls ht
  unfold Inst ctorVal at h
  unfold Mem
  simpa only [hz, Bool.false_eq_true, ite_false] using h

/-- Above a proposition a member of the fibre is its own decoding. -/
theorem mem_Fam_false {ps : List V} (hsh : BlockShape S) (hb : IndSpec.DomsBounded S M ls ps)
    (hz : S.z ls = false) {is : List V} {t : V} :
    t ∈ˢ IndSpec.Fam S M ls ps is ↔ IndSpec.Mem S M ls ps is t := by
  rw [IndSpec.mem_Fam S M ls hsh hb]
  unfold Inst Mem ctorVal
  simp only [hz, Bool.false_eq_true, ite_false]

/-- Above a proposition the members of the fibres are tagged values. -/
theorem tag_of_mem_Fam {ps : List V} (hz : S.z ls = false) {is : List V} {t : V}
    (ht : t ∈ˢ IndSpec.Fam S M ls ps is) : ∃ i x, t = tag i x := by
  obtain ⟨j, c, fs, -, -, -, rfl⟩ := IndSpec.Mem_of_mem_Fam S M ls hz ht
  exact ⟨_, _, rfl⟩

/-- **The fibre is a type of the result sort** (`typeU`), unconditionally: at a
proposition a truth value; above it a set of tagged values, which is
strict (no tagged value is the point or a member of it). -/
theorem Fam_mem_typeU (ps is : List V) : IndSpec.Fam S M ls ps is ∈ˢ (typeU (S.u₀ ls) : V) := by
  cases hz : S.z ls with
  | true =>
    have h := IndSpec.Fam_mem_univ S M ls ps is
    rw [(S.z_iff ls).mp hz] at h ⊢
    exact mem_typeU_zero.mpr h
  | false =>
    rw [mem_typeU_pos (S.u₀_ne_zero ls hz)]
    refine ⟨IndSpec.Fam_mem_univ S M ls ps is, Or.inr ⟨fun he => ?_, fun hpt => ?_⟩⟩
    · obtain ⟨z, hz'⟩ := exists_mem_pt (V := V)
      rw [← he] at hz'
      obtain ⟨i, x, rfl⟩ := IndSpec.tag_of_mem_Fam S M ls hz hz'
      rw [he] at hz'
      exact tag_not_mem_pt hz'
    · obtain ⟨i, x, hx⟩ := IndSpec.tag_of_mem_Fam S M ls hz hpt
      exact tag_ne_pt hx.symm

/-- **The fibres are admissible** (`adm`), unconditionally: at a proposition by
definition, above it as sets of tagged values. -/
theorem adm_Fam (ps is : List V) : IndSpec.adm S ls (IndSpec.Fam S M ls ps is) = IndSpec.Fam S M ls ps is := by
  cases hz : S.z ls with
  | true => exact IndSpec.adm_true S ls hz _
  | false =>
    refine IndSpec.adm_eq_self S ls fun x hx => ?_
    obtain ⟨i, y, rfl⟩ := IndSpec.tag_of_mem_Fam S M ls hz hx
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

/-! ## The bodies are bounded (new)

`appList_lamCtx` (β along a context) asks that the body's values lie in one stage. For the sets of the former and the
constructors this holds over every context, read in any assignment, with no typing. -/

section Bodies

variable {M' : Name → List Nat → V} {φ' : Name → Nat} {ρ : Nat → V} {Γ : List Expr}

/-- The body of a former's set, for a family of members of one stage. -/
theorem famSetF_bdd {F : List Nat → List V → List V → V} {n : Nat} (hF : ∀ ps is, F ls ps is ∈ˢ (univ n : V))
    (p i : (Nat → V) → List V) : BddCtx M' φ' ρ Γ fun ρ' => F ls (p ρ') (i ρ') :=
  .of_univ fun _ _ => hF _ _

/-- The body of the block's former. -/
theorem fam_bdd (p i : (Nat → V) → List V) :
    BddCtx M' φ' ρ Γ fun ρ' => IndSpec.Fam S M ls (p ρ') (i ρ') :=
  .of_univ fun _ _ => IndSpec.Fam_mem_univ S M ls _ _

/-- The body of a constructor's set. -/
theorem ctorBody_bdd (j m : Nat) : BddCtx M' φ' ρ Γ fun ρ' => IndSpec.ctorVal S ls j (readEnv m ρ') := by
  obtain ⟨l, -, hl⟩ := exists_stage_consList (M := M') (φ := φ') ρ Γ m
  refine ⟨l + 1, fun vs hvs => IndSpec.ctorVal_mem_univ S ls j fun v hv => ?_⟩
  unfold readEnv at hv
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
  exact hl vs hvs i (List.mem_range.mp hi)

end Bodies

end IndSpec

end ZfStages
