/-
SPDX-License-Identifier: Apache-2.0
Copied from con-leche (github.com/leanprover/con-leche), whitepaper/Fragment/IndSem.lean at commit
4d3983423b57b7aa127118e1677517e5b40b959e,
Apache License 2.0, a copy in bounded-fragment/LICENSE-con-leche;
part of bounded-fragment.
CHANGED: classic file in namespace BoundedFragment (made by this project's unpublished copy script);
bound premise `hbd : n ≤ SetLib.bound (V := V)` added to `listUnion_mem_univ`, `ctxSet_mem_univ`,
`nat_mem_univ`, `IndSpec.natsBelow_mem_univ`, `IndSpec.classBound_mem_univ`, and
`hbd : S.u₀ ls ≤ SetLib.bound (V := V)` (the family's sort level) to `IndSpec.fieldSet_mem_univ`,
`fitsSet_mem_univ`, `famOp_maps`, `oneSet_mem_typeU`, `oneSet_mem_univ`, `oneFam_inUniv`,
`bound_mem_univ`, `famOp_acc`, `famOp_mono`, `closedFam`, `Fam_mem_univ`, `Fam_inUniv`, `famOp_Fam`,
`mem_Fam`, `ctorVal_mem_Fam`, `Fam_induction`, `sepFam_inUniv`, `FitsFields_of_sep`, `mem_Fam_true`,
`mem_Fam_false`, `Fam_mem_typeU`, `adm_Fam`, `adm_Fam_of`; nested (container) material kept (it
threads mechanically); calls `S.f` of a copied `IndSpec` declaration written `IndSpec.f S` (the
`IndSpec` block opens `Fragment.IndSpec` for the class-free names); `closed_of_acc` called as
`AccIter.closed_of_acc` (see `Access.lean`); the
class-free `Fragment.NestInfo.maxFields`, `length_le_foldr_max`, `Fragment.NestInfo.length_le_maxFields`,
`IndSpec.u₀_ne_zero`, `getD_mem`, `constFam`, `ListNoRecDep` (and `.tail`, `.head`), `noRecDep_drop`, `skolem_pos`
are not copied (imported from the unchanged `Fragment.IndSem`).
-/

import BoundedFragment.IndCommon
import BoundedFragment.Access
import Fragment.IndSem


/-!
# The model of an inductive block: the family

What the type former and the constructors of a plain block (`IndSpec`,
`Decl.lean`) denote, and the laws about it that are pure set theory —
no derivation, no environment.  Everything here is at a fixed list of
concrete levels `ls` for the block's parameters (the valuation is
`valOf S.lparams ls`, `IndSpec.ψ`) and at fixed parameter values `ps`.

**The operator.**  A *family* is a function `W : List V → V` from
index values (innermost first) to sets, its fibres.  The block's
operator `famOp` sends a family `W` to the family whose fibre at `is`
is the set of **constructor values** `ctorVal j fs` — the tagged tuple
`tag j (tuple fs)` above a proposition, the point at one — of all
field lists `fs` *fitting* some constructor `j` relative to `W`, with
`is` that constructor's index expressions read under the fields.  A
field list fits (`FitsFields`) when each value is a member of its
field's set at the earlier values (`fieldSet`): an *ordinary* field's
set is its domain's denotation; a *reflexive* field's set is the
function space over the field's telescope into the fibres of `W` at the
field's index expressions — with an empty telescope (a *recursive*
field), the fibre itself; a *container* field's set is the **class
at the approximant**: the container's family — its set in the model,
`classSet` — read at the class's arguments with the fibre of `W` at
the nested occurrence's index expressions in the nested position.
The fibre is built as a set with the universe's operations: the
fitting lists of a constructor are a set of tuples (`fitsSet`, by
replacement and union along the fields), and the fibre is the image
of those with the right index values.

**The family** is the least fixed point of the operator inside the
set theory (`lfpFamSet`, `LfpSet.lean`), which exists because the
operator has a **closed family in the universe** — at a proposition
outright (`closedFam_zero`), above one by **accessibility**
(`closed_of_acc`, `Access.lean`): every constructor value depends on
a bounded subfamily of its input — and is a fixed point because the
operator is **monotone** on families in the universe, which
accessibility implies (`AccFam.mono`: the support in `W` is in the
larger `W'`; `famOp_mono`).  Accessibility is *by positivity*, field
kind by field kind — the proof the paper is about, `famOp_acc`, with
the bound `bound`, in both regimes (only its membership of the
universe, `bound_mem_univ`, needs a type):

* an **ordinary** field is read in `W`-free terms, so it contributes
  nothing to the support;
* a **recursive** field's value is a member of a fibre of `W`: its
  support is that one occurrence;
* a **reflexive** field's value is a function over its telescope into
  fibres of `W`: its support is one occurrence per fitting argument
  list — a set of tuples, a member of the universe when the
  telescope is;
* a **container** field's value is a member of the class at the fibre
  of `W` at the nested occurrence: its support is the value's own
  support in that fibre, coded inside the class's bound — the fact
  the operator asks of the container's clause (`ContClause`: in the
  universe, accessible with the bound `classBound`, and inhabited at
  the one-fibre set when inhabited at all), which the installation of a
  nested block proves from the container's positivity and the
  leastness of its fixed point (`NestSem.lean`); for a plain block
  there is no container and nothing is asked (`contOk_of_plain`).

Because no field reads an earlier recursive or container field
(`NoRecDep`, the block's own positivity condition: con-leche's
`structUsedLater` guard), the telescopes and the ordinary domains met
along an instance are the same at every family, which is what makes
the bound ONE set.
That the bound and the operator's fibres are members of the universe
is the **universe bound on the fields** (`DomsBounded`): the domains
met along an instance of any family in the universe are members of
the result universe — con-leche's `fieldsOk`, recorded at every hole
frame of the tuple space; the installation derives it from the
checker's field-sort check (`Ok`, `Decl.lean`) read in a model in which
the former denotes an arbitrary family (`InstallInd.lean`).

Con-leche: the hole operator of `ConLeche/Model/Env/BlockLfp.lean`
(`LfpClause.fibre`: a fibre is the set of injections of the spines
fitting a constructor; `fitAcc`: the fit is accessible),
accessibility by inversion of the positivity run, monotonicity derived
from it as here
(`ConLeche/Semantics/Inductives/HoleMono.lean`, `HoleAcc.lean`:
`MonoOn.pi`/`AccOn.pi` for a function space over a hole-free domain,
`MonoOn.holeApp`/`AccOn.holeApp` for a hole applied to hole-free
arguments — the fragment's reflexive and recursive clauses — and
`ConstOn` for a hole-free reading — the ordinary clause), the tagged
tuples of `ConLeche/SetModel/TaggedSum.lean` and `TupleTower.lean`,
the container clause of `Model/Env/BlockLfpMono.lean` (a
container's instance through its lfp clause) and
`SetModel/HoleClose.lean`, and the carrier `LfpDatum.carrier` as
`lfpTuple` of the operator.
-/

namespace BoundedFragment
open Fragment
open BoundedFragment.SetLib BoundedFragment.UnivLib BoundedFragment.IndLib

universe u

variable {V : Type u} [IndLib V]

/-! ## Tuples, read back; finite unions -/

open Classical in
/-- The list a tuple is the tuple of (`[]` off the tuples). -/
noncomputable def untuple (t : V) : List V :=
  if h : ∃ vs, (tuple vs : V) = t then Classical.choose h else []

theorem untuple_tuple (vs : List V) : untuple (tuple vs : V) = vs := by
  unfold untuple
  have h : ∃ ws, (tuple ws : V) = tuple vs := ⟨vs, rfl⟩
  rw [dite_eq_left h]
  exact tuple_inj (Classical.choose_spec h)

/-- The union of a list of sets. -/
noncomputable def listUnion : List V → V
  | [] => empty
  | A :: As => binUnion A (listUnion As)

theorem mem_listUnion {x : V} : ∀ {As : List V}, x ∈ˢ listUnion As ↔ ∃ A ∈ As, x ∈ˢ A
  | [] => by simp [listUnion, not_mem_empty]
  | A :: _ => by
    simp only [listUnion, mem_binUnion, List.mem_cons, exists_eq_or_imp]
    rw [mem_listUnion]

theorem listUnion_mem_univ {n : Nat} (hn : n ≠ 0) (hbd : n ≤ SetLib.bound (V := V)) :
    ∀ {As : List V}, (∀ A ∈ As, A ∈ˢ (univ n : V)) → listUnion As ∈ˢ (univ n : V)
  | [], _ => empty_mem_univ n hbd
  | A :: _, h =>
    binUnion_mem_univ hn hbd (h A List.mem_cons_self)
      (listUnion_mem_univ hn hbd fun B hB => h B (List.mem_cons_of_mem A hB))

/-- The set of tuples of value lists fitting a context (innermost
first): replacement and union along the context. -/
noncomputable def ctxSet (M : Name → List Nat → V) (φ : Name → Nat) (ρ : Nat → V) : List Expr → V
  | [] => sing (tuple [])
  | A :: Γ => famUnion (ctxSet M φ ρ Γ) fun t =>
      famUnion (interp M φ (consList (untuple t) ρ) A) fun y => sing (tuple (y :: untuple t))

theorem mem_ctxSet (M : Name → List Nat → V) (φ : Name → Nat) (ρ : Nat → V) :
    ∀ {Γ : List Expr} {x : V}, x ∈ˢ ctxSet M φ ρ Γ ↔ ∃ ys, FitsVals M φ ρ Γ ys ∧ x = tuple ys
  | [], x => by
    simp only [ctxSet, mem_sing]
    constructor
    · rintro rfl; exact ⟨[], trivial, rfl⟩
    · rintro ⟨ys, hys, rfl⟩
      cases ys with
      | nil => rfl
      | cons _ _ => exact hys.elim
  | A :: Γ, x => by
    simp only [ctxSet, mem_famUnion, mem_sing]
    constructor
    · rintro ⟨t, ht, y, hy, rfl⟩
      obtain ⟨ys, hys, rfl⟩ := (mem_ctxSet M φ ρ).mp ht
      rw [untuple_tuple] at hy ⊢
      exact ⟨y :: ys, ⟨hys, hy⟩, rfl⟩
    · rintro ⟨ys, hys, rfl⟩
      cases ys with
      | nil => exact hys.elim
      | cons y ys =>
        refine ⟨tuple ys, (mem_ctxSet M φ ρ).mpr ⟨ys, hys.1, rfl⟩, y, ?_, ?_⟩
        · rw [untuple_tuple]; exact hys.2
        · rw [untuple_tuple]

/-- The tuples of a context whose domains are members of a positive
universe are members of it. -/
theorem ctxSet_mem_univ (M : Name → List Nat → V) (φ : Name → Nat) {n : Nat} (hn : n ≠ 0)
    (hbd : n ≤ SetLib.bound (V := V)) :
    ∀ {Γ : List Expr} {ρ : Nat → V},
      (∀ i A, Γ[i]? = some A → ∀ vs, FitsVals M φ ρ (Γ.drop (i + 1)) vs →
        interp M φ (consList vs ρ) A ∈ˢ (univ n : V)) →
      ctxSet M φ ρ Γ ∈ˢ (univ n : V) ∧
        ∀ ys, FitsVals M φ ρ Γ ys → ∀ y ∈ ys, y ∈ˢ (univ n : V)
  | [], ρ, _ => by
    refine ⟨sing_mem_univ hn hbd (tuple_mem_univ hn hbd fun _ h => absurd h List.not_mem_nil), ?_⟩
    intro ys hys y hy
    cases ys with
    | nil => exact absurd hy List.not_mem_nil
    | cons _ _ => exact hys.elim
  | A :: Γ, ρ, hdom => by
    obtain ⟨ih, ihv⟩ := ctxSet_mem_univ M φ hn hbd (Γ := Γ) (ρ := ρ)
      fun i B hB vs hvs => hdom (i + 1) B hB vs hvs
    have hval : ∀ ys, FitsVals M φ ρ (A :: Γ) ys → ∀ y ∈ ys, y ∈ˢ (univ n : V) := by
      intro ys hys y hy
      cases ys with
      | nil => exact absurd hy List.not_mem_nil
      | cons y' ys =>
        rcases List.mem_cons.mp hy with rfl | hy
        · exact univ_trans hn hbd (hdom 0 A rfl ys hys.1) hys.2
        · exact ihv ys hys.1 y hy
    refine ⟨?_, hval⟩
    simp only [ctxSet]
    refine famUnion_mem_univ hn hbd ih fun t ht => ?_
    obtain ⟨ys, hys, rfl⟩ := (mem_ctxSet M φ ρ).mp ht
    rw [untuple_tuple]
    refine famUnion_mem_univ hn hbd (hdom 0 A rfl ys hys) fun y hy => ?_
    refine sing_mem_univ hn hbd (tuple_mem_univ hn hbd fun v hv => ?_)
    exact hval (y :: ys) ⟨hys, hy⟩ v hv

/-- Two environments under which a context's domains read alike at
fitting prefixes have the same fits and the same tuples. -/
theorem ctxSet_congr (M : Name → List Nat → V) (φ : Name → Nat) :
    ∀ {Γ : List Expr} {ρ ρ' : Nat → V},
      (∀ i A, Γ[i]? = some A → ∀ vs, FitsVals M φ ρ (Γ.drop (i + 1)) vs →
        interp M φ (consList vs ρ) A = interp M φ (consList vs ρ') A) →
      (∀ ys, FitsVals M φ ρ Γ ys ↔ FitsVals M φ ρ' Γ ys) ∧ ctxSet M φ ρ Γ = ctxSet M φ ρ' Γ
  | [], _, _, _ => ⟨fun ys => by cases ys <;> exact Iff.rfl, rfl⟩
  | A :: Γ, ρ, ρ', h => by
    obtain ⟨ihf, ihs⟩ := ctxSet_congr M φ (Γ := Γ) (ρ := ρ) (ρ' := ρ')
      fun i B hB vs hvs => h (i + 1) B hB vs hvs
    refine ⟨fun ys => ?_, ?_⟩
    · cases ys with
      | nil => exact Iff.rfl
      | cons y ys =>
        simp only [FitsVals_cons]
        rw [ihf ys]
        constructor
        · rintro ⟨hys, hy⟩
          exact ⟨hys, by rwa [← h 0 A rfl ys (by simpa using (ihf ys).mpr hys)]⟩
        · rintro ⟨hys, hy⟩
          exact ⟨hys, by rwa [h 0 A rfl ys (by simpa using (ihf ys).mpr hys)]⟩
    · simp only [ctxSet]
      rw [ihs]
      refine famUnion_congr fun t ht => ?_
      obtain ⟨ys, hys, rfl⟩ := (mem_ctxSet M φ ρ').mp ht
      rw [untuple_tuple, h 0 A rfl ys (by simpa using (ihf ys).mpr hys)]

/-! ## Numerals -/

theorem nat_mem_univ {n : Nat} (hn : n ≠ 0) (hbd : n ≤ SetLib.bound (V := V)) (k : Nat) :
    (nat k : V) ∈ˢ univ n :=
  univ_trans hn hbd (omega_mem_univ hn hbd) (mem_omega.mpr ⟨k, rfl⟩)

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

/-- **Re-typing**: a member of a function space over a context whose
applications at every fitting argument list land in other fibres is a
member of the function space into those fibres — both bodies types. -/
theorem piCtx_retype (M : Name → List Nat → V) (φ : Name → Nat) {ρ : Nat → V}
    {Γ : List Expr} {G G' : (Nat → V) → V} {f : V} (hf : f ∈ˢ piCtx M φ ρ Γ G)
    (hG : Γ ≠ [] → ∀ ys, FitsVals M φ ρ Γ ys → IsTy (G (consList ys ρ)))
    (h : ∀ ys, FitsVals M φ ρ Γ ys → appList f ys.reverse ∈ˢ G' (consList ys ρ))
    (hG' : Γ ≠ [] → ∀ ys, FitsVals M φ ρ Γ ys → IsTy (G' (consList ys ρ))) :
    f ∈ˢ piCtx M φ ρ Γ G' := by
  cases Γ with
  | nil => exact h [] trivial
  | cons A Γ =>
    rw [← lamCtx_eta M φ hf hG]
    refine lamCtx_mem_piCtx M φ (fun ys hys => ?_) (hG' (List.cons_ne_nil A Γ))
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
itself when the telescope is empty; for a container field the class
at the fibre of `W` at the nested occurrence's index expressions
(`classSet`: the container's family, read at the class's arguments
with that fibre in the nested position; a plain block has no
container field, and the clause is empty).  Con-leche: a field's
reading with holes, `LfpDatum.fields`, read at the hole frame of the
tuple (`HFits`, `BlockLfp.lean`); the container clause `contApp`
through the container's lfp clause (`BlockLfpMono.lean`). -/
noncomputable def fieldSet (W : List V → V) (ps fs : List V) : Field → V
  | .ordinary A => interp M (S.ψ ls) (consList fs (envP ps)) A
  | .reflexive tele es =>
    piCtx M (S.ψ ls) (consList fs (envP ps)) tele fun ρ' => IndSpec.reflBody S ls tele (W (IndSpec.idxVals S M ls ρ' es))
  | .container =>
    match S.nest with
    | some N => IndSpec.classSet S M ls N ps (W (IndSpec.memberIdx S M ls N ps))
    | none => empty

/-- The container clause, when the block has a class. -/
theorem fieldSet_container {N : NestInfo} (hN : S.nest = some N) (W : List V → V) (ps fs : List V) :
    IndSpec.fieldSet S M ls W ps fs .container = IndSpec.classSet S M ls N ps (W (IndSpec.memberIdx S M ls N ps)) := by
  simp [fieldSet, hN]

/-- No container clause without a class. -/
theorem fieldSet_container_none (hpl : S.nest = none) (W : List V → V) (ps fs : List V) :
    IndSpec.fieldSet S M ls W ps fs .container = empty := by
  simp [fieldSet, hpl]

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

/-! ## What the operator asks of the container's clause

A container field reads the class at the approximant's fibre at the
nested occurrence.  For the operator to be accessible, the class must
be, in the parameter set: it stays in the result universe, and every
member of the class at `X` has a support
in `X` — occurrences in `X`, coded inside one set fixed by the
specification (`classBound`: the finite paths over the container's
field positions, the bound of the container's own accessibility in
the parameter, `Access.lean`'s `lfpP_acc`) — such that the member is
in the class at every parameter set of the universe holding the
support.  And for the block's bound to be one set the class at the
one-fibre set must be inhabited when the class is inhabited at all
(a container value's stand-in when the fields are read off the
family, `toFam`).  The class reads the container at the admissible
part of a set (`adm`, `IndCommon.lean`), which is a type: the
container's nested parameter ranges over a sort.  These are the facts `ContClause` lists; the
installation of a nested block proves them from the container's
positivity and the leastness of its fixed point (`NestSem.lean`,
`contClause_of`), and nothing is asked of a plain block
(`contOk_of_plain`).  Con-leche: the container case of
`Model/Env/BlockLfpMono.lean` (monotone through the container's lfp
clause), `Model/Inductives/ContAcc.lean` (accessible). -/

/-- The numerals below `n`: `{nat 0, …, nat (n - 1)}`. -/
noncomputable def natsBelow (n : Nat) : V := sep omega fun z => idx z < n

theorem mem_natsBelow {n : Nat} {z : V} : z ∈ˢ natsBelow n ↔ ∃ k, k < n ∧ z = nat k := by
  unfold natsBelow
  rw [mem_sep, mem_omega]
  constructor
  · rintro ⟨⟨k, rfl⟩, hk⟩
    rw [idx_nat] at hk
    exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨⟨k, rfl⟩, by rw [idx_nat]; exact hk⟩

theorem natsBelow_mem_univ {n : Nat} (hn : n ≠ 0) (hbd : n ≤ SetLib.bound (V := V)) (m : Nat) :
    (natsBelow m : V) ∈ˢ univ n :=
  sep_mem_univ hbd (omega_mem_univ hn hbd)

/-- Some member of a set, if it has one; the point if not. -/
noncomputable def pickMem (A : V) : V :=
  open Classical in if h : ∃ v, v ∈ˢ A then Classical.choose h else pt

theorem pickMem_mem {A : V} (h : ∃ v, v ∈ˢ A) : pickMem A ∈ˢ A := by
  unfold pickMem; rw [dite_eq_left h]; exact Classical.choose_spec h

/-! Class-free, so not copied: `Fragment.NestInfo.maxFields`, `length_le_foldr_max` and
`Fragment.NestInfo.length_le_maxFields` (the first and last declared at `_root_.Fragment` by upstream)
are imported from the unchanged `Fragment.IndSem`. -/

/-- **The class's bound**: the finite paths over the container's field
positions — the bound of the container's family's accessibility in
the parameter set (`lfpP_acc`, the paths over the container's joint
bound, which is one code per field position).  Empty for a plain
block. -/
noncomputable def classBound : V :=
  match S.nest with
  | some N => accPaths (natsBelow N.maxFields)
  | none => empty

theorem classBound_mem_univ {n : Nat} (hn : n ≠ 0) (hbd : n ≤ SetLib.bound (V := V)) :
    IndSpec.classBound S ∈ˢ (univ n : V) := by
  unfold classBound
  split
  · exact accPaths_mem_univ hn hbd (natsBelow_mem_univ hn hbd _)
  · exact empty_mem_univ n hbd

/-- **The container's clause, as the operator needs it** at the
parameters `ps` (see the section heading): the class is in the result
universe, accessible with the class's bound, and inhabited at the
one-fibre set when inhabited at all.  That it grows with the parameter
set is not a field: it follows from accessibility
(`ContClause.mono`). -/
structure ContClause (N : NestInfo) (ps : List V) : Prop where
  /-- The class at a parameter set of the universe is in the universe. -/
  mem_univ : ∀ X, X ∈ˢ (univ (S.u₀ ls) : V) → IndSpec.classSet S M ls N ps X ∈ˢ (univ (S.u₀ ls) : V)
  /-- Every member of the class at `X` has a support in `X`, coded in
  the class's bound, carrying it to the class at every parameter set
  holding the support. -/
  acc : ∀ X, X ∈ˢ (univ (S.u₀ ls) : V) → ∀ v, v ∈ˢ IndSpec.classSet S M ls N ps X →
    ∃ (B : V) (g : V → V), B ⊆ˢ IndSpec.classBound S ∧ (∀ b, b ∈ˢ B → g b ∈ˢ X) ∧
      ∀ X', X' ∈ˢ (univ (S.u₀ ls) : V) → (∀ b, b ∈ˢ B → g b ∈ˢ X') → v ∈ˢ IndSpec.classSet S M ls N ps X'
  /-- The class at a parameter set of the universe with an admissible
  member is inhabited when the class at some parameter set of the
  universe is. -/
  inhab : ∀ X Y, X ∈ˢ (univ (S.u₀ ls) : V) → Y ∈ˢ (univ (S.u₀ ls) : V) → (∃ y, y ∈ˢ IndSpec.adm S ls Y) →
    (∃ v, v ∈ˢ IndSpec.classSet S M ls N ps X) → ∃ v, v ∈ˢ IndSpec.classSet S M ls N ps Y

/-- **The class grows with the parameter set**, by accessibility: the
support in `X` is in the larger `Y`.  Con-leche: `AccTuple.monoTuple`
at the container instance. -/
theorem ContClause.mono {S : IndSpec} {M : Name → List Nat → V} {ls : List Nat} {N : NestInfo}
    {ps : List V} (h : IndSpec.ContClause S M ls N ps) {X Y : V}
    (hXY : X ⊆ˢ Y) (hX : X ∈ˢ (univ (S.u₀ ls) : V)) (hY : Y ∈ˢ (univ (S.u₀ ls) : V)) :
    IndSpec.classSet S M ls N ps X ⊆ˢ IndSpec.classSet S M ls N ps Y := by
  intro v hv
  obtain ⟨B, g, -, hg, hs⟩ := h.acc X hX v hv
  exact hs Y hY fun b hb => hXY _ (hg b hb)

/-- **The container's clause holds**, when the block has a class
(vacuous for a plain block). -/
def ContOk (ps : List V) : Prop := ∀ N, S.nest = some N → IndSpec.ContClause S M ls N ps

theorem contOk_of_plain (hpl : S.nest = none) (ps : List V) : IndSpec.ContOk S M ls ps := by
  intro N hN
  rw [hpl] at hN
  cases hN

/-! ## The operator -/

/-- **The fitting lists of a field list, as a set of tuples**:
replacement and union along the fields (innermost first).
Con-leche builds the fibre the same way, by replacement over the
spines (`BlockLfp.lean`, `fibre`). -/
noncomputable def fitsSet (W : List V → V) (ps : List V) : List Field → V
  | [] => sing (tuple [])
  | f :: fs => famUnion (fitsSet W ps fs) fun t =>
      famUnion (IndSpec.fieldSet S M ls W ps (untuple t) f) fun v => sing (tuple (v :: untuple t))

theorem mem_fitsSet {W : List V → V} {ps : List V} :
    ∀ {fields : List Field} {x : V},
      x ∈ˢ IndSpec.fitsSet S M ls W ps fields ↔ ∃ fs, IndSpec.FitsFields S M ls W ps fields fs ∧ x = tuple fs
  | [], x => by
    simp only [fitsSet, mem_sing]
    constructor
    · rintro rfl; exact ⟨[], trivial, rfl⟩
    · rintro ⟨fs, hfs, rfl⟩
      cases fs with
      | nil => rfl
      | cons _ _ => exact hfs.elim
  | f :: fields, x => by
    simp only [fitsSet, mem_famUnion, mem_sing]
    constructor
    · rintro ⟨t, ht, v, hv, rfl⟩
      obtain ⟨fs, hfs, rfl⟩ := mem_fitsSet.mp ht
      rw [untuple_tuple] at hv ⊢
      exact ⟨v :: fs, ⟨hfs, hv⟩, rfl⟩
    · rintro ⟨fs, hfs, rfl⟩
      cases fs with
      | nil => exact hfs.elim
      | cons v fs =>
        refine ⟨tuple fs, mem_fitsSet.mpr ⟨fs, hfs.1, rfl⟩, v, ?_, ?_⟩
        · rw [untuple_tuple]; exact hfs.2
        · rw [untuple_tuple]

/-- **The fibre of constructor `j`** at the family `W` and the index
values `is`: the constructor values of the fitting lists whose index
expressions read as `is`. -/
noncomputable def ctorFibre (W : List V → V) (ps is : List V) (j : Nat) (c : CtorSpec) : V :=
  open Classical in
  image (fun t => IndSpec.ctorVal S ls j (untuple t))
    (sep (IndSpec.fitsSet S M ls W ps c.fields) fun t =>
      is = IndSpec.idxVals S M ls (consList (untuple t) (envP ps)) c.idx)

/-- **The block's operator** on families: the fibre at `is` is the
union over the constructors of their fibres.  Con-leche: the hole
operator `holeOp` (`BlockDatum.lean`), the operator of
`LfpClause.functor`. -/
noncomputable def famOp (ps : List V) (W : List V → V) (is : List V) : V :=
  listUnion ((List.range S.n).map fun j => IndSpec.ctorFibre S M ls W ps is j (S.ctors.getD j ⟨"", [], []⟩))

/-- **A constructor instance over a family** at `is`: `x` is the
constructor value of fields fitting some constructor at `W`, with
`is` that constructor's index expressions read under the fields.
Con-leche: `HFits` with the injection, the right-hand side of
`LfpClause.fibre`. -/
def Inst (W : List V → V) (ps is : List V) (x : V) : Prop :=
  ∃ j c fs, S.ctors[j]? = some c ∧ IndSpec.FitsFields S M ls W ps c.fields fs ∧
    is = IndSpec.idxVals S M ls (consList fs (envP ps)) c.idx ∧ x = IndSpec.ctorVal S ls j fs

/-- **What the operator is**: the members of its fibre at `is` are the
constructor instances over the input family at `is`.  Con-leche:
`LfpClause.fibre`. -/
theorem mem_famOp {ps : List V} {W : List V → V} {is : List V} {x : V} :
    x ∈ˢ IndSpec.famOp S M ls ps W is ↔ IndSpec.Inst S M ls W ps is x := by
  unfold famOp Inst
  rw [mem_listUnion]
  constructor
  · rintro ⟨A, hA, hx⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hA
    have hj' : j < S.n := List.mem_range.mp hj
    unfold ctorFibre at hx
    rw [mem_image] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    rw [mem_sep] at ht
    obtain ⟨ht, his⟩ := ht
    obtain ⟨fs, hfs, rfl⟩ := (IndSpec.mem_fitsSet S M ls).mp ht
    rw [untuple_tuple] at his ⊢
    refine ⟨j, S.ctors.getD j ⟨"", [], []⟩, fs, ?_, hfs, his, rfl⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
    rfl
  · rintro ⟨j, c, fs, hc, hfs, his, rfl⟩
    have hj : j < S.n := (List.getElem?_eq_some_iff.mp hc).1
    have hcd : S.ctors.getD j ⟨"", [], []⟩ = c := by
      rw [List.getD_eq_getElem?_getD, hc]; rfl
    refine ⟨_, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, ?_⟩
    unfold ctorFibre
    rw [hcd, mem_image]
    refine ⟨tuple fs, ?_, by rw [untuple_tuple]⟩
    rw [mem_sep, untuple_tuple]
    exact ⟨(IndSpec.mem_fitsSet S M ls).mpr ⟨fs, hfs, rfl⟩, his⟩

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
universe, and so is every entry of a reflexive field's telescope at
every fitting prefix of the telescope.  Con-leche: the constructors'
fields are small at every hole frame of the tuple space
(`LfpClause.fieldsOk`, `ConLeche/Model/Env/BlockLfp.lean`, the
install's `FieldsOkB`); the installation derives it from the checker's
field-sort check read in a model in which the former denotes the
one-fibre family (`domsBounded_of`, `InstallInd.lean`), whence every
family by `domsBounded_of_fam`. -/
def DomsBounded (ps : List V) : Prop :=
  S.z ls = false → ∀ W, InUniv (S.u₀ ls) W → ∀ c ∈ S.ctors, ∀ k f,
    c.fields[c.fields.length - 1 - k]? = some f → k < c.fields.length →
    ∀ fs, IndSpec.FitsFields S M ls W ps (c.fields.drop (c.fields.length - k)) fs →
      match f with
      | .ordinary A => interp M (S.ψ ls) (consList fs (envP ps)) A ∈ˢ (univ (S.u₀ ls) : V)
      | .reflexive tele _ => ∀ t T, tele[t]? = some T → ∀ ys,
          FitsVals M (S.ψ ls) (consList fs (envP ps)) (tele.drop (t + 1)) ys →
          interp M (S.ψ ls) (consList ys (consList fs (envP ps))) T ∈ˢ (univ (S.u₀ ls) : V)
      | .container => True

/-! Class-free, so not copied: `u₀_ne_zero` is imported from the unchanged `Fragment.IndSem`. -/


/-! ### The bound reads the levels through the valuation only -/

theorem adm_congr_ls {ls' : List Nat} (h : S.ψ ls = S.ψ ls') : IndSpec.adm S ls = (IndSpec.adm S ls' : V → V) := by
  funext X
  have hz : S.z ls = S.z ls' := by unfold z u₀; rw [h]
  unfold adm
  rw [hz]

theorem classSet_congr_ls {ls' : List Nat} (h : S.ψ ls = S.ψ ls') (N : NestInfo) :
    IndSpec.classSet S M ls N = IndSpec.classSet S M ls' N := by
  funext ps X
  unfold classSet
  rw [IndSpec.adm_congr_ls S ls h]
  simp only [classArgsV, lsK, h]

theorem fieldSet_congr_ls {ls' : List Nat} (h : S.ψ ls = S.ψ ls') (W : List V → V) (ps fs : List V) :
    ∀ f : Field, IndSpec.fieldSet S M ls W ps fs f = IndSpec.fieldSet S M ls' W ps fs f
  | .ordinary _ => by simp only [fieldSet, h]
  | .reflexive _ _ => by simp only [fieldSet, idxVals, reflBody, IndSpec.adm_congr_ls S ls h, h]
  | .container => by
    simp only [fieldSet, IndSpec.classSet_congr_ls S M ls h, memberIdx, idxVals, h]

/-- The container's clause depends on the levels only through the
block's valuation. -/
theorem ContOk_congr_ls {ls' : List Nat} (h : S.ψ ls = S.ψ ls') {ps : List V}
    (hc : IndSpec.ContOk S M ls ps) : IndSpec.ContOk S M ls' ps := by
  intro N hN
  have hu : S.u₀ ls = S.u₀ ls' := by unfold u₀; rw [h]
  obtain ⟨h1, h2, h3⟩ := hc N hN
  rw [IndSpec.classSet_congr_ls S M ls h N] at h1 h2 h3
  rw [IndSpec.adm_congr_ls S ls h] at h3
  rw [hu] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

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

/-- A field's set at fitting earlier values is a member of the result
universe (above a proposition). -/
theorem fieldSet_mem_univ {ps : List V} (hz : S.z ls = false) (hbd : S.u₀ ls ≤ SetLib.bound (V := V))
    (hb : IndSpec.DomsBounded S M ls ps)
    (hco : IndSpec.ContOk S M ls ps)
    {W : List V → V} (hW : InUniv (S.u₀ ls) W) {c : CtorSpec} (hc : c ∈ S.ctors) {k : Nat}
    {f : Field} (hf : c.fields[c.fields.length - 1 - k]? = some f) (hk : k < c.fields.length)
    {fs : List V} (hfs : IndSpec.FitsFields S M ls W ps (c.fields.drop (c.fields.length - k)) fs) :
    IndSpec.fieldSet S M ls W ps fs f ∈ˢ (univ (S.u₀ ls) : V) := by
  have hb' := hb hz W hW c hc k f hf hk fs hfs
  cases f with
  | ordinary A => exact hb'
  | reflexive tele es =>
    simp only [fieldSet]
    exact piCtx_mem_univ M _ (S.u₀_ne_zero ls hz) hbd hb' fun _ _ =>
      IndSpec.reflBody_mem_univ S ls _ hbd (hW _)
  | container =>
    cases hN : S.nest with
    | none => rw [IndSpec.fieldSet_container_none S M ls hN]; exact empty_mem_univ _ hbd
    | some N => rw [IndSpec.fieldSet_container S M ls hN]; exact (hco N hN).mem_univ _ (hW _)

/-- The fitting lists of the fields before a position are a set of
the result universe, with members of it as entries (above a
proposition). -/
theorem fitsSet_mem_univ {ps : List V} (hz : S.z ls = false) (hbd : S.u₀ ls ≤ SetLib.bound (V := V))
    (hb : IndSpec.DomsBounded S M ls ps)
    (hco : IndSpec.ContOk S M ls ps)
    {W : List V → V} (hW : InUniv (S.u₀ ls) W) {c : CtorSpec} (hc : c ∈ S.ctors) :
    ∀ k, k ≤ c.fields.length →
      IndSpec.fitsSet S M ls W ps (c.fields.drop (c.fields.length - k)) ∈ˢ (univ (S.u₀ ls) : V) ∧
      ∀ fs, IndSpec.FitsFields S M ls W ps (c.fields.drop (c.fields.length - k)) fs →
        ∀ v ∈ fs, v ∈ˢ (univ (S.u₀ ls) : V)
  | 0, _ => by
    have hn := S.u₀_ne_zero ls hz
    rw [Nat.sub_zero, List.drop_length]
    refine ⟨sing_mem_univ hn hbd (tuple_mem_univ hn hbd fun _ h => absurd h List.not_mem_nil), ?_⟩
    intro fs hfs v hv
    cases fs with
    | nil => exact absurd hv List.not_mem_nil
    | cons _ _ => exact hfs.elim
  | k + 1, hk => by
    have hn := S.u₀_ne_zero ls hz
    obtain ⟨ih, ihv⟩ := fitsSet_mem_univ hz hbd hb hco hW hc k (by omega)
    have hi : c.fields.length - (k + 1) < c.fields.length := by omega
    have hd := List.drop_eq_getElem_cons hi
    rw [show c.fields.length - (k + 1) + 1 = c.fields.length - k by omega] at hd
    have hf : c.fields[c.fields.length - 1 - k]? = some c.fields[c.fields.length - (k + 1)] := by
      rw [show c.fields.length - 1 - k = c.fields.length - (k + 1) by omega]
      exact List.getElem?_eq_getElem hi
    rw [hd]
    have hval : ∀ fs, IndSpec.FitsFields S M ls W ps (c.fields[c.fields.length - (k + 1)] ::
        c.fields.drop (c.fields.length - k)) fs → ∀ v ∈ fs, v ∈ˢ (univ (S.u₀ ls) : V) := by
      intro fs hfs v hv
      cases fs with
      | nil => exact absurd hv List.not_mem_nil
      | cons v' fs =>
        rcases List.mem_cons.mp hv with rfl | hv
        · exact univ_trans hn hbd (IndSpec.fieldSet_mem_univ S M ls hz hbd hb hco hW hc hf (by omega) hfs.1)
            hfs.2
        · exact ihv fs hfs.1 v hv
    refine ⟨?_, hval⟩
    simp only [fitsSet]
    refine famUnion_mem_univ hn hbd ih fun t ht => ?_
    obtain ⟨fs, hfs, rfl⟩ := (IndSpec.mem_fitsSet S M ls).mp ht
    rw [untuple_tuple]
    refine famUnion_mem_univ hn hbd (IndSpec.fieldSet_mem_univ S M ls hz hbd hb hco hW hc hf (by omega) hfs)
      fun v hv => ?_
    exact sing_mem_univ hn hbd (tuple_mem_univ hn hbd fun w hw => hval (v :: fs) ⟨hfs, hv⟩ w hw)

/-! Class-free, so not copied: `getD_mem` is imported from the unchanged `Fragment.IndSem`. -/

/-- **The operator maps families in the universe to families in the
universe**: at a proposition its fibres are truth values; above one
they are sets of tagged tuples of members, built by replacement and
union from sets of the universe (the class's membership in the
universe from the container's clause).  Con-leche: `LfpClause.functor`'s
second conjunct, from `fieldsOk`. -/
theorem famOp_maps {ps : List V} (hbd : S.u₀ ls ≤ SetLib.bound (V := V)) (hb : IndSpec.DomsBounded S M ls ps)
    (hco : IndSpec.ContOk S M ls ps) :
    MapsFam (S.u₀ ls) (IndSpec.famOp S M ls ps) := by
  intro W hW is
  cases hz : S.z ls with
  | true =>
    rw [(S.z_iff ls).mp hz]
    refine mem_univ_zero.mpr fun x hx => ?_
    obtain ⟨j, c, fs, -, -, -, rfl⟩ := (IndSpec.mem_famOp S M ls).mp hx
    simp [ctorVal, hz]
  | false =>
    have hn := S.u₀_ne_zero ls hz
    unfold famOp
    refine listUnion_mem_univ hn hbd fun A hA => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hA
    have hc := S.getD_mem (List.mem_range.mp hj)
    obtain ⟨hset, hval⟩ := IndSpec.fitsSet_mem_univ S M ls hz hbd hb hco hW hc _ (Nat.le_refl _)
    rw [Nat.sub_self, List.drop_zero] at hset hval
    unfold ctorFibre
    refine image_mem_univ hn hbd (sep_mem_univ hbd hset) fun t ht => ?_
    obtain ⟨fs, hfs, rfl⟩ := (IndSpec.mem_fitsSet S M ls).mp (mem_sep.mp ht).1
    rw [untuple_tuple]
    simp only [ctorVal, hz, Bool.false_eq_true, ite_false]
    exact tag_mem_univ hn hbd (tuple_mem_univ hn hbd fun v hv => hval fs hfs v (List.mem_reverse.mp hv))

/-! ## The one-fibre family: reading the fields off the family

No field reads an earlier recursive or container field (`NoRecDep`),
so the ordinary domains and the telescopes met along an instance of
any family are those met along an instance of a **constant family**
(`constFam Y`) at the same ordinary values — the recursive values
replaced by that family's canonical member of the field's set (a
member `y` of `Y` abstracted over the telescope), and the container
values by a member of the class at `Y`, which the container's clause
supplies (`ContClause.inhab`; `toFam`).  At the **one-fibre set**
(`oneSet`: `{pt}` at a proposition, a singleton of a tagged value
above it — a type either way, so the former may denote it in a
model) this is how the support bound is ONE set,
independent of the family (`bound`), and how the universe bound on the
fields at every family follows from the bound at that one family
(`domsBounded_of_fam`).  Con-leche: the frame walk at
arbitrary recursive slots (`structUsedLater`, `Positivity.lean`;
`InvOn`, `HoleAcc.lean`). -/

/-! Class-free, so not copied: `constFam` is imported from the unchanged `Fragment.IndSem`. -/

/-- **The one-fibre set**: `{pt}` at a proposition; above it a
singleton of a tagged value — a type of the result universe either
way, with an admissible member (`oneVal`). -/
noncomputable def oneSet : V := if S.z ls then one else sing (tag 0 empty)

/-- The one-fibre set's member. -/
noncomputable def oneVal : V := if S.z ls then pt else tag 0 empty

/-- The one-fibre family. -/
noncomputable def oneFam : List V → V := constFam (IndSpec.oneSet S ls)

theorem oneVal_mem_adm : (IndSpec.oneVal S ls : V) ∈ˢ IndSpec.adm S ls (IndSpec.oneSet S ls) := by
  unfold oneVal oneSet
  rw [mem_adm]
  cases S.z ls
  · simp only [Bool.false_eq_true, ite_false]
    exact ⟨mem_sing.mpr rfl, fun _ => ⟨tag_ne_pt, tag_not_mem_pt⟩⟩
  · simp only [ite_true]
    exact ⟨mem_one.mpr rfl, fun h => nomatch h⟩

theorem oneVal_mem : (IndSpec.oneVal S ls : V) ∈ˢ IndSpec.oneSet S ls := IndSpec.adm_sub S ls _ _ (IndSpec.oneVal_mem_adm S ls)

theorem oneSet_zero (hz : S.z ls = true) : (IndSpec.oneSet S ls : V) ∈ˢ (univ 0 : V) := by
  unfold oneSet; simp only [hz, ite_true]; exact one_mem_univ_zero

/-- **The one-fibre set is a type** of the result universe. -/
theorem oneSet_mem_typeU (hbd : S.u₀ ls ≤ SetLib.bound (V := V)) :
    (IndSpec.oneSet S ls : V) ∈ˢ (typeU (S.u₀ ls) : V) := by
  cases hz : S.z ls with
  | true =>
    rw [(S.z_iff ls).mp hz, mem_typeU_zero]; exact IndSpec.oneSet_zero S ls hz
  | false =>
    have h0 := S.u₀_ne_zero ls hz
    unfold oneSet
    simp only [hz, Bool.false_eq_true, ite_false]
    rw [mem_typeU_pos h0]
    refine ⟨sing_mem_univ h0 hbd (tag_mem_univ h0 hbd (empty_mem_univ _ hbd)), Or.inr ⟨fun he => ?_,
      fun h => tag_ne_pt (mem_sing.mp h).symm⟩⟩
    obtain ⟨z, hz'⟩ := exists_mem_pt (V := V)
    rw [← he] at hz'
    have := mem_sing.mp hz'
    rw [this, he] at hz'
    exact tag_not_mem_pt hz'

/-- The one-fibre set is admissible. -/
theorem adm_oneSet : IndSpec.adm S ls (IndSpec.oneSet S ls : V) = IndSpec.oneSet S ls := by
  cases hz : S.z ls with
  | true => unfold adm; rw [hz]; rfl
  | false =>
    refine IndSpec.adm_eq_self S ls fun x hx => ?_
    unfold oneSet at hx
    simp only [hz, Bool.false_eq_true, ite_false] at hx
    rw [mem_sing.mp hx]
    exact ⟨tag_ne_pt, tag_not_mem_pt⟩

theorem oneSet_mem_univ (hbd : S.u₀ ls ≤ SetLib.bound (V := V)) :
    (IndSpec.oneSet S ls : V) ∈ˢ (univ (S.u₀ ls) : V) :=
  mem_univ_of_mem_typeU (IndSpec.oneSet_mem_typeU S ls hbd)

theorem oneFam_inUniv (hbd : S.u₀ ls ≤ SetLib.bound (V := V)) :
    InUniv (S.u₀ ls) (IndSpec.oneFam S ls : List V → V) := fun _ => IndSpec.oneSet_mem_univ S ls hbd

/-- A container value's stand-in at the constant family `Y`: a member
of the class at `Y`, if any. -/
noncomputable def contAt (Y : V) (ps : List V) : V :=
  match S.nest with
  | some N => pickMem (IndSpec.classSet S M ls N ps Y)
  | none => pt

/-- An instance's values with every recursive value replaced by the
constant family `Y`'s canonical member of its field's set (the value
`y` abstracted over the telescope), and every container value by its
stand-in.  (`toFam one pt` is the one-fibre family's.) -/
noncomputable def toFam (Y y : V) (ps : List V) : List Field → List V → List V
  | f :: fields, v :: vs =>
    (match f with
      | .reflexive tele _ =>
        lamCtx M (S.ψ ls) (consList (toFam Y y ps fields vs) (envP ps)) tele fun _ => y
      | .container => IndSpec.contAt S M ls Y ps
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

/-- **A fitting list fits a constant family once its recursive and
container values are replaced** — the family `Y` in the universe,
inhabited by `y`, a truth value at a proposition. -/
theorem FitsFields_toFam {ps : List V} (hco : IndSpec.ContOk S M ls ps) {W : List V → V}
    (hW : InUniv (S.u₀ ls) W) {Y y : V} (hY : Y ∈ˢ (univ (S.u₀ ls) : V)) (hy : y ∈ˢ IndSpec.adm S ls Y)
    (hY0 : S.z ls = true → Y ∈ˢ (univ 0 : V)) :
    ∀ {L : List Field} {fs : List V}, ListNoRecDep L → IndSpec.FitsFields S M ls W ps L fs →
      IndSpec.FitsFields S M ls (constFam Y) ps L (IndSpec.toFam S M ls Y y ps L fs)
  | [], [], _, _ => trivial
  | f :: L, v :: fs, hnr, hf => by
    refine ⟨FitsFields_toFam hco hW hY hy hY0 hnr.tail hf.1, ?_⟩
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
      show lamCtx M (S.ψ ls) _ tele (fun _ => y) ∈ˢ piCtx M (S.ψ ls) _ tele _
      cases tele with
      | nil => exact IndSpec.adm_sub S ls _ _ hy
      | cons T tele =>
        refine lamCtx_mem_piCtx M _ (fun _ _ => ?_) fun _ _ => IndSpec.IsTy_reflBody S ls (List.cons_ne_nil T tele) hY0
        unfold reflBody; rw [ite_eq_right (List.cons_ne_nil T tele)]; exact hy
    | container =>
      have hv := hf.2
      cases hN : S.nest with
      | none => rw [IndSpec.fieldSet_container_none S M ls hN] at hv; exact absurd hv (not_mem_empty v)
      | some N =>
        rw [IndSpec.fieldSet_container S M ls hN] at hv
        show IndSpec.contAt S M ls Y ps ∈ˢ IndSpec.fieldSet S M ls (constFam Y) ps _ .container
        rw [IndSpec.fieldSet_container S M ls hN]
        unfold contAt
        rw [hN]
        exact pickMem_mem ((hco N hN).inhab _ _ (hW _) hY ⟨y, hy⟩ ⟨v, hv⟩)
  | [], _ :: _, _, hf => hf.elim
  | _ :: _, [], _, hf => hf.elim

/-- A reflexive field's telescope has the same tuples at the values
and at the replaced values. -/
theorem ctxSet_toFam (Y y : V) (ps : List V) {L : List Field} {tele es : List Expr} {fs : List V}
    (hnr : fieldNoRecDep L (.reflexive tele es)) :
    ctxSet M (S.ψ ls) (consList fs (envP ps)) tele
      = ctxSet M (S.ψ ls) (consList (IndSpec.toFam S M ls Y y ps L fs) (envP ps)) tele := by
  refine (ctxSet_congr M (S.ψ ls) fun t T hT ys hys => ?_).2
  have hl := FitsVals_length M _ hys
  have hd : ys.length = tele.length - 1 - t := by
    rw [hl, List.length_drop]; omega
  rw [IndSpec.interp_toFam S M ls Y y ps (envP ps) T hd fun i f hf hr => (hnr i f hf hr).1 t T hT]

/-- **The universe bound on the fields, from one constant family**:
no field reads an earlier recursive or container field, so the
domains met along an instance of any family are those met along the
instance with its recursive and container values replaced
(`toFam`), which fits the constant family `Y`.  So the bound at
every family of the universe follows from the bound at `Y` alone —
which the installation reads off the checker's typing in a model
whose former is that family (a family of types,
`InstallInd.lean`), where an arbitrary family of the universe would
not be one. -/
theorem domsBounded_of_fam {ps : List V} (hnr : S.NoRecDep) (hco : IndSpec.ContOk S M ls ps) {Y y : V}
    (hY : S.z ls = false → Y ∈ˢ (univ (S.u₀ ls) : V)) (hy : y ∈ˢ IndSpec.adm S ls Y)
    (h : S.z ls = false → ∀ c ∈ S.ctors, ∀ k f,
      c.fields[c.fields.length - 1 - k]? = some f → k < c.fields.length →
      ∀ fs, IndSpec.FitsFields S M ls (constFam Y) ps (c.fields.drop (c.fields.length - k)) fs →
        match f with
        | .ordinary A => interp M (S.ψ ls) (consList fs (envP ps)) A ∈ˢ (univ (S.u₀ ls) : V)
        | .reflexive tele _ => ∀ t T, tele[t]? = some T → ∀ ys,
            FitsVals M (S.ψ ls) (consList fs (envP ps)) (tele.drop (t + 1)) ys →
            interp M (S.ψ ls) (consList ys (consList fs (envP ps))) T ∈ˢ (univ (S.u₀ ls) : V)
        | .container => True) :
    IndSpec.DomsBounded S M ls ps := by
  intro hz W hW c hc k f hf hk fs hfs
  have hnrL := S.noRecDep_drop hnr hc (c.fields.length - k)
  have hfs' := IndSpec.FitsFields_toFam S M ls hco hW (hY hz) hy (fun h => by rw [hz] at h; cases h) hnrL hfs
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
    have hcongr := ctxSet_congr M (S.ψ ls) (Γ := tele.drop (t + 1))
      (ρ := consList fs (envP ps))
      (ρ' := consList (IndSpec.toFam S M ls Y y ps (c.fields.drop (c.fields.length - k)) fs) (envP ps))
      fun i A hA vs hvs => by
        have hl := FitsVals_length M _ hvs
        rw [List.getElem?_drop] at hA
        have hd : vs.length = tele.length - 1 - (t + 1 + i) := by
          rw [hl, List.length_drop, List.length_drop]; omega
        rw [IndSpec.interp_toFam S M ls Y y ps (envP ps) A hd
          fun i' f' hf' hr => (hnrf i' f' hf' hr).1 (t + 1 + i) A hA]
    have hys' := (hcongr.1 ys).mp hys
    have hd : ys.length = tele.length - 1 - t := by
      have := FitsVals_length M _ hys; rw [this, List.length_drop]; omega
    rw [← IndSpec.interp_toFam S M ls Y y ps (envP ps) T hd
      fun i' f' hf' hr => (hnrf i' f' hf' hr).1 t T hT]
    exact hb t T hT ys hys'
  | container => trivial

/-! ## The support bound -/

/-- **A constructor's support bound**: for each reflexive field, the
tuples of its telescope at every list fitting the fields before it
relative to the one-fibre family, each coded by the field's position
(a numeral in a path step, `pcons`); for each container field, the
class's bound, coded likewise.  An ordinary field contributes
nothing; a recursive field, whose telescope is empty, contributes the
one tuple `tuple []` per prefix.  Con-leche: `piBound` glued along the
telescope (`HoleAcc.lean`), made uniform along the fields
(`TeleAcc.lean`); the container's bound `accPaths` of
`ContAccFrame.lean`. -/
noncomputable def ctorBound (ps : List V) (c : CtorSpec) : V :=
  listUnion ((List.range c.fields.length).map fun k =>
    match c.fields[c.fields.length - 1 - k]? with
    | some (.reflexive tele _) =>
      famUnion (IndSpec.fitsSet S M ls (IndSpec.oneFam S ls) ps (c.fields.drop (c.fields.length - k))) fun t =>
        image (pcons (nat k)) (ctxSet M (S.ψ ls) (consList (untuple t) (envP ps)) tele)
    | some .container => image (pcons (nat k)) (IndSpec.classBound S)
    | _ => empty)

/-- **The bound**: the union of the constructors' support bounds.
Con-leche: the block's accessibility bound of `blockAcc_of_run`. -/
noncomputable def bound (ps : List V) : V :=
  listUnion ((List.range S.n).map fun j => IndSpec.ctorBound S M ls ps (S.ctors.getD j ⟨"", [], []⟩))

/-- **The bound is a member of the result universe** (above a
proposition), by the universe bound on the fields at the one-fibre
family. -/
theorem bound_mem_univ {ps : List V} (hz : S.z ls = false) (hbd : S.u₀ ls ≤ SetLib.bound (V := V))
    (hb : IndSpec.DomsBounded S M ls ps)
    (hco : IndSpec.ContOk S M ls ps) : IndSpec.bound S M ls ps ∈ˢ (univ (S.u₀ ls) : V) := by
  have hn := S.u₀_ne_zero ls hz
  unfold bound
  refine listUnion_mem_univ hn hbd fun A hA => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hA
  have hc := S.getD_mem (List.mem_range.mp hj)
  unfold ctorBound
  refine listUnion_mem_univ hn hbd fun B hB => ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hB
  have hk' := List.mem_range.mp hk
  split
  · rename_i tele es hf
    have hW := IndSpec.oneFam_inUniv S (V := V) ls hbd
    refine famUnion_mem_univ hn hbd (IndSpec.fitsSet_mem_univ S M ls hz hbd hb hco hW hc k (by omega)).1
      fun t ht => ?_
    obtain ⟨fs, hfs, rfl⟩ := (IndSpec.mem_fitsSet S M ls).mp ht
    rw [untuple_tuple]
    have hdom := hb hz (IndSpec.oneFam S ls) hW _ hc k _ hf hk' fs hfs
    have hset := (ctxSet_mem_univ M (S.ψ ls) hn hbd hdom).1
    exact image_mem_univ hn hbd hset fun y hy =>
      pcons_mem_univ hn hbd (nat_mem_univ hn hbd k) (univ_trans hn hbd hset hy)
  · exact image_mem_univ hn hbd (IndSpec.classBound_mem_univ S hn hbd) fun y hy =>
      pcons_mem_univ hn hbd (nat_mem_univ hn hbd k)
        (univ_trans hn hbd (IndSpec.classBound_mem_univ S hn hbd) hy)
  · exact empty_mem_univ _ hbd

/-! ## Accessibility, by positivity

A constructor value's **support** in the input family: for each
reflexive field, the occurrences `(the field's index expressions at
`ys`, the field applied to `ys`)` for every argument list `ys` fitting
its telescope — a recursive field's being the one occurrence of its
value at its index expressions; for each container field, the
occurrences at the nested occurrence's index expressions of the
container value's own support in the fibre there, which the
container's clause supplies (`ContClause.acc`); an ordinary field has
none.  The support is coded by the field's position and the argument
tuple (resp. the container value's own code), so it is a subset of
the bound; and a constructor value with its support in a family `W'`
of the universe is a constructor instance over `W'`: its ordinary
fields are read without the family, each reflexive field's value, a
function whose applications lie in `W'`'s fibres, is a member of the
function space into them (`piCtx_retype`), and each container field's value
is in the class at `W'`'s fibre by the container's clause.
Con-leche: `ConstOn.accOn` (an ordinary field), `AccOn.holeApp` (a
recursive field: the bound `{pt}`), `AccOn.pi` (a reflexive field:
the bound glued over the domain) in `HoleAcc.lean`, the container
instance's accessibility in `ContAcc.lean` (`accConcl_of_frameAccOut`),
assembled along the fields by `TeleAcc.lean` and into `AccTuple` by
`blockAcc_of_run`. -/

/-- The codes of an instance's support, given the container values'
own supports `Bk` (by position). -/
noncomputable def instSupp (ps : List V) (c : CtorSpec) (fs : List V) (Bk : Nat → V) : V :=
  listUnion ((List.range c.fields.length).map fun k =>
    match c.fields[c.fields.length - 1 - k]? with
    | some (.reflexive tele _) =>
      image (pcons (nat k)) (ctxSet M (S.ψ ls) (consList (earlier fs k) (envP ps)) tele)
    | some .container => image (pcons (nat k)) (Bk k)
    | _ => empty)

/-- The occurrence a code stands for: at a reflexive field, the field
at the code's position applied to the code's argument tuple, at the
field's index expressions there; at a container field, the container
value's own occurrence `gk` at the code, at the nested occurrence's
index expressions. -/
noncomputable def instOcc (ps : List V) (c : CtorSpec) (fs : List V) (gk : Nat → V → V) (b : V) :
    List V × V :=
  match c.fields[c.fields.length - 1 - idx (pfst b)]? with
  | some (.reflexive _ es) =>
    (IndSpec.idxVals S M ls (consList (untuple (psnd b)) (consList (earlier fs (idx (pfst b))) (envP ps))) es,
      appList (fieldVal fs (idx (pfst b))) (untuple (psnd b)).reverse)
  | some .container =>
    match S.nest with
    | some N => (IndSpec.memberIdx S M ls N ps, gk (idx (pfst b)) (psnd b))
    | none => ([], pt)
  | _ => ([], pt)

/-- The members of the support's codes. -/
theorem mem_instSupp' {ps : List V} {c : CtorSpec} {fs : List V} {Bk : Nat → V} {b : V} :
    b ∈ˢ IndSpec.instSupp S M ls ps c fs Bk ↔
      (∃ k tele es ys, c.fields[c.fields.length - 1 - k]? = some (.reflexive tele es) ∧
        k < c.fields.length ∧
        FitsVals M (S.ψ ls) (consList (earlier fs k) (envP ps)) tele ys ∧
        b = pcons (nat k) (tuple ys)) ∨
      (∃ k b', c.fields[c.fields.length - 1 - k]? = some .container ∧ k < c.fields.length ∧
        b' ∈ˢ Bk k ∧ b = pcons (nat k) b') := by
  unfold instSupp
  rw [mem_listUnion]
  constructor
  · rintro ⟨A, hA, hb⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hA
    have hk' := List.mem_range.mp hk
    revert hb
    split
    · rename_i tele es hf
      intro hb
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hb
      obtain ⟨ys, hys, rfl⟩ := (mem_ctxSet M (S.ψ ls) _).mp ht
      exact Or.inl ⟨k, tele, es, ys, hf, hk', hys, rfl⟩
    · rename_i hf
      intro hb
      obtain ⟨b', hb', rfl⟩ := mem_image.mp hb
      exact Or.inr ⟨k, b', hf, hk', hb', rfl⟩
    · intro hb; exact absurd hb (not_mem_empty _)
  · rintro (⟨k, tele, es, ys, hf, hk, hys, rfl⟩ | ⟨k, b', hf, hk, hb', rfl⟩)
    · refine ⟨_, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩, ?_⟩
      simp only [hf]
      exact mem_image.mpr ⟨tuple ys, (mem_ctxSet M (S.ψ ls) _).mpr ⟨ys, hys, rfl⟩, rfl⟩
    · refine ⟨_, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩, ?_⟩
      simp only [hf]
      exact mem_image.mpr ⟨b', hb', rfl⟩

/-- The occurrence at a reflexive field's code. -/
theorem instOcc_code {ps : List V} {c : CtorSpec} {fs : List V} {gk : Nat → V → V} {k : Nat}
    {tele es : List Expr}
    (hf : c.fields[c.fields.length - 1 - k]? = some (.reflexive tele es)) (ys : List V) :
    IndSpec.instOcc S M ls ps c fs gk (pcons (nat k) (tuple ys)) =
      (IndSpec.idxVals S M ls (consList ys (consList (earlier fs k) (envP ps))) es,
        appList (fieldVal fs k) ys.reverse) := by
  unfold instOcc
  simp only [pfst_pcons, psnd_pcons, idx_nat, untuple_tuple, hf]

/-- The occurrence at a container field's code. -/
theorem instOcc_code_cont {ps : List V} {c : CtorSpec} {fs : List V} {gk : Nat → V → V} {k : Nat}
    (hf : c.fields[c.fields.length - 1 - k]? = some .container) {N : NestInfo}
    (hN : S.nest = some N) (b' : V) :
    IndSpec.instOcc S M ls ps c fs gk (pcons (nat k) b') = (IndSpec.memberIdx S M ls N ps, gk k b') := by
  unfold instOcc
  simp only [pfst_pcons, psnd_pcons, idx_nat, hf, hN]

/-- **A fitting list fits every family holding its support** — the
re-typing of each reflexive field's value, and the container's clause
at each container value. -/
theorem FitsFields_retype {ps : List V} (hco : IndSpec.ContOk S M ls ps) {W W' : List V → V}
    (hW : InUniv (S.u₀ ls) W) (hW' : InUniv (S.u₀ ls) W') :
    ∀ {fields : List Field} {fs : List V}, IndSpec.FitsFields S M ls W ps fields fs →
      (∀ k tele es, fields[fields.length - 1 - k]? = some (.reflexive tele es) → k < fields.length →
        ∀ ys, FitsVals M (S.ψ ls) (consList (earlier fs k) (envP ps)) tele ys →
          appList (fieldVal fs k) ys.reverse ∈ˢ
            W' (IndSpec.idxVals S M ls (consList ys (consList (earlier fs k) (envP ps))) es)) →
      (∀ k, fields[fields.length - 1 - k]? = some .container → k < fields.length →
        ∀ N, S.nest = some N →
          fieldVal fs k ∈ˢ IndSpec.classSet S M ls N ps (W' (IndSpec.memberIdx S M ls N ps))) →
      IndSpec.FitsFields S M ls W' ps fields fs
  | [], [], _, _, _ => trivial
  | f :: fields, v :: fs, hf, h, h' => by
    have hlen := IndSpec.FitsFields_length S M ls hf.1
    refine ⟨FitsFields_retype hco hW hW' hf.1 (fun k tele es hk hkl ys hys => ?_)
      (fun k hk hkl N hN => ?_), ?_⟩
    · have := h k tele es (by
          rw [show (f :: fields).length - 1 - k = (fields.length - 1 - k) + 1 by simp; omega]
          simpa using hk) (by simp; omega) ys (by rwa [earlier_cons (by omega)])
      rwa [fieldVal_cons (by omega), earlier_cons (by omega)] at this
    · have := h' k (by
          rw [show (f :: fields).length - 1 - k = (fields.length - 1 - k) + 1 by simp; omega]
          simpa using hk) (by simp; omega) N hN
      rwa [fieldVal_cons (by omega)] at this
    · cases f with
      | ordinary _ => exact hf.2
      | container =>
        cases hN : S.nest with
        | none =>
          have hv := hf.2
          rw [IndSpec.fieldSet_container_none S M ls hN] at hv
          exact absurd hv (not_mem_empty v)
        | some N =>
          have hk := h' fields.length (by simp) (by simp) N hN
          have hfv : fieldVal (v :: fs) fields.length = v := by
            simp [fieldVal, hlen]
          rw [hfv] at hk
          rw [IndSpec.fieldSet_container S M ls hN]
          exact hk
      | reflexive tele es =>
        have hk := h fields.length tele es (by simp) (by simp)
        have hfv : fieldVal (v :: fs) fields.length = v := by
          simp [fieldVal, hlen]
        have hea : earlier (v :: fs) fields.length = fs := by
          simp only [earlier, List.length_cons, hlen]
          rw [show fields.length + 1 - fields.length = 1 by omega]; rfl
        rw [hfv, hea] at hk
        simp only [fieldSet] at hf ⊢
        exact piCtx_retype M _ hf.2
          (fun ht _ _ => IndSpec.IsTy_reflBody S ls ht fun hz => IndSpec.fibre_mem_univ_zero S ls hW hz _)
          (fun ys hys => IndSpec.mem_reflBody_of S ls (appList_mem_of_piCtx M _ hf.2 hys) (hk ys hys))
          (fun ht _ _ => IndSpec.IsTy_reflBody S ls ht fun hz => IndSpec.fibre_mem_univ_zero S ls hW' hz _)
  | [], _ :: _, hf, _, _ => hf.elim
  | _ :: _, [], hf, _, _ => hf.elim

/-! Class-free (upstream `omit`s the class), so not copied: `skolem_pos` is imported from the
unchanged `Fragment.IndSem`. -/

/-- **The operator is accessible with the bound** — by positivity:
every constructor value's support is coded inside the bound, lies in
the input family, and carries the value to every family of the
universe holding it; at a container field by the container's clause.
Con-leche: `blockAcc_of_run`, the `AccTuple` `closed_of_acc`
consumes. -/
theorem famOp_acc {ps : List V} (hbd : S.u₀ ls ≤ SetLib.bound (V := V)) (hnr : S.NoRecDep)
    (hco : IndSpec.ContOk S M ls ps) :
    AccFam (S.u₀ ls) (IndSpec.famOp S M ls ps) (IndSpec.bound S M ls ps) := by
  intro W hW is x hx
  obtain ⟨j, c, fs, hc, hfs, his, rfl⟩ := (IndSpec.mem_famOp S M ls).mp hx
  have hcm : c ∈ S.ctors := List.mem_of_getElem? hc
  have hj : j < S.n := (List.getElem?_eq_some_iff.mp hc).1
  have hcd : S.ctors.getD j ⟨"", [], []⟩ = c := by rw [List.getD_eq_getElem?_getD, hc]; rfl
  -- the container values' own supports, one per container position
  obtain ⟨Bk, gk, hk⟩ := skolem_pos (Q := fun k B g =>
    ∀ N, S.nest = some N → c.fields[c.fields.length - 1 - k]? = some .container →
      k < c.fields.length →
      B ⊆ˢ IndSpec.classBound S ∧ (∀ b, b ∈ˢ B → g b ∈ˢ W (IndSpec.memberIdx S M ls N ps)) ∧
        ∀ X', X' ∈ˢ (univ (S.u₀ ls) : V) → (∀ b, b ∈ˢ B → g b ∈ˢ X') →
          fieldVal fs k ∈ˢ IndSpec.classSet S M ls N ps X')
    (by
      intro k
      classical
      by_cases hcase : ∃ N, S.nest = some N ∧ c.fields[c.fields.length - 1 - k]? = some .container ∧
        k < c.fields.length
      · obtain ⟨N, hN, hf, hkl⟩ := hcase
        have hget := IndSpec.FitsFields_get S M ls hfs hf hkl
        rw [IndSpec.fieldSet_container S M ls hN] at hget
        obtain ⟨B, g, hB, hg, hs⟩ := (hco N hN).acc _ (hW _) _ hget
        refine ⟨B, g, fun N' hN' _ _ => ?_⟩
        rw [hN] at hN'
        cases hN'
        exact ⟨hB, hg, hs⟩
      · exact ⟨empty, fun _ => pt, fun N hN hf hkl => absurd ⟨N, hN, hf, hkl⟩ hcase⟩)
  refine ⟨IndSpec.instSupp S M ls ps c fs Bk, IndSpec.instOcc S M ls ps c fs gk, ?_, ?_, ?_⟩
  · -- the codes lie in the bound: the prefix transferred to the one-fibre family
    intro b hb
    rcases (IndSpec.mem_instSupp' S M ls).mp hb with ⟨k, tele, es, ys, hf, hk', hys, rfl⟩ |
      ⟨k, b', hf, hk', hb', rfl⟩
    · unfold bound
      refine mem_listUnion.mpr ⟨_, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, ?_⟩
      rw [hcd]
      unfold ctorBound
      refine mem_listUnion.mpr ⟨_, List.mem_map.mpr ⟨k, List.mem_range.mpr hk', rfl⟩, ?_⟩
      simp only [hf]
      have hnrL := S.noRecDep_drop hnr hcm (c.fields.length - k)
      have hpre := IndSpec.FitsFields_earlier S M ls hfs k (Nat.le_of_lt hk')
      refine mem_famUnion.mpr ⟨tuple (IndSpec.toFam S M ls (IndSpec.oneSet S ls) (IndSpec.oneVal S ls) ps _ (earlier fs k)),
        (IndSpec.mem_fitsSet S M ls).mpr ⟨_, IndSpec.FitsFields_toFam S M ls hco hW (IndSpec.oneSet_mem_univ S ls hbd)
          (IndSpec.oneVal_mem_adm S ls) (IndSpec.oneSet_zero S ls) hnrL hpre, rfl⟩, ?_⟩
      rw [untuple_tuple]
      have hnrf : fieldNoRecDep (c.fields.drop (c.fields.length - k)) (.reflexive tele es) := by
        have := hnr c hcm _ _ hf
        rwa [show c.fields.length - 1 - k + 1 = c.fields.length - k by omega] at this
      rw [← IndSpec.ctxSet_toFam S M ls (IndSpec.oneSet S ls) (IndSpec.oneVal S ls) ps hnrf]
      exact mem_image.mpr ⟨tuple ys, (mem_ctxSet M (S.ψ ls) _).mpr ⟨ys, hys, rfl⟩, rfl⟩
    · obtain ⟨N, hN⟩ : ∃ N, S.nest = some N := by
        cases hN : S.nest with
        | none =>
          have hget := IndSpec.FitsFields_get S M ls hfs hf hk'
          rw [IndSpec.fieldSet_container_none S M ls hN] at hget
          exact absurd hget (not_mem_empty _)
        | some N => exact ⟨N, rfl⟩
      unfold bound
      refine mem_listUnion.mpr ⟨_, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, ?_⟩
      rw [hcd]
      unfold ctorBound
      refine mem_listUnion.mpr ⟨_, List.mem_map.mpr ⟨k, List.mem_range.mpr hk', rfl⟩, ?_⟩
      simp only [hf]
      exact mem_image.mpr ⟨b', (hk k N hN hf hk').1 b' hb', rfl⟩
  · -- the support lies in the input family
    intro b hb
    rcases (IndSpec.mem_instSupp' S M ls).mp hb with ⟨k, tele, es, ys, hf, hk', hys, rfl⟩ |
      ⟨k, b', hf, hk', hb', rfl⟩
    · unfold InFam
      rw [IndSpec.instOcc_code S M ls hf]
      have hget := IndSpec.FitsFields_get S M ls hfs hf hk'
      simp only [fieldSet] at hget
      exact IndSpec.reflBody_sub S ls _ _ _ (appList_mem_of_piCtx M _ hget hys)
    · obtain ⟨N, hN⟩ : ∃ N, S.nest = some N := by
        cases hN : S.nest with
        | none =>
          have hget := IndSpec.FitsFields_get S M ls hfs hf hk'
          rw [IndSpec.fieldSet_container_none S M ls hN] at hget
          exact absurd hget (not_mem_empty _)
        | some N => exact ⟨N, rfl⟩
      unfold InFam
      rw [IndSpec.instOcc_code_cont S M ls hf hN]
      exact (hk k N hN hf hk').2.1 b' hb'
  · -- a family holding the support holds the value
    intro W' hW' hsupp
    refine (IndSpec.mem_famOp S M ls).mpr ⟨j, c, fs, hc, ?_, his, rfl⟩
    refine IndSpec.FitsFields_retype S M ls hco hW hW' hfs (fun k tele es hf hk' ys hys => ?_)
      (fun k hf hk' N hN => ?_)
    · have := hsupp _ ((IndSpec.mem_instSupp' S M ls).mpr (Or.inl ⟨k, tele, es, ys, hf, hk', hys, rfl⟩))
      unfold InFam at this
      rwa [IndSpec.instOcc_code S M ls hf] at this
    · refine (hk k N hN hf hk').2.2 _ (hW' _) fun b' hb' => ?_
      have := hsupp _ ((IndSpec.mem_instSupp' S M ls).mpr (Or.inr ⟨k, b', hf, hk', hb', rfl⟩))
      unfold InFam at this
      rwa [IndSpec.instOcc_code_cont S M ls hf hN] at this

/-! ## Monotone, from accessibility

The fixed-point equation needs a monotone operator (`lfpFamSet_eq`);
accessibility implies it on families in the universe — the support in
`W` is in the larger `W'` (`AccFam.mono`).  The universe restriction
is the one accessibility already carries: at a proposition a
reflexive field's set is a truth value, `{pt}` exactly when every
fibre it reads is `{pt}`, and a fibre grown past `{pt}` would falsify
it; in `univ 0` no fibre grows past `{pt}`.  Con-leche derives it the
same way (`LfpClause.mono`, from the recorded fit's accessibility,
`LfpClause.fitAcc`). -/

/-- **The operator is monotone** on families in the result universe:
accessibility's support carries over (`AccFam.mono`).  Con-leche:
`LfpClause.functor`'s first conjunct; `AccTuple.monoTuple`. -/
theorem famOp_mono {ps : List V} (hbd : S.u₀ ls ≤ SetLib.bound (V := V)) (hnr : S.NoRecDep)
    (hco : IndSpec.ContOk S M ls ps) :
    MonoFam (S.u₀ ls) (IndSpec.famOp S M ls ps) :=
  (IndSpec.famOp_acc S M ls hbd hnr hco).mono

/-- **A fitting list fits at every larger family of the universe**: it
holds its own support (`FitsFields_retype`) — each reflexive field's
applications lie in the smaller family's fibres, each container value
in the class at the smaller fibre, which grows (`ContClause.mono`). -/
theorem FitsFields_mono {ps : List V} (hco : IndSpec.ContOk S M ls ps) {W W' : List V → V}
    (hW : InUniv (S.u₀ ls) W) (hW' : InUniv (S.u₀ ls) W') (hle : FamLe W W')
    {fields : List Field} {fs : List V} (hfit : IndSpec.FitsFields S M ls W ps fields fs) :
    IndSpec.FitsFields S M ls W' ps fields fs := by
  refine IndSpec.FitsFields_retype S M ls hco hW hW' hfit (fun k tele es hf hk ys hys => ?_)
    (fun k hf hk N hN => ?_)
  · have hget := IndSpec.FitsFields_get S M ls hfit hf hk
    simp only [fieldSet] at hget
    exact hle _ _ (IndSpec.reflBody_sub S ls _ _ _ (appList_mem_of_piCtx M _ hget hys))
  · have hget := IndSpec.FitsFields_get S M ls hfit hf hk
    rw [IndSpec.fieldSet_container S M ls hN] at hget
    exact (hco N hN).mono (hle _) (hW _) (hW' _) _ hget

/-! ## The family -/

/-- **A closed family in the universe**: at a proposition the family
of truth values `{pt}` (`closedFam_zero`); above one, from
accessibility (`closed_of_acc`).  Con-leche: `LfpClause.functor`'s
third conjunct, `closedTuple_zero` and `closed_of_acc`. -/
theorem closedFam {ps : List V} (hbd : S.u₀ ls ≤ SetLib.bound (V := V)) (hnr : S.NoRecDep)
    (hb : IndSpec.DomsBounded S M ls ps)
    (hco : IndSpec.ContOk S M ls ps) : ∃ L, IsClosedFam (S.u₀ ls) (IndSpec.famOp S M ls ps) L := by
  cases hz : S.z ls with
  | true =>
    have hm := IndSpec.famOp_maps S M ls hbd hb hco
    rw [(S.z_iff ls).mp hz] at hm ⊢
    exact closedFam_zero hm
  | false =>
    exact AccIter.closed_of_acc (S.u₀_ne_zero ls hz) hbd (IndSpec.bound_mem_univ S M ls hz hbd hb hco)
      (IndSpec.famOp_maps S M ls hbd hb hco) (IndSpec.famOp_acc S M ls hbd hnr hco)

/-- **The family**: the fibre at the index values `is` is the least
fixed point of the block's operator inside the set theory.
Con-leche: `LfpDatum.carrier`, `lfpTuple` of the hole operator. -/
noncomputable def Fam (ps is : List V) : V := lfpFamSet (S.u₀ ls) (IndSpec.famOp S M ls ps) is

/-- **The fibre is a member of the result universe** — unconditionally,
by the definition of the least fixed point inside the set theory.
Con-leche: `lfpTuple_mem`. -/
theorem Fam_mem_univ (ps is : List V) (hbd : S.u₀ ls ≤ SetLib.bound (V := V)) :
    IndSpec.Fam S M ls ps is ∈ˢ (univ (S.u₀ ls) : V) :=
  lfpFamSet_mem _ _ hbd is

theorem Fam_inUniv (ps : List V) (hbd : S.u₀ ls ≤ SetLib.bound (V := V)) :
    InUniv (S.u₀ ls) (IndSpec.Fam S M ls ps) := lfpFamSet_mem _ _ hbd

/-- **The fixed-point equation**: the operator at the family is the
family.  Con-leche: `LfpClause.carrier_eq`. -/
theorem famOp_Fam {ps : List V} (hbd : S.u₀ ls ≤ SetLib.bound (V := V)) (hnr : S.NoRecDep)
    (hb : IndSpec.DomsBounded S M ls ps)
    (hco : IndSpec.ContOk S M ls ps) (is : List V) :
    IndSpec.famOp S M ls ps (IndSpec.Fam S M ls ps) is = IndSpec.Fam S M ls ps is :=
  lfpFamSet_eq hbd (IndSpec.closedFam S M ls hbd hnr hb hco) (IndSpec.famOp_mono S M ls hbd hnr hco)
    (IndSpec.famOp_maps S M ls hbd hb hco) is

/-- **The family's case analysis**: a member of the fibre at `is` is
a constructor instance over the family at `is`, and conversely.
Con-leche: `LfpClause.carrier_case`. -/
theorem mem_Fam {ps : List V} (hbd : S.u₀ ls ≤ SetLib.bound (V := V)) (hnr : S.NoRecDep)
    (hb : IndSpec.DomsBounded S M ls ps)
    (hco : IndSpec.ContOk S M ls ps) {is : List V} {t : V} :
    t ∈ˢ IndSpec.Fam S M ls ps is ↔ IndSpec.Inst S M ls (IndSpec.Fam S M ls ps) ps is t := by
  rw [← IndSpec.famOp_Fam S M ls hbd hnr hb hco]
  exact IndSpec.mem_famOp S M ls

/-- **A constructor's value is in the fibre** at its index expressions
when its fields fit the family.  Con-leche: `LfpClause.ctor` with the
carrier's closure. -/
theorem ctorVal_mem_Fam {ps : List V} (hbd : S.u₀ ls ≤ SetLib.bound (V := V)) (hnr : S.NoRecDep)
    (hb : IndSpec.DomsBounded S M ls ps)
    (hco : IndSpec.ContOk S M ls ps) {j : Nat}
    {c : CtorSpec} (hc : S.ctors[j]? = some c) {fs : List V}
    (hfit : IndSpec.FitsFields S M ls (IndSpec.Fam S M ls ps) ps c.fields fs) :
    IndSpec.ctorVal S ls j fs ∈ˢ IndSpec.Fam S M ls ps (IndSpec.idxVals S M ls (consList fs (envP ps)) c.idx) :=
  (IndSpec.mem_Fam S M ls hbd hnr hb hco).mpr ⟨j, c, fs, hc, hfit, rfl, rfl⟩

/-- **Induction over the family**: a property that holds of every
constructor instance over the family's separation by it holds on the
family.  Con-leche: `lfpTuple_induction`, the block's induction the
recursor's graph is built with. -/
theorem Fam_induction {ps : List V} (hbd : S.u₀ ls ≤ SetLib.bound (V := V)) (hnr : S.NoRecDep)
    (hb : IndSpec.DomsBounded S M ls ps)
    (hco : IndSpec.ContOk S M ls ps) (P : List V → V → Prop)
    (h : ∀ is x, IndSpec.Inst S M ls (fun is' => sep (IndSpec.Fam S M ls ps is') (P is')) ps is x → P is x) :
    ∀ is x, x ∈ˢ IndSpec.Fam S M ls ps is → P is x :=
  lfpFamSet_induction hbd (IndSpec.closedFam S M ls hbd hnr hb hco) (IndSpec.famOp_mono S M ls hbd hnr hco) P
    fun is x hx =>
    h is x ((IndSpec.mem_famOp S M ls).mp hx)

/-- The family's separation by a property is in the universe. -/
theorem sepFam_inUniv (ps : List V) (P : List V → V → Prop) (hbd : S.u₀ ls ≤ SetLib.bound (V := V)) :
    InUniv (S.u₀ ls) fun is' => sep (IndSpec.Fam S M ls ps is') (P is') :=
  fun is => sep_mem_univ hbd (IndSpec.Fam_mem_univ S M ls ps is hbd)

/-- A fitting list at the family's separation fits the family. -/
theorem FitsFields_of_sep {ps : List V} (hbd : S.u₀ ls ≤ SetLib.bound (V := V)) (hco : IndSpec.ContOk S M ls ps)
    (P : List V → V → Prop)
    {fields : List Field} {fs : List V}
    (hfit : IndSpec.FitsFields S M ls (fun is' => sep (IndSpec.Fam S M ls ps is') (P is')) ps fields fs) :
    IndSpec.FitsFields S M ls (IndSpec.Fam S M ls ps) ps fields fs :=
  IndSpec.FitsFields_mono S M ls hco (IndSpec.sepFam_inUniv S M ls ps P hbd) (IndSpec.Fam_inUniv S M ls ps hbd)
    (fun _ => sep_sub)
    hfit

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
theorem mem_Fam_true {ps : List V} (hbd : S.u₀ ls ≤ SetLib.bound (V := V)) (hnr : S.NoRecDep)
    (hb : IndSpec.DomsBounded S M ls ps)
    (hco : IndSpec.ContOk S M ls ps) (hz : S.z ls = true) {is : List V} {t : V} :
    t ∈ˢ IndSpec.Fam S M ls ps is ↔ t = pt ∧ ∃ x, IndSpec.Mem S M ls ps is x := by
  rw [IndSpec.mem_Fam S M ls hbd hnr hb hco]
  unfold Inst Mem ctorVal
  simp only [hz, ite_true]
  constructor
  · rintro ⟨j, c, fs, hc, hfit, his, rfl⟩
    exact ⟨rfl, _, j, c, fs, hc, hfit, his, rfl⟩
  · rintro ⟨rfl, -, j, c, fs, hc, hfit, his, -⟩
    exact ⟨j, c, fs, hc, hfit, his, rfl⟩

/-- Above a proposition a member of the fibre is its own decoding. -/
theorem mem_Fam_false {ps : List V} (hbd : S.u₀ ls ≤ SetLib.bound (V := V)) (hnr : S.NoRecDep)
    (hb : IndSpec.DomsBounded S M ls ps)
    (hco : IndSpec.ContOk S M ls ps) (hz : S.z ls = false) {is : List V} {t : V} :
    t ∈ˢ IndSpec.Fam S M ls ps is ↔ IndSpec.Mem S M ls ps is t := by
  rw [IndSpec.mem_Fam S M ls hbd hnr hb hco]
  unfold Inst Mem ctorVal
  simp only [hz, Bool.false_eq_true, ite_false]

/-- **The fibre is a type of the result sort** (`typeU`): at a
proposition a truth value; above it a set of tagged values, which is
strict (no tagged value is the point or a member of it). -/
theorem Fam_mem_typeU {ps : List V} (hbd : S.u₀ ls ≤ SetLib.bound (V := V)) (hnr : S.NoRecDep)
    (hb : IndSpec.DomsBounded S M ls ps)
    (hco : IndSpec.ContOk S M ls ps) (is : List V) : IndSpec.Fam S M ls ps is ∈ˢ (typeU (S.u₀ ls) : V) := by
  cases hz : S.z ls with
  | true =>
    rw [(S.z_iff ls).mp hz, mem_typeU_zero, ← (S.z_iff ls).mp hz]
    exact IndSpec.Fam_mem_univ S M ls ps is hbd
  | false =>
    rw [mem_typeU_pos (S.u₀_ne_zero ls hz)]
    have htag : ∀ t, t ∈ˢ IndSpec.Fam S M ls ps is → ∃ i x, t = tag i x := by
      intro t ht
      obtain ⟨j, c, fs, -, -, -, rfl⟩ := (IndSpec.mem_Fam_false S M ls hbd hnr hb hco hz).mp ht
      exact ⟨_, _, rfl⟩
    refine ⟨IndSpec.Fam_mem_univ S M ls ps is hbd, Or.inr ⟨fun he => ?_, fun hpt => ?_⟩⟩
    · obtain ⟨z, hz'⟩ := exists_mem_pt (V := V)
      rw [← he] at hz'
      obtain ⟨i, x, rfl⟩ := htag z hz'
      rw [he] at hz'
      exact tag_not_mem_pt hz'
    · obtain ⟨i, x, hx⟩ := htag pt hpt
      exact tag_ne_pt hx.symm

/-- **The fibres are admissible** (`adm`): at a proposition by
definition, above it as sets of tagged values. -/
theorem adm_Fam {ps : List V} (hbd : S.u₀ ls ≤ SetLib.bound (V := V)) (hnr : S.NoRecDep)
    (hb : IndSpec.DomsBounded S M ls ps)
    (hco : IndSpec.ContOk S M ls ps) (is : List V) : IndSpec.adm S ls (IndSpec.Fam S M ls ps is) = IndSpec.Fam S M ls ps is := by
  cases hz : S.z ls with
  | true => unfold adm; rw [hz]; rfl
  | false =>
    refine IndSpec.adm_eq_self S ls fun x hx => ?_
    obtain ⟨j, c, fs, -, -, -, rfl⟩ := (IndSpec.mem_Fam_false S M ls hbd hnr hb hco hz).mp hx
    exact ⟨tag_ne_pt, tag_not_mem_pt⟩

/-- **The fibres are admissible**, with no universe bound: the
admissible part of the least fixed point is a closed family (the
operator's values are constructor values, tagged above a proposition),
so the fixed point lies inside it. -/
theorem adm_Fam_of {ps : List V} (hbd : S.u₀ ls ≤ SetLib.bound (V := V)) (hnr : S.NoRecDep)
    (hco : IndSpec.ContOk S M ls ps) (is : List V) :
    IndSpec.adm S ls (IndSpec.Fam S M ls ps is) = IndSpec.Fam S M ls ps is := by
  cases hz : S.z ls with
  | true => unfold adm; rw [hz]; rfl
  | false =>
    refine IndSpec.adm_eq_self S ls fun x hx => ?_
    unfold Fam at hx
    by_cases h : ∃ L, IsClosedFam (S.u₀ ls) (IndSpec.famOp S M ls ps) L
    · let X' : List V → V := fun is => sep (IndSpec.Fam S M ls ps is) fun x => x ≠ pt ∧ ¬ x ∈ˢ pt
      have hmono := IndSpec.famOp_mono S M ls hbd hnr hco
      have hX' : InUniv (S.u₀ ls) X' := fun is => sep_mem_univ hbd (lfpFamSet_mem _ _ hbd is)
      have hsub : FamLe X' (IndSpec.Fam S M ls ps) := fun is y hy => (mem_sep.mp hy).1
      have hcl : IsClosedFam (S.u₀ ls) (IndSpec.famOp S M ls ps) X' := by
        refine ⟨hX', fun is y hy => ?_⟩
        have hy' := lfpFamSet_closed hbd h hmono is y
          (hmono X' _ hX' (lfpFamSet_mem _ _ hbd) hsub is y hy)
        refine mem_sep.mpr ⟨hy', ?_⟩
        obtain ⟨j, c, fs, -, -, -, rfl⟩ := (IndSpec.mem_famOp S M ls).mp hy
        unfold ctorVal
        simp only [hz, Bool.false_eq_true, ite_false]
        exact ⟨tag_ne_pt, tag_not_mem_pt⟩
      exact (mem_sep.mp (lfpFamSet_least hcl is x hx)).2
    · rw [lfpFamSet_of_not h] at hx; exact absurd hx (not_mem_empty x)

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

end BoundedFragment
