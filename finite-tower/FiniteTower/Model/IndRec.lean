/-
SPDX-License-Identifier: Apache-2.0
Changed copy, by way of zf-stages/ZfStages/IndRec.lean, of con-leche's whitepaper/Fragment/IndRec.lean (github.com/leanprover/con-leche at 4d39834,
Apache License 2.0). Part of finite-tower 0.4.0.
-/
import FiniteTower.Model.IndSem

/-!
# The model of an inductive block: the recursor

**The recursor** is a function of the parameters, the motive, the
minors, the indices and the major, `recSem`.  Its **graph**
`RecGraph` is a least fixed point on predicates (`Lfp`, `TowerIndLib.lean`
— the ambient logic's impredicative `Prop` provides it outright): "the
value at the constructor value of fitting fields is the constructor's
minor applied to the fields and to the inductive hypotheses, where
each hypothesis is the recursor's value at the field (through its own
telescope at a reflexive field)".  The graph is **total** on the
family (`RecGraph_total`, by induction over the family, which is the
set-theoretic least fixed point's induction, `Fam_induction`) and
**single-valued** (`RecGraph_fun`, by induction over the graph): above
a proposition a member is the tagged tuple of its fields, which decode
it uniquely (tags and tuples are injective); at a proposition the
major is the point and every instance decodes it, so the subsingleton
criterion (`Uniq`, discharged in `Uniq.lean`) is what makes the
decodings agree — the one sort-dependent fact.  Together that is the
recursion theorem; `recSem` chooses the value, and the ι law follows
(`recSem_eq`).  The recursor's **typing**, that its value lies in the
motive at the indices and the major, is again induction over the
family, from the minors' typing (`recSem_mem`).

Con-leche: the recursor as the single value of its graph, one
mechanism for every sort and regime (`GraphRecKit.exu`,
`ConLeche/SetModel/GraphRec.lean`: `Dec` the decodings, `huniq` the
sort-dependent fact — `huniq_of_dec` by injectivity above a
proposition and by the subsingleton criterion at one — and `ind` the
block's own induction; `Semantics/Tower/BlockRecTower.lean`).
-/

namespace FiniteTower
open Fragment
open TowerLib TowerIndLib

universe u

variable {V : Type u} [TowerIndLib V]

namespace IndSpec
open Fragment.IndSpec

variable (S : IndSpec) (M : Name → List Nat → V) (ls : List Nat)

/-- **Uniqueness of decodings**: at a proposition, two decodings of a
member of the fibre at fitting parameters are equal — what the
subsingleton criterion buys (`Uniq.lean`).  Con-leche: `huniq` of
`GraphRecKit`, in the regime SQ. -/
noncomputable def Uniq : Prop :=
  S.z ls = true → ∀ ps : List V, FitsVals M (S.ψ ls) base S.params ps →
    ∀ (is : List V) (x x' : V), IndSpec.Mem S M ls ps is x → IndSpec.Mem S M ls ps is x' → x = x'

/-- **An inductive hypothesis' value** relative to a graph `R`: at a
reflexive field, the abstraction over the field's telescope of `R`'s
values at the field's index expressions and the field applied to the
telescope's variables (at a recursive field — the telescope empty —
just `R`'s value at the field). -/
noncomputable def IhOk (R : RecP V) (ps : List V) (m : V) (mins fs : List V) : Nat × Field → V → Prop
  | (k, .reflexive tele es), ih =>
    let env := consList (earlier fs k) (envP ps)
    ∃ g : (Nat → V) → V, ih = lamCtx M (S.ψ ls) env tele g ∧
      ∀ ys, FitsVals M (S.ψ ls) env tele ys →
        R ps m mins (IndSpec.idxVals S M ls (consList ys env) es) (appList (fieldVal fs k) ys.reverse)
          (g (consList ys env))
  | (_, .ordinary _), _ => False
  | (_, .container), _ => False

/-- **The operator** whose least fixed point is the recursor's graph:
at the constructor value of fitting fields, the value is the
constructor's minor at the fields and the inductive hypotheses.
Con-leche: the graph functor `gStep` (`GraphRec.lean`). -/
noncomputable def rstep (R : RecP V) (ps : List V) (m : V) (mins is : List V) (t v : V) : Prop :=
  ∃ j c fs ihs, S.ctors[j]? = some c ∧ IndSpec.FitsFields S M ls (IndSpec.Fam S M ls ps) ps c.fields fs ∧
    is = IndSpec.idxVals S M ls (consList fs (envP ps)) c.idx ∧ t = IndSpec.ctorVal S ls j fs ∧
    ListRel (IndSpec.IhOk S M ls R ps m mins fs) c.recFields ihs ∧
    v = appList (IndSpec.minorAt S mins j) (fs.reverse ++ ihs)

/-- The operator on sextuples. -/
noncomputable def rstepT (R : List V × V × List V × List V × V × V → Prop)
    (t : List V × V × List V × List V × V × V) : Prop :=
  IndSpec.rstep S M ls (fun ps m mins is x v => R (ps, m, mins, is, x, v))
    t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2

/-- **The recursor's graph**: the least fixed point of `rstep`.
Con-leche: `gGraph`. -/
noncomputable def RecGraph (ps : List V) (m : V) (mins is : List V) (t v : V) : Prop :=
  Lfp (IndSpec.rstepT S M ls) (ps, m, mins, is, t, v)

theorem IhOk_mono {R R' : RecP V} (h : ∀ ps m mins is x v, R ps m mins is x v → R' ps m mins is x v)
    (ps : List V) (m : V) (mins fs : List V) :
    ∀ (kf : Nat × Field) (ih : V),
      IndSpec.IhOk S M ls R ps m mins fs kf ih → IndSpec.IhOk S M ls R' ps m mins fs kf ih := by
  intro kf ih hh
  match kf, hh with
  | (_, .ordinary _), hh => exact hh.elim
  | (_, .container), hh => exact hh.elim
  | (_, .reflexive _ _), ⟨g, hg, hall⟩ => exact ⟨g, hg, fun ys hys => h _ _ _ _ _ _ (hall ys hys)⟩

theorem rstepT_mono : Mono (IndSpec.rstepT S M ls) := by
  intro R R' h t hs
  obtain ⟨j, c, fs, ihs, hc, hfit, his, hx, hihs, hv⟩ := hs
  exact ⟨j, c, fs, ihs, hc, hfit, his, hx,
    ListRel.mono (IndSpec.IhOk_mono S M ls (fun ps m mins is x v => h (ps, m, mins, is, x, v)) _ _ _ _)
      hihs, hv⟩

theorem RecGraph_intro {ps : List V} {m : V} {mins is : List V} {t v : V}
    (h : IndSpec.rstep S M ls (IndSpec.RecGraph S M ls) ps m mins is t v) :
    IndSpec.RecGraph S M ls ps m mins is t v :=
  Lfp.closed (IndSpec.rstepT_mono S M ls) h

theorem RecGraph_elim {ps : List V} {m : V} {mins is : List V} {t v : V}
    (h : IndSpec.RecGraph S M ls ps m mins is t v) :
    IndSpec.rstep S M ls (IndSpec.RecGraph S M ls) ps m mins is t v :=
  Lfp.unfold (IndSpec.rstepT_mono S M ls) h

theorem RecGraph_ind {P : RecP V}
    (h : ∀ ps m mins is t v,
      IndSpec.rstep S M ls (fun ps m mins is t v => IndSpec.RecGraph S M ls ps m mins is t v ∧ P ps m mins is t v)
        ps m mins is t v → P ps m mins is t v)
    {ps : List V} {m : V} {mins is : List V} {t v : V} (hg : IndSpec.RecGraph S M ls ps m mins is t v) :
    P ps m mins is t v :=
  Lfp.induction (IndSpec.rstepT_mono S M ls)
    (P := fun t => P t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2)
    (fun _ ht => h _ _ _ _ _ _ ht) hg

/-- **Two decodings of one value agree**: above a proposition the
value is the tagged tuple of either (tags and tuples are injective);
at a proposition by uniqueness of decodings. -/
theorem decode_unique (hu : IndSpec.Uniq S M ls) {ps : List V} (hp : FitsVals M (S.ψ ls) base S.params ps)
    {is : List V} {j j' : Nat} {c c' : CtorSpec} {fs fs' : List V}
    (hc : S.ctors[j]? = some c) (hc' : S.ctors[j']? = some c')
    (hfit : IndSpec.FitsFields S M ls (IndSpec.Fam S M ls ps) ps c.fields fs)
    (hfit' : IndSpec.FitsFields S M ls (IndSpec.Fam S M ls ps) ps c'.fields fs')
    (his : is = IndSpec.idxVals S M ls (consList fs (envP ps)) c.idx)
    (his' : is = IndSpec.idxVals S M ls (consList fs' (envP ps)) c'.idx)
    (ht : IndSpec.ctorVal S ls j fs = IndSpec.ctorVal S ls j' fs') : j = j' ∧ fs = fs' := by
  have key : tag (S.tagOf j) (tuple fs.reverse) = tag (S.tagOf j') (tuple fs'.reverse) := by
    cases hz : S.z ls with
    | false =>
      unfold ctorVal at ht
      rw [hz] at ht
      simpa using ht
    | true =>
      exact hu hz ps hp is _ _ ⟨j, c, fs, hc, hfit, his, rfl⟩ ⟨j', c', fs', hc', hfit', his', rfl⟩
  obtain ⟨hjj, hfs⟩ := tag_inj key
  refine ⟨?_, List.reverse_inj.mp (tuple_inj hfs)⟩
  simp only [tagOf] at hjj
  omega

/-- **Single-valuedness of the graph**: two values at one major come
from one decoding, and their inductive hypotheses agree by induction
over the graph.  Con-leche: the uniqueness half of `GraphRecKit.exu`. -/
theorem RecGraph_fun (hu : IndSpec.Uniq S M ls) {ps : List V} (hp : FitsVals M (S.ψ ls) base S.params ps)
    {m : V} {mins is : List V} {t v v' : V}
    (h : IndSpec.RecGraph S M ls ps m mins is t v) (h' : IndSpec.RecGraph S M ls ps m mins is t v') : v = v' := by
  refine IndSpec.RecGraph_ind S M ls
    (P := fun ps m mins is t v => FitsVals M (S.ψ ls) base S.params ps →
      ∀ v', IndSpec.RecGraph S M ls ps m mins is t v' → v = v') ?_ h hp v' h'
  intro ps m mins is t v hs hp v' h'
  obtain ⟨j, c, fs, ihs, hc, hfit, his, ht, hihs, hv⟩ := hs
  obtain ⟨j', c', fs', ihs', hc', hfit', his', ht', hihs', hv'⟩ := IndSpec.RecGraph_elim S M ls h'
  obtain ⟨rfl, rfl⟩ := IndSpec.decode_unique S M ls hu hp hc hc' hfit hfit' his his' (ht.symm.trans ht')
  rw [hc] at hc'
  cases hc'
  subst hv hv'
  congr 2
  refine ListRel.unique ?_ hihs hihs'
  intro kf ih ih' h1 h2
  match kf, h1, h2 with
  | (_, .ordinary _), h1, _ => exact h1.elim
  | (_, .container), h1, _ => exact h1.elim
  | (_, .reflexive _ _), ⟨_, hg1, hg⟩, ⟨_, hg1', hg'⟩ =>
    rw [hg1, hg1']
    exact lamCtx_congr M _ fun ys hys => (hg ys hys).2 hp _ (hg' ys hys)

/-- **The recursor's semantic value** at parameters, motive, minors,
indices and the major: the one the graph relates, if any.
Con-leche: `recSel`, the graph's selector. -/
noncomputable def recSem (ps : List V) (m : V) (mins is : List V) (t : V) : V :=
  open Classical in
  if h : ∃ v, IndSpec.RecGraph S M ls ps m mins is t v then Classical.choose h else pt

theorem recSem_eq_of (hu : IndSpec.Uniq S M ls) {ps : List V} (hp : FitsVals M (S.ψ ls) base S.params ps)
    {m : V} {mins is : List V} {t v : V} (h : IndSpec.RecGraph S M ls ps m mins is t v) :
    IndSpec.recSem S M ls ps m mins is t = v := by
  unfold recSem
  rw [dite_eq_left ⟨v, h⟩]
  exact IndSpec.RecGraph_fun S M ls hu hp (Classical.choose_spec ⟨v, h⟩) h

theorem RecGraph_recSem {ps : List V} {m : V} {mins is : List V} {t : V}
    (h : ∃ v, IndSpec.RecGraph S M ls ps m mins is t v) :
    IndSpec.RecGraph S M ls ps m mins is t (IndSpec.recSem S M ls ps m mins is t) := by
  unfold recSem
  rw [dite_eq_left h]
  exact Classical.choose_spec h

/-- **The inductive hypotheses' semantic values**, one per reflexive
field: the recursor at the field, through the field's telescope. -/
noncomputable def ihSem (ps : List V) (m : V) (mins fs : List V) : Nat × Field → V
  | (k, .reflexive tele es) =>
    let env := consList (earlier fs k) (envP ps)
    lamCtx M (S.ψ ls) env tele fun ρ' =>
      IndSpec.recSem S M ls ps m mins (IndSpec.idxVals S M ls ρ' es)
        (appList (fieldVal fs k) (readEnv tele.length ρ').reverse)
  | (_, .ordinary _) => pt
  | (_, .container) => pt

/-- **Totality of the graph on the family** (with single-valuedness,
the recursion theorem): by induction over the family — at a
constructor instance over the family's separation by "the graph has a
value", every application of a reflexive field has one, and the
inductive hypotheses' semantic values build the instance's. -/
theorem RecGraph_total {ps : List V} (hbd : S.u₀ ls ≤ top (V := V)) (hb : IndSpec.DomsBounded S M ls ps)
    {is : List V} {t : V} (ht : t ∈ˢ IndSpec.Fam S M ls ps is) (m : V) (mins : List V) :
    ∃ v, IndSpec.RecGraph S M ls ps m mins is t v := by
  revert m mins
  refine IndSpec.Fam_induction S M ls hbd hb
    (fun is t => ∀ m mins, ∃ v, IndSpec.RecGraph S M ls ps m mins is t v) ?_ is t ht
  intro is t hs m mins
  obtain ⟨j, c, fs, hc, hfit, his, rfl⟩ := hs
  have hfitF := IndSpec.FitsFields_of_sep S M ls hbd hb _ (List.mem_of_getElem? hc) hfit
  suffices hihs : ListRel (IndSpec.IhOk S M ls (IndSpec.RecGraph S M ls) ps m mins fs) c.recFields
      (c.recFields.map (IndSpec.ihSem S M ls ps m mins fs)) from
    ⟨_, IndSpec.RecGraph_intro S M ls ⟨j, c, fs, _, hc, hfitF, his, rfl, hihs, rfl⟩⟩
  refine ListRel.map ?_
  intro kf hkf
  obtain ⟨hf, hk, hrec⟩ := mem_recFields hkf
  have hget := IndSpec.FitsFields_get S M ls hfit hf hk
  obtain ⟨k, f⟩ := kf
  cases f with
  | ordinary _ => simp [Field.isRec] at hrec
  | container => exact absurd hget (IndSpec.not_mem_container S M ls _ ps _ _)
  | reflexive tele es =>
    dsimp only [IhOk, ihSem]
    refine ⟨_, rfl, ?_⟩
    intro ys hys
    have hlen := FitsVals_length M _ hys
    have hmem := IndSpec.app_mem_of_reflexive S M ls hget hys
    simp only [readEnv_consList hlen]
    exact IndSpec.RecGraph_recSem S M ls ((mem_sep.mp hmem).2 m mins)

/-- The inductive hypotheses' semantic values are what the graph
demands. -/
theorem IhOk_ihSem {ps : List V} (hbd : S.u₀ ls ≤ top (V := V)) (hb : IndSpec.DomsBounded S M ls ps)
    {c : CtorSpec} {fs : List V} (hfit : IndSpec.FitsFields S M ls (IndSpec.Fam S M ls ps) ps c.fields fs)
    (m : V) (mins : List V) :
    ListRel (IndSpec.IhOk S M ls (IndSpec.RecGraph S M ls) ps m mins fs) c.recFields
      (c.recFields.map (IndSpec.ihSem S M ls ps m mins fs)) := by
  refine ListRel.map ?_
  intro kf hkf
  obtain ⟨hf, hk, hrec⟩ := mem_recFields hkf
  have hget := IndSpec.FitsFields_get S M ls hfit hf hk
  obtain ⟨k, f⟩ := kf
  cases f with
  | ordinary _ => simp [Field.isRec] at hrec
  | container => exact absurd hget (IndSpec.not_mem_container S M ls _ ps _ _)
  | reflexive tele es =>
    dsimp only [IhOk, ihSem]
    refine ⟨_, rfl, ?_⟩
    intro ys hys
    have hlen := FitsVals_length M _ hys
    have hmem := IndSpec.app_mem_of_reflexive S M ls hget hys
    simp only [readEnv_consList hlen]
    exact IndSpec.RecGraph_recSem S M ls (IndSpec.RecGraph_total S M ls hbd hb hmem m mins)

/-- **The ι equation**: at a constructor value whose fields fit the
family, the recursor is the minor at the fields and the inductive
hypotheses' values. -/
theorem recSem_eq {ps : List V} (hbd : S.u₀ ls ≤ top (V := V)) (hb : IndSpec.DomsBounded S M ls ps)
    (hu : IndSpec.Uniq S M ls)
    (hp : FitsVals M (S.ψ ls) base S.params ps) {j : Nat} {c : CtorSpec} {fs : List V}
    (hc : S.ctors[j]? = some c) (hfit : IndSpec.FitsFields S M ls (IndSpec.Fam S M ls ps) ps c.fields fs)
    (m : V) (mins : List V) :
    IndSpec.recSem S M ls ps m mins (IndSpec.idxVals S M ls (consList fs (envP ps)) c.idx) (IndSpec.ctorVal S ls j fs)
      = appList (IndSpec.minorAt S mins j)
          (fs.reverse ++ c.recFields.map (IndSpec.ihSem S M ls ps m mins fs)) :=
  IndSpec.recSem_eq_of S M ls hu hp (IndSpec.RecGraph_intro S M ls
    ⟨j, c, fs, _, hc, hfit, rfl, rfl, IndSpec.IhOk_ihSem S M ls hbd hb hfit m mins, rfl⟩)

/-! ### The recursor's typing -/

/-- An inductive hypothesis' value lies in the motive at the field's
indices and the field (through the telescope at a reflexive field). -/
noncomputable def IhTyped (ps : List V) (m : V) (fs : List V) : Nat × Field → V → Prop
  | (k, .reflexive tele es), ih =>
    let env := consList (earlier fs k) (envP ps)
    ih ∈ˢ piCtx M (S.ψ ls) env tele fun ρ' =>
      appList m ((IndSpec.idxVals S M ls ρ' es).reverse ++
        [appList (fieldVal fs k) (readEnv tele.length ρ').reverse])
  | (_, .ordinary _), _ => True
  | (_, .container), _ => False

/-- **A minor's typing**: at fitting fields and typed inductive
hypotheses, the minor's value lies in the motive at the constructor's
index expressions and its value. -/
noncomputable def MinorOk (ps : List V) (m : V) (mins : List V) (j : Nat) (c : CtorSpec) : Prop :=
  ∀ fs, IndSpec.FitsFields S M ls (IndSpec.Fam S M ls ps) ps c.fields fs →
    ∀ ihs, ListRel (IndSpec.IhTyped S M ls ps m fs) c.recFields ihs →
      appList (IndSpec.minorAt S mins j) (fs.reverse ++ ihs) ∈ˢ
        appList m ((IndSpec.idxVals S M ls (consList fs (envP ps)) c.idx).reverse ++ [IndSpec.ctorVal S ls j fs])

/-- Fields fitting a subfamily of the block fit any larger family in the universe.
At each position, use the result for the earlier fields at the block itself to
obtain the small telescope needed to abstract the field's applications. -/
theorem recursor_fields {ps : List V} {W : List V → V}
    (hW : InUniv (S.u₀ ls) W) (hF : InUniv (S.u₀ ls) (IndSpec.Fam S M ls ps))
    (hle : FamLe W (IndSpec.Fam S M ls ps))
    (hts : IndSpec.TelesSmall S M ls (IndSpec.Fam S M ls ps) ps)
    {c : CtorSpec} (hc : c ∈ S.ctors) {fields : List Field} {fs : List V}
    (hpre : ∃ pre, c.fields = pre ++ fields) (hfit : IndSpec.FitsFields S M ls W ps fields fs) :
    ∀ X, InUniv (S.u₀ ls) X → FamLe W X → IndSpec.FitsFields S M ls X ps fields fs := by
  induction fields generalizing fs with
  | nil =>
    cases fs with
    | nil => exact fun _ _ _ => trivial
    | cons _ _ => exact hfit.elim
  | cons f fields ih =>
    cases fs with
    | nil => exact hfit.elim
    | cons v fs =>
      obtain ⟨pre, he⟩ := hpre
      have htail := ih (fs := fs) ⟨pre ++ [f], by simp [he]⟩ hfit.1
      intro X hX hWX
      refine ⟨htail X hX hWX, ?_⟩
      cases f with
      | ordinary _ => exact hfit.2
      | container => exact hfit.2
      | reflexive tele es =>
        have hv := hfit.2
        by_cases ht : tele = []
        · subst tele
          exact hWX _ _ hv
        have hk : fields.length < c.fields.length := by rw [he, List.length_append, List.length_cons]; omega
        have hidx : c.fields.length - 1 - fields.length = pre.length := by
          rw [he, List.length_append, List.length_cons]; omega
        have hdrop : c.fields.drop (c.fields.length - fields.length) = fields := by
          rw [show c.fields.length - fields.length = pre.length + 1 by omega, he]
          simp
        have hsm := hts c hc fields.length tele es (by rw [hidx, he]; simp) hk fs
          (by rw [hdrop]; exact htail _ hF hle)
        dsimp only [fieldSet] at hv ⊢
        rw [← lamCtx_eta M _ hv (fun _ _ _ =>
          IndSpec.IsTy_reflBody S ls ht fun hz => IndSpec.fibre_mem_univ_zero S ls hW hz _)]
        refine lamCtx_mem_piCtx M _ hsm (fun ys hys => ?_) fun _ _ =>
          IndSpec.IsTy_reflBody S ls ht fun hz => IndSpec.fibre_mem_univ_zero S ls hX hz _
        rw [readEnv_consList (FitsVals_length M _ hys)]
        have ha := appList_mem_of_piCtx M _ hv hys
        exact IndSpec.mem_reflBody_of S ls ha (hWX _ _ (IndSpec.reflBody_sub S ls tele _ _ ha))

/-- **The recursor's typing**: at a member of the fibre, the
recursor's value lies in the motive at the indices and the member —
by induction over the family, from the minors' typing. -/
theorem recSem_mem {ps : List V} (hbd : S.u₀ ls ≤ top (V := V)) (hb : IndSpec.DomsBounded S M ls ps)
    (hts : IndSpec.TelesSmall S M ls (IndSpec.Fam S M ls ps) ps) (hu : IndSpec.Uniq S M ls)
    (hp : FitsVals M (S.ψ ls) base S.params ps) (m : V) (mins : List V)
    (hmin : ∀ j c, S.ctors[j]? = some c → IndSpec.MinorOk S M ls ps m mins j c)
    (hmo : ∀ is t, t ∈ˢ IndSpec.Fam S M ls ps is → IsTy (appList m (is.reverse ++ [t])))
    {is : List V} {t : V} (ht : t ∈ˢ IndSpec.Fam S M ls ps is) :
    IndSpec.recSem S M ls ps m mins is t ∈ˢ appList m (is.reverse ++ [t]) := by
  let F := IndSpec.Fam S M ls ps
  let W := fun i => sep (F i) fun x =>
    let v := IndSpec.recSem S M ls ps m mins i x
    IndSpec.RecGraph S M ls ps m mins i x v ∧ v ∈ˢ appList m (i.reverse ++ [x])
  have hleast : ∀ X, IsClosedFam (S.u₀ ls) (IndSpec.famOp S M ls ps) X → FamLe F X :=
    fun X hX _ _ hx => (mem_sep.mp hx).2.2 X hX
  obtain ⟨L, hL⟩ := exists_closed_of_mem ht
  have hF : InUniv (S.u₀ ls) F := fun i => mem_univ_of_sub hbd (hL.1 i) (hleast L hL i)
  have hW : InUniv (S.u₀ ls) W := fun i => sep_mem_univ hbd (hF i)
  have hle : FamLe W F := fun _ => sep_sub
  suffices hclosed : IsClosedFam (S.u₀ ls) (IndSpec.famOp S M ls ps) W from
    (mem_sep.mp (hleast W hclosed is t ht)).2.2
  refine ⟨hW, ?_⟩
  rintro i x ⟨j, c, fs, hc, hfit, rfl, rfl⟩
  have hcm := List.mem_of_getElem? hc
  have hfields := IndSpec.recursor_fields S M ls hW hF hle hts hcm ⟨[], rfl⟩ hfit
  have hfitF := hfields F hF hle
  refine mem_sep.mpr ⟨?_, ?_⟩
  · have hall : ∀ X, IsClosedFam (S.u₀ ls) (IndSpec.famOp S M ls ps) X →
        IndSpec.ctorVal S ls j fs ∈ˢ X (IndSpec.idxVals S M ls (consList fs (envP ps)) c.idx) :=
      fun X hX => hX.2 _ _ ⟨j, c, fs, hc, hfields X hX.1 (hle.trans (hleast X hX)), rfl, rfl⟩
    exact mem_sep.mpr ⟨univ_trans top_ne_zero (Nat.le_refl _) (univ_mono hbd (Nat.le_refl _) (hL.1 _))
      (hall L hL), ⟨L, hL⟩, hall⟩
  · let ih := IndSpec.ihSem S M ls ps m mins fs
    have hih : ∀ kf ∈ c.recFields,
        IndSpec.IhOk S M ls (IndSpec.RecGraph S M ls) ps m mins fs kf (ih kf) ∧
        IndSpec.IhTyped S M ls ps m fs kf (ih kf) := by
      intro kf hkf
      obtain ⟨hf, hk, hrec⟩ := mem_recFields hkf
      have hget := IndSpec.FitsFields_get S M ls hfit hf hk
      obtain ⟨k, f⟩ := kf
      cases f with
      | ordinary _ => simp [Field.isRec] at hrec
      | container => exact absurd hget (IndSpec.not_mem_container S M ls _ ps _ _)
      | reflexive tele es =>
        have hearlier := IndSpec.FitsFields_earlier S M ls hfitF k (Nat.le_of_lt hk)
        have hsm := hts c hcm k tele es hf hk _ hearlier
        dsimp only [ih, IhOk, IhTyped, ihSem]
        refine ⟨⟨_, rfl, ?_⟩, lamCtx_mem_piCtx M _ hsm ?_ ?_⟩
        all_goals
          intro ys hys
          have hmem := mem_sep.mp (IndSpec.app_mem_of_reflexive S M ls hget hys)
          simp only [readEnv_consList (FitsVals_length M _ hys)]
        · exact hmem.2.1
        · exact hmem.2.2
        · exact hmo _ _ hmem.1
    have hg := IndSpec.RecGraph_intro S M ls
      ⟨j, c, fs, c.recFields.map ih, hc, hfitF, rfl, rfl, ListRel.map (fun k hk => (hih k hk).1), rfl⟩
    dsimp only
    rw [IndSpec.recSem_eq_of S M ls hu hp hg]
    exact ⟨hg, hmin j c hc fs hfitF _ (ListRel.map fun k hk => (hih k hk).2)⟩

/-! ## The recursor's set -/

/-- **The recursor's set** at its own levels `lsr` (the elimination
level in front, if large): the abstraction over its context — the
parameters, the motive, the minors, the indices, the major — of the
recursor's semantic value, the family read at the block's levels.
Into `Prop` (`qv`) the body is the point outright: the motive's fibres
are truth values, and the abstraction is read by its values,
so a body that is not the point would make it a graph. -/
noncomputable def recSet (lsr : List Nat) : V :=
  let ψr := valOf S.recLparams lsr
  let ls := S.lparams.map ψr
  lamCtx (IndSpec.M₂ S M) ψr base
    (S.famVars (S.n + 1) :: S.indicesAt (S.n + 1) ++ S.minorsCtx ++ [S.motiveTy] ++ S.params)
    fun ρ' => if S.qv ψr then pt else
      IndSpec.recSem S M ls (readEnv S.nP (shiftE (1 + S.nI + S.n + 1) 0 ρ')) (ρ' (1 + S.nI + S.n))
        (readEnv S.n (shiftE (1 + S.nI) 0 ρ')) (readEnv S.nI (shiftE 1 0 ρ')) (ρ' 0)

/-- **The model of the installed block**: the recursor on top. -/
noncomputable def M₃ : Name → List Nat → V :=
  fun n ls' => if n = S.recName then IndSpec.recSet S M ls' else IndSpec.M₂ S M n ls'

end IndSpec

end FiniteTower
