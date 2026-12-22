/-
SPDX-License-Identifier: Apache-2.0
Copied from con-leche (github.com/leanprover/con-leche), whitepaper/Fragment/IndRec.lean at commit
4d3983423b57b7aa127118e1677517e5b40b959e,
Apache License 2.0, a copy in zf-stages/LICENSE-con-leche;
by way of bounded-fragment 0.1.0 (bounded-fragment/BoundedFragment/IndRec.lean); part of zf-stages 0.1.0.
CHANGED: classic file in namespace ZfStages, over the stage interface. The premises `hbd`, `hpl`, `hnr` and
`hb : DomsBounded` are gone from every statement: they entered through the family's induction, which asks nothing here
(`IndSem.lean`). New: `IndSpec.recSem_mem_univ` and `IndSpec.recBody_bdd`, the bound on the recursor's own value, which
is not the reading of a term. Every other statement is con-leche's text.
-/

import ZfStages.IndSem

/-!
# The model of an inductive block: the recursor

**The recursor** is a function of the parameters, the motive, the
minors, the indices and the major, `recSem`.  Its **graph**
`RecGraph` is a least fixed point on predicates (`Lfp`, `IndLib.lean`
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

**Size.** The recursor's graph is a predicate and needs no bound. Its value at any arguments is a minor applied to a
spine, or the point, so it lies in every positive stage that holds the minors (`recSem_mem_univ`): a stage is closed
under application. That is the bound under which the abstraction over the recursor's context computes
(`recBody_bdd`), and it needs no typing. The motive's fibres are spines with a fixed head (`BddCtx.spine`).
-/

namespace ZfStages
open Fragment
open ZfStages.SetLib ZfStages.IndLib

universe u

variable {V : Type u} [IndLib V]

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
theorem RecGraph_total {ps is : List V} {t : V} (ht : t ∈ˢ IndSpec.Fam S M ls ps is) (m : V) (mins : List V) :
    ∃ v, IndSpec.RecGraph S M ls ps m mins is t v := by
  revert m mins
  refine IndSpec.Fam_induction S M ls
    (fun is t => ∀ m mins, ∃ v, IndSpec.RecGraph S M ls ps m mins is t v) ?_ is t ht
  intro is t hs m mins
  obtain ⟨j, c, fs, hc, hfit, his, rfl⟩ := hs
  have hfitF := IndSpec.FitsFields_of_sep S M ls _ hfit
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
    have hmem := IndSpec.app_mem_of_reflexive S M ls (IndSpec.sepFam_inUniv S M ls ps _) hget hys
    simp only [readEnv_consList hlen]
    exact IndSpec.RecGraph_recSem S M ls ((mem_sep.mp hmem).2 m mins)

/-- The inductive hypotheses' semantic values are what the graph
demands. -/
theorem IhOk_ihSem {ps : List V}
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
    have hmem := IndSpec.app_mem_of_reflexive S M ls (IndSpec.Fam_inUniv S M ls ps) hget hys
    simp only [readEnv_consList hlen]
    exact IndSpec.RecGraph_recSem S M ls (IndSpec.RecGraph_total S M ls hmem m mins)

/-- **The ι equation**: at a constructor value whose fields fit the
family, the recursor is the minor at the fields and the inductive
hypotheses' values. -/
theorem recSem_eq {ps : List V} (hu : IndSpec.Uniq S M ls)
    (hp : FitsVals M (S.ψ ls) base S.params ps) {j : Nat} {c : CtorSpec} {fs : List V}
    (hc : S.ctors[j]? = some c) (hfit : IndSpec.FitsFields S M ls (IndSpec.Fam S M ls ps) ps c.fields fs)
    (m : V) (mins : List V) :
    IndSpec.recSem S M ls ps m mins (IndSpec.idxVals S M ls (consList fs (envP ps)) c.idx) (IndSpec.ctorVal S ls j fs)
      = appList (IndSpec.minorAt S mins j)
          (fs.reverse ++ c.recFields.map (IndSpec.ihSem S M ls ps m mins fs)) :=
  IndSpec.recSem_eq_of S M ls hu hp (IndSpec.RecGraph_intro S M ls
    ⟨j, c, fs, _, hc, hfit, rfl, rfl, IndSpec.IhOk_ihSem S M ls hfit m mins, rfl⟩)

/-! ### The recursor's bound (new) -/

/-- **The recursor's value lies in every positive stage that holds the minors**, at any arguments whatever: it is a
minor applied to a spine, or the point. -/
theorem recSem_mem_univ {n : Nat} (hn : n ≠ 0) {mins : List V} (hm : ∀ x ∈ mins, x ∈ˢ (univ n : V))
    (ps : List V) (m : V) (is : List V) (t : V) : IndSpec.recSem S M ls ps m mins is t ∈ˢ (univ n : V) := by
  by_cases h : ∃ v, IndSpec.RecGraph S M ls ps m mins is t v
  · obtain ⟨j, c, fs, ihs, -, -, -, -, -, hv⟩ :=
      IndSpec.RecGraph_elim S M ls (IndSpec.RecGraph_recSem S M ls h)
    rw [hv]
    refine appList_mem_univ hn _ ?_
    unfold minorAt
    rw [List.getD_eq_getElem?_getD]
    cases hx : mins[S.n - 1 - j]? with
    | none => exact pt_mem_univ hn
    | some x => exact hm x (List.mem_of_getElem? hx)
  · unfold recSem
    rw [dite_eq_right h]
    exact pt_mem_univ hn

/-- **The body of the recursor's set is bounded** over every context, read in any assignment, whatever variables its
arguments are: the minors are `a` variables of an environment that fits. -/
theorem recBody_bdd {M' : Name → List Nat → V} {φ' : Name → Nat} {ρ : Nat → V} {Γ : List Expr} (q : Bool)
    (a b : Nat) (p i : (Nat → V) → List V) (m t : (Nat → V) → V) :
    BddCtx M' φ' ρ Γ fun ρ' => if q then pt else
      IndSpec.recSem S M ls (p ρ') (m ρ') (readEnv a (shiftE b 0 ρ')) (i ρ') (t ρ') := by
  obtain ⟨l, hl0, hl⟩ := exists_stage_consList (M := M') (φ := φ') ρ Γ (a + b)
  refine ⟨l, fun vs hvs => ?_⟩
  dsimp only
  split
  · exact pt_mem_univ hl0
  · refine IndSpec.recSem_mem_univ S M ls hl0 (fun x hx => ?_) _ _ _ _
    unfold readEnv at hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    have hk' := List.mem_range.mp hk
    simp only [shiftE, Nat.not_lt_zero, ite_false]
    exact hl vs hvs _ (by omega)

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

/-- **The recursor's typing**: at a member of the fibre, the
recursor's value lies in the motive at the indices and the member —
by induction over the family, from the minors' typing. -/
theorem recSem_mem {ps : List V} (hu : IndSpec.Uniq S M ls)
    (hp : FitsVals M (S.ψ ls) base S.params ps) (m : V) (mins : List V)
    (hmin : ∀ j c, S.ctors[j]? = some c → IndSpec.MinorOk S M ls ps m mins j c)
    (hmo : ∀ is t, t ∈ˢ IndSpec.Fam S M ls ps is → IsTy (appList m (is.reverse ++ [t])))
    {is : List V} {t : V} (ht : t ∈ˢ IndSpec.Fam S M ls ps is) :
    IndSpec.recSem S M ls ps m mins is t ∈ˢ appList m (is.reverse ++ [t]) := by
  refine IndSpec.Fam_induction S M ls
    (fun is t => IndSpec.recSem S M ls ps m mins is t ∈ˢ appList m (is.reverse ++ [t])) ?_ is t ht
  intro is t hs
  obtain ⟨j, c, fs, hc, hfit, his, rfl⟩ := hs
  have hfitF := IndSpec.FitsFields_of_sep S M ls _ hfit
  subst his
  rw [IndSpec.recSem_eq S M ls hu hp hc hfitF]
  refine hmin j c hc fs hfitF _ (ListRel.map ?_)
  intro kf hkf
  obtain ⟨hf, hk, hrec⟩ := mem_recFields hkf
  have hget := IndSpec.FitsFields_get S M ls hfit hf hk
  obtain ⟨k, f⟩ := kf
  cases f with
  | ordinary _ => simp [Field.isRec] at hrec
  | container => exact absurd hget (IndSpec.not_mem_container S M ls _ ps _ _)
  | reflexive tele es =>
    dsimp only [IhTyped, ihSem]
    refine lamCtx_mem_piCtx M _ (.spine m _) (fun ys hys => ?_) fun ys hys => ?_
    · have hlen := FitsVals_length M _ hys
      have hmem := IndSpec.app_mem_of_reflexive S M ls (IndSpec.sepFam_inUniv S M ls ps _) hget hys
      simp only [readEnv_consList hlen]
      exact (mem_sep.mp hmem).2
    · have hlen := FitsVals_length M _ hys
      have hmem := IndSpec.app_mem_of_reflexive S M ls (IndSpec.sepFam_inUniv S M ls ps _) hget hys
      simp only [readEnv_consList hlen]
      exact hmo _ _ (mem_sep.mp hmem).1

/-- **The inductive hypotheses' values are typed**: at fitting
fields, each `ihSem` lies in the motive at the field (through its
telescope at a reflexive field) — `recSem_mem` at every recursive
position. -/
theorem IhTyped_ihSem {ps : List V} (hu : IndSpec.Uniq S M ls)
    (hp : FitsVals M (S.ψ ls) base S.params ps) (m : V) (mins : List V)
    (hmin : ∀ j c, S.ctors[j]? = some c → IndSpec.MinorOk S M ls ps m mins j c)
    (hmo : ∀ is t, t ∈ˢ IndSpec.Fam S M ls ps is → IsTy (appList m (is.reverse ++ [t])))
    {c : CtorSpec} {fs : List V} (hfit : IndSpec.FitsFields S M ls (IndSpec.Fam S M ls ps) ps c.fields fs) :
    ListRel (IndSpec.IhTyped S M ls ps m fs) c.recFields (c.recFields.map (IndSpec.ihSem S M ls ps m mins fs)) := by
  refine ListRel.map ?_
  intro kf hkf
  obtain ⟨hf, hk, hrec⟩ := mem_recFields hkf
  have hget := IndSpec.FitsFields_get S M ls hfit hf hk
  obtain ⟨k, f⟩ := kf
  cases f with
  | ordinary _ => simp [Field.isRec] at hrec
  | container => exact absurd hget (IndSpec.not_mem_container S M ls _ ps _ _)
  | reflexive tele es =>
    dsimp only [IhTyped, ihSem]
    refine lamCtx_mem_piCtx M _ (.spine m _) (fun ys hys => ?_) fun ys hys => ?_
    · have hlen := FitsVals_length M _ hys
      have hmem := IndSpec.app_mem_of_reflexive S M ls (IndSpec.Fam_inUniv S M ls ps) hget hys
      simp only [readEnv_consList hlen]
      exact IndSpec.recSem_mem S M ls hu hp m mins hmin hmo hmem
    · have hlen := FitsVals_length M _ hys
      have hmem := IndSpec.app_mem_of_reflexive S M ls (IndSpec.Fam_inUniv S M ls ps) hget hys
      simp only [readEnv_consList hlen]
      exact hmo _ _ hmem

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

end ZfStages
