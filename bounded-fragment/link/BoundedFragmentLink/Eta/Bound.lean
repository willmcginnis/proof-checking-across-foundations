/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: made from BoundedFragmentLink/Axioms/Sparing.lean, whose `recInfo_below` follows `staysBelow_rec`, StaysBelow.lean, which rests on restated lemmas of con-leche's, Apache-2.0, a copy in bounded-fragment/LICENSE-con-leche.)
Part of the link package bounded-fragment/link/. The proof of `EtaBoundStatement`. Made by a script from Axioms/Sparing.lean.
-/
import BoundedFragmentLink.Eta.BoundStatement
import BoundedFragmentLink.Eta.MeaningProof.Whole
import BoundedFragmentLink.Axioms.Sparing

/-!
# The bound of a yes, for files checked with structure eta

`sparing_below` (Axioms/Sparing.lean) speaks of terms and of no check, and is used as it is. Here is the walk along the file again, with `Eta.FileOk`.
-/

namespace BoundedFragmentLink.Eta

-- each statement is for every level oracle on purpose, as in EveryFile.lean
set_option linter.concreteInstances false

open Fragment hiding Infer Red DefEq DefEqLams DefEqIn DefOk ThmOk
open BoundedFragment hiding ChecksGiven
open BoundedFragment.Eta (DeclOk ChecksGiven)
open ProvedCore
open ProvedCore.ExportFile (Tables DeclRec Each)
open Checker.Translate (LocalDecl FConst FIndType FCtor FRec)
open ProvedCore.ExportFile (CtorRec TypeRec RecRec)

variable {P : Name → List Nat → Prop} {N : Nat} {φ : Name → Nat} {env : Env}

section File

variable {T : Tables} {recs₂ : List Rec}

/-- The two properties needed to extend the environment, attached to each declaration
so that we can restrict them to any part of the file. -/
private def StoredBelow (P : Name → List Nat → Prop) (N : Nat) (ds : List Decl) : Prop :=
  ∀ d ∈ ds, DeclBelow P N d ∧ ∀ S : IndSpec, (S.name, S.indInfo) ∈ d.stores → Covers P N S

private theorem storedBelow_covered (hok : FileOk false Env.empty recs₂)
    (hex : ∃ Q, DeclsBelow Q N (fileDeclsA recs₂)) :
    StoredBelow (CoveredA recs₂ N) N (fileDeclsA recs₂) := by
  have hc := fileOk_checks hok classicalOracle
  have hb := @blocksCovered_of_checks _ _ classicalOracle _ hc (fun _ h => mem_fileDeclsA_ind h) hex
  intro d hd
  exact ⟨StaysBelow.declsBelow hex d hd, fun S hm =>
    hb S (@ChecksGiven.find?_of_stores classicalOracle _ _ _ hc _ _ _ hd hm)⟩

private theorem StoredBelow.single {d : Decl} (hd : DeclBelow P N d)
    (hb : ∀ S : IndSpec, (S.name, S.indInfo) ∈ d.stores → Covers P N S) :
    StoredBelow P N [d] := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  exact ⟨hd, hb⟩

private theorem StoredBelow.split {r : Rec} {rs : List Rec} (h : StoredBelow P N (fileDeclsA (r :: rs))) :
    StoredBelow P N (recDecls r) ∧ StoredBelow P N (fileDeclsA rs) := by
  rw [fileDeclsA_cons] at h
  exact ⟨fun d hd => h d (List.mem_append_left _ hd), fun d hd => h d (List.mem_append_right _ hd)⟩

private theorem StoredBelow.step {r : Rec} {rs : List Rec} (h : StoredBelow P N (recDecls r))
    (hE : EnvBelow P N env) (hB : BlocksCovered P N env)
    (tail : EnvBelow P N (applyAll (recDecls r) env) → BlocksCovered P N (applyAll (recDecls r) env) →
      DeclsBelow P N (fileDeclsA rs)) : DeclsBelow P N (fileDeclsA (r :: rs)) := by
  have hd : DeclsBelow P N (recDecls r) := fun d hm => (h d hm).1
  have ht := tail (envBelow_applyAll hE hd) (blocksCovered_applyAll (fun d hm => (h d hm).2) hB)
  rw [fileDeclsA_cons]
  intro d hm
  exact (List.mem_append.1 hm).elim (hd d) (ht d)

private theorem same_const {c : ExportFile.Const} {C D : FConst}
    (h : T.ConstSays c C) (h' : T.ConstSays c D) : C.name = D.name ∧ C.lparams = D.lparams :=
  ⟨h.1.unique h'.1, each_unique (R := T.NameSays) (fun a b => a.unique b) h.2.1 h'.2.1⟩

/-- The name determines which of the three given statements is stored. -/
private theorem same_given {q q' : Bool} {E E' : Env} {n : Name} {ci ci' : ConstInfo}
    (h : Given q E [.defn n ci]) (h' : Given q' E' [.defn n ci']) : ci = ci' := by
  rcases h.one with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h'.one with ⟨hn, rfl⟩ | ⟨hn, rfl⟩ | ⟨hn, rfl⟩ <;> first | rfl | contradiction

/-- Matching names make both searches stop at the same constructor record. -/
private theorem sparing_find_ctor {X Y : FIndType} {cs : List CtorRec} {Cs Ds : List FCtor}
    (hs : Each (fun c C => Sparing T env [] c.const.type C.c.type) cs Cs)
    (h : Each (T.CtorSays X) cs Cs) (h' : Each (T.CtorSays Y) cs Ds)
    {n : Name} {C D : FCtor} (hf : Cs.find? (·.c.name == n) = some C) (hf' : Ds.find? (·.c.name == n) = some D) :
    ∃ i, Sparing T env [] i C.c.type ∧ T.TermSays i D.c.type := by
  induction hs generalizing Ds with
  | nil => cases hf
  | @cons a b as bs ha _ ih =>
    cases h with
    | cons hb ht =>
      cases h' with
      | @cons _ d _ ds hd ht' =>
        have hn := hb.1.1.unique hd.1.1
        by_cases he : b.c.name = n
        · simp only [List.find?_cons, he, ← hn, beq_self_eq_true] at hf hf'
          cases hf
          cases hf'
          exact ⟨_, ha, hd.1.2.2⟩
        · have hne : (b.c.name == n) = false := by simp [he]
          simp only [List.find?_cons, ← hn, hne] at hf hf'
          exact ih ht ht' hf hf'


/-- What the two readings of an inductive block have in common. The expressions can
differ, but in each pair the same term record determines both expressions. -/
private structure SparingBlock (T : Tables) (env : Env) (A B : IndSpec) : Prop where
  plain : A.nest = none
  plain' : B.nest = none
  name : A.name = B.name
  params : A.lparams = B.lparams
  recName : A.recName = B.recName
  recParams : A.recLparams = B.recLparams
  former : ∃ i, Sparing T env [] i A.indType ∧ T.TermSays i B.indType
  ctors : ∀ c ∈ A.ctors, ∃ d ∈ B.ctors, c.name = d.name ∧
    ∃ i, Sparing T (A.envInd env) [] i (A.ctorType c) ∧ T.TermSays i (B.ctorType d)

private theorem sparing_block {A B : IndSpec} {t : TypeRec} {cs : List CtorRec} {rs : List RecRec}
    {X Y : FIndType} {Cs Ds : List FCtor} {Rs Us : List FRec}
    (ht : Sparing T env [] t.const.type X.c.type)
    (hs : Each (fun c C => Sparing T (A.envInd env) [] c.const.type C.c.type) cs Cs)
    (hx : T.TypeSays t X) (hc : Each (T.CtorSays X) cs Cs) (hr : Each T.RecSays rs Rs)
    (hy : T.TypeSays t Y) (hd : Each (T.CtorSays Y) cs Ds) (hu : Each T.RecSays rs Us)
    (ha : BlockMatches [X] Cs Rs A) (hb : BlockMatches [Y] Ds Us B) :
    SparingBlock T env A B := by
  obtain ⟨x, r, ex, rfl, pa, na, la, ta, ca, -, fa, ra, sa, -⟩ := ha
  obtain ⟨y, u, ey, rfl, pb, nb, lb, tb, cb, -, fb, rb, sb, -⟩ := hb
  obtain rfl : x = X := (List.cons.inj ex).1.symm
  obtain rfl : y = Y := (List.cons.inj ey).1.symm
  obtain ⟨hn, hl⟩ := same_const hx.1 hy.1
  have hru : r.c.name = u.c.name ∧ r.c.lparams = u.c.lparams := by
    cases hr with
    | cons hr _ =>
      cases hu with
      | cons hu _ => exact same_const hr.1 hu.1
  refine ⟨pa, pb, na.symm.trans (hn.trans nb), la.symm.trans (hl.trans lb),
    ra.symm.trans (hru.1.trans rb), sa.symm.trans (hru.2.trans sb), ?_, ?_⟩
  · rw [← ta, ← tb]
    exact ⟨_, ht, hy.1.2.2⟩
  · intro c hca
    have names : A.ctors.map (·.name) = B.ctors.map (·.name) := by
      rw [← ca, ← cb]
      exact each_unique (R := T.NameSays) (fun a b => a.unique b) hx.2.2.2.1 hy.2.2.2.1
    have hm : c.name ∈ B.ctors.map (·.name) := names ▸ List.mem_map.2 ⟨c, hca, rfl⟩
    obtain ⟨d, hdb, he⟩ := List.mem_map.1 hm
    obtain ⟨C, hf, -, hC⟩ := fa c hca
    obtain ⟨D, hg, -, hD⟩ := fb d hdb
    refine ⟨d, hdb, he.symm, ?_⟩
    rw [← hC, ← hD]
    rw [he] at hg
    exact sparing_find_ctor hs hc hd hf hg

private theorem SparingBlock.covers {A B : IndSpec} (h : SparingBlock T env A B)
    (hb : Covers P N B) : Covers P N A := by
  intro vs hv
  rw [h.name] at hv
  obtain ⟨hc, hr⟩ := hb vs hv
  refine ⟨fun c ha => ?_, ?_⟩
  · obtain ⟨d, hd, hn, -⟩ := h.ctors c ha
    rw [hn]
    exact hc d hd
  · rw [h.recName, (elim_same h.params h.recParams).1]
    exact hr

private theorem blocksCovered_envInd {A : IndSpec} (h : BlocksCovered P N env) (ha : Covers P N A) :
    BlocksCovered P N (A.envInd env) := by
  intro S hf
  rw [IndSpec.envInd, Env.find?_add] at hf
  split at hf
  · have he := congrArg ConstInfo.kind (Option.some.inj hf)
    simp only [IndSpec.indInfo, ConstKind.induct.injEq] at he
    rw [← he.2.2.2]
    exact ha
  · exact h S hf

/-- For a type former or a constructor only the type needs to be compared. -/
private theorem sparing_ci_type {c d : Name} {a b : ConstInfo} {i : Nat}
    (hE : EnvBelow P N env) (hB : BlocksCovered P N env)
    (hb : CIBelow P N d b) (hn : c = d) (hl : a.lparams = b.lparams)
    (hs : Sparing T env [] i a.type) (ht : T.TermSays i b.type)
    (hv : a.value? = none) (hk : ∀ p m n j rs, a.kind ≠ .recursor p m n j rs)
    : CIBelow P N c a := by
  intro φ ls hlen hadm
  refine ⟨?_, ?_, fun p m n j rs h => (hk p m n j rs h).elim⟩
  · rw [hn] at hadm
    rw [hl] at hlen ⊢
    exact sparing_below_instL hE hB hs ht _ _ (hb φ ls hlen hadm).1
  · intro v h
    rw [hv] at h
    cases h

private theorem SparingBlock.below {A B : IndSpec} (h : SparingBlock T env A B)
    (hE : EnvBelow P N env) (hB : BlocksCovered P N env)
    (hs : A.Scoped env) (hb : StoredBelow P N [.ind B]) : StoredBelow P N [.ind A] := by
  obtain ⟨hd, hcov⟩ := hb (.ind B) List.mem_cons_self
  have ha := h.covers (hcov B ((mem_stores_plain h.plain').2 (.inr (.inr rfl))))
  obtain ⟨i, hi, hi'⟩ := h.former
  have ht : CIBelow P N A.name A.indInfo :=
    sparing_ci_type hE hB (hd.ind_former h.plain') h.name h.params hi hi' rfl (fun _ _ _ _ _ he => by cases he)
  have hc : ∀ c ∈ A.ctors, CIBelow P N c.name (A.ctorInfo c) := by
    intro c hca
    obtain ⟨d, hdb, hn, j, hj, hj'⟩ := h.ctors c hca
    exact sparing_ci_type (envBelow_add hE ht) (blocksCovered_envInd hB ha) (hd.ind_ctor h.plain' hdb)
      hn h.params hj hj' rfl (fun _ _ _ _ _ he => by cases he)
  have hu := fun vs hv => (ha vs hv).1
  have hr := recInfo_below hs h.plain h.name h.params h.recName h.recParams (elim_same h.params h.recParams).2
    ht.below_type_at (fun c hca => (hc c hca).below_type_at) hu (hd.ind_rec h.plain')
  refine StoredBelow.single ⟨?_, hu⟩ ?_
  · intro p hp
    rcases (mem_stores_plain h.plain).1 hp with rfl | ⟨c, hca, rfl⟩ | rfl
    · exact hr
    · exact hc c hca
    · exact ht
  · intro S hm
    rw [indInfo_stored h.plain hm]
    exact ha


private theorem scoped_of_block {X : FIndType} {Cs : List FCtor} {Rs : List FRec} {A : IndSpec}
    (ha : specOfE [X] Cs Rs = .ok A)
    (hc : ∀ o : LevelOracle, ∀ x ∈ toDecls (.induct [X] Cs Rs) .accepted, @DeclOk o env x) :
    A.Scoped env := by
  have ho : @IndOk classicalOracle env A := hc classicalOracle (.ind A) (by rw [toDecls_ind ha]; exact List.mem_cons_self)
  have hok : @IndSpec.Ok classicalOracle A env := by
    unfold IndOk at ho
    rwa [specOfE_nest ha] at ho
  exact hok.2.2.1

/-- Transfer both bounds for the declarations stored by one record. -/
private theorem sparing_decl {d : DeclRec} {r s : Rec} {q q' : Bool} {E : Env}
    (hE : EnvBelow P N env) (hB : BlocksCovered P N env) (hs : SparingDecl T env d r)
    (h₁ : T.DeclSays d r) (h₂ : T.DeclSays d s) (o₁ : RecOk q env r) (o₂ : RecOk q' E s)
    (hb : StoredBelow P N (recDecls s)) : StoredBelow P N (recDecls r) := by
  cases hs with
  | defn ht hv =>
    cases h₁ with
    | defn hc _ =>
      cases h₂ with
      | @defn _ _ _ _ D W hd hw =>
        obtain ⟨hn, hl⟩ := same_const hc hd
        have h : CIBelow P N D.name ⟨D.lparams, D.type, .defn W⟩ := (hb _ List.mem_cons_self).1
        simp only [recDecls, toDecls, hn, hl]
        refine StoredBelow.single (ciBelow_defn ?_) ?_
        · intro φ ls hlen ha
          obtain ⟨hT, hV, -⟩ := h φ ls hlen ha
          exact ⟨sparing_below_instL hE hB ht hd.2.2 _ _ hT,
            sparing_below_instL hE hB hv hw _ _ (hV W rfl)⟩
        · exact fun S hm => (not_ind_of_kind (fun _ _ _ _ he => by cases he) (.inl rfl) S hm).elim
  | opaq ht hv =>
    cases h₁ with
    | opaq hc _ =>
      cases h₂ with
      | @opaq _ _ _ D W hd hw =>
        obtain ⟨hn, hl⟩ := same_const hc hd
        have h : CIBelow P N D.name ⟨D.lparams, D.type, .defn W⟩ := (hb _ List.mem_cons_self).1
        simp only [recDecls, toDecls, hn, hl]
        refine StoredBelow.single (ciBelow_defn ?_) ?_
        · intro φ ls hlen ha
          obtain ⟨hT, hV, -⟩ := h φ ls hlen ha
          exact ⟨sparing_below_instL hE hB ht hd.2.2 _ _ hT,
            sparing_below_instL hE hB hv hw _ _ (hV W rfl)⟩
        · exact fun S hm => (not_ind_of_kind (fun _ _ _ _ he => by cases he) (.inl rfl) S hm).elim
  | thm ht hv =>
    cases h₁ with
    | thm hc _ =>
      cases h₂ with
      | @thm _ _ _ D W hd hw =>
        obtain ⟨hn, hl⟩ := same_const hc hd
        have h : DeclBelow P N (.thm D.name (axInfo D) W) := (hb _ List.mem_cons_self).1
        simp only [recDecls, toDecls, hn, hl]
        refine StoredBelow.single ⟨ciBelow_assumed ?_, ?_⟩ ?_
        · intro φ ls hlen ha
          exact sparing_below_instL hE hB ht hd.2.2 _ _ (h.1 φ ls hlen ha).1
        · intro φ ls hlen ha
          exact sparing_below_instL hE hB hv hw _ _ (h.2 φ ls hlen ha)
        · exact fun S hm => (not_ind_of_kind (fun _ _ _ _ he => by cases he) (.inr ⟨_, rfl⟩) S hm).elim
  | ax =>
    cases h₁ with
    | ax hc =>
      cases h₂ with
      | ax hd =>
        have hn := hc.1.unique hd.1
        simp only [RecOk] at o₁ o₂
        simp only [recDecls]
        rw [hn] at o₁ ⊢
        rw [same_given o₁ o₂]
        exact hb
  | ind ha ht hs =>
    cases h₁ with
    | ind hx hc hr =>
      cases h₂ with
      | ind hy hd hu =>
        obtain ⟨hck, ⟨_, ha', ma⟩, -⟩ := o₁
        rw [ha] at ha'
        cases ha'
        obtain ⟨_, ⟨_, hb', mb⟩, -⟩ := o₂
        rw [recDecls, toDecls_ind hb'] at hb
        rw [recDecls, toDecls_ind ha]
        exact (sparing_block ht hs hx hc hr hy hd hu ma mb).below hE hB (scoped_of_block ha hck) hb


/-- A single declaration in one reading takes exactly one record in the other. -/
private theorem one_tails {d : DeclRec} {ds : List DeclRec} {r : Rec} {rs ss : List Rec}
    (hs : SparingDecl T env d r) (h : T.DeclsSay (d :: ds) (r :: rs)) (h' : T.DeclsSay (d :: ds) ss) :
    T.DeclSays d r ∧ T.DeclsSay ds rs ∧ ∃ s ss', ss = s :: ss' ∧ T.DeclSays d s ∧ T.DeclsSay ds ss' := by
  cases h with
  | one hd ht =>
    cases h' with
    | one hd' ht' => exact ⟨hd, ht, _, _, rfl, hd', ht'⟩
    | quot | quot' => cases hd
  | quot | quot' => cases hs

/-- Both orders of the last two quotient records consume four records. -/
private theorem quot_tails {a b c d : DeclRec} {ds : List DeclRec} {cs : List FConst} {rs ss : List Rec}
    (h : T.DeclsSay (a :: b :: c :: d :: ds) (.quot cs :: rs)) (h' : T.DeclsSay (a :: b :: c :: d :: ds) ss) :
    T.DeclsSay ds rs ∧ ∃ cs' ss', ss = .quot cs' :: ss' ∧ T.DeclsSay ds ss' := by
  cases h with
  | one hd _ => cases hd
  | quot _ _ _ _ ht =>
    cases h' with
    | one hd _ => cases hd
    | quot _ _ _ _ ht' => exact ⟨ht, _, _, rfl, ht'⟩
  | quot' _ _ _ _ ht =>
    cases h' with
    | one hd _ => cases hd
    | quot' _ _ _ _ ht' => exact ⟨ht, _, _, rfl, ht'⟩

private theorem sparing_file {ds : List DeclRec} {recs₁ : List Rec} {q q' : Bool} {E : Env}
    (hs : SparingFile T env ds recs₁) (h₁ : T.DeclsSay ds recs₁) (h₂ : T.DeclsSay ds recs₂)
    (o₁ : FileOk q env recs₁) (o₂ : FileOk q' E recs₂)
    (hE : EnvBelow P N env) (hB : BlocksCovered P N env) (hb : StoredBelow P N (fileDeclsA recs₂)) :
    DeclsBelow P N (fileDeclsA recs₁) := by
  induction hs generalizing q q' E recs₂ with
  | nil => intro d hd; cases hd
  | one hs _ ih =>
    obtain ⟨hd, ht, s, ss, rfl, hd', ht'⟩ := one_tails hs h₁ h₂
    cases o₁ with
    | cons ho ot =>
      cases o₂ with
      | cons ho' ot' =>
        obtain ⟨head, tail⟩ := hb.split
        exact (sparing_decl hE hB hs hd hd' ho ho' head).step hE hB
          (fun he hc => ih ht ht' ot ot' he hc tail)
  | @quot _ _ _ _ _ cs _ _ _ ih =>
    obtain ⟨ht, cs', ss, rfl, ht'⟩ := quot_tails h₁ h₂
    cases o₁ with
    | cons _ ot =>
      cases o₂ with
      | cons _ ot' =>
        have head : StoredBelow P N (recDecls (.quot cs)) := hb.split.1
        exact head.step hE hB (fun he hc => ih ht ht' ot ot' he hc hb.split.2)

end File

/-- **No reading of a file covers more than one whose projections are written sparingly.** -/
theorem etaBound : EtaBoundStatement := by
  intro f recs₁ recs₂ h₁ h₂ o₁ o₂ hs N c vs hc
  have hex : ∃ Q, DeclsBelow Q N (fileDeclsA recs₂) := by
    obtain ⟨Q, hQ, -⟩ := hc
    exact ⟨Q, hQ⟩
  refine ⟨CoveredA recs₂ N, ?_, hc⟩
  exact sparing_file hs h₁.decls h₂.decls o₁ o₂ envBelow_empty (fun _ hf => by cases hf) (storedBelow_covered o₂ hex)

end BoundedFragmentLink.Eta
