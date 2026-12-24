/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.12.1 (2026-12-23). New: the structure that a projection's clause speaks of is the block that was checked.
-/
import ProvedCore.SayNames
import ProvedCore.BlockCounts

/-!
# The structure of a projection, in the file and in the check

The clause for projections (`Tables.TermSays.proj`) speaks of a structure as the file's records state it (`Tables.Structure`): so many parameters, so many fields, and a recursor whose premise begins with so many binders.
The check reads a block (`IndSpec`) off the same records. `structure_spec`: for a checked block these are the same numbers, and the premise's binders are the constructor's fields and one hypothesis for each recursive field.
Nothing the file merely claims goes into this: the type's own `numIndices` and `isRec`, which the check compares with nothing, are not read.
-/

namespace ProvedCore

open Fragment
open Checker.Translate (FConst FRule FIndType FCtor FRec FDecl)

/-! ## The binders `∀` a term begins with -/

def piCount : Expr → Nat
  | .pi _ B => piCount B + 1
  | _ => 0

/-- The domain of binder number `m`. -/
def piDom : Nat → Expr → Option Expr
  | 0, .pi A _ => some A
  | m + 1, .pi _ B => piDom m B
  | _, _ => none

theorem piCount_mkAppN (f : Expr) (h : piCount f = 0) : ∀ as : List Expr, piCount (Expr.mkAppN f as) = 0
  | [] => h
  | a :: as => piCount_mkAppN (.app f a) rfl as

theorem piCount_natLitTerm (n : Nat) : piCount (natLitTerm n) = 0 := by
  rw [natLitTerm]
  split
  · rfl
  · cases n <;> rfl

theorem piCount_mkPis (b : Expr) : ∀ Γ : List Expr, piCount (Expr.mkPis Γ b) = Γ.length + piCount b := by
  intro Γ
  induction Γ generalizing b with
  | nil => simp [Expr.mkPis]
  | cons A Γ ih => rw [Expr.mkPis, ih, piCount, List.length_cons]; omega

theorem piDom_mkPis : ∀ (Γ : List Expr) (b : Expr) (m : Nat), piDom (Γ.length + m) (Expr.mkPis Γ b) = piDom m b
  | [], b, m => by simp [Expr.mkPis]
  | A :: Γ, b, m => by
    rw [Expr.mkPis, List.length_cons, show Γ.length + 1 + m = Γ.length + (m + 1) by omega, piDom_mkPis Γ]
    rfl

theorem piDom_mkPis_append (Γ Δ : List Expr) (A b : Expr) : piDom Δ.length (Expr.mkPis (Γ ++ A :: Δ) b) = some A := by
  induction Γ generalizing b with
  | nil =>
    have := piDom_mkPis Δ (.pi A b) 0
    simpa [Expr.mkPis, piDom] using this
  | cons B Γ ih => exact ih _

/-! ## The annotations that the check takes off a recursor's type do not change how many there are -/

theorem piCount_consumePiDomsAnn : ∀ e : Expr, piCount (consumePiDomsAnn e).1 = piCount e
  | .pi A B => by simp only [consumePiDomsAnn, piCount, piCount_consumePiDomsAnn B]
  | .bvar _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ | .letE _ _ _ => rfl

theorem piDom_consumeTeleAnn (lo hi : Nat) : ∀ (m i : Nat) (e : Expr), piDom m (consumeTeleAnn lo hi i e).1 = (piDom m e).map fun A => (consumeDomAnn lo hi (i + m) A).1
  | 0, i, .pi A B => rfl
  | m + 1, i, .pi A B => by
    simp only [consumeTeleAnn, piDom]
    rw [piDom_consumeTeleAnn lo hi m (i + 1) B, show i + 1 + m = i + (m + 1) by omega]
  | 0, _, .bvar _ | 0, _, .sort _ | 0, _, .const _ _ | 0, _, .app _ _ | 0, _, .lam _ _ | 0, _, .letE _ _ _ => rfl
  | _ + 1, _, .bvar _ | _ + 1, _, .sort _ | _ + 1, _, .const _ _ | _ + 1, _, .app _ _ | _ + 1, _, .lam _ _ | _ + 1, _, .letE _ _ _ => rfl

/-- A term with a variable at its head has no annotation there. -/
theorem consumeHeadAnn_var (i : Nat) (as : List Expr) : (Expr.consumeHeadAnn (Expr.mkAppN (.bvar i) as)).1 = Expr.mkAppN (.bvar i) as := by
  have hd : ∀ e : Expr, e.getAppFn = .bvar i → (Expr.consumeHeadAnn e).1 = e := by
    intro e h
    rcases e with _ | _ | _ | ⟨f, a⟩ | _ | _ | _ <;> try rfl
    rcases f with _ | _ | ⟨n, ls⟩ | ⟨g, b⟩ | _ | _ | _ <;> try rfl
    · simp [Expr.getAppFn] at h
    · rcases g with _ | _ | ⟨n, ls⟩ | _ | _ | _ | _ <;> try rfl
      simp [Expr.getAppFn] at h
  exact hd _ (by rw [Expr.getAppFn_mkAppN]; rfl)

theorem consumeHeadAnn_mkPis (i : Nat) (as : List Expr) : ∀ Γ : List Expr, (Expr.consumeHeadAnn (Expr.mkPis Γ (Expr.mkAppN (.bvar i) as))).1 = Expr.mkPis Γ (Expr.mkAppN (.bvar i) as)
  | [] => consumeHeadAnn_var i as
  | A :: Γ => by
    have h : ∀ (Γ : List Expr) (A b : Expr), ∃ A' b', Expr.mkPis Γ (.pi A b) = .pi A' b' := by
      intro Γ
      induction Γ with
      | nil => intro A b; exact ⟨A, b, rfl⟩
      | cons B Γ ih => intro A b; exact ih B _
    obtain ⟨A', b', h⟩ := h Γ A (Expr.mkAppN (.bvar i) as)
    rw [Expr.mkPis, h]
    rfl

/-- **The premise of a structure's recursor** has as many binders as the constructor has fields and recursive fields. -/
theorem premise_count {S : IndSpec} {c : CtorSpec} (hc : S.ctors = [c]) {P : Expr} (h : piDom (S.nP + 1) (consumeRecAnn S S.recType) = some P) :
    piCount P = c.fields.length + c.recFields.length := by
  have hn : S.n = 1 := by simp [IndSpec.n, hc]
  have hm : S.minorsCtx = [S.minorTy c 0] := by simp [IndSpec.minorsCtx, hn, hc]
  have h1 : piDom (S.nP + 1) S.recType = some (S.minorTy c 0) := by
    have := piDom_mkPis_append (S.famVars (S.n + 1) :: S.indicesAt (S.n + 1)) (S.motiveTy :: S.params) (S.minorTy c 0) (Expr.mkAppN (.bvar (1 + S.nI + S.n)) (Expr.varsAt 1 S.nI ++ [.bvar 0]))
    rw [IndSpec.recType, hm]
    simpa [IndSpec.nP] using this
  rw [consumeRecAnn, consumeRecAnnW, piDom_consumeTeleAnn, h1] at h
  obtain rfl := Option.some.inj h
  show piCount (consumeDomAnn S.nP (S.nP + S.n) (0 + (S.nP + 1)) (S.minorTy c 0)).1 = _
  have hpos : S.nP ≤ 0 + (S.nP + 1) ∧ 0 + (S.nP + 1) ≤ S.nP + S.n := by omega
  simp only [consumeDomAnn, hpos, and_self, ite_true]
  rw [piCount_consumePiDomsAnn]
  unfold IndSpec.minorTy
  dsimp only
  rw [consumeHeadAnn_mkPis, piCount_mkPis, piCount_mkAppN _ rfl]
  simp [IndSpec.ihCtx, IndSpec.fieldCtxAt, IndSpec.length_fieldCtx, Expr.length_liftCtx]
  omega

namespace ExportFile

variable {T : Tables}

/-! ## What a file says, once -/

theorem Tables.NameSays.unique {i : Nat} {a b : Name} (ha : T.NameSays i a) (hb : T.NameSays i b) : a = b := by
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  rw [hx.unique hy]

theorem Tables.Foralls.count {i m : Nat} (h : T.Foralls i m) : ∀ {e : Expr}, T.TermSays i e → piCount e = m := by
  induction h with
  | stop ht hn =>
    intro e he
    cases he with
    | forallE h => rw [ht] at h; exact absurd (Option.some.inj h) (hn _ _ _ _)
    | natVal => exact piCount_natLitTerm _
    | proj => exact piCount_mkAppN _ rfl _
    | _ => rfl
  | next ht _ ih =>
    intro e he
    cases he with
    | forallE h h1 h2 => rw [ht] at h; cases h; rw [piCount, ih h2]
    | _ h => rw [ht] at h; cases h

theorem Tables.Domain.dom {i m t : Nat} (h : T.Domain i m t) : ∀ {e : Expr}, T.TermSays i e → ∃ A, piDom m e = some A ∧ T.TermSays t A := by
  induction h with
  | here ht =>
    intro e he
    cases he with
    | forallE h h1 h2 => rw [ht] at h; cases h; exact ⟨_, rfl, h1⟩
    | _ h => rw [ht] at h; cases h
  | next ht _ ih =>
    intro e he
    cases he with
    | forallE h h1 h2 => rw [ht] at h; cases h; exact ih h2
    | _ h => rw [ht] at h; cases h

/-- What an inductive record declares is among the file's declarations. -/
theorem Tables.DeclsSay.ind {ds : List DeclRec} {recs : List Rec} (h : T.DeclsSay ds recs) {t : TypeRec} {c : CtorRec} {r : RecRec} (hm : .indD [t] [c] [r] ∈ ds) :
    ∃ X C R, Rec.decl (.induct [X] [C] [R]) ∈ recs ∧ T.TypeSays t X ∧ T.CtorSays X c C ∧ T.RecSays r R := by
  induction h with
  | nil => cases hm
  | one hd _ ih =>
    rcases List.mem_cons.1 hm with rfl | hm
    · cases hd with
      | ind h1 h2 h3 =>
        cases h2 with | cons h2 h2' => cases h2' with | nil => cases h3 with | cons h3 h3' => cases h3' with | nil => exact ⟨_, _, _, List.mem_cons_self, h1, h2, h3⟩
    · obtain ⟨X, C, R, h, h'⟩ := ih hm
      exact ⟨X, C, R, List.mem_cons_of_mem _ h, h'⟩
  | quot _ _ _ _ _ ih | quot' _ _ _ _ _ ih =>
    simp only [List.mem_cons, reduceCtorEq, false_or] at hm
    obtain ⟨X, C, R, h, h'⟩ := ih hm
    exact ⟨X, C, R, List.mem_cons_of_mem _ h, h'⟩

/-- **The structure that the clause for projections speaks of is the checked block.** `hb` is what a yes says of the blocks of a file (`GoodWith.blocks`). -/
theorem structure_spec {recs : List Rec} (h : T.DeclsSay T.decls.toList recs)
    (hb : ∀ types ctors rs, Rec.decl (.induct types ctors rs) ∈ recs → ∃ S, specOfE types ctors rs = .ok S ∧ Decl.ind S ∈ fileDeclsA recs ∧ BlockMatches types ctors rs S)
    {I : Name} {np nf nb : Nat} (hs : T.Structure I np nf nb) :
    ∃ (S : IndSpec) (c : CtorSpec), Decl.ind S ∈ fileDeclsA recs ∧ S.name = I ∧ S.recName = I ++ ".rec" ∧ S.ctors = [c] ∧ S.indices = [] ∧ S.nP = np ∧
      c.fields.length = nf ∧ c.fields.length + c.recFields.length = nb := by
  obtain ⟨j, t, c, r, p, hj, hI, hi, hp, hf, hd, hn⟩ := hs
  obtain ⟨X, C, R, hm, hX, hC, hR⟩ := h.ind (t := t) (c := c) (r := r) (by
    obtain ⟨hj1, hj2⟩ := Array.getElem?_eq_some_iff.1 hj
    rw [← hj2]; exact Array.mem_toList_iff.2 (Array.getElem_mem hj1))
  obtain ⟨S, hS, hSd, t', r', e1, e2, -, hname, -, -, hct, hcl, hcs, hrn, -, hrt, -, -⟩ := hb _ _ _ hm
  obtain rfl : X = t' := by simpa using e1
  obtain rfl : R = r' := by simpa using e2
  have hname' : X.c.name = I := hX.1.1.unique hI
  obtain ⟨c', hc'⟩ : ∃ c', S.ctors = [c'] := List.length_eq_one_iff.1 (by simpa using hcl.symm)
  obtain ⟨h1, h2, h3⟩ := specOfE_counts hS
  obtain ⟨cr, c₂, hf2, hc2, hf3⟩ := h3 c'.name (by rw [hct, hc']; rfl)
  obtain rfl : c' = c₂ := by rw [hc'] at hc2; simpa using hc2
  obtain rfl : cr = C := by
    have := List.mem_of_find?_eq_some hf2
    simpa using this
  have hrec : S.recName = I ++ ".rec" := by
    have h4 := hS
    unfold specOfE InductSpec.specBase at h4
    dsimp only at h4
    split at h4
    · rename_i he
      rw [← hrn, ← hname']; simpa using he
    · cases h4
  obtain ⟨A, hA, hA'⟩ := hd.dom hR.1.2.2
  rw [hrt, ← hp, ← hX.2.1, ← h1] at hA
  refine ⟨S, c', hSd, hname.symm.trans hname', hrec, hc', List.eq_nil_of_length_eq_zero ?_, ?_, ?_, ?_⟩
  · exact h2.trans (hR.2.2.2.2.1.trans hi)
  · rw [h1, hX.2.1, hp]
  · rw [hf3, hC.2.2.2.1, hf]
  · rw [← premise_count hc' hA, hn.count hA']

end ExportFile

end ProvedCore
