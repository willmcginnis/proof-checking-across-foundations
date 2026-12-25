/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the link package bounded-fragment/link/. The statement; it is proved in another file.
-/
import BoundedFragmentLinkTests.LeftOutFiles

/-!
# What a yes about bytes says is false without the binder count of a projection

The specification says of `s.k`, for `s` in a structure `I`, that the declared term is `I`'s recursor at a function which gives back binder `k` and which **has as many binders as the recursor's premise** (`TermSays.proj`, the condition
`binders.length = nb`). In an unpublished version that condition was missing for some structures, and a file could get a yes about a term that is not the field.

`Loose.…` is the specification with that one condition left out: `Loose.TermSays` differs from `Tables.TermSays` in the clause `proj` alone, and the definitions after it say the same with it in its place (each marked with the one it
copies). `boxFile` (LeftOutFiles.lean) says by it the declarations `boxRecs`, whose term for `s.0` has two binders where the premise has one; they are accepted, and `FileProjections` fails for them in every model.
-/

namespace BoundedFragmentLinkTests.LeftOut

open Fragment Checker.Translate ProvedCore ProvedCore.ExportFile BoundedFragmentLink

namespace Loose
variable (T : Tables)

/-- `Tables.TermSays` without `binders.length = nb` in the last clause. -/
inductive TermSays : Nat → Expr → Prop
  | bvar {i k} : T.terms[i]? = some (.bvar k) → TermSays i (.bvar k)
  | sort {i u U} : T.terms[i]? = some (.sort u) → T.LevelSays u U → TermSays i (.sort U)
  | const {i n us N Us} : T.terms[i]? = some (.const n us) → T.NameSays n N → Each T.LevelSays us Us → TermSays i (.const N Us)
  | app {i f a F A} : T.terms[i]? = some (.app f a) → TermSays f F → TermSays a A → TermSays i (.app F A)
  | lam {i x bi t b A B} : T.terms[i]? = some (.lam x bi t b) → TermSays t A → TermSays b B → TermSays i (.lam A B)
  | forallE {i x bi t b A B} : T.terms[i]? = some (.forallE x bi t b) → TermSays t A → TermSays b B → TermSays i (.pi A B)
  | letE {i x nd t v b A V B} : T.terms[i]? = some (.letE x nd t v b) → TermSays t A → TermSays v V → TermSays b B → TermSays i (.letE A V B)
  | natVal {i n} : T.terms[i]? = some (.natVal n) → TermSays i (natLitTerm n)
  | strVal {i s} : T.terms[i]? = some (.strVal s) → TermSays i (Numbers.strLit s)
  | proj {i n k s I np nf nb S levels params motive binders} : T.terms[i]? = some (.proj n k s) → T.NameSays n I → T.Structure I np nf nb → TermSays s S →
      k < nf → params.length = np →
      TermSays i (Expr.mkAppN (.const (I ++ ".rec") levels) (params ++ [motive, lams binders (.bvar (binders.length - 1 - k)), S]))

/-- `Tables.ConstSays`. -/
def ConstSays (c : Const) (C : FConst) : Prop :=
  T.NameSays c.name C.name ∧ Each T.NameSays c.levelParams C.lparams ∧ TermSays T c.type C.type

/-- `Tables.TypeSays`. -/
def TypeSays (t : TypeRec) (X : FIndType) : Prop :=
  ConstSays T t.const X.c ∧ X.numParams = t.numParams ∧ X.numIndices = t.numIndices ∧ Each T.NameSays t.ctors X.ctors ∧ t.isUnsafe = false

/-- `Tables.CtorSays`. -/
def CtorSays (X : FIndType) (c : CtorRec) (C : FCtor) : Prop :=
  ConstSays T c.const C.c ∧ C.induct = (if C.c.name ∈ X.ctors then X.c.name else "") ∧ C.numParams = c.numParams ∧ C.numFields = c.numFields ∧
    C.cidx = some c.cidx ∧ (∃ I, C.claimedInduct = some I ∧ T.NameSays c.induct I) ∧ c.isUnsafe = false

/-- `Tables.RuleSays`. -/
def RuleSays (r : RuleRec) (R : FRule) : Prop :=
  T.NameSays r.ctor R.ctor ∧ R.nfields = r.nfields ∧ TermSays T r.rhs R.rhs

/-- `Tables.RecSays`. -/
def RecSays (r : RecRec) (R : FRec) : Prop :=
  ConstSays T r.const R.c ∧ R.numParams = r.numParams ∧ R.numMotives = r.numMotives ∧ R.numMinors = r.numMinors ∧ R.numIndices = r.numIndices ∧
    R.k = r.k ∧ Each (RuleSays T) r.rules R.rules ∧ r.isUnsafe = false

/-- `Tables.DeclSays`. -/
inductive DeclSays : DeclRec → Rec → Prop
  | defn {c v h al C V} : ConstSays T c C → TermSays T v V → DeclSays (.defnD c v h .safe al) (.decl (.defn C V))
  | thm {c v al C V} : ConstSays T c C → TermSays T v V → DeclSays (.thmD c v al) (.decl (.thm C V))
  | ax {c C} : ConstSays T c C → DeclSays (.axiomD c false) (.ax C)
  | ind {t cs rs X Cs Rs} : TypeSays T t X → Each (CtorSays T X) cs Cs → Each (RecSays T) rs Rs → DeclSays (.indD [t] cs rs) (.decl (.induct [X] Cs Rs))

/-- `Tables.DeclsSay`. -/
inductive DeclsSay : List DeclRec → List Rec → Prop
  | nil : DeclsSay [] []
  | one {d f ds fs} : DeclSays T d f → DeclsSay ds fs → DeclsSay (d :: ds) (f :: fs)
  | quot {q m l i Q M L I ds fs} : ConstSays T q Q → ConstSays T m M → ConstSays T l L → ConstSays T i I → DeclsSay ds fs →
      DeclsSay (.quotD q .type :: .quotD m .ctor :: .quotD l .lift :: .quotD i .ind :: ds) (.quot [Q, M, L, I] :: fs)
  | quot' {q m l i Q M L I ds fs} : ConstSays T q Q → ConstSays T m M → ConstSays T l L → ConstSays T i I → DeclsSay ds fs →
      DeclsSay (.quotD q .type :: .quotD m .ctor :: .quotD i .ind :: .quotD l .lift :: ds) (.quot [Q, M, L, I] :: fs)

/-- `File.Says`. -/
structure Says (f : File) (recs : List Rec) : Prop where
  decls : DeclsSay f.tables f.tables.decls.toList recs
  apart : ∀ i j a b, f.tables.NameIs i a → f.tables.NameIs j b → nameText a = nameText b → a = b

open BoundedFragment.SetLib in
/-- `FileProjections`, with `Loose.TermSays` for what stands for the record. -/
def FileProjections (N : Nat) (V : Type*) [BoundedChain.IndLibB N V] (fs : List Rec) (M : Name → List Nat → V) : Prop :=
  letI : BoundedFragment.IndLib V := BoundedFragment.IndLib.ofIndLibB N V
    ∀ (d : Name) (ps : List Name) (t : Expr), TermOf fs d ps t → ∀ φ : Name → Nat, CoveredA fs N d (ps.map φ) →
    ∀ (ρ : Nat → V) (e : Expr) (ρ' : Nat → V), PartAt M φ t ρ e ρ' →
    ∀ i n k s : Nat, T.terms[i]? = some (.proj n k s) → TermSays T i e →
      ∃ (S : IndSpec) (c : CtorSpec) (f E : Expr) (us : List Level) (as vs : List V),
        Decl.ind S ∈ fileDeclsA fs ∧ T.NameSays n S.name ∧ S.ctors = [c] ∧ S.indices = [] ∧ e = .app f E ∧ TermSays T s E ∧
        as.length = S.nP ∧ vs.length = c.fields.length ∧ k < vs.length ∧ us.length = S.lparams.length ∧ CoveredA fs N c.name (us.map (Level.eval φ)) ∧
        (∀ ρ₂, BoundedFragment.TeleFitV M φ ρ₂ ((S.ctorType c).instL S.lparams us) (as ++ vs)) ∧
        BoundedFragment.interp M φ ρ' E = BoundedFragment.appList (M c.name (us.map (Level.eval φ))) (as ++ vs) ∧
        (vs[k]? = some (BoundedFragment.interp M φ ρ' e) ∨ ∃ P, P ∈ˢ BoundedFragment.SetLib.univ 0 ∧ BoundedFragment.interp M φ ρ' e ∈ˢ P)

end Loose

/-- The set theory of `verifyBytes_yes` at the bound 3. -/
noncomputable abbrev zf3 : BoundedChain.IndLibB 3 ZFSet.{4} := classesUpTo4 3 (by omega)

/-- **`boxFile`: everything a yes asks but the binder count, and its projection is not the field**: in every model of the declarations. -/
structure WithoutBinderCount : Prop where
  inOrder : boxFile.inOrder = true
  reads : Loose.Says boxFile boxRecs
  names : KernelNamesOk boxFile boxRecs
  accepted : Accepted boxRecs
  not_fields : ∀ M, @ModelOf 3 ZFSet.{4} zf3 boxRecs M → ¬ @Loose.FileProjections boxFile.tables 3 ZFSet.{4} zf3 boxRecs M

/-- **Without the binder count of a projection, what a yes says of projections is false.** -/
def LeftOutBindersStatement : Prop := WithoutBinderCount

/-- In the words of Bytes.lean: without the binder count, the clause of `verifyBytes_means` about projections is false. -/
theorem without_binder_count (h : LeftOutBindersStatement) :
    ¬ ∀ (bytes : ByteArray) (f : File) (recs : List Rec), f.bytes = bytes → f.inOrder = true → Loose.Says f recs → KernelNamesOk f recs → Accepted recs →
      ∃ M, @ModelOf 3 ZFSet.{4} zf3 recs M ∧ @Loose.FileProjections f.tables 3 ZFSet.{4} zf3 recs M := fun H =>
  let ⟨M, h1, h2⟩ := H _ boxFile boxRecs rfl h.inOrder h.reads h.names h.accepted
  h.not_fields M h1 h2

end BoundedFragmentLinkTests.LeftOut
