/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment, the link package bounded-fragment/link/.
New in link 0.6.1: `Good` for a file with an inductive type, with no hypothesis, and controls of the clauses 0.6.0 added.
-/
import BoundedFragmentLink.EveryFile
import BoundedFragmentLinkTests.EveryFileDegenerate

/-!
# A file with an inductive type that `Good` holds of, and what its new clauses do

The file `file`: `inductive Two : Type | a | b`; `def c : Two := b`; `theorem same : ∀ P : Two → Prop, P b → P c := fun P h => h`,
whose proof has its type only up to unfolding `c`.

* `two_good`: `Good` at the bound 3 in `ZFSet.{3}`, with no hypothesis: con-leche's check of the three declarations, the type's
  included, is written out by hand. (`EveryFileTiny.lean`'s file has no inductive type, so half the clauses are empty there.)
* What the clauses then say of it: its model reads `a` and `b` as different sets (`two_model`); no closed term within the
  bound proves `a = b` (`two_no_proof`); `same`'s proof was checked, and its type is not the statement as written (`two_proof_checked`); `Two.rec`
  is covered at the levels 0, 1 and 2 (`two_rec_covered`).

**Controls: this file does not compile when `proofs`, or the second half of `model`, is made to say nothing** (tried).

* `proofs`: `junk_not_good`. The file `theorem idProp : ∀ p : Prop, p → p := nowhere`, a true statement whose proof is a constant
  that does not exist. No clause about statements or the model objects to it: the proof here uses `Good.proofs`.
* the second half of `model`: `model_tells_apart`, for every file with the type `Two`; and
  `degenerate_model_refused`: the model of `EveryFileDegenerate.lean`, with one element for `a` and `b`, which was enough for
  0.5.0's statement, is not one `Good.model` can mean.
* 0.5.0's `Good` has neither, nor a `covered_rec`: with it, this file does not compile, nor do `not_good` and `rec_covered` of
  `EveryFileDegenerate.lean`.
-/

namespace BoundedFragmentLinkTests.EveryFileTwo

universe w

open Fragment Checker.Translate ProvedCore BoundedFragmentLink
open BoundedFragmentLinkTests.EveryFileDegenerate (two ka kb T ca cb r S hS hB hAnn mot recTy)

/-- `def c : Two := b`. -/
def c : FConst := ⟨"c", [], two⟩
def kc : Expr := .const "c" []
/-- `P b → P x`, for all `P : Two → Prop`. -/
def fromB (x : Expr) : Expr := .pi (.pi two (.sort .zero)) (.pi (.app (.bvar 0) kb) (.app (.bvar 1) x))
/-- `theorem same : ∀ P : Two → Prop, P b → P c`. -/
def same : FConst := ⟨"same", [], fromB kc⟩
/-- `fun P h => h`. -/
def sameV : Expr := .lam (.pi two (.sort .zero)) (.lam (.app (.bvar 0) kb) (.bvar 0))

/-- The file. -/
def file : List FDecl := [.induct [T] [ca, cb] [r], .defn c kb, .thm same sameV]

/-- What it stores. -/
theorem fileDecls_file : fileDecls file =
    [.ind S, .defn "c" ⟨[], two, .defn kb⟩, .thm "same" ⟨[], fromB kc, .assumed⟩ sameV] := by
  simp only [fileDecls, file, List.flatMap_cons, List.flatMap_nil, toDecls_ind hS]; rfl

/-! ## con-leche's check, by hand -/

section

variable [o : LevelOracle]

-- stated for every level oracle on purpose, as in NoProofOfFalse.lean
set_option linter.concreteInstances false

/-- The type with its constructors, before the recursor. -/
abbrev E1 : Fragment.Env := S.envCtors Env.empty

theorem two_ty (E : Fragment.Env) (h : E.find? "Two" = some S.indInfo) (Γ : List Expr) : Infer E Γ two (.sort (.succ .zero)) :=
  .const (ls := []) h rfl

/-- A motive applied to a member. -/
theorem mot_app {E : Fragment.Env} {Γ : List Expr} {i : Nat} {x : Expr} {u : Level} (hΓ : Γ[i]? = some (.pi two (.sort u)))
    (hx : Infer E Γ x two) : Infer E Γ (.app (.bvar i) x) (.sort u) :=
  .app (A := two) (B := .sort u) (.bvar hΓ) .refl hx .refl

theorem mot_ty {E : Fragment.Env} (h : E.find? "Two" = some S.indInfo) (Γ : List Expr) (u : Level) :
    Infer E Γ (.pi two (.sort u)) (.sort (.imax (.succ .zero) (.succ u))) :=
  .pi (two_ty E h Γ) .refl .sort .refl

theorem ka_ty {E : Fragment.Env} (h : E.find? "Two.a" = some (S.ctorInfo ⟨"Two.a", [], []⟩)) (Γ : List Expr) : Infer E Γ ka two :=
  .const (ls := []) h rfl
theorem kb_ty {E : Fragment.Env} (h : E.find? "Two.b" = some (S.ctorInfo ⟨"Two.b", [], []⟩)) (Γ : List Expr) : Infer E Γ kb two :=
  .const (ls := []) h rfl

omit o in
theorem f1 : E1.find? "Two" = some S.indInfo := by decide +kernel
omit o in
theorem f2 : E1.find? "Two.a" = some (S.ctorInfo ⟨"Two.a", [], []⟩) := by decide +kernel
omit o in
theorem f3 : E1.find? "Two.b" = some (S.ctorInfo ⟨"Two.b", [], []⟩) := by decide +kernel

/-- `∀ (motive : Two → Sort u) (x : motive a) (y : motive b), motive z`, for a member `z`. -/
theorem rule_ty {z : Expr} (hz : ∀ Γ, Infer E1 Γ z two) : ∃ t, Infer E1 []
    (.pi mot (.pi (.app (.bvar 0) ka) (.pi (.app (.bvar 1) kb) (.app (.bvar 2) z)))) t :=
  ⟨_, .pi (mot_ty f1 _ _) .refl (.pi (mot_app rfl (ka_ty f2 _)) .refl (.pi (mot_app rfl (kb_ty f3 _)) .refl
    (mot_app rfl (hz _)) .refl) .refl) .refl⟩

/-- The recursor's type has a sort. -/
theorem rec_ty : ∃ t, Infer E1 [] recTy t :=
  ⟨_, .pi (mot_ty f1 _ _) .refl (.pi (mot_app rfl (ka_ty f2 _)) .refl (.pi (mot_app rfl (kb_ty f3 _)) .refl
    (.pi (two_ty _ f1 _) .refl (mot_app rfl (.bvar (A := two) rfl)) .refl) .refl) .refl) .refl⟩

/-- **The inductive type passes con-leche's check of a block.** -/
theorem two_ok : IndOk Env.empty S := by
  have hnp : S.NeverProp := (LevelOracle.le_iff _ _).2 fun φ => by simp [S, Level.eval]
  have hI : (S.envInd Env.empty).find? "Two" = some S.indInfo := by decide +kernel
  have hc : ∀ d ∈ S.ctors, d = ⟨"Two.a", [], []⟩ ∨ d = ⟨"Two.b", [], []⟩ := by simp [S]
  show S.Ok Env.empty
  refine ⟨by decide +kernel, fun _ _ => rfl, ⟨by simp [S], by simp [S], by decide +kernel, ?_, by simp [S], by simp [S],
    fun N h => by simp [S] at h⟩, ⟨_, .sort (u := .succ .zero)⟩, ?_, fun _ h => absurd hnp h, ?_⟩
  · intro d hd
    rcases hc d hd with rfl | rfl <;> simp [S, IndSpec.nI]
  · intro d hd
    rcases hc d hd with rfl | rfl
    · refine ⟨⟨_, _, two_ty _ hI [], .refl⟩, by simp [IndSpec.fieldCtx], by simp, ?_⟩
      rw [show S.ruleType ⟨"Two.a", [], []⟩ =
        .pi mot (.pi (.app (.bvar 0) ka) (.pi (.app (.bvar 1) kb) (.app (.bvar 2) ka))) by decide +kernel]
      exact rule_ty (ka_ty f2)
    · refine ⟨⟨_, _, two_ty _ hI [], .refl⟩, by simp [IndSpec.fieldCtx], by simp, ?_⟩
      rw [show S.ruleType ⟨"Two.b", [], []⟩ =
        .pi mot (.pi (.app (.bvar 0) ka) (.pi (.app (.bvar 1) kb) (.app (.bvar 2) kb))) by decide +kernel]
      exact rule_ty (kb_ty f3)
  · rw [show S.recType = recTy by decide +kernel]
    exact rec_ty

/-- The environments after the type, and after `c`. -/
abbrev E2 : Fragment.Env := (Decl.ind S).apply Env.empty
abbrev E3 : Fragment.Env := (Decl.defn "c" ⟨[], two, .defn kb⟩).apply E2

theorem checks : Checks Env.empty (fileDecls file) := by
  rw [fileDecls_file]
  have g1 : E2.find? "Two" = some S.indInfo := by decide +kernel
  have g3 : E2.find? "Two.b" = some (S.ctorInfo ⟨"Two.b", [], []⟩) := by decide +kernel
  have h1 : E3.find? "Two" = some S.indInfo := by decide +kernel
  have h3 : E3.find? "Two.b" = some (S.ctorInfo ⟨"Two.b", [], []⟩) := by decide +kernel
  have hc : E3.find? "c" = some ⟨[], two, .defn kb⟩ := by decide +kernel
  have ic : ∀ Γ, Infer E3 Γ kc two := fun Γ => .const (ls := []) hc rfl
  have hp : ∀ v : Level, LevelOracle.eq (.imax v (.imax .zero .zero)) .zero = true := fun v =>
    (LevelOracle.eq_iff _ _).2 fun φ => by simp [Level.eval, Level.imaxNat]
  -- the statement of `same` is a proposition
  have hs : Infer E3 [] (fromB kc) (.sort (.imax (.imax (.succ .zero) (.succ .zero)) (.imax .zero .zero))) :=
    .pi (mot_ty h1 _ _) .refl (.pi (mot_app rfl (kb_ty h3 _)) .refl (mot_app rfl (ic _)) .refl) .refl
  refine .cons (d := .ind S) two_ok (.cons (d := .defn "c" ⟨[], two, .defn kb⟩) ?_
    (.cons (d := .thm "same" ⟨[], fromB kc, .assumed⟩ sameV) ?_ .nil))
  · exact ⟨by decide +kernel, ⟨_, _, two_ty _ g1 [], .refl⟩, ⟨_, _, rfl, kb_ty g3 [], .refl, by decide +kernel⟩, by decide +kernel⟩
  · refine ⟨rfl, ⟨by decide +kernel, ⟨_, _, hs, .refl⟩, ⟨sameV, fromB kb, rfl, ?_, ?_, by decide +kernel⟩, by decide +kernel⟩,
      ⟨_, _, hs, .refl, hp _⟩⟩
    · exact .lam (mot_ty h1 _ _) .refl (.lam (mot_app rfl (kb_ty h3 _)) .refl (.bvar (A := .app (.bvar 0) kb) rfl))
    · -- `P b` against `P c`: `c` unfolds
      exact .pi .refl (.pi .refl (.app .refl (.symm (.redL (.delta (ls := []) (v := kb) hc rfl rfl) .refl))))

end

/-! ## The closed theorem, and what it says -/

/-- **`Good` for a file with an inductive type, with no hypothesis.** -/
theorem two_good : Good 3 ZFSet.{3} file := by
  have hb : ∀ types ctors recs, FDecl.induct types ctors recs ∈ file → types = [T] ∧ ctors = [ca, cb] ∧ recs = [r] := by
    intro types ctors recs h
    simpa [file] using h
  refine good_of_checks 3 ZFSet.{3} file (levelPairs file 1000) (fun o => @checks o) ?_ ?_
    (by rw [levelPairs, fileDecls_file]; decide +kernel) (by rw [levelPairs, fileDecls_file]; decide +kernel)
  · intro types ctors recs h
    obtain ⟨rfl, rfl, rfl⟩ := hb _ _ _ h
    exact ⟨S, hS, hB⟩
  · intro types ctors recs h
    obtain ⟨rfl, rfl, rfl⟩ := hb _ _ _ h
    exact ⟨S, [], [.defn c kb, .thm same sameV], hS, rfl, by rw [hAnn]; simp⟩

-- the check says yes to it, at the bound 3 (evaluated, not proved)
#guard (checkFile verifyBounds file 100000 1000).bound? == some 3

/-- `a` and `b` are apart, in every file with the type `Two`. -/
theorem apart {ds : List FDecl} (hm : Decl.ind S ∈ fileDecls ds) : Apart (fileDecls ds) ka kb :=
  members_apart (S := S) (j := 0) (k := 1) (c := ⟨"Two.a", [], []⟩) (d := ⟨"Two.b", [], []⟩) hm rfl
    (fun φ => by simp [S, Level.eval]) rfl rfl (by decide) rfl rfl

section

variable {N : Nat} {V : Type w} [BoundedChain.IndLibB N V] {ds : List FDecl}

theorem stored (g : Good N V ds) (o : LevelOracle) (hm : Decl.ind S ∈ fileDecls ds) :
    (fileEnv ds).find? "Two" = some S.indInfo ∧ (fileEnv ds).find? "Two.a" = some (S.ctorInfo ⟨"Two.a", [], []⟩) ∧
      (fileEnv ds).find? "Two.b" = some (S.ctorInfo ⟨"Two.b", [], []⟩) :=
  ⟨(g.checked o).find?_of_stores hm ((mem_stores_plain rfl).2 (.inr (.inr rfl))),
    (g.checked o).find?_of_stores hm ((mem_stores_plain rfl).2 (.inr (.inl ⟨⟨"Two.a", [], []⟩, by simp [S], rfl⟩))),
    (g.checked o).find?_of_stores hm ((mem_stores_plain rfl).2 (.inr (.inl ⟨⟨"Two.b", [], []⟩, by simp [S], rfl⟩)))⟩

theorem covered (g : Good N V ds) (hm : Decl.ind S ∈ fileDecls ds) :
    Covered ds N "Two" [] ∧ Covered ds N "Two.a" [] ∧ Covered ds N "Two.b" [] :=
  ⟨g.covered "Two" S.indInfo ⟨_, hm, (mem_stores_plain rfl).2 (.inr (.inr rfl))⟩,
    g.covered "Two.a" (S.ctorInfo ⟨"Two.a", [], []⟩)
      ⟨_, hm, (mem_stores_plain rfl).2 (.inr (.inl ⟨⟨"Two.a", [], []⟩, by simp [S], rfl⟩))⟩,
    g.covered "Two.b" (S.ctorInfo ⟨"Two.b", [], []⟩)
      ⟨_, hm, (mem_stores_plain rfl).2 (.inr (.inl ⟨⟨"Two.b", [], []⟩, by simp [S], rfl⟩))⟩⟩

/-- **In every file `Good` holds of that has the type `Two`, the model reads `a` and `b` as different sets**: the second half
of `Good.model`. -/
theorem model_tells_apart (g : Good N V ds) (hm : Decl.ind S ∈ fileDecls ds) : ∃ M : Name → List Nat → V,
    @BoundedFragment.IsModel V (BoundedFragment.IndLib.ofIndLibB N V).toSetLib (Covered ds N) M
      (constantsOf (fileDecls ds)) ∧ M "Two.a" [] ≠ M "Two.b" [] := by
  obtain ⟨M, h1, h2⟩ := g.model
  obtain ⟨-, ha, hb⟩ := stored g classicalOracle hm
  obtain ⟨-, ca, cb⟩ := covered g hm
  let _ : BoundedFragment.IndLib V := BoundedFragment.IndLib.ofIndLibB N V
  exact ⟨M, h1, h2 classicalOracle (fun _ => 0) ka kb two two (apart hm) (@ka_ty classicalOracle _ ha [])
    (@kb_ty classicalOracle _ hb []) ca cb fun _ => BoundedFragment.SetLib.pt⟩

end

/-- **The degenerate model is refused.** `M` of `EveryFileDegenerate.lean` reads `a` and `b` as one element, and was enough for
0.5.0's statement. It has not what `Good.model` asks: two closed, well-typed, fully applied terms of different constructors of `Two`, which
is no proposition, have one value in it. -/
theorem degenerate_model_refused : ¬ ∀ (o : LevelOracle) (φ : Name → Nat) (a b ta tb : Expr), Apart (fileDecls file) a b →
    @Infer o (fileEnv file) [] a ta → @Infer o (fileEnv file) [] b tb →
    BoundedFragment.Below (Covered file 3) 3 φ a → BoundedFragment.Below (Covered file 3) 3 φ b →
    ∀ ρ, @BoundedFragment.interp ZFSet.{3} (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3}).toSetLib
        (@EveryFileDegenerate.M ZFSet.{3} (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3})) φ ρ a ≠
      @BoundedFragment.interp ZFSet.{3} (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3}).toSetLib
        (@EveryFileDegenerate.M ZFSet.{3} (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3})) φ ρ b := by
  intro h
  have hm : Decl.ind S ∈ fileDecls file := by rw [fileDecls_file]; simp
  obtain ⟨-, ha, hb⟩ := stored two_good classicalOracle hm
  obtain ⟨-, ca, cb⟩ := covered two_good hm
  let _ : BoundedFragment.IndLib ZFSet.{3} := BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3}
  refine h classicalOracle (fun _ => 0) ka kb two two (apart hm) (@ka_ty classicalOracle _ ha [])
    (@kb_ty classicalOracle _ hb []) ca cb (fun _ => BoundedFragment.SetLib.pt) ?_
  simp [ka, kb, EveryFileDegenerate.M]

/-- The file has a model that tells `a` from `b`. -/
theorem two_model : ∃ M : Name → List Nat → ZFSet.{3},
    @BoundedFragment.IsModel ZFSet.{3} (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3}).toSetLib (Covered file 3) M
      (constantsOf (fileDecls file)) ∧ M "Two.a" [] ≠ M "Two.b" [] :=
  model_tells_apart two_good (by rw [fileDecls_file]; simp)

/-- `same`'s proof was checked: it has a type definitionally equal to the statement, in the environment of the declarations
before it. -/
theorem two_proof_checked (o : LevelOracle) : ∃ before after d, file = before ++ d :: after ∧
    (d = FDecl.thm same sameV ∨ d = FDecl.defn same sameV) ∧
    ∃ t, @Infer o (fileEnv before) [] sameV t ∧ @DefEq o (fileEnv before) [] t (fromB kc) :=
  two_good.proofs o same sameV (.inl (by simp [file]))

/-- `Two.rec` is covered at every elimination level below the bound. -/
theorem two_rec_covered : ∀ e, e < 3 → Covered file 3 "Two.rec" [e] := fun e he =>
  two_good.covered_rec S (by rw [fileDecls_file]; simp) []
    (covered two_good (by rw [fileDecls_file]; simp)).1 e he

/-- **Nothing proves `a = b`**, `∀ P : Two → Prop, P a → P b`, from this file's constants below the bound: `Good.no_proof`, with
its premises met. -/
theorem two_no_proof (o : LevelOracle) (t t' : Expr) (hb : BoundedFragment.Below (Covered file 3) 3 (fun _ => 0) t)
    (ht : @Infer o (fileEnv file) [] t t') : ¬ @DefEq o (fileEnv file) [] t' (leibniz two ka kb) := by
  have hm : Decl.ind S ∈ fileDecls file := by rw [fileDecls_file]; simp
  obtain ⟨h1, h2, h3⟩ := stored two_good o hm
  obtain ⟨c1, c2, c3⟩ := covered two_good hm
  exact two_good.no_proof o (fun _ => 0) t t' _ (.leibniz (apart hm))
    ⟨_, _, @Infer.pi o _ _ _ _ _ _ _ _ (@mot_ty o _ h1 _ _) .refl
      (.pi (@mot_app o _ _ _ _ _ rfl (@ka_ty o _ h2 _)) .refl (@mot_app o _ _ _ _ _ rfl (@kb_ty o _ h3 _)) .refl) .refl, .refl⟩
    ⟨⟨c1, show 0 < 3 by decide⟩, ⟨trivial, c2⟩, trivial, c3⟩ hb ht

/-! ## The clause `proofs` -/

/-- The file `theorem idProp : ∀ p : Prop, p → p := nowhere`: a true statement, and a proof that is a constant no one declared. -/
def junk : List FDecl := [.thm ⟨"idProp", [], .pi (.sort .zero) (.pi (.bvar 0) (.bvar 1))⟩ (.const "nowhere" [])]

/-- **`Good` fails of it, at every bound**: by `proofs`, since the proof has no type. -/
theorem junk_not_good (N : Nat) (V : Type w) [BoundedChain.IndLibB N V] : ¬ Good N V junk := by
  intro g
  obtain ⟨before, after, d, h1, -, t, h2, -⟩ := g.proofs classicalOracle _ _ (.inl (List.mem_singleton.2 rfl))
  have hb : before = [] := by
    have := congrArg List.length h1
    simp [junk] at this
    exact List.length_eq_zero_iff.1 (by omega)
  subst hb
  cases h2 with
  | const hf _ => simp [fileEnv, fileDecls, applyAll] at hf

end BoundedFragmentLinkTests.EveryFileTwo

#print axioms BoundedFragmentLinkTests.EveryFileTwo.two_good
#print axioms BoundedFragmentLinkTests.EveryFileTwo.junk_not_good
#print axioms BoundedFragmentLinkTests.EveryFileTwo.model_tells_apart
#print axioms BoundedFragmentLinkTests.EveryFileTwo.degenerate_model_refused
