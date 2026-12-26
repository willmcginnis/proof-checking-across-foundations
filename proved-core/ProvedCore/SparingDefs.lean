/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: clauses of `Step` and `Finds` restate rules of con-leche's `Red` and `Infer`, whitepaper/Fragment/Rules.lean at con-leche 4d39834, Apache-2.0, a copy in bounded-fragment/LICENSE-con-leche, modified: without
their certificates, and in a context that keeps the values of `let` variables.)
Part of proved-core 0.16.0 (2026-12-24). Moved here, word for word, from the link package's BoundedFragmentLink/Axioms/SparingStatement.lean, whose names they keep: what they mean and why is said there.
-/
import BoundedFragment.Eta.Projectors
import ProvedCore.AxiomFile
import ProvedCore.ExportFile

/-!
# A file whose projections are written sparingly

`SparingFile` is a condition on a reading of a file: each projection is written with the parts that `Struct.projectors` makes from a type found for the structure's term (`Finds`, `Step`) and from levels at most the structure's, all 0 unless its recursor goes into every sort. If a reading is so, no other
accepted reading of the file covers more level values (`sparing_covers_most`, bounded-fragment/link/BoundedFragmentLink/Axioms/Sparing.lean). SparingTest.lean finds out whether one is.
-/

namespace BoundedFragmentLink

open Fragment ProvedCore
open ProvedCore.ExportFile (Tables DeclRec Each)
open Checker.Translate (LocalDecl)
open BoundedFragment (IsStructure)
open BoundedFragment.Struct (typeAt projectors)

/-- **Reduction at the head**, as the reader does it: β, `let`, a `let` variable, a definition, a recursor at a constructor. In the context `Δ` a variable has its type and, if a `let` binds it, its value. -/
inductive Step (env : Env) (Δ : List LocalDecl) : Expr → Expr → Prop
  | refl {e} : Step env Δ e e
  | trans {a b c} : Step env Δ a b → Step env Δ b c → Step env Δ a c
  | appFn {f f' a} : Step env Δ f f' → Step env Δ (.app f a) (.app f' a)
  | beta {A b a} : Step env Δ (.app (.lam A b) a) (b.inst a)
  | zeta {A v b} : Step env Δ (.letE A v b) (b.inst v)
  | letVar {i A v} : Δ[i]? = some ⟨A, some v⟩ → Step env Δ (.bvar i) (v.liftN (i + 1))
  | delta {c ls ci v} : env.find? c = some ci → ci.value? = some v → ls.length = ci.lparams.length → Step env Δ (.const c ls) (v.instL ci.lparams ls)
  | iota {c us ci nP nM nMin nI rules args cj usj margs rl n} : env.find? c = some ci → ci.kind = .recursor nP nM nMin nI rules → us.length = ci.lparams.length →
      Step env Δ (args.getD (nP + nM + nMin + nI) (.bvar 0)) (.mkAppN (.const cj usj) margs) → rl ∈ rules → rl.ctor = cj →
      Step env Δ (.mkAppN (.const c us) args) (.mkAppN (rl.rhs.instL ci.lparams us) (args.take (nP + nM + nMin) ++ margs.drop n))

/-- **The type found for a term**, as the reader finds it: going down the term, no argument looked at. -/
inductive Finds (env : Env) : List LocalDecl → Expr → Expr → Prop
  | bvar {Δ i d} : Δ[i]? = some d → Finds env Δ (.bvar i) (d.type.liftN (i + 1))
  | sort {Δ u} : Finds env Δ (.sort u) (.sort (.succ u))
  | const {Δ c ls ci} : env.find? c = some ci → ls.length = ci.lparams.length → Finds env Δ (.const c ls) (ci.type.instL ci.lparams ls)
  | app {Δ f a tf A B} : Finds env Δ f tf → Step env Δ tf (.pi A B) → Finds env Δ (.app f a) (B.inst a)
  | lam {Δ A b B} : Finds env (⟨A, none⟩ :: Δ) b B → Finds env Δ (.lam A b) (.pi A B)
  | pi {Δ A B s t u v} : Finds env Δ A s → Step env Δ s (.sort u) → Finds env (⟨A, none⟩ :: Δ) B t → Step env (⟨A, none⟩ :: Δ) t (.sort v) → Finds env Δ (.pi A B) (.sort (.imax u v))
  | letE {Δ A v b B} : Finds env (⟨A, some v⟩ :: Δ) b B → Finds env Δ (.letE A v b) (B.inst v)

/-- **Record `i` says `e`, and every projection in `e` is written sparingly**, in the context `Δ`. Every clause but the last only goes down the term, as `TermSays` does. -/
inductive Sparing (T : Tables) (env : Env) : List LocalDecl → Nat → Expr → Prop
  | bvar {Δ i k} : T.terms[i]? = some (.bvar k) → Sparing T env Δ i (.bvar k)
  | sort {Δ i u U} : T.terms[i]? = some (.sort u) → T.LevelSays u U → Sparing T env Δ i (.sort U)
  | const {Δ i n us N Us} : T.terms[i]? = some (.const n us) → T.NameSays n N → Each T.LevelSays us Us → Sparing T env Δ i (.const N Us)
  | app {Δ i f a F A} : T.terms[i]? = some (.app f a) → Sparing T env Δ f F → Sparing T env Δ a A → Sparing T env Δ i (.app F A)
  | lam {Δ i x bi t b A B} : T.terms[i]? = some (.lam x bi t b) → Sparing T env Δ t A → Sparing T env (⟨A, none⟩ :: Δ) b B → Sparing T env Δ i (.lam A B)
  | forallE {Δ i x bi t b A B} : T.terms[i]? = some (.forallE x bi t b) → Sparing T env Δ t A → Sparing T env (⟨A, none⟩ :: Δ) b B → Sparing T env Δ i (.pi A B)
  | letE {Δ i x nd t v b A V B} : T.terms[i]? = some (.letE x nd t v b) → Sparing T env Δ t A → Sparing T env Δ v V → Sparing T env (⟨A, some V⟩ :: Δ) b B →
      Sparing T env Δ i (.letE A V B)
  | natVal {Δ i n} : T.terms[i]? = some (.natVal n) → Sparing T env Δ i (natLitTerm n)
  | strVal {Δ i s} : T.terms[i]? = some (.strVal s) → Sparing T env Δ i (Numbers.strLit s)
  | proj {Δ i n k s E S c ls ps us tt q} : T.terms[i]? = some (.proj n k s) → Sparing T env Δ s E →
      T.NameSays n S.name → IsStructure env S c → ls.length = S.lparams.length → ps.length = S.nP → us.length = c.fields.length →
      -- the type found for the structure's term is `S.{ls} ps`
      Finds env Δ E tt → Step env Δ tt (typeAt S ls ps) →
      -- the levels given for the fields' sorts are at most the structure's (for a field that `s.k` does not need, any such level); a recursor into propositions alone serves fields that are propositions
      (∀ u ∈ us, ∀ φ, Level.eval φ u ≤ Level.eval φ (S.sort.subst S.lparams ls)) → (S.large = true ∨ ∀ u ∈ us, ∀ φ, Level.eval φ u = 0) →
      (projectors S c ls ps us)[k]? = some q → Sparing T env Δ i (.app q E)

/-- A record's declaration, on top of the constants `env`, has all its projections written sparingly. A constructor's type is read with the type former added. An axiom's statement has no projection: it is Lean's own. -/
inductive SparingDecl (T : Tables) (env : Env) : DeclRec → Rec → Prop
  | defn {c v h al C V} : Sparing T env [] c.type C.type → Sparing T env [] v V → SparingDecl T env (.defnD c v h .safe al) (.decl (.defn C V))
  /-- (0.18.0) An opaque constant is a definition of the declarations. -/
  | opaq {c v al C V} : Sparing T env [] c.type C.type → Sparing T env [] v V → SparingDecl T env (.opaqueD c v false al) (.decl (.defn C V))
  | thm {c v al C V} : Sparing T env [] c.type C.type → Sparing T env [] v V → SparingDecl T env (.thmD c v al) (.decl (.thm C V))
  | ax {c C} : SparingDecl T env (.axiomD c false) (.ax C)
  | ind {t cs rs X Cs Rs S} : specOfE [X] Cs Rs = .ok S → Sparing T env [] t.const.type X.c.type →
      Each (fun c C => Sparing T (S.envInd env) [] c.const.type C.c.type) cs Cs → SparingDecl T env (.indD [t] cs rs) (.decl (.induct [X] Cs Rs))

/-- **All projections of the file are written sparingly**, each declaration read on top of the ones before it. (The four quotient records are one declaration, `DeclsSay`; they have no projection.) -/
inductive SparingFile (T : Tables) : Env → List DeclRec → List Rec → Prop
  | nil {env} : SparingFile T env [] []
  | one {env d r ds rs} : SparingDecl T env d r → SparingFile T (applyAll (recDecls r) env) ds rs → SparingFile T env (d :: ds) (r :: rs)
  | quot {env a b c d cs ds rs} : SparingFile T (applyAll (recDecls (.quot cs)) env) ds rs → SparingFile T env (a :: b :: c :: d :: ds) (.quot cs :: rs)

end BoundedFragmentLink
