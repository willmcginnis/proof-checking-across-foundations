/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: one step of a proof below, the call of `Checks.blockModel` and its arguments, is that of con-leche's
`no_empty_prop_inhabitant`, whitepaper/Fragment/Main.lean at con-leche 4d39834, Apache-2.0, a copy in
bounded-fragment/LICENSE-con-leche, modified.)
Part of bounded-fragment, the link package bounded-fragment/link/.
New, but for that step: the first subject's no-proof-of-False corollary, in place of the consistency
corollaries the bounded copy dropped (`BoundedFragment/Main.lean`'s header: upstream's forms need a
declared empty proposition, which the first subject does not declare).
Added in link 0.2.0.
-/
import BoundedFragmentLink.NoProofOfFalseModel
import BoundedFragmentLink.EndToEnd

/-!
# The first subject proves no `∀ p : Prop, p`

**What is proved.** Let `env` be the environment the first subject's accepted declarations end in:
`Fragment.applyAll (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty`.
If the proved core accepts every declaration of the first subject (`h`), then no closed term `t` whose
sorts are below 3 and whose constants occur only at valuations `FirstSubject.A` admits (`Below … 3 φ t`,
for some valuation `φ` of its level parameters) is inferred, in `env`, a type that the fragment's
definitional equality relates to `∀ p : Prop, p` (`Expr.pi (.sort .zero) (.bvar 0)`):

* `firstSubject_no_proof_of_false`: `Fragment.Infer env [] t T` and `Fragment.DefEq env [] T (∀ p : Prop, p)`
  give `False`;
* `firstSubject_not_infer_forallProp`: the special case `T = ∀ p : Prop, p`;
* `firstSubject_no_theorem_of_false`: one more theorem declaration after the first subject, whose
  statement is `∀ p : Prop, p` and whose proof is such a term, never passes the fragment's check for
  theorems (`Fragment.ThmOk env c ci v`).

Besides proved-core's `run` and `toDecls` and the first subject's `decls` and `A`, the statements name
only the upstream judgments (`Fragment.Infer`, `Fragment.DefEq`, `Fragment.ThmOk`, `Fragment.applyAll`),
at every level oracle (`run_accepts` gives the check at any oracle), and the syntactic invariant `Below`;
no set and no model appears in them. The proof builds the first subject's
model in `ZFSet.{3}` (`Checks.blockModel` at bounded-chain's instance `IndLibB 3 ZFSet.{3}`, as
`firstSubject_model` does) and applies `no_closed_proof_of_forallProp`.

**What it does not say.**

* It is about the proved core (`ProvedCore.run`, a re-implementation), not about the checker in `checker/`.
  Acceptance `h` is a hypothesis, established outside Lean by running the compiled proved core on the
  subject's file; that `FirstSubject.decls` is the reading of that file is also checked outside Lean
  (`EndToEnd.lean`'s module docstring).
* It covers only terms within the admitted valuations: sorts below 3 (`Prop`, `Type`, `Type 1`), the
  382 closed constants, and the 17 level-generic constants only at the 32 pairs of a constant
  and its level values that `FirstSubject.A` lists. A term that uses, say, `List` at universe 1 is not covered.
* It does not say that Lean, con-leche's fragment in general, or any other subject is consistent; it
  rests on Lean's logic with `propext`, `Classical.choice` and `Quot.sound` (the model is built in
  Mathlib's `ZFSet.{3}`).
* It is about the fragment's judgments (inference and definitional equality, and the theorem check
  built from them), not about acceptance of a further declaration by `ProvedCore.run`.
-/

namespace BoundedFragmentLink

-- The theorems below are stated for every level oracle on purpose (`[Fragment.LevelOracle]`: the check
-- holds at every oracle, and the conclusion is then about the judgments at whichever is in scope), so
-- Mathlib's linter that asks for a global instance in place of a parameter-free instance assumption does
-- not apply here.
set_option linter.concreteInstances false

-- `letI` (inlined), as `firstSubject_model` (through `run_model_bounded_of`) does: the instance the proof
-- passes to `Checks.blockModel` is then literally the bridge's structure; Mathlib's style linter would
-- prefer `let` in a proof.
set_option linter.style.haveILetI false in
/-- **The first subject proves no `∀ p : Prop, p`.** If the proved core accepts every declaration of the
first subject, then in the environment its declarations end in, no closed term `t` that is `Below` 3 at
a valuation `φ` (sorts below 3, constants only at valuations `FirstSubject.A` admits) is inferred a type
`T` that the fragment's definitional equality (`Fragment.DefEq`) relates to `∀ p : Prop, p`
(`Expr.pi (.sort .zero) (.bvar 0)`).
This is about the proved core, not the checker in `checker/`; acceptance `h` is established outside Lean; it does not
say that Lean is consistent. -/
theorem firstSubject_no_proof_of_false [Fragment.LevelOracle] (budget : Nat)
    (h : ∀ it ∈ (ProvedCore.run FirstSubject.decls budget).items, it.outcome = .accepted)
    (φ : Fragment.Name → Nat) (t T : Fragment.Expr)
    (hb : BoundedFragment.Below (fun c vs => (c, vs) ∈ FirstSubject.A) 3 φ t)
    (ht : Fragment.Infer (Fragment.applyAll
      (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] t T)
    (hd : Fragment.DefEq (Fragment.applyAll
      (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] T
      (.pi (.sort .zero) (.bvar 0))) :
    False := by
  letI : BoundedFragment.IndLib ZFSet.{3} := BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3}
  -- the check, at the oracle in scope, and the level invariant from the census
  have hc := (ProvedCore.run_accepts FirstSubject.decls budget h ‹Fragment.LevelOracle›).1
  have hlev := BoundedFragment.levelCensus_sound firstSubject_census
  -- the model of the environment the declarations end in, in `ZFSet.{3}`
  obtain ⟨m, -, -, -⟩ := BoundedFragment.Checks.blockModel (V := ZFSet.{3}) hc
    Fragment.Env.Scoped.empty BoundedFragment.envBelow_empty hlev (toDecls_accepted_plain _)
    (BoundedFragment.BlockModel.empty (V := ZFSet.{3}) (fun c vs => (c, vs) ∈ FirstSubject.A)
      fun _ _ => BoundedFragment.SetLib.pt)
    (fun _ _ hf => by simp at hf) (BoundedFragment.Holds.empty _ _)
  exact no_closed_proof_of_forallProp m.toEnvModel (BoundedFragment.envBelow_applyAll_empty hlev)
    (show 0 < 3 by decide) φ ht hb hd

/-- **No closed term has the type `∀ p : Prop, p` itself** in the first subject's environment, among
the terms `Below` 3 at the admitted valuations (the special case `T = ∀ p : Prop, p` of
`firstSubject_no_proof_of_false`). -/
theorem firstSubject_not_infer_forallProp [Fragment.LevelOracle] (budget : Nat)
    (h : ∀ it ∈ (ProvedCore.run FirstSubject.decls budget).items, it.outcome = .accepted)
    (φ : Fragment.Name → Nat) (t : Fragment.Expr)
    (hb : BoundedFragment.Below (fun c vs => (c, vs) ∈ FirstSubject.A) 3 φ t) :
    ¬ Fragment.Infer (Fragment.applyAll
      (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] t
      (.pi (.sort .zero) (.bvar 0)) :=
  fun ht => firstSubject_no_proof_of_false budget h φ t _ hb ht .refl

/-- **No theorem of `∀ p : Prop, p` passes the fragment's theorem check after the first subject.** A
theorem declaration `c` with stored information `ci` and proof `v`, checked in the environment the first
subject's accepted declarations end in (`Fragment.ThmOk`: the fragment's check for theorems, as
`Checks` applies it), never passes when its statement `ci.type` is `∀ p : Prop, p` and its proof is
`Below` 3 at the admitted valuations. -/
theorem firstSubject_no_theorem_of_false [Fragment.LevelOracle] (budget : Nat)
    (h : ∀ it ∈ (ProvedCore.run FirstSubject.decls budget).items, it.outcome = .accepted)
    (c : Fragment.Name) (ci : Fragment.ConstInfo) (v : Fragment.Expr) (φ : Fragment.Name → Nat)
    (hok : Fragment.ThmOk (Fragment.applyAll
      (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) c ci v)
    (hty : ci.type = .pi (.sort .zero) (.bvar 0))
    (hb : BoundedFragment.Below (fun c vs => (c, vs) ∈ FirstSubject.A) 3 φ v) :
    False := by
  obtain ⟨-, ⟨-, -, ⟨v', T, hk, hinf, hdef, -⟩, -⟩, -⟩ := hok
  have hv : v = v' := Fragment.ConstKind.defn.inj hk
  subst hv
  have hdef' : Fragment.DefEq (Fragment.applyAll
      (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] T
      ci.type := hdef
  rw [hty] at hdef'
  exact firstSubject_no_proof_of_false budget h φ v T hb hinf hdef'

end BoundedFragmentLink
