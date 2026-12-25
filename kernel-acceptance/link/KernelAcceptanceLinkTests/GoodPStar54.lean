/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link.
-/
import KernelAcceptanceLink.PStar54Good
import KernelAcceptanceLinkTests.Altered

/-!
# What `pstar54_good` says and rests on, and what an altered file gets

The statements written out again; the axioms; everything the theorems use (`Closure.lean`: no `ProvedCore.run`, so no program's answer). Then the controls: with a
changed statement and with a changed proof the honest producer finds no derivation, and says why; a derivation written wrongly is refused by Lean's kernel; the
theorem is no proof about an altered list; and of the list with a false statement `Good` is false.
-/

-- the kernel answers inside the commands that ask it
set_option Elab.async false

namespace KernelAcceptanceLinkTests.GoodPStar54

open BoundedFragmentLink ProvedCore KernelAcceptanceLink Fragment Checker.Translate

universe w

example : ∀ (V : Type w) [BoundedChain.IndLibB 4 V], GoodWith [] 4 V (PStar54.decls.map Rec.decl) := pstar54_good
example : GoodWith [] 4 ZFSet.{4} (PStar54.decls.map Rec.decl) := pstar54_good_zf
example : Good 4 ZFSet.{4} PStar54.decls := pstar54_good_decls
example : ∀ n ∈ pstar54Names, n ∈ fileTheorems PStar54.decls := pstar54_propositions.2

#print axioms KernelAcceptanceLink.pstar54_good
#print axioms KernelAcceptanceLink.pstar54_good_zf
#print axioms KernelAcceptanceLink.pstar54_good_decls
#print axioms KernelAcceptanceLink.pstar54_propositions

open Lean KernelAcceptanceLinkTests in
run_cmd Elab.Command.liftCoreM do
  for n in [``KernelAcceptanceLink.pstar54_good, ``KernelAcceptanceLink.pstar54_good_zf, ``KernelAcceptanceLink.pstar54_good_decls,
      ``KernelAcceptanceLink.pstar54_propositions] do
    checkClosure n
  checkClosureControl
  for m in [`KernelAcceptanceLink.PStar54.Store, `KernelAcceptanceLink.PStar54.Part1, `KernelAcceptanceLink.PStar54.Part2, `KernelAcceptanceLink.PStar54.Part3,
      `KernelAcceptanceLink.PStar54.Part4, `KernelAcceptanceLink.PStar54.Accepted] do
    checkModule m
  -- 50 evaluations of 25 records each, and what puts them together
  checkModule `KernelAcceptanceLink.PStar54.Levels 150

/-! ## An altered file -/

open PStar54

/-- ✱54·43, `α, β ∈ 1 ⊃ (α ∩ β = Λ ≡ α ∪ β ∈ 2)`, as the file has it: its last two hypotheses are the variables 1 and 0 of its proof. -/
theorem q54_43_is : d1220 = .thm { name := "PM.q54_43", lparams := [], type := (.pi e11958 (.pi e12253 (.pi (.const "PM.Arg" []) (.pi e13600 (.pi e32035 (.pi e32735 (.app e12411 (.app e58339 (.app e53109 (.app (.app e51504 e40790) e51511)))))))))) }
    (.lam e11958 (.lam e12253 (.lam (.const "PM.Arg" []) (.lam e13600 (.lam e32035 (.lam e32735 (.app (.app e71251 (.bvar 1)) (.bvar 0)))))))) := rfl

/-- A changed statement: that of ✱54·42, under the name and with the proof of ✱54·43. -/
def badStatement : FDecl := .thm { name := "PM.q54_43", lparams := [], type := (.pi e11958 (.pi e12253 e70156)) }
  (.lam e11958 (.lam e12253 (.lam (.const "PM.Arg" []) (.lam e13600 (.lam e32035 (.lam e32735 (.app (.app e71251 (.bvar 1)) (.bvar 0))))))))
/-- A changed proof: the two hypotheses the other way round. -/
def badProof : FDecl := .thm { name := "PM.q54_43", lparams := [], type := (.pi e11958 (.pi e12253 (.pi (.const "PM.Arg" []) (.pi e13600 (.pi e32035 (.pi e32735 (.app e12411 (.app e58339 (.app e53109 (.app (.app e51504 e40790) e51511)))))))))) }
  (.lam e11958 (.lam e12253 (.lam (.const "PM.Arg" []) (.lam e13600 (.lam e32035 (.lam e32735 (.app (.app e71251 (.bvar 0)) (.bvar 1))))))))

open Lean KernelAcceptanceLinkTests in
run_cmd Elab.Command.liftCoreM do
  for (n, d) in [(`withStatement, ``badStatement), (`withProof, ``badProof), (`asItWas, ``d1220)] do
    alteredList n ``PStar54.decls ``d1220 d

open KernelAcceptance.Producer in
#accept_subject asItWas only "PM.q54_43" control accepted
open KernelAcceptance.Producer in
#accept_subject withStatement only "PM.q54_43" control producer "the value's type is not the declared one"
open KernelAcceptance.Producer in
#accept_subject withProof only "PM.q54_43" control producer "the value's type is not the declared one"
-- the record as it is, with a producer that uses a wrong lemma: it writes a derivation, and Lean's kernel refuses it
open KernelAcceptance.Producer in
#accept_subject asItWas only "PM.q54_43" lie inst control kernel "(kernel) application type mismatch"
-- where the refusal does not come, the controls fail
#control_fails "not as wanted: ok=1 refused=0" in
open KernelAcceptance.Producer in
#accept_subject asItWas only "PM.q54_43" control producer "the value's type is not the declared one"
#control_fails "not as wanted: ok=1 refused=0" in
open KernelAcceptance.Producer in
#accept_subject asItWas only "PM.q54_43" control kernel "(kernel) application type mismatch"

open Lean KernelAcceptanceLinkTests in
run_cmd Elab.Command.liftCoreM do
  for d in [``badStatement, ``badProof] do
    offerRefused ``KernelAcceptanceLink.pstar54_good_zf ``PStar54.decls ``d1220 d
  offerRefusedControl ``KernelAcceptanceLink.pstar54_good_zf ``PStar54.decls ``d1220

/-- The file's own `Nat`, as the fragment's block. -/
def ownNat : IndSpec := ⟨⟨"Nat", [], [], [], .succ .zero,
  [⟨"Nat.zero", [], []⟩, ⟨"Nat.succ", [.reflexive [] []], []⟩], "Nat.rec", true, "u"⟩, none⟩
/-- The file's own `Eq`. -/
def ownEq : IndSpec := ⟨⟨"Eq", ["u_1"], [.bvar 0, .sort (.param "u_1")], [.bvar 1], .zero,
  [⟨"Eq.refl", [], [.bvar 0]⟩], "Eq.rec", true, "u"⟩, none⟩
/-- `0 = 1`, in the file's own words. -/
def zeroEqOne : Expr :=
  .app (.app (.app (.const "Eq" [.succ .zero]) (.const "Nat" [])) (.const "Nat.zero" [])) (.app (.const "Nat.succ" []) (.const "Nat.zero" []))

/-- The file with one false statement: ✱54·43 now states `0 = 1`. -/
def withFalse : List FDecl := PStar54.decls.map fun d => match d with
  | .thm c v => if c.name = "PM.q54_43" then .thm { c with type := zeroEqOne } v else .thm c v
  | d => d

set_option maxHeartbeats 0 in
/-- **Of the file with a false statement `Good` is false**, at every bound and in every `V`: so it is no statement that holds of any list. -/
theorem withFalse_not_good (N : Nat) (V : Type*) [BoundedChain.IndLibB N V] : ¬ Good N V withFalse := fun g => by
  have hb : Decl.ind ownNat ∈ fileDecls withFalse ∧ Decl.ind ownEq ∈ fileDecls withFalse := by decide +kernel
  have ha : (withFalse.any fun d => match d with
      | .thm c _ => decide (c.type = zeroEqOne)
      | _ => false) = true := by decide +kernel
  obtain ⟨d, hd, h⟩ := List.any_eq_true.1 ha
  cases d with
  | thm c v =>
    refine g.no_false c v (.inl hd) ?_
    rw [of_decide_eq_true h]
    exact .equality (S := ownEq) hb.2 ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩
      (numeral_apart (zero := "Nat.zero") (succ := "Nat.succ") (m := 0) (n := 1) hb.1
        ⟨rfl, fun φ => by simp [ownNat, Level.eval], _, rfl⟩ (by decide))
  | defn c v => simp at h
  | induct types ctors recs => simp at h

#print axioms withFalse_not_good

end KernelAcceptanceLinkTests.GoodPStar54
