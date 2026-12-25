/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link.
-/
import KernelAcceptanceLink.PStar2Good
import KernelAcceptanceLinkTests.Altered
import BoundedFragmentLink.Star9.Decls

/-!
# What `pstar2_good` says and rests on, and what an altered file gets

The statements written out again; the axioms; everything the theorems use (`Closure.lean`: no `ProvedCore.run`, so no program's answer). Then the controls: with a
changed statement and with a changed proof the honest producer finds no derivation, and says why; a producer that lies about it is refused by Lean's kernel; the
theorem is no proof about an altered list; and of the list with a false statement `Good` is false.
-/

-- the kernel answers inside the commands that ask it
set_option Elab.async false

namespace KernelAcceptanceLinkTests.GoodPStar2

open BoundedFragmentLink ProvedCore KernelAcceptanceLink Fragment Checker.Translate

universe w

example : ∀ (V : Type w) [BoundedChain.IndLibB 3 V], GoodWith [] 3 V (PStar2.decls.map Rec.decl) := pstar2_good
example : GoodWith [] 3 ZFSet.{3} (PStar2.decls.map Rec.decl) := pstar2_good_zf
example : ∀ n ∈ pstar2Names, n ∈ fileTheorems PStar2.decls := pstar2_propositions.2

#print axioms KernelAcceptanceLink.pstar2_good
#print axioms KernelAcceptanceLink.pstar2_good_zf
#print axioms KernelAcceptanceLink.pstar2_good_decls
#print axioms KernelAcceptanceLink.pstar2_propositions

open Lean KernelAcceptanceLinkTests in
run_cmd Elab.Command.liftCoreM do
  checkGood ``KernelAcceptanceLink.pstar2_good_decls ``BoundedFragmentLink.PStar2.decls ``BoundedFragmentLink.Star9.decls
  for n in [``KernelAcceptanceLink.pstar2_good, ``KernelAcceptanceLink.pstar2_good_zf, ``KernelAcceptanceLink.pstar2_good_decls,
      ``KernelAcceptanceLink.pstar2_propositions] do
    checkClosure n
  checkClosureControl
  checkModule `KernelAcceptanceLink.PStar2Accepted

/-! ## An altered file -/

open PStar2

/-- ✱2·12, `p ⊃ ∼(∼p)`, as the file has it: its proof is ✱2·11, `p ∨ ∼p`, at `∼p`. -/
theorem t2_12_is : d278 = .thm { name := "PM.t2_12", lparams := [], type := (.pi (.const "PM.F" []) (.app (.const "PM.Thm" []) e9000)) }
    (.lam (.const "PM.F" []) (.app (.const "PM.t2_11" []) e8859)) := rfl

/-- A changed statement: that of ✱2·11, under the name and with the proof of ✱2·12. -/
def badStatement : FDecl := .thm { name := "PM.t2_12", lparams := [], type := (.pi (.const "PM.F" []) (.app (.const "PM.Thm" []) e8979)) }
  (.lam (.const "PM.F" []) (.app (.const "PM.t2_11" []) e8859))
/-- A changed proof: ✱2·11 at `p` instead of `∼p`. -/
def badProof : FDecl := .thm { name := "PM.t2_12", lparams := [], type := (.pi (.const "PM.F" []) (.app (.const "PM.Thm" []) e9000)) }
  (.lam (.const "PM.F" []) (.app (.const "PM.t2_11" []) (.bvar 0)))
/-- Another changed proof: the rule of inference, given ✱2·11 for both of its premisses. Its conclusion is the right statement, whatever the premisses are. -/
def badPremisses : FDecl := .thm { name := "PM.t2_12", lparams := [], type := (.pi (.const "PM.F" []) (.app (.const "PM.Thm" []) e9000)) }
  (.lam (.const "PM.F" []) (.app (.app (.app (.app (.const "PM.Thm.mp" []) (.bvar 0)) e9000) (.app (.const "PM.t2_11" []) (.bvar 0)))
    (.app (.const "PM.t2_11" []) (.bvar 0))))

open Lean KernelAcceptanceLinkTests in
run_cmd Elab.Command.liftCoreM do
  for (n, d) in [(`withStatement, ``badStatement), (`withProof, ``badProof), (`withPremisses, ``badPremisses), (`asItWas, ``d278)] do
    alteredList n ``PStar2.decls ``d278 d

open KernelAcceptance.Producer in
#accept_subject asItWas only "PM.t2_12" control accepted
open KernelAcceptance.Producer in
#accept_subject withStatement only "PM.t2_12" control producer "the value's type is not the declared one"
open KernelAcceptance.Producer in
#accept_subject withProof only "PM.t2_12" control producer "the value's type is not the declared one"
open KernelAcceptance.Producer in
#accept_subject withPremisses only "PM.t2_12" control producer "an argument's type is not the domain"
-- the same with a producer that claims that every argument fits: it writes a derivation, and Lean's kernel refuses it
open KernelAcceptance.Producer in
#accept_subject withPremisses only "PM.t2_12" lie arg control kernel "(kernel) application type mismatch"

/-! These controls fail where the refusal does not come, where another one comes, and where the producer only says the kernel's words. -/

#control_fails "not as wanted: ok=1 refused=0" in
open KernelAcceptance.Producer in
#accept_subject asItWas only "PM.t2_12" control producer "the value's type is not the declared one"
#control_fails "not as wanted: ok=0 refused=1 by_kernel=0 by_limit=0 with_another_text=1" in
open KernelAcceptance.Producer in
#accept_subject withProof only "PM.t2_12" control producer "an argument's type is not the domain"
#control_fails "not as wanted: ok=1 refused=0" in
open KernelAcceptance.Producer in
#accept_subject asItWas only "PM.t2_12" lie arg control kernel "(kernel) application type mismatch"
#control_fails "not as wanted: ok=0 refused=1 by_kernel=0 by_limit=0 with_another_text=0" in
open KernelAcceptance.Producer in
#accept_subject withPremisses only "PM.t2_12" lie said control kernel "(kernel) application type mismatch"
-- that last refusal is the producer's, with those words
open KernelAcceptance.Producer in
#accept_subject withPremisses only "PM.t2_12" lie said control producer "(kernel) application type mismatch"

open Lean KernelAcceptanceLinkTests in
run_cmd Elab.Command.liftCoreM do
  for d in [``badStatement, ``badProof, ``badPremisses] do
    offerRefused ``KernelAcceptanceLink.pstar2_good_zf ``PStar2.decls ``d278 d
  offerRefusedControl ``KernelAcceptanceLink.pstar2_good_zf ``PStar2.decls ``d278

/-- The file's own `Nat`, as the fragment's block. -/
def ownNat : IndSpec := ⟨⟨"Nat", [], [], [], .succ .zero,
  [⟨"Nat.zero", [], []⟩, ⟨"Nat.succ", [.reflexive [] []], []⟩], "Nat.rec", true, "u"⟩, none⟩
/-- The file's own `Eq`. -/
def ownEq : IndSpec := ⟨⟨"Eq", ["u_1"], [.bvar 0, .sort (.param "u_1")], [.bvar 1], .zero,
  [⟨"Eq.refl", [], [.bvar 0]⟩], "Eq.rec", true, "u"⟩, none⟩
/-- `0 = 1`, in the file's own words. -/
def zeroEqOne : Expr :=
  .app (.app (.app (.const "Eq" [.succ .zero]) (.const "Nat" [])) (.const "Nat.zero" [])) (.app (.const "Nat.succ" []) (.const "Nat.zero" []))

/-- The file with one false statement: ✱2·12 now states `0 = 1`. -/
def withFalse : List FDecl := PStar2.decls.map fun d => match d with
  | .thm c v => if c.name = "PM.t2_12" then .thm { c with type := zeroEqOne } v else .thm c v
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

end KernelAcceptanceLinkTests.GoodPStar2
