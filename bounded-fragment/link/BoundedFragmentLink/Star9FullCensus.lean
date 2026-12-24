/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the link package bounded-fragment/link/: ✱9 whole, ✱9·31 included, its facts proved by
kernel evaluation (no Mathlib here).
-/
import BoundedFragmentLink.Star9Full.Decls
import BoundedFragmentLink.Star9Full.A
import BoundedFragmentLink.BlockAnns
import BoundedFragmentLink.NoProofOfFalseConstant
import ProvedCore.Check
import BoundedFragment.Census

/-!
# ✱9 with ✱9·31: census, coverage and consumed annotations

The subject is `star9-28.string-as-nat.ndjson` (not published): the closure of all 28 roots of ✱9 in the
Principia formalization at `757ca2d`, one for each proposition of ✱9, with `String` swapped for `Nat`; 502 records, 657
declarations. 27 of the roots are stated for every reading; `PM.F9.f9_31_printed` alone is stated for one, the definitions as
printed and no added rule (`Reading.printed`; its closure has `f9_31_printed_any` too: any added rule). `Star9Full.decls` is that file read by `subject-gen`
(`Star9Full/Decls.lean`, generated); `Star9Full.A` its admissible (constant, valuation) pairs (`Star9Full/A.lean`, generated from
`censusClosure`).

There is no theorem here with an acceptance hypothesis: when this was written the compiled proved core declined one lemma of this subject,
`PM.F9.Star9_31Printed.tautF_thm`, at every work budget tried (version 0.6.0 up to 2×10¹⁰ steps on its closure, 0.7.0 at 2×10⁸), so such a hypothesis had
not been established (proved-core 0.9.3 accepts the subject at the default budget). `Star9` (`Star9Census.lean`, `Star9End.lean`) is the subject without ✱9·31. The two files number the
atoms differently (`"p"` is 0 there and 1 here), so neither list is a part of the other.

Each fact is closed by kernel evaluation (`decide +kernel`, never `native_decide`), or follows from one; they are the facts
`Star9Census.lean` has for that subject.
-/

namespace BoundedFragmentLink

set_option maxHeartbeats 0 in
/-- **The census of ✱9 with ✱9·31 at `N = 3`**, by kernel evaluation. -/
theorem star9Full_census : BoundedFragment.levelCensus 3 Star9Full.A
    (Star9Full.decls.flatMap fun d => ProvedCore.toDecls d .accepted) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- **Coverage of ✱9 with ✱9·31**, by kernel evaluation: every stored constant has an entry of its parameter count in
`Star9Full.A`. -/
theorem star9Full_covers : BoundedFragment.censusCovers Star9Full.A
    (Star9Full.decls.flatMap fun d => ProvedCore.toDecls d .accepted) = true := by
  decide +kernel

/-- **No clause of the model theorem is vacuous for lack of an admissible valuation**: every constant this subject stores has
a valuation of its parameter count in `Star9Full.A`. -/
theorem star9Full_every_constant_admitted :
    ∀ c ci, Fragment.constantsOf
        (Star9Full.decls.flatMap fun d => ProvedCore.toDecls d .accepted) c ci →
      ∃ vs : List Nat, vs.length = ci.lparams.length ∧ (c, vs) ∈ Star9Full.A := by
  intro c ci hc
  obtain ⟨d, hd, hm⟩ := hc
  exact BoundedFragment.censusCovers_sound star9Full_covers d hd (c, ci) hm

/-- Every stored constant of this subject with no level parameter is admitted at `[]`. -/
theorem star9Full_closed_admitted :
    ∀ c ci, Fragment.constantsOf
        (Star9Full.decls.flatMap fun d => ProvedCore.toDecls d .accepted) c ci →
      ci.lparams = [] → (c, ([] : List Nat)) ∈ Star9Full.A := by
  intro c ci hc hps
  obtain ⟨vs, hlen, hmem⟩ := star9Full_every_constant_admitted c ci hc
  have hv : vs = [] := List.eq_nil_of_length_eq_zero (by simp [hlen, hps])
  subst hv
  exact hmem

set_option maxHeartbeats 0 in
/-- **The blocks of this subject that consume an annotation** (information), by kernel evaluation: the specifications of all 45
inductive blocks read, and `ProvedCore.annConsumedRec` is empty for all but three, `HAdd`, `Membership` and `HAppend`, which consume
`outParam` twice each. (`Star9`, the subject without ✱9·31, has none.) -/
theorem star9Full_blocks_annotations :
    (blockAnns Star9Full.decls).length = 45 ∧
      (blockAnns Star9Full.decls).filter (fun b => !b.2.isEmpty) =
        ([("HAdd", ["outParam", "outParam"]), ("Membership", ["outParam", "outParam"]),
          ("HAppend", ["outParam", "outParam"])] : List (Fragment.Name × List Fragment.Name)) := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- **The environment of this subject stores its own `False`**, by kernel evaluation. -/
theorem star9Full_False_stored : FalseStored (Fragment.applyAll
    (Star9Full.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) := by
  decide +kernel

/-- `Star9Full.A` admits `False` at `[]` and `False.rec` at `[0]`. -/
theorem star9Full_False_admitted :
    ("False", ([] : List Nat)) ∈ Star9Full.A ∧ ("False.rec", [0]) ∈ Star9Full.A := by
  decide +kernel

/-- The statement of ✱9·31 under the definitions as printed, as the subject stores it, written out: for every `V : Ty → Type`,
`S : Sys V`, type `τ` and function `φ : V τ → EF V`, `Thm9 S printed (printed.imp (printed.or (Ex φ) (Ex φ)) (Ex φ))`, that
is `⊢ :. (∃x) . φx . ∨ . (∃x) . φx : ⊃ . (∃x) . φx`. -/
def star9_31PrintedStatement : Fragment.Expr :=
  let printed : Fragment.Expr := .const "PM.F9.Reading.printed" []
  let ex : Fragment.Expr := .app (.app (.app (.const "PM.F9.Ex" []) (.bvar 3)) (.bvar 1)) (.bvar 0)
  let conn (c : Fragment.Name) (p q : Fragment.Expr) : Fragment.Expr :=
    .app (.app (.app (.app (.const c []) (.bvar 3)) printed) p) q
  .pi (.pi (.const "PM.Ty" []) (.sort (.succ .zero))) <|
    .pi (.app (.const "PM.Sys" []) (.bvar 0)) <|
      .pi (.const "PM.Ty" []) <|
        .pi (.pi (.app (.bvar 2) (.bvar 0)) (.app (.const "PM.F9.EF" []) (.bvar 3))) <|
          .app (.app (.app (.app (.const "PM.F9.Thm9" []) (.bvar 3)) (.bvar 2)) printed)
            (conn "PM.F9.Reading.imp" (conn "PM.F9.Reading.or" ex ex) ex)

set_option maxHeartbeats 0 in
/-- **✱9·31 is in the subject** (information), by kernel evaluation: the environment its declarations end in stores
`PM.F9.f9_31_printed`, with no level parameter, at the statement written out above; and it stores
`PM.F9.Star9_31Printed.tautF_thm`, the lemma `Star9`'s subject leaves out. -/
theorem star9Full_stores_9_31 :
    ((Fragment.applyAll (Star9Full.decls.flatMap fun d => ProvedCore.toDecls d .accepted)
        Fragment.Env.empty).find? "PM.F9.f9_31_printed").map (fun ci => (ci.lparams, ci.type)) =
      some ([], star9_31PrintedStatement) ∧
    ((Fragment.applyAll (Star9Full.decls.flatMap fun d => ProvedCore.toDecls d .accepted)
        Fragment.Env.empty).find? "PM.F9.Star9_31Printed.tautF_thm").map (fun ci => (ci.lparams, ci.type)) =
      some ([], .app (.const "PM.Thm" []) (.const "PM.F9.Star9_31Printed.tautF" [])) := by
  decide +kernel

end BoundedFragmentLink
