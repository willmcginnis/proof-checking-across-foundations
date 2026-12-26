/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the link package bounded-fragment/link/ 0.10.0. New: the theorem about the bytes of a file.
-/
import BoundedFragmentLink.Axioms.GoodWith
import ProvedCore.ExportFileInj
import ProvedCore.VerifyBytes

/-!
# Every list of bytes the check says yes to

`verifyBytes_yes`: if `ProvedCore.verifyBytes` says yes to a list of bytes, then the bytes are what the exporter writes for a header and a list of records, for no others, and `GoodWith` holds of the
declarations these records say. The yes is the only hypothesis. The definitions this speaks of are in `ProvedCore/ExportFile.lean` (how a file is written, what its records say), `Axioms/GoodWith.lean` and
`EveryFile.lean`.
(A yes here is one by con-leche's rules, `bound?`. For one with structure eta, `boundEta?`, see `Eta/BytesMeaning.lean`.)
-/

namespace BoundedFragmentLink

open Fragment ProvedCore

theorem declsOf_map_decl (ds : List Checker.Translate.FDecl) : declsOf (ds.map .decl) = ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [declsOf, List.map_cons, List.filterMap_cons] at ih ⊢; rw [ih]

/-- A yes to a list of declarations, whichever of the two checks was asked. -/
theorem checkDecls_yes (recs : List Rec) (budget N : Nat) (h : (checkDecls recs budget).bound? = some N) :
    (N = 3 ∨ N = 4) ∧ ∃ hN : N ≤ 4, @GoodWith (givenNames recs) N ZFSet.{4} (classesUpTo4 N hN) recs := by
  unfold checkDecls at h
  split at h
  · rename_i hg
    obtain ⟨ds, rfl⟩ := eq_decls_of_givenNames hg
    rw [declsOf_map_decl] at h
    obtain ⟨h34, hN, hgood⟩ := verify_yes ds budget N h
    exact ⟨h34, hN, by rw [hg]; exact (@goodWith_nil_iff N ZFSet.{4} (classesUpTo4 N hN) ds).2 hgood⟩
  · exact verifyWith_yes recs budget N h

/-- What a yes to a file's declarations means, whichever check was asked: `GoodWith`. -/
theorem accepted_yes (recs : List Rec) (N : Nat) (h : Accepted recs N) : (N = 3 ∨ N = 4) ∧ ∃ hN : N ≤ 4, @GoodWith (givenNames recs) N ZFSet.{4} (classesUpTo4 N hN) recs := by
  obtain ⟨hN, hok, A, hlev, hcov⟩ := h
  have h34 : N = 3 ∨ N = 4 := by simpa [verifyBounds] using hN
  have hN4 : N ≤ 4 := by omega
  exact ⟨h34, hN4, @goodWith_of_fileOk N ZFSet.{4} (classesUpTo4 N hN4) recs A hok hlev hcov⟩

/-- **What a yes says about the bytes of a file.** For every list of bytes and every budget: if the check says yes at the bound `N`, then there are a header with records `f` and declarations `recs` such that

* the bytes are what the exporter writes for `f`, and for nothing else;
* every record of `f` stands after those it speaks of;
* `f` says `recs`: its records declare them, in order (`ExportFile.File.Says`);
* `N` is 3 or 4, and all of `GoodWith` holds of `recs` at `N` in Mathlib's `ZFSet.{4}`, the names in it being those of the file's axioms and quotient constants.

A constant that the file declares `opaque` stands in `recs` as a definition: that is what its value is in the model, and not that later proofs had it. That they did not is `verifyBytes_hides` (OpaqueBytes.lean), which belongs beside this theorem for a file that has one. -/
theorem verifyBytes_yes (bytes : ByteArray) (budget N : Nat) (h : (verifyBytes bytes budget).bound? = some N) :
    ∃ (f : ExportFile.File) (recs : List Rec),
      f.bytes = bytes ∧ (∀ g : ExportFile.File, g.bytes = bytes → g = f) ∧
      f.inOrder = true ∧ f.Says recs ∧
      (N = 3 ∨ N = 4) ∧ ∃ hN : N ≤ 4, @GoodWith (givenNames recs) N ZFSet.{4} (classesUpTo4 N hN) recs := by
  obtain ⟨f, recs, hb, ho, hs, -, hc⟩ := verifyBytes_found h
  exact ⟨f, recs, hb, fun g hg => ExportFile.File.bytes_injective (hg.trans hb.symm), ho, hs, accepted_yes recs N hc⟩

/-- Records without an axiom and without a quotient constant say declarations alone. -/
theorem decls_of_no_given {T : ExportFile.Tables} {ds : List ExportFile.DeclRec} {recs : List Rec} (h : T.DeclsSay ds recs)
    (hn : ∀ d ∈ ds, (∀ c u, d ≠ .axiomD c u) ∧ ∀ c k, d ≠ .quotD c k) : givenNames recs = [] := by
  induction h with
  | nil => rfl
  | one h _ ih =>
    have h1 := ih fun d hd => hn d (List.mem_cons_of_mem _ hd)
    cases h with
    | ax _ => exact absurd rfl ((hn _ List.mem_cons_self).1 _ _)
    | _ => simpa [givenNames] using h1
  | quot => exact absurd rfl ((hn _ List.mem_cons_self).2 _ _)
  | quot' => exact absurd rfl ((hn _ List.mem_cons_self).2 _ _)

/-- **A file without axioms and quotient constants**: `Good` holds of the declarations its records say. -/
theorem verifyBytes_yes_good (bytes : ByteArray) (budget N : Nat) (h : (verifyBytes bytes budget).bound? = some N) :
    ∃ (f : ExportFile.File) (recs : List Rec), f.bytes = bytes ∧ (∀ g : ExportFile.File, g.bytes = bytes → g = f) ∧ f.inOrder = true ∧ f.Says recs ∧
      ((∀ d ∈ f.tables.decls.toList, (∀ c u, d ≠ .axiomD c u) ∧ ∀ c k, d ≠ .quotD c k) →
        ∃ ds : List Checker.Translate.FDecl, recs = ds.map .decl ∧ (N = 3 ∨ N = 4) ∧ ∃ hN : N ≤ 4, @Good N ZFSet.{4} (classesUpTo4 N hN) ds) := by
  obtain ⟨f, recs, hb, h1, ho, hs, h34, hN, hg⟩ := verifyBytes_yes bytes budget N h
  refine ⟨f, recs, hb, h1, ho, hs, fun hn => ?_⟩
  have h2 := decls_of_no_given hs.decls hn
  obtain ⟨ds, rfl⟩ := eq_decls_of_givenNames h2
  rw [h2] at hg
  exact ⟨ds, rfl, h34, hN, (@goodWith_nil_iff N ZFSet.{4} (classesUpTo4 N hN) ds).1 hg⟩

end BoundedFragmentLink

/-- info: 'BoundedFragmentLink.verifyBytes_yes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BoundedFragmentLink.verifyBytes_yes
