/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.16.0 (2026-12-24). New: the test for the bound, asked of an answer of `verifyBytes`.
-/
import ProvedCore.SparingTest
import ProvedCore.KernelOps

/-!
# After a yes: the test for the bound

`widestCover` asks `sparing?` (SparingTest.lean) of the declarations that `verifyBytes` read. The command asks it after a yes, of either kind, and the yes does not depend on it. What follows from it is
`BoundedFragmentLink.verifyBytes_bound` (bounded-fragment/link/BoundedFragmentLink/Eta/BoundOfBytes.lean): no other accepted reading of the same bytes covers more level values, at any bound.
-/

namespace ProvedCore

open Fragment

/-- Are the projections of the declarations read written sparingly? `budget`: the work for each term. Else the first declaration of which it is not shown, and why. -/
def widestCover (c : BytesCheck) (budget : Nat) : Except (Fragment.Name × String) Unit :=
  match c.read with
  | .ok r => match r.recs? with
    | some recs => match sparing? r.file recs.1 recs.2 budget with
      | .ok _ => .ok ()
      | .error e => .error e
    | none => .error ("", "the declarations were not read")
  | .error _ => .error ("", "the file was not read")

/-- The test passed: the condition holds of the declarations read. -/
theorem widestCover_sparing {c : BytesCheck} {budget : Nat} (h : widestCover c budget = .ok ()) :
    ∃ (r : ReadBytes) (recs : {recs : List Rec // r.file.Says recs}), c.read = .ok r ∧ r.recs? = some recs ∧ BoundedFragmentLink.SparingFile r.file.tables Env.empty r.file.tables.decls.toList recs.1 := by
  unfold widestCover at h
  split at h
  · rename_i r hr
    split at h
    · rename_i recs hrecs
      split at h
      · rename_i hs _
        exact ⟨r, recs, hr, hrecs, hs.down⟩
      · cases h
    · cases h
  · cases h

/-- What a yes with structure eta was found to be (`verifyBytes_foundEta`), of the declarations that the answer holds. -/
theorem verifyBytes_readEta {bytes : ByteArray} {budget N : Nat} (h : (verifyBytes bytes budget).boundEta? = some N) :
    ∃ r recs, (verifyBytes bytes budget).read = .ok r ∧ r.recs? = some recs ∧ r.file.bytes = bytes ∧ r.file.inOrder = true ∧ KernelNamesOk r.file recs.1 ∧ FileOkE false Env.empty recs.1 := by
  unfold verifyBytes at h ⊢
  split at h
  · cases h
  · rename_i r hr
    split at h
    · cases h
    · rename_i recs hrecs
      simp only at h
      split at h
      · split at h <;> cases h
      · rename_i hc hw
        split at h
        · rename_i e he
          split at h
          · rename_i N' hN
            split at h
            · rename_i hl hk
              have hw' := hw
              rw [Bool.and_eq_true, decide_eq_true_eq] at hw
              cases h
              refine ⟨r, recs, ?_, hrecs, hw.1, hw.2, hl.down, (checkEta_yes he hN).2.1⟩
              simp only [hc, hw', he, hN]
            · cases h
          · cases h
        · cases h
      · cases h

/-- **The operations of a file with a yes with structure eta**: as `verifyBytes_operations`, whose test and whose conclusion speak of con-leche's rules and of the environment of the file's declarations alone. -/
theorem verifyBytes_operationsEta {bytes : ByteArray} {budget N : Nat} (h : (verifyBytes bytes budget).boundEta? = some N) (ht : operationsCompute (verifyBytes bytes budget) = true) :
    ∃ (f : ExportFile.File) (recs : List Rec), f.bytes = bytes ∧ (∀ g : ExportFile.File, g.bytes = bytes → g = f) ∧ f.Says recs ∧ FileOkE false Env.empty recs ∧
      (∀ c ∈ kernelNames, c ∈ recs.flatMap Rec.declares → LeansOwn recs c) ∧
      Operations (envOf recs) (recs.flatMap Rec.declares) ∧
      ∀ i n : Nat, f.tables.terms[i]? = some (ExportFile.TermRec.natVal n) → f.tables.TermSays i (natLitTerm n) ∧ IsNumeral (envOf recs) (natLitTerm n) n := by
  obtain ⟨r, recs, h1, h2, h3, -, h5, h6⟩ := verifyBytes_readEta h
  simp only [operationsCompute, h1, h2] at ht
  obtain ⟨⟨hops⟩, -⟩ := Option.isSome_iff_exists.1 ht
  refine ⟨r.file, recs.1, h3, fun g hg => ExportFile.File.bytes_injective (hg.trans h3.symm), recs.2, h6, h5.names, hops, fun i n hi => ⟨.natVal hi, .written n ?_⟩⟩
  by_cases hn : natLitSmall < n
  · exact .inr (h5.big i _ hi (by simpa [ExportFile.TermRec.big] using hn))
  · exact .inl (Nat.not_lt.1 hn)

end ProvedCore
