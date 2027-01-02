/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of finite-tower-acceptance 0.3.1.
-/
import KernelAcceptance.ReadFile
import FiniteTowerAcceptance.RulesBlock

/-!
# The 631 declarations as they are read from the file, and `False` among them

`files/star1-5-195-strings.ndjson` (sha256 a3e70c8a…) has 631 declarations: ✱1 to ✱5 of the Principia formalization at its commit 6b95af9
(the 195 theorems whose proofs do not use `PM.Pf.hy`, of 218) with what of Lean's library they use.
-/

set_option maxRecDepth 100000
#read_file "files/star1-5-195-strings.ndjson" into FiniteTowerAcceptance.Star1To5Strings.Old

namespace FiniteTowerAcceptance.Star1To5Strings
open Fragment

/-- `False` is a declaration of the file: a type without constructors, parameters and indices; its recursor is named otherwise; and nothing else in the file has its name. -/
theorem false_alone : ∃ S : IndSpec, .ind S ∈ fileOf Old.decls ∧ S.name = "False" ∧ S.ctors = [] ∧ S.params = [] ∧ S.indices = [] ∧ S.recName ≠ S.name ∧
    ∀ d ∈ fileOf Old.decls, S.name ∈ d.names → d = .ind S := by
  let S : IndSpec :=
    { name := "False", lparams := [], params := [], indices := [],
      sort := .zero, ctors := [], recName := "False.rec", large := true, elim := "u" }
  have h : (fileOf Old.decls).filter (fun d => d.names.contains "False") = [.ind S] := by
    rfl
  refine ⟨S, ?_, rfl, rfl, rfl, rfl, by decide +revert, ?_⟩
  · have hm : Decl.ind S ∈ (fileOf Old.decls).filter (fun d => d.names.contains "False") := by
      rw [h]
      exact List.mem_singleton.mpr rfl
    exact (List.mem_filter.mp hm).1
  · intro d hd hn
    have hm : d ∈ (fileOf Old.decls).filter (fun d => d.names.contains "False") :=
      List.mem_filter.mpr ⟨hd, List.contains_iff_mem.mpr hn⟩
    rw [h] at hm
    exact List.mem_singleton.mp hm

end FiniteTowerAcceptance.Star1To5Strings
