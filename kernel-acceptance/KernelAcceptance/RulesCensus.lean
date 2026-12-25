/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance.
-/
import ProvedCore.AxiomFile

/-!
# The level check of a file, record by record

`levelCensus N A` and `coversZero A` are what a yes finds of a file's universe levels, two Booleans about all its declarations. For a small file Lean's kernel evaluates
each at once. Here they follow from one Boolean about a few records at a time, so that they can be evaluated in modules side by side, with the search tree of the listed
pairs written out once.
-/

namespace KernelAcceptance

open Fragment ProvedCore BoundedFragment

/-- The level check of one declaration, with the tree `T` of the listed pairs. -/
def declLevels (N : Nat) (T : HashTrie (Name × List Nat)) (d : Decl) : Bool :=
  declScoped d && declClosed N T d && declUniform T d && d.stores.all fun p => trieMem T p.1 (p.2.lparams.map fun _ => 0)

/-- The level check of the records `fs`. -/
def Levels (N : Nat) (T : HashTrie (Name × List Nat)) (fs : List Rec) : Prop := ∀ d ∈ fileDeclsA fs, declLevels N T d = true

theorem Levels.nil (N : Nat) (T : HashTrie (Name × List Nat)) : Levels N T [] := fun _ h => by simp [fileDeclsA] at h
/-- Some records at once, in front of the rest: the constants they share are looked up once. -/
theorem Levels.front (N : Nat) (T : HashTrie (Name × List Nat)) (fs gs : List Rec) (h : (fileDeclsA fs).all (declLevels N T) = true) (hs : Levels N T gs) :
    Levels N T (fs ++ gs) := by
  intro d hd
  rw [fileDeclsA, List.flatMap_append] at hd
  rcases List.mem_append.1 hd with hd | hd
  · exact List.all_eq_true.1 h d hd
  · exact hs d hd

theorem Levels.census {N : Nat} {A : List (Name × List Nat)} {T : HashTrie (Name × List Nat)} {fs : List Rec} (hT : censusTrie A = T) (h : Levels N T fs) :
    levelCensus N A (fileDeclsA fs) = true ∧ coversZero A (fileDeclsA fs) = true := by
  subst hT
  have h' := fun d hd => by simpa only [declLevels, Bool.and_eq_true] using h d hd
  refine ⟨?_, List.all_eq_true.2 fun d hd => (h' d hd).2⟩
  simp only [levelCensus, censusScoped, censusClosed, censusUniform, Bool.and_eq_true, List.all_eq_true]
  exact ⟨⟨fun d hd => (h' d hd).1.1.1, fun d hd => (h' d hd).1.1.2⟩, fun d hd => (h' d hd).1.2⟩

end KernelAcceptance
