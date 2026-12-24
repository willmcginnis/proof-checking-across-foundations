/- SPDX-License-Identifier: MIT OR Apache-2.0
theorem_kinds.lean 0.2.0 (2026-12-23; 0.2.0: every theorem of the formalization's own modules, whatever its name; 0.1.0 took those named PM.…): which theorems were
written down in a source file, and which did Lean make? Run in the Principia formalization's build (README.md). For each theorem that a
module of the formalization (PM…, Checks…) defines, and each named Nat.… or List.…, one line: name, module, and
  written    Lean has a place in the source for it, which is not the place of a declaration it is named under;
  made       it has none, or that of a declaration it is named under: a lemma Lean generates (equations, injectivity, sizes, parts of proofs, …). -/
import Lean
import PM
import Checks.PinnedStatements

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  let mut out := #[]
  let mut roots : Std.HashMap String Nat := {}
  for (n, ci) in env.constants.map₁.toList do
    unless ci matches .thmInfo _ do continue
    let mod := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `unknown
    let r := mod.getRoot.toString
    roots := roots.insert r (roots.getD r 0 + 1)
    unless [`PM, `Checks].contains mod.getRoot || [`Nat, `List].contains n.getRoot do continue
    let some r ← findDeclarationRanges? n | out := out.push s!"{n.toString (escape := false)}\t{mod}\tmade"; continue
    let mut p := n.getPrefix
    let mut same := false
    while !p.isAnonymous do
      if let some r' ← findDeclarationRanges? p then
        if r'.range.pos == r.range.pos then same := true
      p := p.getPrefix
    out := out.push s!"{n.toString (escape := false)}\t{mod}\t{if same then "made" else "written"}"
  IO.FS.writeFile "kinds.tsv" ("\n".intercalate out.toList ++ "\n")
  IO.println s!"{out.size} theorems; all theorems of the environment by the first part of their module's name: {(roots.toList.toArray.qsort fun a b => a.1 < b.1).toList}"
