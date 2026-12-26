/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link. Written by a program of this project (not published): do not edit.
-/
import KernelAcceptance.ReadFile
import KernelAcceptancePropositions.R16_0_0.Store
import KernelAcceptanceLinkTests.Altered
import KernelAcceptancePropositionsTests.Altering

/-!
# The list against the export, and what altered records get

The export is read again, by the same reader, and each record compared with the compiled list's. Then ✱54·43 is altered: with the statement of ✱54·42, and with the two classes α and β that its proof gives its last
lemma exchanged, the honest producer finds no derivation and says why; a producer that claims that every argument fits writes one, and Lean's kernel refuses it; and it refuses a derivation of the record as it is
that uses a wrong lemma. This file is given to Lean itself and not to Lake, which does not know of the export (../../README.md, Building). This module knows the stored environment (`Store`) and none of the parts, so that the record can be asked about again.
-/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace KernelAcceptancePropositionsTests.R16_0_0

open Lean KernelAcceptance.Producer KernelAcceptancePropositionsTests

/-- How many records of the export at `path`, read again, are not those of the list `recs`, term for term. -/
def differences (path : String) (recs : Name) : CoreM (Nat × List String) := do
  let _ns : Ns := ⟨`KernelAcceptancePropositionsTests.Again⟩
  let r ← match ← ProvedCore.Reader.readFileA path with
    | .ok r => pure r
    | .error o => throwError "{o.lines}"
  let .ok tr := r.tr | throwError "the reader's rewrite failed"
  let again := ProvedCore.Reader.toRecs r.marks tr.decls.toList
  let es := listElems (← getConstInfoDefn recs).value
  unless es.length == again.length do throwError "SAME-FILE FAIL: {es.length} records in the list, {again.length} in the file"
  let go : M (List String) := do
    modify fun s => { s with shared := true }
    let mut no := []
    for (r, e) in again.zip es do
      let .decl d := r | throwError "SAME-FILE FAIL: not a declaration"
      unless e.isAppOfArity ``ProvedCore.Rec.decl 1 do throwError "SAME-FILE FAIL: not a declaration in the list"
      let some n := e.appArg!.constName? | throwError "SAME-FILE FAIL: a record that is no constant"
      unless Expr.equal (← declE d) (← getConstInfoDefn n).value do no := n.toString :: no
    return no
  let (no, _) ← go.run {}
  return (es.length, no.reverse)

run_cmd Elab.Command.liftCoreM (alter5443 `KernelAcceptancePropositions.R16_0_0)

run_cmd Elab.Command.liftCoreM do
  let some path ← IO.getEnv "PROPOSITIONS" | throwError "PROPOSITIONS: the export"
  let (n, no) ← differences path `KernelAcceptancePropositions.R16_0_0.File.recs
  unless no.isEmpty do throwError "SAME-FILE FAIL: {no.length} of {n} records are not those of the file: {no.take 5}"
  let (_, no) ← differences path `withStatement
  unless no == ["badStatement"] do throwError "SAME-FILE-CONTROL FAIL: {no.take 5}"
  IO.println s!"SAME-FILE ok: the list has the {n} records of the export, as the reader reads them now, term for term; of the list with one altered it says which: {no}"

/-! ## ✱54·43, asked about again

Each control keeps nothing of what it ran; the record as it is comes last, since its theorems would take the names. -/

open Elab Command KernelAcceptanceLinkTests in
/-- `cmd` has to end in one error with the text, and not one that came from a submission to the kernel: the producer found no derivation. -/
elab "#refused_by_producer " t:str " in" ppLine cmd:command : command => do
  let es ← errorsOf cmd
  let [e] := es | throwError "REFUSAL FAIL: {es.length} errors"
  let said := (← liftCoreM e.toString).replace "\n" " "
  if e.hasTag (· == kernelMark) then throwError "REFUSAL FAIL: by the kernel, not by the producer: {said.take 300}"
  unless (said.splitOn t.getString).length > 1 do throwError "REFUSAL FAIL: another refusal: {said.take 300}"
  IO.println s!"REFUSAL ok, by the producer: {said.take 120}"

#refused_by_producer "the value's type is not the declared one" in
#check_records withStatement from 0 to 100000 only "PM.q54_43" strict into KernelAcceptancePropositions.R16_0_0.File
#refused_by_producer "the value's type is not the declared one" in
#check_records withProof from 0 to 100000 only "PM.q54_43" strict into KernelAcceptancePropositions.R16_0_0.File
-- a producer that claims that every argument fits writes a derivation for the exchanged classes
#refused_by_kernel "(kernel) application type mismatch" in
#check_records withProof from 0 to 100000 only "PM.q54_43" lie arg strict into KernelAcceptancePropositions.R16_0_0.File
-- the record as it is, with a producer that uses a wrong lemma
#refused_by_kernel "(kernel) application type mismatch" in
#check_records KernelAcceptancePropositions.R16_0_0.File.recs from 0 to 100000 only "PM.q54_43" lie inst strict into KernelAcceptancePropositions.R16_0_0.File
-- where the refusal does not come, or another one does, the controls fail
#control_fails "REFUSAL FAIL: 0 errors" in
#refused_by_producer "the value's type is not the declared one" in
#check_records KernelAcceptancePropositions.R16_0_0.File.recs from 0 to 100000 only "PM.q54_43" strict into KernelAcceptancePropositions.R16_0_0.File
#control_fails "REFUSAL FAIL: 0 errors" in
#refused_by_kernel "(kernel) application type mismatch" in
#check_records KernelAcceptancePropositions.R16_0_0.File.recs from 0 to 100000 only "PM.q54_43" strict into KernelAcceptancePropositions.R16_0_0.File
#control_fails "REFUSAL FAIL: not at a submission to the kernel" in
#refused_by_kernel "(kernel) application type mismatch" in
#check_records withProof from 0 to 100000 only "PM.q54_43" strict into KernelAcceptancePropositions.R16_0_0.File
#control_fails "REFUSAL FAIL: by the kernel, not by the producer" in
#refused_by_producer "the value's type is not the declared one" in
#check_records withProof from 0 to 100000 only "PM.q54_43" lie arg strict into KernelAcceptancePropositions.R16_0_0.File
#control_fails "REFUSAL FAIL: not at a submission to the kernel" in
#refused_by_kernel "(kernel) application type mismatch" in
#check_records withProof from 0 to 100000 only "PM.q54_43" lie said strict into KernelAcceptancePropositions.R16_0_0.File

/-- The record as it is gets its derivation, and Lean's kernel takes it. -/
elab "#asked_again" : command => IO.println "ASKED AGAIN ok: ✱54·43 as the file has it is accepted"
#check_records KernelAcceptancePropositions.R16_0_0.File.recs from 0 to 100000 only "PM.q54_43" strict into KernelAcceptancePropositions.R16_0_0.File
#asked_again

end KernelAcceptancePropositionsTests.R16_0_0
