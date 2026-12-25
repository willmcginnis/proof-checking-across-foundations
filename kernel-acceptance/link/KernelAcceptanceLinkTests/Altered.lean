/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link.
-/
import KernelAcceptance.Run
import KernelAcceptanceLinkTests.CompareGood

/-!
# Tools for the controls about an altered file

`alteredList`: a subject's list written out again with one declaration replaced by another, as a definition the producer can be run on.
`offerRefused`: offers a subject's theorem to Lean's kernel as a proof of the same statement about the altered list, and fails unless the kernel refuses it
as a type error; the same offer about the list written out again, unaltered, has to be accepted first.
`#refused_by_kernel "text" in cmd`: `cmd` has to end in one error, which came out of a declaration's submission to the kernel (`kernelMark`) and has the text.
`#control_fails "text" in cmd`: a control on the controls: `cmd` has to end in one error with the text, where the refusal it asks for does not come.
Neither command keeps anything of `cmd`.
-/

namespace KernelAcceptanceLinkTests

open Lean

open Elab Command in
/-- Run a command, keep nothing of it, and return the errors it left. -/
def errorsOf (cmd : TSyntax `command) : CommandElabM (List MessageData) := do
  let env ← getEnv
  let before := (← get).messages
  modify fun s => { s with messages := {} }
  elabCommand cmd
  let after := (← get).messages
  modify fun s => { s with env, messages := before }
  return after.toList.filterMap fun m => if m.severity == .error then some m.data else none

open Elab Command in
elab "#refused_by_kernel " t:str " in" ppLine cmd:command : command => do
  let es ← errorsOf cmd
  let [e] := es | throwError "REFUSAL FAIL: {es.length} errors"
  let said := (← liftCoreM e.toString).replace "\n" " "
  unless e.hasTag (· == KernelAcceptance.Producer.kernelMark) do throwError "REFUSAL FAIL: not at a submission to the kernel: {said.take 300}"
  unless (said.splitOn t.getString).length > 1 do throwError "REFUSAL FAIL: another refusal: {said.take 300}"
  IO.println s!"REFUSAL ok, by the kernel: {said.take 120}"

open Elab Command in
elab "#control_fails " t:str " in" ppLine cmd:command : command => do
  let es ← errorsOf cmd
  let [e] := es | throwError "CONTROL-FAILS FAIL: {es.length} errors"
  let said := (← liftCoreM e.toString).replace "\n" " "
  unless (said.splitOn t.getString).length > 1 do throwError "CONTROL-FAILS FAIL: another error: {said.take 300}"
  IO.println s!"CONTROL-FAILS ok: {said.take 120}"

/-- Defines `name` as the list `decls` with the constant `old` replaced by `new`. -/
def alteredList (name decls old new : Name) : CoreM Unit := do
  let ci ← getConstInfoDefn decls
  let n := ci.value.getUsedConstants.filter (· == old)
  unless n.size == 1 do throwError "ALTERED {old} is not in the list"
  let value := ci.value.replace fun e => if e.isConstOf old then some (.const new []) else none
  addAndCompile (.defnDecl { ci with name, value, all := [name] })

/-- `thm`, about `decls`, is no proof of its statement about the list with `old` replaced by `new`; it is one about the list written out again. -/
def offerRefused (thm decls old new : Name) : CoreM Unit := do
  let env ← getEnv
  offerAltered thm decls old old `goodTwin
  let said ← try offerAltered thm decls old new `badTwin; pure "" catch e => e.toMessageData.toString
  setEnv env
  unless said.startsWith "(kernel) declaration type mismatch, 'badTwin'" do throwError "OFFER FAIL {thm}: the kernel said: {said.take 300}"
  IO.println s!"OFFER ok {thm}: accepted about the list written out again, refused by the kernel with {new} for {old}: {said.take 80}"

/-- `offerRefused` fails where nothing is altered: its refusal then does not come. -/
def offerRefusedControl (thm decls old : Name) : CoreM Unit := do
  let env ← getEnv
  let said ← try offerRefused thm decls old old; pure "nothing" catch e => e.toMessageData.toString
  setEnv env
  unless said == s!"OFFER FAIL {thm}: the kernel said: " do throwError "OFFER-CONTROL FAIL {thm}: {said.take 300}"
  IO.println s!"OFFER-CONTROL ok {thm}: with nothing altered there is no refusal, and the check says so"

end KernelAcceptanceLinkTests
