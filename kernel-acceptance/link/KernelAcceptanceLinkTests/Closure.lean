/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance-link 0.6.0 (0.6.0: `checkModule` takes the least number of constants; before, always 1000).
-/
import Lean
import ProvedCore.EndToEnd

/-!
# What a theorem rests on, all the way down

`checkClosure n` walks everything `n` uses, types and proofs, and fails unless the only axioms are the three
standard ones and `ProvedCore.run` is not among the constants. `checkModule m` fails when the module `m` declares an
axiom, or anything opaque, unsafe or partial. `checkClosureControl` is a control: `checkClosure` refuses a theorem
whose proof alone names `ProvedCore.run`, so the walk reaches proofs and not only types.
-/

namespace KernelAcceptanceLinkTests

open Lean

/-- Every constant `n` uses, through types, values and proofs. -/
partial def closure (env : Environment) (todo : List Name) (seen : NameSet := {}) : NameSet :=
  match todo with
  | [] => seen
  | n :: rest =>
    if seen.contains n then closure env rest seen else
      match env.checked.get.find? n with
      | none => closure env rest (seen.insert n)
      | some ci =>
        let used := ci.type.getUsedConstants ++ (match ci.value? (allowOpaque := true) with
          | some v => v.getUsedConstants | none => #[]) ++ (match ci with
          | .inductInfo i => i.ctors.toArray | .ctorInfo c => #[c.induct] | .recInfo r => r.all.toArray | _ => #[])
        closure env (used.toList ++ rest) (seen.insert n)

/-- Fails unless the axioms under `n` are within the three standard ones, with a line saying what was found. -/
def checkClosure (n : Name) (allowRun : Bool := false) : CoreM Unit := do
  let env ← getEnv
  let s := closure env [n]
  let missing := s.toList.filter fun c => (env.checked.get.find? c).isNone
  let ax := s.toList.filter fun c => match env.checked.get.find? c with | some (.axiomInfo _) => true | _ => false
  let bad := ax.filter fun a => !([``propext, ``Classical.choice, ``Quot.sound].contains a)
  let run := s.contains ``ProvedCore.run
  unless missing.isEmpty && bad.isEmpty do throwError "CLOSURE FAIL {n}: axioms {ax}, missing {missing}"
  if run && !allowRun then throwError "CLOSURE FAIL {n}: uses ProvedCore.run"
  IO.println s!"CLOSURE ok {n}: {s.toList.length} constants, axioms {ax}, uses ProvedCore.run: {run}"

/-- Fails unless the module declares over 1000 constants (`least`, where another number is given), none of them an axiom, opaque, unsafe or partial. -/
def checkModule (m : Name) (least : Nat := 1000) : CoreM Unit := do
  let env ← getEnv
  let some i := env.getModuleIdx? m | throwError "MODULE FAIL {m} not found"
  let cs := env.header.moduleData[i.toNat]!.constants
  let bad := cs.filter fun c => match c with
    | .axiomInfo _ | .opaqueInfo _ => true | c => c.isUnsafe || c.isPartial
  unless cs.size > least && bad.isEmpty do throwError "MODULE FAIL {m}: {cs.size} constants, refused {bad.map (·.name)}"
  IO.println s!"MODULE ok {m}: {cs.size} constants, none an axiom, opaque, unsafe or partial"

/-- For the control: only the proof names `ProvedCore.run`. -/
theorem runNamedOnlyInTheProof : True := by
  have _h : @ProvedCore.run = @ProvedCore.run := rfl
  exact trivial

/-- Fails unless `checkClosure` refuses `runNamedOnlyInTheProof` for its use of `ProvedCore.run`, whose name its
statement does not hold. -/
def checkClosureControl : CoreM Unit := do
  let n := ``runNamedOnlyInTheProof
  let some ci := (← getEnv).checked.get.find? n | throwError "CLOSURE-CONTROL-PROOF FAIL: {n} not found"
  if ci.type.getUsedConstants.contains ``ProvedCore.run then
    throwError "CLOSURE-CONTROL-PROOF FAIL: the statement names ProvedCore.run"
  let said ← try checkClosure n; pure "nothing" catch e => e.toMessageData.toString
  unless said == s!"CLOSURE FAIL {n}: uses ProvedCore.run" do
    throwError "CLOSURE-CONTROL-PROOF FAIL: the check said {said}"
  IO.println s!"CLOSURE-CONTROL-PROOF ok: {n}, whose proof alone names ProvedCore.run, is refused"

end KernelAcceptanceLinkTests
