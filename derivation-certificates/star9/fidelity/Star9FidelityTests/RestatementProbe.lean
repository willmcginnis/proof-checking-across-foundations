import Star9Fidelity.Link
import Star9Fidelity.Gate
import PM.Found9.Star9_31Printed

/-!
# Star9FidelityTests/RestatementProbe.lean (star9-certificates-fidelity)

Two hand restatements in the shape the generator writes: does the kernel
accept `Thm9 S Reading.printed (den ρ noEnv goal)` as the subject's declared statement at
`Reading.printed`? Not in any library: run by the script with `lake env lean`.

- ✱9·33 (`PM.F9.f9_33`, letters φ q x, context [0]) through a closed `Deriv9` fact derived by
  hand here (✱1·3, ✱9·1, ✱9·12).
- ✱9·31 (`PM.F9.f9_31_printed`, no reading binder) through a `Deriv9` fact taken as a hypothesis:
  the defeq question is the same; its certificate is the core's business.
-/

open PM PM.F9 Star9Cert Star9Fidelity

namespace Star9FidelityProbe

/-- ✱9·33's goal, `q ⊃ : (∃x) . φx . ∨ . q`, in `Fm` (q = `lt 0`, φ = `ap 0`). -/
theorem closed_f9_33 :
    Deriv9 [0] (Fm.imp (.el (.lt 0)) (Fm.or (.ex (.el (.ap 0 (.bv 0)))) (.el (.lt 0)))) :=
  Deriv9.mp (p := .el (Mx.imp (.lt 0) (.or (.ap 0 (.fv 0)) (.lt 0))))
    (Deriv9.add (.ap 0 (.fv 0)) (.lt 0))
    (Deriv9.ex1 (.el (Mx.imp (.lt 0) (.or (.ap 0 (.bv 0)) (.lt 0)))) 0 rfl (List.Mem.head _))

/-- ✱9·31's goal, `(∃x) . φx . ∨ . (∃x) . φx : ⊃ . (∃x) . φx`, in `Fm`. -/
def goal31 : Fm :=
  Fm.imp (Fm.or (.ex (.el (.ap 0 (.bv 0)))) (.ex (.el (.ap 0 (.bv 0))))) (.ex (.el (.ap 0 (.bv 0))))

theorem probe_f9_33 {V : Ty → Type} {S : Sys V} {τ : Ty} :
    type_of% (@_root_.PM.F9.f9_33 V S Reading.printed τ) :=
  fun φ q x => Star9Fidelity.link S (Star9Fidelity.Rho.ofLists [q] [φ] [x]) closed_f9_33 rfl

theorem probe_f9_31_printed {V : Ty → Type} {S : Sys V} {τ : Ty} (h : Deriv9 [] goal31) :
    type_of% (@_root_.PM.F9.f9_31_printed V S τ) :=
  fun φ => Star9Fidelity.link S (Star9Fidelity.Rho.ofLists [] [φ] []) h rfl

end Star9FidelityProbe

#print axioms Star9FidelityProbe.closed_f9_33
#print axioms Star9FidelityProbe.probe_f9_33
#print axioms Star9FidelityProbe.probe_f9_31_printed
#print axioms Star9Fidelity.link
#print axioms Star9Fidelity.peq_imp
#print axioms Star9Fidelity.peq_imp'
#print axioms Star9Fidelity.transport
#print axioms Star9Fidelity.liftDeriv
#print axioms Star9Fidelity.idEl
#print axioms Star9Fidelity.den_ren
#print axioms Star9Fidelity.den_neg
#print axioms Star9Fidelity.den_orElR
#print axioms Star9Fidelity.den_orR
#print axioms Star9Fidelity.den_or
#print axioms Star9Fidelity.den_imp
#print axioms Star9Fidelity.den_open
#print axioms Star9Fidelity.den_inst_val
#print axioms Star9Fidelity.den_inst_upd
#print axioms Star9Fidelity.PEq.orPrinted

/-! The gates on the ✱9·33 probe alone (gate (3)'s library count skipped: no library here). -/

/-- Control: a restatement through the subject's own theorem (must be caught by gate (2)). -/
theorem Star9FidelityProbe.bad_f9_2 {V : Ty → Type} {S : Sys V} {τ : Ty} :
    type_of% (@_root_.PM.F9.f9_2 V S Reading.printed τ) :=
  @_root_.PM.F9.f9_2 V S Reading.printed τ

open Lean Elab Command Star9Fidelity.Gate in
run_cmd do
  let cfg : Cfg := { names := #[`PM.F9.f9_33], closedOf := fun _ => `Star9FidelityProbe.closed_f9_33,
                     entries := none, badControl := some `Star9FidelityProbe.bad_f9_2 }
  gate cfg #[(`Star9FidelityProbe.probe_f9_33, `PM.F9.f9_33)] #[]
