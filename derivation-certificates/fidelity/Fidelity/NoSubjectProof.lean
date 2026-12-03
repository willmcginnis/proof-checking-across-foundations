import Fidelity

/-!
# Fidelity/NoSubjectProof.lean (derivation-certificates-fidelity)

The no-subject-proof gate on the real re-derivations. Not in any
library: run with `lake env lean` after
`lake build`. It fails (an error, non-zero exit) unless every check of `Fidelity.Gate.gate`
holds; the checks are listed in Fidelity/NoSubjectGate.lean. In short: the module
`Fidelity.Rederive` declares exactly 195 theorems, all named `Fidelity.<X>`, and the names `<X>`
are exactly the roots list `roots-star1-5-no-hy-195.txt` (the names of the subject's 195
theorems); each has
the very type of `<X>`; the transitive closure of the constants they reach holds no root and no
forbidden subject constant (a theorem, or since 0.2.1 any constant whose type is a proposition
other than the constructors and recursor of `PM.Thm`); since 0.2.1 each goes through its own
closed theorem (`DerivCert.Closed.<X>`, or `DerivCert.deriv_dist` / `DerivCert.deriv_self_ctx`
for the two context-general ones); and the in-environment controls hold.

0.2.1: the decision code moved to Fidelity.NoSubjectGate, so
the same entry point also runs, and must fail, on FidelityTests/MustFail/GateBadRederive.lean.

The positive controls with deliberately bad theorems are FidelityTests/NoSubjectControl.lean.
Lines for the script start with `NOSUBJ`.
-/

open Lean Elab Command Fidelity.Walk Fidelity.Gate

run_cmd do
  let env ← getEnv
  let file ← getFileName
  let dir := (System.FilePath.mk file).parent.getD "."
  let roots ← readRoots (dir / ".." / "roots-star1-5-no-hy-195.txt")
  let (pairs, pre) ← match rederivedOfModule env `Fidelity.Rederive with
    | .ok p => pure p
    | .error e => throwError "NOSUBJ cannot list Fidelity.Rederive: {e}"
  gate pairs pre roots
