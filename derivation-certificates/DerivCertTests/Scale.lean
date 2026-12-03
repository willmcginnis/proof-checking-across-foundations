import DerivCert

/-!
# DerivCertTests.Scale (derivation-certificates)

The negative control at scale (at the size of the real library): the generated
`lib` with one step of one large entry corrupted is rejected by `check`, by kernel evaluation.
The entry is ✱2·15 (index 27, 103 lines, the largest); the step is line 49, a `lem` of entry 12
whose substitution's first formula is wrapped in a `.neg`. That the index and the line are the
ones meant is checked here too, by kernel evaluation. The must-fail file
`MustFail/ScaleCorrupt.lean` asserts `check scaleBad = true` and must not compile; its twin
(`MustFail/ScaleCorruptTwin.lean`, the identity in place of the corruption) must.
-/

namespace DerivCertTests
open DerivCert

/-- Apply `g` to the `n`-th element (0-based); the list unchanged past the end. -/
def mapAt {β : Type} : Nat → (β → β) → List β → List β
  | _, _, [] => []
  | 0, g, a :: l => g a :: l
  | n + 1, g, a :: l => a :: mapAt n g l

/-- Wrap the first formula of a list in `.neg`. -/
def negHead : List (Formula Nat) → List (Formula Nat)
  | [] => []
  | f :: l => .neg f :: l

/-- Corrupt a step: a `lem`'s substitution gets its first formula negated; an axiom instance
gets its first formula negated; `mp` and `hyp` swap or shift their indices. -/
def corruptStep : Step → Step
  | .taut p => .taut (.neg p)
  | .add p q => .add (.neg p) q
  | .perm p q => .perm (.neg p) q
  | .assoc p q r => .assoc (.neg p) q r
  | .sum p q r => .sum (.neg p) q r
  | .mp i j => .mp j i
  | .hyp k => .hyp (k + 1)
  | .lem k σ prems => .lem k (negHead σ) prems

/-- `true` iff the step is a `lem` with a non-empty substitution. -/
def isLemWithSigma : Step → Bool
  | .taut _ => false
  | .add _ _ => false
  | .perm _ _ => false
  | .assoc _ _ _ => false
  | .sum _ _ _ => false
  | .mp _ _ => false
  | .hyp _ => false
  | .lem _ σ _ => match σ with
    | [] => false
    | _ :: _ => true

def scaleEntry : Nat := 27
def scaleLine : Nat := 49

/-- The real library with line `scaleLine` of entry `scaleEntry` corrupted. -/
def scaleBad : List Entry :=
  mapAt scaleEntry (fun e => { e with steps := mapAt scaleLine corruptStep e.steps }) lib

/-- The entry corrupted is ✱2·15 and has 103 lines; line 49 is a `lem` with a substitution. -/
theorem scale_target :
    (optBind (lookup lib scaleEntry) (fun e => some (e.name, e.steps.length,
      boolOf (lookup e.steps scaleLine) isLemWithSigma))) = some ("PM.t2_15", 103, true) := by
  decide +kernel

/-- The corrupted library has as many entries as the real one. -/
theorem scaleBad_length : scaleBad.length = 193 := by decide +kernel

/-- The corrupted library is rejected. -/
theorem scaleBad_check : check scaleBad = false := by decide +kernel

end DerivCertTests
