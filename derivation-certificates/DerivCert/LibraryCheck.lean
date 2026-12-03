import DerivCert.Library
import DerivCert.Sound

/-!
# DerivCert.LibraryCheck (derivation-certificates)

The library check: `check lib = true`, decided by the kernel (`decide +kernel`:
the kernel evaluates `check lib` itself; the elaborator does not, and no `Lean.ofReduceBool`
is involved), and so, by `check_sound`, every entry of the generated library is valid.

Also the schema/rule gate, as kernel-checked facts about `lib`: it has 193
entries; exactly 171 have no premises; the names of those with premises are exactly the 22 rules
of the subject, listed below by hand from `PM/Derived.lean` and `PM/Replay*.lean` at pin 6b95af9
(each named once, and each named entry present once).
-/

namespace DerivCert

/-- The library check, by kernel evaluation. -/
theorem lib_check : check lib = true := by decide +kernel

/-- Every entry of the library is valid, at every atom type. -/
theorem lib_valid {α : Type} : ∀ e ∈ lib, e.Valid α := check_sound lib_check

/-! ## The schema/rule gate -/

/-- `true` iff the entry has no premises. -/
def Entry.isSchema (e : Entry) : Bool :=
  match e.hyps with
  | [] => true
  | _ :: _ => false

/-- The number of entries with no premises. -/
def countSchemas : List Entry → Nat
  | [] => 0
  | e :: l => cond e.isSchema (countSchemas l + 1) (countSchemas l)

/-- The names of the entries with premises, in library order. -/
def ruleNames : List Entry → List String
  | [] => []
  | e :: l => cond e.isSchema (ruleNames l) (e.name :: ruleNames l)

/-- `s` occurs in the list. -/
def strMem (s : String) : List String → Bool
  | [] => false
  | t :: l => decide (s = t) || strMem s l

/-- Every element of the second list occurs in the first. -/
def strAllMem (m : List String) : List String → Bool
  | [] => true
  | s :: l => strMem s m && strAllMem m l

/-- No element occurs twice. -/
def strNodup : List String → Bool
  | [] => true
  | s :: l => !(strMem s l) && strNodup l

/-- The subject's 22 rules (theorems of the shape `Thm a → … → Thm c`, or `Pf [] a → Thm a`),
written by hand from the subject at pin 6b95af9, alphabetically. -/
def expectedRuleNames : List String :=
  ["PM.andE1h", "PM.andE2h", "PM.andIh", "PM.comm", "PM.iffIh", "PM.iffMph", "PM.iffMprh",
   "PM.iffSylAnt", "PM.iffSylCons", "PM.iffSymmh", "PM.iffTransh", "PM.kI", "PM.link1",
   "PM.link2", "PM.link3", "PM.ofPf", "PM.syl", "PM.sylAnt", "PM.sylCons", "PM.sylEnd",
   "PM.sylMid", "PM.sylUnder"]

theorem lib_length : lib.length = 193 := by decide +kernel

theorem ble_le : ∀ (n m : Nat), Nat.ble n m = true → n ≤ m
  | 0, m, _ => Nat.zero_le m
  | _ + 1, 0, h => absurd (h : false = true) ff_ne_tt
  | n + 1, m + 1, h => Nat.succ_le_succ (ble_le n m h)

/-- An index below 193 is an index of `lib` (used by the closed theorems as `lt_lib_length i rfl`:
the side condition is one `Nat.ble` on literals, where `by decide` on `i < lib.length` would
walk the list's spine and exceed the elaborator's recursion depth). -/
theorem lt_lib_length (i : Nat) (h : Nat.ble (i + 1) 193 = true) : i < lib.length :=
  Eq.mpr (congrArg (fun n => i < n) lib_length) (ble_le (i + 1) 193 h)

theorem lib_schema_count : countSchemas lib = 171 := by decide +kernel

theorem lib_rule_count : (ruleNames lib).length = 22 := by decide +kernel

theorem expectedRuleNames_length : expectedRuleNames.length = 22 := by decide +kernel

/-- The rule names are exactly the hand-written list: each is in the other, and neither names
anything twice (with the two counts above, the same 22 distinct names). -/
theorem lib_rule_names :
    (strAllMem (ruleNames lib) expectedRuleNames && strAllMem expectedRuleNames (ruleNames lib)
      && strNodup (ruleNames lib) && strNodup expectedRuleNames) = true := by decide +kernel

end DerivCert
