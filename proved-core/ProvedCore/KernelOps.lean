/-
SPDX-License-Identifier: MIT OR Apache-2.0
New beside proved-core 0.14.4 (2026-12-24; since 0.16.0 `verify` asks `operationsCompute` after a yes and prints a line on it): in a file with a yes of `verifyBytes` for which `operationsCompute` is true,
each of the fourteen operations that Lean's kernel computes by name gives, if the file declares it, by con-leche's rules the value of Lean's function of that name.
-/
import ProvedCore.VerifyBytes
import ProvedCore.ExportFileInj
import ProvedCore.Numbers.Pieces.All
import ProvedCore.Numbers.Pieces.Check

/-!
# The kernel's arithmetic, and the file's own definitions

Lean's kernel computes fourteen operations on numbers by itself, `Nat.add` to `Nat.shiftRight`: at two numbers it uses its own arithmetic, not the file's definition (KernelNames.lean). A yes of `verifyBytes` asks that each of them that
the file declares is Lean's own (`LeansOwn`, KernelNames.lean). This file is about the definitions: **an operation whose stored terms are those of Numbers/Stored.lean and Numbers/Pieces/Stored.lean gives, by con-leche's rules and for
all numbers, the value of Lean's function of that name.**

* `Operations env declared` is the statement, for each of the fourteen that is declared: operands that reduce to numbers, a result that reduces to a number, or to `Bool.true` or `Bool.false`. So it composes: an operand may be another
  operation, and a recursor of the environment has at the result the reduction of its major premise that it needs.
* `Arithmetic env declared t n`: the term `t`, made of numbers, `Nat.succ` and declared operations, has the value `n`. `Operations.arithmetic` is what `Operations` says of these, for a reader who does not want to know `IsNum`: two of
  them with one value are definitionally equal.
* `Operations.atNumbers`: the same of one operation at two numbers as they are written, up to definitional equality alone.
* `operations?` finds out whether an environment stores those terms, and gives the proof.
* `verifyBytes_operations` is the theorem about a file: with a yes by con-leche's rules (`verifyBytes_operationsEta`, WidestCover.lean, has the other kind), and `operationsCompute` true, `Operations` holds of the declarations that the file says.

**Why a test.** Our proofs ask for exact stored terms, and `LeansOwn` alone does not fix them. It says that the file declares what the records of Lean's library say; for a projection `s.k` those leave the levels, the motive, the
parameters and the types of the binders of the recursor open (`TermSays.proj`, ExportFile.lean), and `Nat.brecOn`, `HDiv.hDiv` and others have a projection in them. So the hypotheses are found by a separate test. Whether a yes alone,
which also says that the declarations are accepted, gives `Operations` is open; we think it probably does: a motive is carried along and never computed with. Our reader writes one fixed term for a projection, so the test finds it in what it reads
(ProvedCoreTests/Numbers/PiecesTests.lean: both libraries, each operation with nothing but what it is made of, and with another motive in `Nat.brecOn`, where it says no).

**What it does not speak of**: docs/progress.md of this repository, "The arithmetic of Lean's kernel".
-/

namespace ProvedCore

open Fragment
open Numbers (Look IsNum LeansVersion)

/-! ## The operations -/

/-- The twelve operations of Lean's kernel that give a number. -/
inductive NumberOp
  | add | sub | mul | pow | gcd | mod | div | land | lor | xor | shiftLeft | shiftRight
  deriving DecidableEq

def NumberOp.name : NumberOp → Name
  | .add => "Nat.add" | .sub => "Nat.sub" | .mul => "Nat.mul" | .pow => "Nat.pow" | .gcd => "Nat.gcd" | .mod => "Nat.mod" | .div => "Nat.div"
  | .land => "Nat.land" | .lor => "Nat.lor" | .xor => "Nat.xor" | .shiftLeft => "Nat.shiftLeft" | .shiftRight => "Nat.shiftRight"

/-- Lean's function of that name. -/
def NumberOp.fn : NumberOp → Nat → Nat → Nat
  | .add => Nat.add | .sub => Nat.sub | .mul => Nat.mul | .pow => Nat.pow | .gcd => Nat.gcd | .mod => Nat.mod | .div => Nat.div
  | .land => Nat.land | .lor => Nat.lor | .xor => Nat.xor | .shiftLeft => Nat.shiftLeft | .shiftRight => Nat.shiftRight

/-- The two that give a truth value. -/
inductive TruthOp
  | beq | ble
  deriving DecidableEq

def TruthOp.name : TruthOp → Name
  | .beq => "Nat.beq" | .ble => "Nat.ble"

/-- Lean's function of that name. -/
def TruthOp.fn : TruthOp → Nat → Nat → Bool
  | .beq => Nat.beq | .ble => Nat.ble

/-- With `Bool.true`, `Nat.zero` and `Nat.succ` these are all of `kernelNames`. -/
theorem kernelNames_all : ∀ c ∈ kernelNames, c = "Bool.true" ∨ c = "Nat.zero" ∨ c = "Nat.succ" ∨ (∃ op : NumberOp, op.name = c) ∨ ∃ op : TruthOp, op.name = c := by
  intro c hc
  simp only [kernelNames, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl ⟨.add, h.symm⟩)))
  · exact .inr (.inr (.inr (.inl ⟨.sub, h.symm⟩)))
  · exact .inr (.inr (.inr (.inl ⟨.mul, h.symm⟩)))
  · exact .inr (.inr (.inr (.inl ⟨.pow, h.symm⟩)))
  · exact .inr (.inr (.inr (.inl ⟨.gcd, h.symm⟩)))
  · exact .inr (.inr (.inr (.inl ⟨.mod, h.symm⟩)))
  · exact .inr (.inr (.inr (.inl ⟨.div, h.symm⟩)))
  · exact .inr (.inr (.inr (.inr ⟨.beq, h.symm⟩)))
  · exact .inr (.inr (.inr (.inr ⟨.ble, h.symm⟩)))
  · exact .inr (.inr (.inr (.inl ⟨.land, h.symm⟩)))
  · exact .inr (.inr (.inr (.inl ⟨.lor, h.symm⟩)))
  · exact .inr (.inr (.inr (.inl ⟨.xor, h.symm⟩)))
  · exact .inr (.inr (.inr (.inl ⟨.shiftLeft, h.symm⟩)))
  · exact .inr (.inr (.inr (.inl ⟨.shiftRight, h.symm⟩)))

/-! ## The statement -/

/-- `c a b`. -/
abbrev opTerm (c : Name) (a b : Expr) : Expr := .app (.app (.const c []) a) b

/-- `Bool.true` or `Bool.false`. -/
abbrev truthTerm (v : Bool) : Expr := .const (if v then "Bool.true" else "Bool.false") []

/-- **Each of the fourteen operations that is among `declared` gives, by con-leche's rules and in every context, the value of Lean's function of its name.** `IsNum env Γ t n` (Numbers/Ops.lean) says that `t` stands for the number `n`:
it head-reduces to `Nat.succ` of a term that does so in turn, `n` times, and then to `Nat.zero`. `DerRed` is head reduction by con-leche's rules (by the core's, with the switch off: those are con-leche's, `DerRed.to_fragment`). -/
structure Operations (env : Env) (declared : List Name) : Prop where
  number : ∀ op : NumberOp, op.name ∈ declared → ∀ {Γ : List Expr} {a b : Expr} {m n : Nat},
    IsNum env Γ a m → IsNum env Γ b n → IsNum env Γ (opTerm op.name a b) (op.fn m n)
  truth : ∀ op : TruthOp, op.name ∈ declared → ∀ {Γ : List Expr} {a b : Expr} {m n : Nat},
    IsNum env Γ a m → IsNum env Γ b n → DerRed env Γ (opTerm op.name a b) (truthTerm (op.fn m n))

/-! ## The same, of terms as they are written -/

/-- **The term `t` is the number `n`, written** in one of two ways: `Nat.succ` applied `n` times to `Nat.zero`, which is what Lean's kernel takes the number `n` of a file for; or the term that stands in the checked declarations for the
number `n` of a file (`natLitTerm`), which above 256 is written with `Nat.add` and `Nat.mul`, so that there the environment has to store the terms of Stored.lean for these (`LeansArithmetic`; a yes asks this of every file with such a
number). -/
inductive IsNumeral (env : Env) : Expr → Nat → Prop
  | chain (n : Nat) : IsNumeral env (natSuccChain n) n
  | written (n : Nat) (h : n ≤ natLitSmall ∨ LeansArithmetic env) : IsNumeral env (natLitTerm n) n

/-- **The term `t` is made of written numbers, `Nat.succ` and declared operations, and its value is `n`**, worked out with Lean's functions. -/
inductive Arithmetic (env : Env) (declared : List Name) : Expr → Nat → Prop
  | numeral {t : Expr} {n : Nat} : IsNumeral env t n → Arithmetic env declared t n
  | succ {t : Expr} {n : Nat} : Arithmetic env declared t n → Arithmetic env declared (.app (.const "Nat.succ" []) t) (n + 1)
  | op (op : NumberOp) {a b : Expr} {m n : Nat} : op.name ∈ declared → Arithmetic env declared a m → Arithmetic env declared b n → Arithmetic env declared (opTerm op.name a b) (op.fn m n)

/-- A written number stands for that number. -/
theorem IsNumeral.isNum {env : Env} {t : Expr} {n : Nat} (h : IsNumeral env t n) (Γ : List Expr) : IsNum env Γ t n := by
  cases h with
  | chain => rw [← succChain_eq]; exact Numbers.succChain_num n
  | written _ h =>
    rcases h with h | h
    · rw [natLitTerm_small h, ← succChain_eq]; exact Numbers.succChain_num n
    · rw [← numLit_eq]; exact Numbers.numLit_num h.mul n

variable {env : Env} {declared : List Name}

/-- An arithmetic term stands for its value: it reduces to it, layer by layer. -/
theorem Operations.isNum (H : Operations env declared) {t : Expr} {n : Nat} (h : Arithmetic env declared t n) (Γ : List Expr) : IsNum env Γ t n := by
  induction h with
  | numeral h => exact h.isNum Γ
  | succ _ ih => exact .succ .refl ih
  | op op hd _ _ iha ihb => exact H.number op hd iha ihb

/-- **Two arithmetic terms with one value are definitionally equal by con-leche's rules**, in every context. So each is equal to every written form of its value, and `Nat.add (Nat.add 1 2) 3` to `6`. -/
theorem Operations.arithmetic (H : Operations env declared) {t t' : Expr} {n : Nat} (h : Arithmetic env declared t n) (h' : Arithmetic env declared t' n) (Γ : List Expr) : DerEq env Γ t t' :=
  (H.isNum h Γ).defEq (H.isNum h' Γ)

/-- **`Nat.beq` or `Nat.ble`, declared, at two arithmetic terms, reduces to `Bool.true` or `Bool.false`**, as Lean's function says of their values. -/
theorem Operations.decides (H : Operations env declared) (op : TruthOp) (hd : op.name ∈ declared) {a b : Expr} {m n : Nat} (ha : Arithmetic env declared a m) (hb : Arithmetic env declared b n) (Γ : List Expr) :
    DerRed env Γ (opTerm op.name a b) (truthTerm (op.fn m n)) :=
  H.truth op hd (H.isNum ha Γ) (H.isNum hb Γ)

/-- **One operation at two written numbers**, up to definitional equality: weaker than `Operations`, since con-leche's definitional equality has no rule of transitivity and a recursor asks for a reduction. -/
structure OperationsAtNumbers (env : Env) (declared : List Name) : Prop where
  number : ∀ op : NumberOp, op.name ∈ declared → ∀ (Γ : List Expr) (m n : Nat) (a b c : Expr), IsNumeral env a m → IsNumeral env b n → IsNumeral env c (op.fn m n) →
    DerEq env Γ (.app (.app (.const op.name []) a) b) c
  truth : ∀ op : TruthOp, op.name ∈ declared → ∀ (Γ : List Expr) (m n : Nat) (a b : Expr), IsNumeral env a m → IsNumeral env b n →
    DerEq env Γ (.app (.app (.const op.name []) a) b) (.const (if op.fn m n then "Bool.true" else "Bool.false") [])

theorem Operations.atNumbers (H : Operations env declared) : OperationsAtNumbers env declared where
  number op hd Γ _ _ _ _ _ ha hb hc := H.arithmetic (.op op hd (.numeral ha) (.numeral hb)) (.numeral hc) Γ
  truth op hd Γ _ _ _ _ ha hb := .redL (H.decides op hd (.numeral ha) (.numeral hb) Γ) fun _ => .refl

/-! ## The test, with the proof -/

/-- What the proof of an operation gives. -/
def Computes (env : Env) (op : NumberOp) : Prop :=
  ∀ {Γ : List Expr} {a b : Expr} {m n : Nat}, IsNum env Γ a m → IsNum env Γ b n → IsNum env Γ (opTerm op.name a b) (op.fn m n)

def Decides (env : Env) (op : TruthOp) : Prop :=
  ∀ {Γ : List Expr} {a b : Expr} {m n : Nat}, IsNum env Γ a m → IsNum env Γ b n → DerRed env Γ (opTerm op.name a b) (truthTerm (op.fn m n))

/-- A test for the one version of Lean's library, and then for the other. -/
def either {P : Prop} (f : LeansVersion → Option (PLift P)) : Option (PLift P) := f .v4_34_1 <|> f .v4_36_0

/-- Does the environment store what the proof of this operation reads? -/
def computes? {env : Env} (look : Look env) : (op : NumberOp) → Option (PLift (Computes env op))
  | .add => (Numbers.NumEnv.check look).add.map fun ⟨h⟩ => ⟨Numbers.add_num h⟩
  | .sub => (Numbers.NumEnv.check look).sub.map fun ⟨h⟩ => ⟨Numbers.sub_num h⟩
  | .mul => (Numbers.NumEnv.check look).mul.map fun ⟨h⟩ => ⟨Numbers.mul_num h⟩
  | .pow => (Numbers.NumEnv.check look).pow.map fun ⟨h⟩ => ⟨Numbers.pow_num h⟩
  | .gcd => either fun w => (Numbers.gcdOk? look w).map fun ⟨h⟩ => ⟨Numbers.natGcd_num h⟩
  | .mod => either fun w => (Numbers.modOk? look w).map fun ⟨h⟩ => ⟨Numbers.natMod_num h⟩
  | .div => either fun w => (Numbers.divOk? look w).map fun ⟨h⟩ => ⟨Numbers.natDiv_num h⟩
  | .land => either fun w => (Numbers.landOk? look w).map fun ⟨h⟩ => ⟨Numbers.natLand_num h⟩
  | .lor => either fun w => (Numbers.lorOk? look w).map fun ⟨h⟩ => ⟨Numbers.natLor_num h⟩
  | .xor => either fun w => (Numbers.xorOk? look w).map fun ⟨h⟩ => ⟨Numbers.natXor_num h⟩
  | .shiftLeft => (Numbers.shiftLeftOk? look).map fun ⟨h⟩ => ⟨Numbers.natShiftLeft_num h⟩
  | .shiftRight => either fun w => (Numbers.shiftRightOk? look w).map fun ⟨h⟩ => ⟨Numbers.natShiftRight_num h⟩

def decides? {env : Env} (look : Look env) : (op : TruthOp) → Option (PLift (Decides env op))
  | .beq => (Numbers.NumEnv.check look).beq.map fun ⟨h⟩ => ⟨Numbers.beq_red h⟩
  | .ble => (Numbers.NumEnv.check look).ble.map fun ⟨h⟩ => ⟨Numbers.ble_red h⟩

def NumberOp.all : List NumberOp := [.add, .sub, .mul, .pow, .gcd, .mod, .div, .land, .lor, .xor, .shiftLeft, .shiftRight]
def TruthOp.all : List TruthOp := [.beq, .ble]
theorem NumberOp.mem_all (op : NumberOp) : op ∈ NumberOp.all := by cases op <;> simp [NumberOp.all]
theorem TruthOp.mem_all (op : TruthOp) : op ∈ TruthOp.all := by cases op <;> simp [TruthOp.all]

/-- What is asked only when `c` is declared. -/
def ifDeclared (declared : List Name) (c : Name) {P : Prop} (test : Unit → Option (PLift P)) : Option (PLift (c ∈ declared → P)) :=
  if h : c ∈ declared then (test ()).map fun ⟨p⟩ => ⟨fun _ => p⟩ else some ⟨fun hc => absurd hc h⟩

/-- **The test.** -/
def operations? (env : Env) (declared : List Name) : Option (PLift (Operations env declared)) := do
  let ⟨h1⟩ ← allOf (P := fun op : NumberOp => op.name ∈ declared → Computes env op) (fun op => ifDeclared declared op.name fun _ => computes? (lookIn env) op) NumberOp.all
  let ⟨h2⟩ ← allOf (P := fun op : TruthOp => op.name ∈ declared → Decides env op) (fun op => ifDeclared declared op.name fun _ => decides? (lookIn env) op) TruthOp.all
  pure ⟨⟨fun op hd => h1 op op.mem_all hd, fun op hd => h2 op op.mem_all hd⟩⟩

/-! ## Of a file -/

/-- The test on the declarations that `verifyBytes` read. -/
def operationsCompute (c : BytesCheck) : Bool :=
  match c.read with
  | .ok r => match r.recs? with
    | some recs => (operations? (envOf recs.1) (recs.1.flatMap Rec.declares)).isSome
    | none => false
  | .error _ => false

/-- **The operations of a file with a yes.** The yes says that `f`, the one file with these bytes, says the declarations `recs`, that these are accepted, and that each constant of `kernelNames` that they declare is Lean's own (`LeansOwn`).
If the test `operationsCompute` says yes too, then each of the fourteen operations that the file declares gives, by con-leche's rules, for all numbers and in the environment of the file's own declarations, the value of Lean's function of
its name (`Operations`; `Operations.arithmetic` and `Operations.decides` say it of whole terms); and every number of the file is one of the written numbers that these speak of.

**The environment meant is `envOf recs`, in which every definition has its value, an opaque constant of the file too.** So with `opaque c : Nat := 5` the theorem gives `Nat.add c 1` the value 6, by unfolding `c`, which neither Lean nor the check of the file does.
Where the values of the opaque constants are hidden, as they were in the check, `verifyBytes_operations_hidden` says it of the operations, with a test of its own, and nothing of the file's numbers.

(Until 0.17.0 the fourth part said that `checkDecls` answers `N`; `verifyBytes_operations_noneOpaque` still says it, of a file without opaque constants.) -/
theorem verifyBytes_operations {bytes : ByteArray} {budget N : Nat} (h : (verifyBytes bytes budget).bound? = some N) (ht : operationsCompute (verifyBytes bytes budget) = true) :
    ∃ (f : ExportFile.File) (recs : List Rec), f.bytes = bytes ∧ (∀ g : ExportFile.File, g.bytes = bytes → g = f) ∧ f.Says recs ∧ Accepted recs N ∧
      (∀ c ∈ kernelNames, c ∈ recs.flatMap Rec.declares → LeansOwn recs c) ∧
      Operations (envOf recs) (recs.flatMap Rec.declares) ∧
      ∀ i n : Nat, f.tables.terms[i]? = some (ExportFile.TermRec.natVal n) → f.tables.TermSays i (natLitTerm n) ∧ IsNumeral (envOf recs) (natLitTerm n) n := by
  obtain ⟨r, recs, h1, h2, h3, -, ⟨h5, -⟩, h6⟩ := verifyBytes_read h
  simp only [operationsCompute, h1, h2] at ht
  obtain ⟨⟨hops⟩, -⟩ := Option.isSome_iff_exists.1 ht
  refine ⟨r.file, recs.1, h3, fun g hg => ExportFile.File.bytes_injective (hg.trans h3.symm), recs.2, (checkHiding_accepted h6).1, h5.names, hops, fun i n hi => ⟨.natVal hi, .written n ?_⟩⟩
  by_cases hn : natLitSmall < n
  · exact .inr (h5.big i _ hi (by simpa [ExportFile.TermRec.big] using hn))
  · exact .inl (Nat.not_lt.1 hn)

/-- (0.18.0) **As it was stated until 0.17.0, for a file without an opaque constant**: there our function `checkDecls` itself answers `N` for the declarations. `verifyBytes_operations` alone no longer says that; it says `Accepted recs N`, which is what that answer means (`checkDecls_accepted`). For a file with opaque constants
the check is another function (`checkHiding`), and `checkDecls`, which hides nothing, may answer otherwise. -/
theorem verifyBytes_operations_noneOpaque {bytes : ByteArray} {budget N : Nat} (h : (verifyBytes bytes budget).bound? = some N) (ht : operationsCompute (verifyBytes bytes budget) = true)
    (hn : ∀ g : ExportFile.File, g.bytes = bytes → ∀ n, ¬ g.tables.IsOpaque n) :
    ∃ (f : ExportFile.File) (recs : List Rec), f.bytes = bytes ∧ (∀ g : ExportFile.File, g.bytes = bytes → g = f) ∧ f.Says recs ∧ (checkDecls recs budget).bound? = some N ∧
      (∀ c ∈ kernelNames, c ∈ recs.flatMap Rec.declares → LeansOwn recs c) ∧
      Operations (envOf recs) (recs.flatMap Rec.declares) ∧
      ∀ i n : Nat, f.tables.terms[i]? = some (ExportFile.TermRec.natVal n) → f.tables.TermSays i (natLitTerm n) ∧ IsNumeral (envOf recs) (natLitTerm n) n := by
  obtain ⟨r, recs, h1, h2, h3, -, ⟨h5, -⟩, h6⟩ := verifyBytes_read h
  have he : r.hidden.1.isEmpty = true := by
    refine Std.HashSet.isEmpty_iff_forall_contains.2 fun n => ?_
    exact Bool.eq_false_iff.2 fun hc => hn r.file h3 n ((r.hidden.2 n).1 hc)
  unfold checkHiding at h6
  rw [ite_eq_left he] at h6
  simp only [operationsCompute, h1, h2] at ht
  obtain ⟨⟨hops⟩, -⟩ := Option.isSome_iff_exists.1 ht
  refine ⟨r.file, recs.1, h3, fun g hg => ExportFile.File.bytes_injective (hg.trans h3.symm), recs.2, h6, h5.names, hops, fun i n hi => ⟨.natVal hi, .written n ?_⟩⟩
  by_cases hn : natLitSmall < n
  · exact .inr (h5.big i _ hi (by simpa [ExportFile.TermRec.big] using hn))
  · exact .inl (Nat.not_lt.1 hn)

/-- (0.18.0) The same test where the values of the file's opaque constants are hidden, as they were in the check. For a file without them the environment is `envOf recs`. -/
def operationsComputeHidden (c : BytesCheck) : Bool :=
  match c.read with
  | .ok r => match r.recs? with
    | some recs => (operations? (hiddenEnv (fun n => r.hidden.1.contains n) recs.1) (recs.1.flatMap Rec.declares)).isSome
    | none => false
  | .error _ => false

/-- **The operations of a file with a yes of either kind, the values of its opaque constants hidden**: `Operations` for the environment in which each constant that the file declares opaque is a name with a type and has no value. It is a theorem beside `verifyBytes_operations`, with a test of its own; `verify` does not run
that test (`numbers-pieces-tests` does). Of the numbers of the file it says nothing. -/
theorem verifyBytes_operations_hidden {bytes : ByteArray} {budget N : Nat} (h : (verifyBytes bytes budget).bound? = some N ∨ (verifyBytes bytes budget).boundEta? = some N)
    (ht : operationsComputeHidden (verifyBytes bytes budget) = true) :
    ∃ (f : ExportFile.File) (recs : List Rec) (H : Name → Bool), f.bytes = bytes ∧ (∀ g : ExportFile.File, g.bytes = bytes → g = f) ∧ f.Says recs ∧ (∀ n, H n = true ↔ f.tables.IsOpaque n) ∧
      Operations (hiddenEnv H recs) (recs.flatMap Rec.declares) := by
  have h' : ∃ r recs, (verifyBytes bytes budget).read = .ok r ∧ r.recs? = some recs ∧ r.file.bytes = bytes := by
    rcases h with h | h
    · obtain ⟨r, recs, h1, h2, h3, -⟩ := verifyBytes_read h; exact ⟨r, recs, h1, h2, h3⟩
    · obtain ⟨r, recs, h1, h2, h3, -⟩ := verifyBytes_readHE h; exact ⟨r, recs, h1, h2, h3⟩
  obtain ⟨r, recs, h1, h2, h3⟩ := h'
  simp only [operationsComputeHidden, h1, h2] at ht
  obtain ⟨⟨hops⟩, -⟩ := Option.isSome_iff_exists.1 ht
  exact ⟨r.file, recs.1, _, h3, fun g hg => ExportFile.File.bytes_injective (hg.trans h3.symm), recs.2, r.hidden.2, hops⟩

end ProvedCore
