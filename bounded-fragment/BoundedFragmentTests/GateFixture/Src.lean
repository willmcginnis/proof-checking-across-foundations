/-
SPDX-License-Identifier: Apache-2.0
Part of bounded-fragment. Test fixture of the patch gate (BoundedFragmentTests/PatchGate.lean),
untrusted: the "upstream" side, a miniature of con-leche's fragment in namespace `GateSrc` (its class fields adapted from con-leche's whitepaper/Fragment/Lib.lean and Univ.lean at 4d39834, Apache-2.0, a copy in bounded-fragment/LICENSE-con-leche; modified). Its target copy is
GateFixture/Tgt.lean; GateFixture/expected.txt says what the gate must print for the pair.
-/
import BoundedFragmentTests.GateFixture.SrcBase
set_option linter.unusedVariables false

namespace GateSrc

universe u

abbrev Name := String

/-- Judgment-like syntax (class-free): imported by the target, never copied. -/
inductive Level where
  | zero
  | succ (l : Level)
  | param (n : Name)

def Level.eval (φ : Name → Nat) : Level → Nat
  | .zero => 0
  | .succ l => Level.eval φ l + 1
  | .param n => φ n

/-- A judgment-like inductive. -/
inductive Infer : Level → Prop where
  | sort (u : Level) : Infer (.succ u)

structure Spec where
  nest : Option Nat

/-- A family's level (stand-in for upstream's `IndSpec.u₀`; class-free, imported by the target). -/
def Spec.u₀ (S : Spec) (ls : List Nat) : Nat := ls.length + (S.nest.getD 0)

inductive Decl where
  | ind (S : Spec)
  | defn (n : Nat)

/-- The class, with an unbounded chain law. -/
class SetLib (V : Type u) where
  Mem : V → V → Prop
  univ : Nat → V
  univ_mem_succ : ∀ n : Nat, Mem (univ n) (univ (n + 1))
  pt : V

class UnivLib (V : Type u) extends SetLib V where
  univ_trans : ∀ {n : Nat} {x y : V}, n ≠ 0 → Mem x y → Mem y (univ n) → Mem x (univ n)

open SetLib

variable {V : Type u}

def typeU [SetLib V] (n : Nat) : V := univ n

def mkUniv [SetLib V] : Nat → V := fun n => univ n

def pick [SetLib V] (x : V) : V := x

/-- (gate 0.5.0, the AUX check) A definition with a `match`: its value names the matcher
`GateSrc.pickB.match_1`, which the comparison maps by name to the target's `GateTgt.pickB.match_1`; the gate
compares the two matchers (AUX lines). Control Y swaps the pattern constructors in the target while the
alternatives' text stays the same. -/
def pickB [SetLib V] (b : Bool) (x y : V) : V := match b with | true => x | false => y

theorem typeU_mem [SetLib V] (n : Nat) : Mem (typeU (V := V) n) (typeU (n + 1)) := univ_mem_succ n

theorem sort_sound [SetLib V] (φ : Name → Nat) (u : Level) (h : Infer u) :
    Mem (univ (V := V) (Level.eval φ u)) (univ (Level.eval φ u + 1)) := univ_mem_succ _

theorem sort_sound2 [SetLib V] (φ : Name → Nat) (u : Level) :
    Mem (univ (V := V) (Level.eval φ u)) (univ (Level.eval φ u)) ∨ True := Or.inr trivial

theorem trans_mem [UnivLib V] {n : Nat} {x y : V} (hn : n ≠ 0) (hxy : Mem x y)
    (hy : Mem y (univ n)) : Mem x (univ n) := UnivLib.univ_trans hn hxy hy

/-- A law quantified over every valuation (restated with `adm` in the target). -/
def Law [SetLib V] (M : Name → List Nat → V) (c : Name) : Prop :=
  ∀ (φ : Name → Nat) (ls : List Level), Mem (M c (ls.map (Level.eval φ))) (univ 0)

/-- An `EnvModel`-like structure (gains `adm` in the target). -/
structure Model (V : Type u) [SetLib V] where
  M : Name → List Nat → V
  ok : ∀ c, Law M c

/-- A restated construction (the target's takes `adm` and a bound premise it uses only in a proof). -/
def Model.shift [SetLib V] (n : Nat) (m : Model V) : Model V := ⟨m.M, fun c => m.ok c⟩

theorem Model.shift_M [SetLib V] (n : Nat) (m : Model V) : (Model.shift n m).M = m.M := rfl

/-- A consumer of it. -/
def IsModel [SetLib V] (m : Model V) : Prop := ∀ c, Law m.M c

theorem model_exists [SetLib V] (ds : List Decl) (m : Model V) (h : IsModel m) : True := trivial

/-- Read at a family's level (the target adds `Spec.u₀ S ls ≤ bound`, shape `bound-family`). -/
theorem fam_mem [SetLib V] (S : Spec) (ls : List Nat) :
    Mem (univ (V := V) (Spec.u₀ S ls)) (univ (Spec.u₀ S ls)) ∨ True := Or.inr trivial

/-- The same at a compound argument (as `S.u₀ (S.lparams.map φ)` upstream). -/
theorem fam_map [SetLib V] (S : Spec) (φ : Name → Nat) (ls : List Level) :
    Mem (univ (V := V) (Spec.u₀ S (ls.map (Level.eval φ)))) (univ 0) ∨ True := Or.inr trivial

/-- A spec's sort (stand-in for upstream's `IndBase.sort`; class-free, imported by the target). -/
def Spec.sort (S : Spec) : Level := .param "s"

/-- Read at a spec's sort (gate 0.3.0: the target adds `Level.eval φ (Spec.sort S) ≤ bound`, shape
`bound-level`). -/
theorem sort_at [SetLib V] (S : Spec) (φ : Name → Nat) :
    Mem (univ (V := V) (Level.eval φ (Spec.sort S))) (univ 0) ∨ True := Or.inr trivial

/-- The same with `<` (shape `bound-level`). -/
theorem sort_at_lt [SetLib V] (S : Spec) (φ : Name → Nat) :
    Mem (univ (V := V) (Level.eval φ (Spec.sort S))) (univ 1) ∨ True := Or.inr trivial

/-- On a single block (gate 0.3.0: the target adds `S.nest = none`, shape `plain-block`). -/
theorem plain_at [SetLib V] (S : Spec) : Mem (univ (V := V) (Spec.u₀ S [])) (univ 0) ∨ True :=
  Or.inr trivial

/-- A constant's level parameters (stand-in for upstream's `ConstInfo`; class-free, imported). -/
structure CI where
  lparams : List Name

/-- A law at every level list (gate 0.3.0: the target adds `adm c ls` and, beside it,
`ls.length = ci.lparams.length`, shape `length`). -/
def LenLaw [SetLib V] (M : Name → List Nat → V) (c : Name) (ci : CI) : Prop :=
  ∀ ls : List Nat, Mem (M c ls) (univ 0)

/-- A restated predicate that gains a constant's name (gate 0.3.0: as upstream's `PropType`; the
target's reads `M c ls` under `adm c ls`, a restatement allowed by hash). -/
def PropT [SetLib V] (M : Name → List Nat → V) (ci : CI) : Prop :=
  ∀ ls : List Nat, Mem (M "x" ls) (univ ci.lparams.length)

/-- A use of it (the target passes `adm` and the name: erased by `erase` and `erase-name`). -/
theorem propT_use [SetLib V] (M : Name → List Nat → V) (c : Name) (ci : CI) (h : PropT M ci) :
    True := trivial

/-- Class-free: the target should reuse it, and copies it anyway (a WARN). -/
def classFree (n : Nat) : Nat := n + 1

/-- (gate 0.5.0, theorem namesakes) A class-free theorem with a THEOREM namesake of another statement
outside the target modules (GateFixture/TgtBelow.lean), as upstream's `Fragment.lookup_zip_map` (in a source
module) has `BoundedFragment.lookup_zip_map` in BoundedFragment/Census.lean: a shadow, not a copy, read
`DIFFERS … WARN` beside its `SHADOW … WARN`. Control Z: the namesake a definition (a FAIL). -/
theorem classFree_succ (n : Nat) : classFree n = n + 1 := rfl

/-- (gate 0.6.0) Read at an ordinary `Nat` maximum: the target adds
`max n m ≤ bound` (`Max.max` at `Nat`'s own instance, shape `bound`) and `Nat.max n m ≤ bound`. Control MX
adds, to `typeU_mem`, a `Max.max` premise at a made-up instance (`⟨fun _ _ => 1000⟩`): it must read DIFFERS. -/
theorem max_mem [SetLib V] (n m : Nat) :
    Mem (typeU (V := V) (max n m)) (typeU (Nat.max n m)) ∨ True := Or.inr trivial

/-- (gate 0.6.0) A miniature of upstream's `PropType.congr`: the target's
gains the implicit binders `adm` and `c` that the restated `PropT` needs (a dependent binder no pinned shape
covers, so it reads DIFFERS and is allowed by hash). Control PN specializes the copy to the name `"x"`
(no `{c}`): it then reads BOUNDED, so its pin must FAIL whatever it reads. -/
theorem PropT.congr [SetLib V] {M M' : Name → List Nat → V} {ci : CI} (h : M = M') (hp : PropT M ci) :
    PropT M' ci := h ▸ hp

/-- (gate 0.6.0) An ordinary definition whose name is spelled like one Lean
generates (`below`), with no inductive type behind it, and a class-dependent caller. Control GB negates the
copy's helper: the caller still reads IDENTICAL by the name mapping, so the helper must be compared. -/
def Flag.below (b : Bool) : Bool := b

def useBelow [SetLib V] (b : Bool) (x y : V) : V := if Flag.below b then x else y

/-- (gate 0.6.0, projections) A structure with two fields of one type, and a
reader. Control PJ swaps the copy's two fields: the constructor's and projections' types are unchanged, but
`(Two.mk true false).a` is not, so the field names are compared in constructor order. -/
structure Two (V : Type u) [SetLib V] where
  a : Bool
  b : Bool

def twoA [SetLib V] : Bool := (Two.mk (V := V) true false).a

/-- (gate 0.7.0) An ordinary public definition spelled like a generated one (`below`)
that no compared declaration names (class-dependent, so no CLASS-FREE-COPIED warning). Control GU negates the copy:
with no compared caller the AUX check never meets it, so the declaration loop must compare it. -/
def Unused.below [SetLib V] (b : Bool) (x : V) : Bool := b

/-- Dropped by name in dropped-allowed.txt. -/
theorem nestOnly [SetLib V] (n : Nat) : Mem (typeU (V := V) n) (typeU (n + 1)) := univ_mem_succ n

end GateSrc
