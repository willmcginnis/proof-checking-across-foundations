/-
SPDX-License-Identifier: Apache-2.0
Part of bounded-fragment. Test fixture of the patch gate, untrusted: the correct "target"
copy of GateFixture/Src.lean in namespace `GateTgt` (the twin). Its judgments (`Level`, `Infer`, `Decl`, `Spec`)
are imported, never copied; the class carries `bound` as a field; `Law`, `Model`, `IsModel` gain `adm` (Src.lean's con-leche-derived class fields, edited; Apache-2.0, bounded-fragment/LICENSE-con-leche).
The controls of this project's unpublished gate script are this file with ONE line replaced (the lines
marked `-- CTL:<key>`, edits in GateFixture/controls.tsv), so each differs from this twin by one defect.
-/
import BoundedFragmentTests.GateFixture.Src
import BoundedFragmentTests.GateFixture.TgtBelow -- CTL:below_import

set_option linter.unusedVariables false

namespace GateTgt

universe u

class SetLib (V : Type u) where
  bound : Nat
  Mem : V → V → Prop
  univ : Nat → V
  univ_mem_succ : ∀ n : Nat, n < bound → Mem (univ n) (univ (n + 1))
  pt : V

class UnivLib (V : Type u) extends SetLib V where
  univ_trans : ∀ {n : Nat} {x y : V}, n ≠ 0 → n ≤ bound → Mem x y → Mem y (univ n) → Mem x (univ n)

open SetLib

variable {V : Type u}

-- CTL:slot

def typeU [SetLib V] (n : Nat) : V := univ n

def mkUniv [SetLib V] : Nat → V := fun n => univ n -- CTL:mkUniv

def pick [SetLib V] (x : V) : V := x -- CTL:pick

def pickB [SetLib V] (b : Bool) (x y : V) : V := match b with | true => x | false => y -- CTL:matchB

theorem sort_sound [SetLib V] (φ : GateSrc.Name → Nat) (u : GateSrc.Level) (h : GateSrc.Infer u) (hu : GateSrc.Level.eval φ u < SetLib.bound (V := V)) : Mem (univ (V := V) (GateSrc.Level.eval φ u)) (univ (GateSrc.Level.eval φ u + 1)) := univ_mem_succ _ hu

/-- New, V-free: a `Below`-like premise (config `below-const`). -/
def BelowL (adm : GateSrc.Name → List Nat → Prop) (N : Nat) (φ : GateSrc.Name → Nat) (u : GateSrc.Level) : Prop := GateSrc.Level.eval φ u < N ∧ adm "x" [] -- CTL:below_def

/-- (gate 0.8.0) New: a `Below`-like predicate that is false of some closed terms (as `BoundedFragment.DeclBelow` is of
a `.hole`), config `below-const`. The twin has no premise of it; control IP adds one about a closed term. -/
def DeclBelowL (adm : GateSrc.Name → List Nat → Prop) (N : Nat) : GateSrc.Decl → Prop
  | .ind _ => N = N ∧ adm = adm
  | .defn _ => False

theorem sort_sound2 [SetLib V] (adm : GateSrc.Name → List Nat → Prop) (φ : GateSrc.Name → Nat) (u : GateSrc.Level) (hb : BelowL adm (SetLib.bound (V := V)) φ u) : Mem (univ (V := V) (GateSrc.Level.eval φ u)) (univ (GateSrc.Level.eval φ u)) ∨ True := Or.inr trivial -- CTL:sort_sound2

theorem trans_mem [UnivLib V] {n : Nat} {x y : V} (hn : n ≠ 0) (hb : n ≤ SetLib.bound (V := V)) (hxy : Mem x y) (hy : Mem y (univ n)) : Mem x (univ n) := UnivLib.univ_trans hn hb hxy hy

def Law [SetLib V] (adm : GateSrc.Name → List Nat → Prop) (M : GateSrc.Name → List Nat → V) (c : GateSrc.Name) : Prop := ∀ (φ : GateSrc.Name → Nat) (ls : List GateSrc.Level), adm c (ls.map (GateSrc.Level.eval φ)) → Mem (M c (ls.map (GateSrc.Level.eval φ))) (univ 0)

structure Model (V : Type u) [SetLib V] (adm : GateSrc.Name → List Nat → Prop) where
  M : GateSrc.Name → List Nat → V
  ok : ∀ c, Law adm M c

def Model.shift [SetLib V] (adm : GateSrc.Name → List Nat → Prop) (n : Nat) (m : Model V adm) (hn : n ≤ SetLib.bound (V := V)) : Model V adm := ⟨m.M, fun c => (And.intro (m.ok c) hn).left⟩

theorem Model.shift_M [SetLib V] (adm : GateSrc.Name → List Nat → Prop) (n : Nat) (m : Model V adm) (hn : n ≤ SetLib.bound (V := V)) : (Model.shift adm n m hn).M = m.M := rfl -- CTL:shift_M

def IsModel [SetLib V] (adm : GateSrc.Name → List Nat → Prop) (m : Model V adm) : Prop := ∀ c, Law adm m.M c -- CTL:IsModel

theorem model_exists [SetLib V] (ds : List GateSrc.Decl) (adm : GateSrc.Name → List Nat → Prop) (hplain : ∀ S, GateSrc.Decl.ind S ∈ ds → S.nest = none) (m : Model V adm) (h : IsModel adm m) : True := trivial -- CTL:model_exists

theorem fam_mem [SetLib V] (S : GateSrc.Spec) (ls : List Nat) (hbd : GateSrc.Spec.u₀ S ls ≤ SetLib.bound (V := V)) : Mem (univ (V := V) (GateSrc.Spec.u₀ S ls)) (univ (GateSrc.Spec.u₀ S ls)) ∨ True := Or.inr trivial -- CTL:fam_mem

theorem fam_map [SetLib V] (S : GateSrc.Spec) (φ : GateSrc.Name → Nat) (ls : List GateSrc.Level) (hbd : GateSrc.Spec.u₀ S (ls.map (GateSrc.Level.eval φ)) ≤ SetLib.bound (V := V)) : Mem (univ (V := V) (GateSrc.Spec.u₀ S (ls.map (GateSrc.Level.eval φ)))) (univ 0) ∨ True := Or.inr trivial

theorem sort_at [SetLib V] (S : GateSrc.Spec) (φ : GateSrc.Name → Nat) (hsort : GateSrc.Level.eval φ (GateSrc.Spec.sort S) ≤ SetLib.bound (V := V)) : Mem (univ (V := V) (GateSrc.Level.eval φ (GateSrc.Spec.sort S))) (univ 0) ∨ True := Or.inr trivial -- CTL:sort_at

theorem sort_at_lt [SetLib V] (S : GateSrc.Spec) (φ : GateSrc.Name → Nat) (hsort : GateSrc.Level.eval φ (GateSrc.Spec.sort S) < SetLib.bound (V := V)) : Mem (univ (V := V) (GateSrc.Level.eval φ (GateSrc.Spec.sort S))) (univ 1) ∨ True := Or.inr trivial

theorem plain_at [SetLib V] (S : GateSrc.Spec) (hpl : S.nest = none) : Mem (univ (V := V) (GateSrc.Spec.u₀ S [])) (univ 0) ∨ True := Or.inr trivial -- CTL:plain_at

def LenLaw [SetLib V] (adm : GateSrc.Name → List Nat → Prop) (M : GateSrc.Name → List Nat → V) (c : GateSrc.Name) (ci : GateSrc.CI) : Prop := ∀ ls : List Nat, ls.length = ci.lparams.length → adm c ls → Mem (M c ls) (univ 0) -- CTL:LenLaw

def PropT [SetLib V] (adm : GateSrc.Name → List Nat → Prop) (M : GateSrc.Name → List Nat → V) (c : GateSrc.Name) (ci : GateSrc.CI) : Prop := ∀ ls : List Nat, adm c ls → Mem (M c ls) (univ ci.lparams.length)

theorem propT_use [SetLib V] (adm : GateSrc.Name → List Nat → Prop) (M : GateSrc.Name → List Nat → V) (c : GateSrc.Name) (ci : GateSrc.CI) (h : PropT adm M c ci) : True := trivial -- CTL:propT_use

/-- (gate 0.4.0) New, and configured `pair GateTgt.LenLawAll GateSrc.LenLaw`: upstream's `LenLaw`, text
unchanged, under a new name (as `BoundedFragment.ModelOfAll` is upstream's `ModelOf`); must read
PAIR-IDENTICAL. Controls W (a changed body) and X (an `adm` binder and premise: equal only once deleted)
must read PAIR-DIFFERS. -/
def LenLawAll [SetLib V] (M : GateSrc.Name → List Nat → V) (c : GateSrc.Name) (ci : GateSrc.CI) : Prop := ∀ ls : List Nat, Mem (M c ls) (univ 0) -- CTL:pair_lenlaw

/-- (gate 0.4.0) New, and configured `pair GateTgt.evalAll GateSrc.Level.eval`: a recursive definition with
a match: its auxiliaries (`evalAll._f`, the matcher) are named after the new name, so the gate unfolds
them against `GateSrc.Level.eval`'s and compares their types and values. -/
def evalAll (φ : GateSrc.Name → Nat) : GateSrc.Level → Nat
  | .zero => 0
  | .succ l => evalAll φ l + 1
  | .param n => φ n

def classFree (n : Nat) : Nat := n + 1

/-- (gate 0.6.0) The copies of `max_mem`, `PropT.congr`, `Flag.below`,
`useBelow`, `Two` and `twoA` (controls MX, PN, GB, PJ). -/
theorem max_mem [SetLib V] (n m : Nat) (hm : max n m ≤ SetLib.bound (V := V)) (hm2 : Nat.max n m ≤ SetLib.bound (V := V)) : Mem (typeU (V := V) (max n m)) (typeU (Nat.max n m)) ∨ True := Or.inr trivial -- CTL:max_mem

theorem PropT.congr [SetLib V] {adm : GateSrc.Name → List Nat → Prop} {c : GateSrc.Name} {M M' : GateSrc.Name → List Nat → V} {ci : GateSrc.CI} (h : M = M') (hp : PropT adm M c ci) : PropT adm M' c ci := h ▸ hp -- CTL:propT_congr

def Flag.below (b : Bool) : Bool := b -- CTL:flag_below

def useBelow [SetLib V] (b : Bool) (x y : V) : V := if Flag.below b then x else y

structure Two (V : Type u) [SetLib V] where
  a : Bool -- CTL:two_a
  b : Bool -- CTL:two_b

def twoA [SetLib V] : Bool := (Two.mk (V := V) true false).a

def Unused.below [SetLib V] (b : Bool) (x : V) : Bool := b -- CTL:unused_below

/- (gate 0.7.0) `typeU_mem` stands last, after a slot line, so that control MI can
declare `instance (priority := 2000) badMax : Max Nat` there with no other `max` of this file elaborating to it. -/
-- CTL:max_inst
theorem typeU_mem [SetLib V] (n : Nat) (hn : n < SetLib.bound (V := V)) : Mem (typeU (V := V) n) (typeU (n + 1)) := univ_mem_succ n hn -- CTL:typeU_mem

end GateTgt
