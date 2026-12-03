/- SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment. New: tests and negative controls of the level census
(BoundedFragment/Census.lean; the census controls). Every `= true` and
`= false` below is evaluated by the kernel (`decide +kernel`); each control differs from a passing
twin by one change. -/
import Lean
import BoundedFragment.Census

namespace BoundedFragmentTests.Census
open Fragment BoundedFragment

/-- Two lists of pairs hold the same pairs. -/
def sameSet (A B : List (Name × List Nat)) : Bool :=
  A.all (fun p => pairMem B p.1 p.2) && B.all (fun p => pairMem A p.1 p.2)

/-! ## Test 1: a closed definition, a generic definition used at two valuations, a theorem whose
proof mentions a constant -/

/-- `T.{u} : Sort (u+1) := Sort u`, generic. -/
def declT : Decl := .defn "T" ⟨["u"], .sort (.succ (.param "u")), .defn (.sort (.param "u"))⟩
/-- `a : Sort 2 := T.{1}`, closed. -/
def declA : Decl := .defn "a" ⟨[], .sort (.succ (.succ .zero)), .defn (.const "T" [.succ .zero])⟩
/-- `b : Sort 1 := T.{0}`, closed. -/
def declB : Decl := .defn "b" ⟨[], .sort (.succ .zero), .defn (.const "T" [.zero])⟩
/-- `Q : Sort 1 := Prop`, closed, mentioned only in `P`'s proof. -/
def declQ : Decl := .defn "Q" ⟨[], .sort (.succ .zero), .defn (.sort .zero)⟩
/-- A theorem `P : b` whose proof is `Q`. -/
def declP : Decl := .thm "P" ⟨[], .const "b" [], .assumed⟩ (.const "Q" [])

def ds1 : List Decl := [declT, declA, declB, declQ, declP]
def A1 : List (Name × List Nat) := [("T", [0]), ("T", [1]), ("a", []), ("b", []), ("Q", []), ("P", [])]
/-- `A1` without the pair `a` needs, `(T, [1])`. -/
def A1noT1 : List (Name × List Nat) := [("T", [0]), ("a", []), ("b", []), ("Q", []), ("P", [])]
/-- `A1` without the pair only `P`'s proof needs, `(Q, [])`. -/
def A1noQ : List (Name × List Nat) := [("T", [0]), ("T", [1]), ("a", []), ("b", []), ("P", [])]

-- passing twin: the largest sort reached is 2 (`a`'s type, and `T`'s type at `u = 1`), so N = 3
example : levelCensus 3 A1 ds1 = true := by decide +kernel
-- control (2): N too small by one
example : levelCensus 2 A1 ds1 = false := by decide +kernel
example : censusClosed 2 A1 ds1 = false := by decide +kernel
-- control (3): one needed pair removed (closure)
example : levelCensus 3 A1noT1 ds1 = false := by decide +kernel
example : censusClosed 3 A1noT1 ds1 = false := by decide +kernel
example : censusScoped ds1 = true := by decide +kernel
example : censusUniform A1noT1 ds1 = true := by decide +kernel
-- a theorem's proof is read: the pair only the proof needs removed
example : levelCensus 3 A1noQ ds1 = false := by decide +kernel
-- coverage
example : censusCovers A1 ds1 = true := by decide +kernel
example : censusCovers A1noQ ds1 = false := by decide +kernel
-- the closure reproduces A1
example : sameSet (censusClosure 100 ds1) A1 = true := by decide +kernel
example : (censusClosure 100 ds1).length = 6 := by decide +kernel
-- not enough fuel: an incomplete candidate, which the census rejects
example : levelCensus 3 (censusClosure 2 ds1) ds1 = false := by decide +kernel

/-! ## Test 2: an inductive block with a constructor (large elimination) -/

/-- `Box.{u} : Sort (u+1)` with `Box.mk : Sort u → Box`, eliminating into `Sort v`. -/
def boxSpec : IndSpec :=
  { name := "Box", lparams := ["u"], params := [], indices := [], sort := .succ (.param "u"),
    ctors := [{ name := "Box.mk", fields := [.ordinary (.sort (.param "u"))], idx := [] }],
    recName := "Box.rec", large := true, elim := "v" }
def ds2 : List Decl := [.ind boxSpec]
def A2 : List (Name × List Nat) := [("Box", [0]), ("Box.mk", [0]), ("Box.rec", [0, 0])]

-- the block stores three constants
example : ((Decl.ind boxSpec).stores.map (·.1)) = ["Box.rec", "Box.mk", "Box"] := by decide +kernel
-- passing twin: the largest sort reached is 1 (`Box`'s type at `u = 0`), so N = 2
example : levelCensus 2 A2 ds2 = true := by decide +kernel
-- control (2) on a block: N too small by one
example : levelCensus 1 A2 ds2 = false := by decide +kernel
-- control (3) on a block: the recursor's minor premise mentions `Box.mk`; its pair removed
example : levelCensus 2 [("Box", [0]), ("Box.rec", [0, 0])] ds2 = false := by decide +kernel
example : censusClosed 2 [("Box", [0]), ("Box.rec", [0, 0])] ds2 = false := by decide +kernel
-- the closure reproduces A2
example : sameSet (censusClosure 100 ds2) A2 = true := by decide +kernel
example : censusCovers A2 ds2 = true := by decide +kernel
example : censusCovers [("Box", [0]), ("Box.mk", [0])] ds2 = false := by decide +kernel

/-! ## Block-uniformity: the family admitted at `u = 1` -/

def A2up : List (Name × List Nat) := A2 ++ [("Box", [1]), ("Box.mk", [1])]
def A2upNoMk : List (Name × List Nat) := A2 ++ [("Box", [1])]

-- passing twin (at `u = 1`, `Box`'s type is `Sort 2`, so N = 3)
example : levelCensus 3 A2up ds2 = true := by decide +kernel
-- control: the constructor's pair at `u = 1` removed; closure still holds, uniformity fails
example : levelCensus 3 A2upNoMk ds2 = false := by decide +kernel
example : censusClosed 3 A2upNoMk ds2 = true := by decide +kernel
example : censusUniform A2upNoMk ds2 = false := by decide +kernel

/-! ## Scope: repeated and unscoped level parameters -/

def declR : Decl := .defn "R" ⟨["u", "v"], .sort (.param "u"), .defn (.sort (.param "u"))⟩
def declRrep : Decl := .defn "R" ⟨["u", "u"], .sort (.param "u"), .defn (.sort (.param "u"))⟩
def AR : List (Name × List Nat) := [("R", [0, 0])]

-- passing twin
example : levelCensus 1 AR [declR] = true := by decide +kernel
-- control: a repeated level parameter
example : levelCensus 1 AR [declRrep] = false := by decide +kernel
example : censusScoped [declRrep] = false := by decide +kernel
example : censusClosed 1 AR [declRrep] = true := by decide +kernel

def declW : Decl := .defn "W" ⟨["u"], .sort (.param "u"), .defn (.sort .zero)⟩
def declWfree : Decl := .defn "W" ⟨["u"], .sort (.param "w"), .defn (.sort .zero)⟩
def AW : List (Name × List Nat) := [("W", [0])]

-- passing twin
example : levelCensus 1 AW [declW] = true := by decide +kernel
-- control: an unscoped level parameter (`w`, read as 0 by `valOf`, so only scope catches it)
example : levelCensus 1 AW [declWfree] = false := by decide +kernel
example : censusScoped [declWfree] = false := by decide +kernel
example : censusClosed 1 AW [declWfree] = true := by decide +kernel

/-! ## A hole fails the census -/

example : levelCensus 5 [("H", [])] [.hole "H" [] (.sort .zero)] = false := by decide +kernel

/-! ## The theorems the census exports (printed axioms) -/

#print axioms levelCensus_sound
#print axioms levelCensus_lparams_nodup
#print axioms censusCovers_sound

/-- The semantic invariant of test 1, from the kernel's evaluation. -/
theorem ds1_below : DeclsBelow (fun c vs => (c, vs) ∈ A1) 3 ds1 :=
  levelCensus_sound (by decide +kernel)
/-- The semantic invariant of test 2. -/
theorem ds2_below : DeclsBelow (fun c vs => (c, vs) ∈ A2) 2 ds2 :=
  levelCensus_sound (by decide +kernel)

#print axioms ds1_below
#print axioms ds2_below

/-! ## Timing: synthetic chains of definitions with literal names (kernel evaluation)

`synth_lit% n k` elaborates to a literal list: a generic `g.{u} : Sort (u+1) := Sort u`, then
`t(i+1) : t(i) → Sort 1 := t(i) g.{1} (… (t(i) g.{1} (fun x : Prop => x)))` with `k` nested
applications, for `i < n`. The names are string literals, as in a translated export. The closure is
the `n` definitions at `[]`, `t0` at `[]`, and `g` at `[0]` and `[1]` (`n + 3` pairs); `g`'s type at
`u = 1` is `Sort 2`, so N = 3. -/

section Timing
open Lean Elab Term

/-- The synthetic literal list (see the section header). -/
elab "synth_lit% " n:num k:num : term => do
  let n := n.getNat
  let k := k.getNat
  let mut items : Array Term := #[]
  for i in [0:n] do
    let a : Term := quote s!"t{i + 1}"
    let b : Term := quote s!"t{i}"
    let mut body : Term ← `(Fragment.Expr.lam (Fragment.Expr.sort .zero) (Fragment.Expr.bvar 0))
    for _ in [0:k] do
      body ← `(Fragment.Expr.app (Fragment.Expr.app (Fragment.Expr.const $b [])
        (Fragment.Expr.const "g" [.succ .zero])) $body)
    items := items.push (← `(Fragment.Decl.defn $a ⟨[], Fragment.Expr.pi (Fragment.Expr.const $b [])
      (Fragment.Expr.sort (.succ .zero)), Fragment.ConstKind.defn $body⟩))
  let g ← `(Fragment.Decl.defn "g" ⟨["u"], Fragment.Expr.sort (.succ (.param "u")),
    Fragment.ConstKind.defn (Fragment.Expr.sort (.param "u"))⟩)
  let all := #[g] ++ items
  elabTerm (← `([$all,*])) (some (mkApp (mkConst ``List [Lean.Level.zero]) (mkConst ``Fragment.Decl)))

end Timing

/-! The measured runs (profiler, sequential elaboration): `lit400` has 401 declarations and 403
pairs; `lit400k16` four times as many constant nodes. Each `type checking took` line of the log is the
kernel's evaluation of the theorem after the `TIMING` line before it. A sweep over 100, 200 and 400
definitions is in this project's measurement log (not published). -/

set_option Elab.async false

def lit400 : List Decl := synth_lit% 400 4
set_option maxRecDepth 100000 in
def lit400k16 : List Decl := synth_lit% 400 16

#print "TIMING lit400_closure"
set_option profiler true in
theorem lit400_closure : (censusClosure 100000 lit400).length = 403 := by decide +kernel
#print "TIMING lit400_census (closure included)"
set_option profiler true in
theorem lit400_census : levelCensus 3 (censusClosure 100000 lit400) lit400 = true := by decide +kernel
#print "TIMING lit400k16_census (closure included)"
set_option profiler true in
theorem lit400k16_census : levelCensus 3 (censusClosure 100000 lit400k16) lit400k16 = true := by
  decide +kernel
#print "TIMING end"

end BoundedFragmentTests.Census
