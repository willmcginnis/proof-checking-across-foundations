/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of finite-tower-acceptance 0.3.1. What the program that proves `Relabels` has to do.
-/
import FiniteTowerAcceptance.Copy
import FiniteTowerAcceptanceTests.Files
import FiniteTower.Relabel

/-!
# A file and the same file with other numbers in its sorts

`#tower_copies OLD NEW by COPIES into M` proves `M.relabels : FiniteTower.Relabels (fileOf OLD) (fileOf NEW)`. COPIES says of each constant of NEW which constant of OLD
it is a copy of, at which numbers for the level parameters, and if it is a recursor that eliminates into any sort. It is a hint, never part of a statement.
-/

namespace FiniteTowerAcceptance.CopyFiles
open Fragment Checker.Translate FiniteTowerAcceptance.Files
open FiniteTower (num Relabels)

/-- A constant that kept its name, without level parameters. -/
def kept (c : Name) (elim : Bool := false) : Copied := ⟨c, c, [], elim⟩

/-! ## Without level parameters -/

/-- `def Pred : Sort 1 := Prop → Prop`, Lean's own number. -/
def o1 : FDecl := .defn ⟨"Pred", [], .sort (num 1)⟩ (.pi prop prop)
def oldFirst : List FDecl := [a0, o1, a2, a3]
def copiesFirst : List Copied := [kept "id_prop", kept "Pred", kept "Always", kept "always_id"]
#tower_copies oldFirst first by copiesFirst into OutFirst
theorem first_relabels : Relabels (fileOf oldFirst) (fileOf first) := OutFirst.relabels

/-! ## With level parameters: a block and a theorem at two numbers each -/

def u : Level := .param "u"
/-- `inductive Same.{u} (A : Sort u) (a : A) : A → Prop | refl : Same A a a`. -/
def sameU : IndSpec :=
  { name := "Same", lparams := ["u"], params := [.bvar 0, .sort u], indices := [.bvar 1], sort := .zero,
    ctors := [⟨"Same.refl", [], [.bvar 0]⟩], recName := "Same.rec", large := true, elim := "u_1" }
/-- Its copy for `u = n`, with the height `h` and the name `Same` followed by `at`. -/
def sameAt (c : String) (h : Nat) : IndSpec :=
  { name := "Same" ++ c, lparams := [], params := [.bvar 0, .sort (num h)], indices := [.bvar 1], sort := .zero,
    ctors := [⟨"Same" ++ c ++ ".refl", [], [.bvar 0]⟩], recName := "Same" ++ c ++ ".rec", large := true, elim := "u_1" }
def same (c : Name) (ls : List Level) (A a b : Expr) : Expr := .app (.app (.app (.const c ls) A) a) b

def p0 : FDecl := blockOf sameU true
/-- `theorem again.{u} : ∀ (A : Sort u) (a : A), Same A a a := fun A a => Same.refl A a`. -/
def p1 : FDecl := .thm ⟨"again", ["u"], .pi (.sort u) (.pi (.bvar 0) (same "Same" [u] (.bvar 1) (.bvar 0) (.bvar 0)))⟩
  (.lam (.sort u) (.lam (.bvar 0) (.app (.app (.const "Same.refl" [u]) (.bvar 1)) (.bvar 0))))
/-- `theorem at_num : ∀ n : Num, Same.{1} Num n n`. -/
def p2 : FDecl := .thm ⟨"at_num", [], .pi (cst "Num") (same "Same" [num 1] (cst "Num") (.bvar 0) (.bvar 0))⟩ (.app (.const "again" [.succ .zero]) (cst "Num"))
/-- `theorem at_type : Same.{2} (Sort 1) Num Num`. -/
def p3 : FDecl := .thm ⟨"at_type", [], same "Same" [num 2] (.sort (num 1)) (cst "Num") (cst "Num")⟩ (.app (.app (.const "again" [num 2]) (.sort (num 1))) (cst "Num"))
/-- `def cast (a b : Num) (h : Same.{1} Num a b) (x : Num) : Num := Same.rec.{1,1} Num a (fun _ _ => Num) x b h`. -/
def castOf (rec_ : Expr) (I : Name) (ls : List Level) : FDecl :=
  let motive : Expr := .lam (cst "Num") (.lam (same I ls (cst "Num") (.bvar 4) (.bvar 0)) (cst "Num"))
  let bind (f : Expr → Expr → Expr) (e : Expr) : Expr := f (cst "Num") (f (cst "Num") (f (same I ls (cst "Num") (.bvar 1) (.bvar 0)) (f (cst "Num") e)))
  .defn ⟨"cast", [], bind .pi (cst "Num")⟩
    (bind .lam (.app (.app (.app (.app (.app (.app rec_ (cst "Num")) (.bvar 3)) motive) (.bvar 0)) (.bvar 2)) (.bvar 1)))
def p4 : FDecl := castOf (.const "Same.rec" [num 1, num 1]) "Same" [num 1]
def oldPoly : List FDecl := [n1, p0, p1, p2, p3, p4]

def againAt (c : String) (h : Nat) : FDecl := .thm ⟨"again" ++ c, [], .pi (.sort (num h)) (.pi (.bvar 0) (same ("Same" ++ c) [] (.bvar 1) (.bvar 0) (.bvar 0)))⟩
  (.lam (.sort (num h)) (.lam (.bvar 0) (.app (.app (cst ("Same" ++ c ++ ".refl")) (.bvar 1)) (.bvar 0))))
def q2 : FDecl := .thm ⟨"at_num", [], .pi (cst "Num") (same "Same" [] (cst "Num") (.bvar 0) (.bvar 0))⟩ (.app (cst "again") (cst "Num"))
def q3 : FDecl := .thm ⟨"at_type", [], same "Same@2" [] (.sort (num 1)) (cst "Num") (cst "Num")⟩ (.app (.app (cst "again@2") (.sort (num 1))) (cst "Num"))
def q4 : FDecl := castOf (.const "Same.rec" [num 1]) "Same" []
/-- The copy for `u = 2` has the height 3, higher than it has to be: any number but 0 is a copy. -/
def newPoly : List FDecl := [n1, blockOf (sameAt "" 1) true, blockOf (sameAt "@2" 3) true, againAt "" 1, againAt "@2" 3, q2, q3, q4]
def copiesPoly : List Copied :=
  [kept "Num", kept "Num.zero", kept "Num.succ", kept "Num.rec" true, ⟨"Same", "Same", [1], false⟩, ⟨"Same.refl", "Same.refl", [1], false⟩, ⟨"Same.rec", "Same.rec", [1], true⟩,
    ⟨"Same@2", "Same", [2], false⟩, ⟨"Same@2.refl", "Same.refl", [2], false⟩, ⟨"Same@2.rec", "Same.rec", [2], true⟩, ⟨"again", "again", [1], false⟩,
    ⟨"again@2", "again", [2], false⟩, kept "at_num", kept "at_type", kept "cast"]
#tower_copies oldPoly newPoly by copiesPoly into OutPoly
theorem poly_relabels : Relabels (fileOf oldPoly) (fileOf newPoly) := OutPoly.relabels

/-! ## Function-valued fields -/

def oldTrees : List FDecl := [n1, k0, tLow, t1, t2]
def copiesTrees : List Copied := [kept "Num", kept "Num.zero", kept "Num.succ", kept "Num.rec" true, kept "Same", kept "Same.refl", kept "Same.rec" true,
  kept "Tree", kept "Tree.node", kept "Tree.rec" true, kept "left", kept "left_node"]
#tower_copies oldTrees trees by copiesTrees into OutTrees
theorem trees_relabels : Relabels (fileOf oldTrees) (fileOf trees) := OutTrees.relabels

#print axioms first_relabels
#print axioms poly_relabels
#print axioms trees_relabels

/-! ## No copies: each is refused by the program, for a reason of its own; and a program that lies is refused by the kernel -/

/-- `Prop` became `Sort 1`. -/
def x1 : FDecl := .defn ⟨"Pred", [], .sort (num 2)⟩ (.pi prop (.sort (num 1)))
def notProp : List FDecl := [a0, x1, a2, a3]
#tower_copies oldFirst notProp by copiesFirst control program
#tower_copies oldFirst notProp by copiesFirst lie sort control kernel
/-- `Sort 1` became `Prop`. -/
def x2 : FDecl := .defn ⟨"Pred", [], prop⟩ (.pi prop prop)
def madeProp : List FDecl := [a0, x2, a2, a3]
#tower_copies oldFirst madeProp by copiesFirst control program
/-- Another proof. -/
def x3 : FDecl := .thm ⟨"always_id", [], .app (cst "Always") (.lam prop (.pi (.bvar 0) (.bvar 1)))⟩ (.lam prop (.lam (.bvar 0) (.bvar 0)))
def otherProof : List FDecl := [a0, a1, a2, x3]
#tower_copies oldFirst otherProof by copiesFirst control program
/-- A declaration has no copy. -/
def without : List FDecl := [a0, a1, a2]
#tower_copies oldFirst without by copiesFirst control program
/-- The use at 2 goes to the copy for 1. -/
def x4 : FDecl := .thm ⟨"at_type", [], same "Same" [] (.sort (num 1)) (cst "Num") (cst "Num")⟩ (.app (.app (cst "again") (.sort (num 1))) (cst "Num"))
def wrongUse : List FDecl := [n1, blockOf (sameAt "" 1) true, blockOf (sameAt "@2" 3) true, againAt "" 1, againAt "@2" 3, q2, x4, q4]
#tower_copies oldPoly wrongUse by copiesPoly control program
#tower_copies oldPoly wrongUse by copiesPoly lie use control kernel

end FiniteTowerAcceptance.CopyFiles
