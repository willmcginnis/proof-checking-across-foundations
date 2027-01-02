/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of finite-tower-acceptance 0.3.1. The files that the producer is tried on.
-/
import FiniteTowerAcceptance.RulesBlock

/-!
# Small files, written by hand

Each is a list of declarations as the reader makes them, one definition per declaration; the numbers in the sorts are heights. What each is for stands beside it.
-/

namespace FiniteTowerAcceptance.Files
open Fragment Checker.Translate
open FiniteTower (num)

abbrev prop : Expr := .sort .zero
abbrev cst (c : Name) : Expr := .const c []
abbrev arrow (A B : Expr) : Expr := .pi A B

/-! ## Definitions and theorems (`ExampleFirst.lean`'s small file): passes at 3 -/

def a0 : FDecl := .thm ⟨"id_prop", [], .pi prop (.pi (.bvar 0) (.bvar 1))⟩ (.lam prop (.lam (.bvar 0) (.bvar 0)))
def a1 : FDecl := .defn ⟨"Pred", [], .sort (num 2)⟩ (.pi prop prop)
def a2 : FDecl := .defn ⟨"Always", [], .pi (cst "Pred") prop⟩ (.lam (cst "Pred") (.pi prop (.app (.bvar 1) (.bvar 0))))
def a3 : FDecl := .thm ⟨"always_id", [], .app (cst "Always") (.lam prop (.pi (.bvar 0) (.bvar 1)))⟩ (cst "id_prop")
def first : List FDecl := [a0, a1, a2, a3]

/-! ## `High : Sort t := ((Prop → Prop) → Prop) → Prop`: its least height is 4, and `Sort 4` needs an N of 5 or more -/

def highBody : Expr := .pi (.pi (.pi prop prop) prop) prop
def h1 : FDecl := .defn ⟨"High", [], .sort (num 1)⟩ highBody
def h3 : FDecl := .defn ⟨"High", [], .sort (num 3)⟩ highBody
def h4 : FDecl := .defn ⟨"High", [], .sort (num 4)⟩ highBody
/-- Lean's own number: con-leche's rules take it, these refuse it at every bound. -/
def high1 : List FDecl := [h1]
/-- One too few: refused at every bound. -/
def high3 : List FDecl := [h3]
/-- Passes at 5, not at 4. -/
def high4 : List FDecl := [h4]

/-! ## `ExampleInductive.lean`'s file: an empty type, numbers, a function by recursion; passes at 3 with `Num.rec` at 0 and 1 -/

/-- The records of the block that a specification describes, with the types and the recursor as con-leche makes them. -/
def blockOf (S : IndSpec) (k : Bool) : FDecl :=
  .induct [⟨⟨S.name, S.lparams, S.indType⟩, S.params.length, S.indices.length, S.ctors.map (·.name)⟩]
    (S.ctors.map fun c => ⟨⟨c.name, S.lparams, S.ctorType c⟩, S.name, S.params.length, c.fields.length, none, none⟩)
    [⟨⟨S.recName, S.recLparams, S.recType⟩, S.params.length, 1, S.ctors.length, S.indices.length, k, S.rules.map fun r => ⟨r.ctor, r.nfields, r.rhs⟩⟩]

def nothing : IndSpec :=
  { name := "Nothing", lparams := [], params := [], indices := [], sort := .zero, ctors := [], recName := "Nothing.rec", large := true, elim := "u" }
def numS : IndSpec :=
  { name := "Num", lparams := [], params := [], indices := [], sort := num 1,
    ctors := [⟨"Num.zero", [], []⟩, ⟨"Num.succ", [.reflexive [] []], []⟩], recName := "Num.rec", large := true, elim := "u" }
def isZeroBody : Expr :=
  .app (.app (.app (.app (.const "Num.rec" [num 1]) (.lam (cst "Num") prop)) (.pi prop (.pi (.bvar 0) (.bvar 1))))
    (.lam (cst "Num") (.lam prop (cst "Nothing")))) (.bvar 0)

def n0 : FDecl := blockOf nothing false
def n1 : FDecl := blockOf numS false
def n2 : FDecl := .defn ⟨"IsZero", [], .pi (cst "Num") prop⟩ (.lam (cst "Num") isZeroBody)
def n3 : FDecl := .thm ⟨"isZero_zero", [], .app (cst "IsZero") (cst "Num.zero")⟩ (.lam prop (.lam (.bvar 0) (.bvar 0)))
def n4 : FDecl := .thm ⟨"not_isZero_succ", [], .pi (cst "Num") (.pi (.app (cst "IsZero") (.app (cst "Num.succ") (.bvar 0))) (cst "Nothing"))⟩
  (.lam (cst "Num") (.lam (.app (cst "IsZero") (.app (cst "Num.succ") (.bvar 0))) (.bvar 0)))
def numbers : List FDecl := [n0, n1, n2, n3, n4]

/-! ## A part taken for the whole: `Sort 1` where `Sort 2` is asked, behind a function type too; and two controls -/

/-- `def Fam : Sort 4 := Num → Sort 2`. The least heights of `Num → Sort 1` and `Num → Sort 2` are 2 and 3; `Fam` is written one higher on purpose. -/
def s1 : FDecl := .defn ⟨"Fam", [], .sort (num 4)⟩ (.pi (cst "Num") (.sort (num 2)))
/-- `def const_num : Fam := fun _ => Num`: the λ has the type `Num → Sort 1`, which is a part of `Num → Sort 2`. -/
def s2 : FDecl := .defn ⟨"const_num", [], cst "Fam"⟩ (.lam (cst "Num") (cst "Num"))
/-- `def use : (Num → Sort 2) → Sort 2 := fun f => f Num.zero`. -/
def s3 : FDecl := .defn ⟨"use", [], .pi (.pi (cst "Num") (.sort (num 2))) (.sort (num 2))⟩ (.lam (.pi (cst "Num") (.sort (num 2))) (.app (.bvar 0) (cst "Num.zero")))
/-- `def used : Sort 2 := let g := fun _ : Num => Num; use g`: an argument whose type is a part of the domain. -/
def s4 : FDecl := .defn ⟨"used", [], .sort (num 2)⟩ (.letE (.pi (cst "Num") (.sort (num 1))) (.lam (cst "Num") (cst "Num")) (.app (cst "use") (.bvar 0)))
/-- Passes at 5. -/
def parts : List FDecl := [n0, n1, s1, s2, s3, s4]
/-- `fun f : Num → Sort 2 => f`, given the type `(Num → Sort 2) → (Num → Sort 1)`: the part and the whole changed over. -/
def w1 : FDecl := .defn ⟨"backwards", [], .pi (.pi (cst "Num") (.sort (num 2))) (.pi (cst "Num") (.sort (num 1)))⟩ (.lam (.pi (cst "Num") (.sort (num 2))) (.bvar 0))
def backwards : List FDecl := [n0, n1, w1]
/-- `fun F : Num → Sort 1 => F`, given the type `(Num → Sort 2) → (Num → Sort 2)`: domains have to be equal, a part is not enough. -/
def w2 : FDecl := .defn ⟨"domains", [], .pi (.pi (cst "Num") (.sort (num 2))) (.pi (cst "Num") (.sort (num 2)))⟩ (.lam (.pi (cst "Num") (.sort (num 1))) (.bvar 0))
def domains : List FDecl := [n0, n1, w2]

/-! ## A block with a parameter, an index and K; one with a function-valued field; and one whose field is too high -/

/-- `inductive Same (A : Sort 2) (a : A) : A → Prop | refl : Same A a a`. -/
def sameS : IndSpec :=
  { name := "Same", lparams := [], params := [.bvar 0, .sort (num 2)], indices := [.bvar 1], sort := .zero,
    ctors := [⟨"Same.refl", [], [.bvar 0]⟩], recName := "Same.rec", large := true, elim := "u" }
/-- `inductive Tree : Sort 2 | node (f : Num → Tree) (b : Num) : Tree`: the binder `Num` of the field lies strictly below. -/
def treeS (s : Nat) : IndSpec :=
  { name := "Tree", lparams := [], params := [], indices := [], sort := num s,
    ctors := [⟨"Tree.node", [.ordinary (cst "Num"), .reflexive [cst "Num"] []], []⟩], recName := "Tree.rec", large := true, elim := "u" }

def k0 : FDecl := blockOf sameS true
/-- `∀ (A : Sort 2) (a : A) (h : Same A a a) (x : Num), Same Num (Same.rec.{1} A a (fun _ _ => Num) x a h) x`, by `Same.refl Num x`: the recursor computes by K, at a variable `h`,
and `Num : Sort 1` is taken for the `A : Sort 2` of `Same`. -/
def k1 : FDecl :=
  let same (A a b : Expr) : Expr := .app (.app (.app (cst "Same") A) a) b
  let motive : Expr := .lam (.bvar 3) (.lam (same (.bvar 4) (.bvar 3) (.bvar 0)) (cst "Num"))
  let cast : Expr := .app (.app (.app (.app (.app (.app (.const "Same.rec" [num 1]) (.bvar 3)) (.bvar 2)) motive) (.bvar 0)) (.bvar 2)) (.bvar 1)
  let bind (f : Expr → Expr → Expr) (e : Expr) : Expr :=
    f (.sort (num 2)) (f (.bvar 0) (f (same (.bvar 1) (.bvar 0) (.bvar 0)) (f (cst "Num") e)))
  .thm ⟨"cast_same", [], bind .pi (same (cst "Num") cast (.bvar 0))⟩ (bind .lam (.app (.app (cst "Same.refl") (cst "Num")) (.bvar 0)))
/-- Passes at 4 with `Same.rec` at 0 and 1. -/
def sames : List FDecl := [n1, k0, k1]
/-- The same with `h : Same A a b` for any `b`: the recursor does not compute there, as `a` and `b` are two variables. Refused; for `lie k`. -/
def k2 : FDecl :=
  let same (A a b : Expr) : Expr := .app (.app (.app (cst "Same") A) a) b
  let motive : Expr := .lam (.bvar 4) (.lam (same (.bvar 5) (.bvar 4) (.bvar 0)) (cst "Num"))
  let cast : Expr := .app (.app (.app (.app (.app (.app (.const "Same.rec" [num 1]) (.bvar 4)) (.bvar 3)) motive) (.bvar 0)) (.bvar 2)) (.bvar 1)
  let bind (f : Expr → Expr → Expr) (e : Expr) : Expr :=
    f (.sort (num 2)) (f (.bvar 0) (f (.bvar 1) (f (same (.bvar 2) (.bvar 1) (.bvar 0)) (f (cst "Num") e))))
  .thm ⟨"cast_other", [], bind .pi (same (cst "Num") cast (.bvar 0))⟩ (bind .lam (.app (.app (cst "Same.refl") (cst "Num")) (.bvar 0)))
def samesWrong : List FDecl := [n1, k0, k2]

def t0 : FDecl := blockOf (treeS 2) false
/-- `def left : Tree → Num := Tree.rec.{1} (fun _ => Num) (fun f b ih => ih Num.zero)`. -/
def t1 : FDecl := .defn ⟨"left", [], .pi (cst "Tree") (cst "Num")⟩
  (.app (.app (.const "Tree.rec" [num 1]) (.lam (cst "Tree") (cst "Num")))
    (.lam (.pi (cst "Num") (cst "Tree")) (.lam (cst "Num") (.lam (.pi (cst "Num") (cst "Num")) (.app (.bvar 0) (cst "Num.zero"))))))
/-- `∀ (f : Num → Tree) (b : Num), Same Num (left (Tree.node f b)) (left (f Num.zero))`: the recursor computes under a function-valued field. -/
def t2 : FDecl :=
  let l (e : Expr) : Expr := .app (cst "left") e
  let rhs : Expr := l (.app (.bvar 1) (cst "Num.zero"))
  let bind (f : Expr → Expr → Expr) (e : Expr) : Expr := f (.pi (cst "Num") (cst "Tree")) (f (cst "Num") e)
  .thm ⟨"left_node", [], bind .pi (.app (.app (.app (cst "Same") (cst "Num")) (l (.app (.app (cst "Tree.node") (.bvar 1)) (.bvar 0)))) rhs)⟩
    (bind .lam (.app (.app (cst "Same.refl") (cst "Num")) rhs))
/-- Passes at 4 with `Tree.rec` at 0 and 1. -/
def trees : List FDecl := [n1, k0, t0, t1, t2]
def tLow : FDecl := blockOf (treeS 1) false
/-- `Tree : Sort 1`: the binder `Num : Sort 1` of the field does not lie strictly below, so it is refused at every bound. con-leche's rules take it. -/
def treesLow : List FDecl := [n1, tLow]

/-! ## Wrong files -/

/-- `theorem bad : Nothing := (fun h : Nothing => h) isZero_zero`: wrong whatever the numbers. -/
def bad : FDecl := .thm ⟨"bad", [], cst "Nothing"⟩ (.app (.lam (cst "Nothing") (.bvar 0)) (cst "isZero_zero"))
def wrong : List FDecl := [n0, n1, n2, n3, bad]

end FiniteTowerAcceptance.Files
