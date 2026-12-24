/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: `trueS` and `orS` restate the types `True` and `Or` of Lean's own library, Apache-2.0. The rest is ours.) Part of bounded-fragment. A test, not part of the proof: compiling this file is the test.
-/
import Lean
import BoundedFragment.Census
import BoundedFragment.Choice.All
import BoundedFragmentTests.QuotPins
import BoundedFragmentTests.ChoiceChecker

/-!
# `Classical.choice`, and the three axioms together, against Lean itself

* The texts of `Classical.choice` and `Nonempty` are those of the Lean that compiles this file (types, level names, rules).
* `items`: a list with all three axioms in which every other declaration is taken from Lean's environment, its proof as Lean elaborated it: a proof of
  excluded middle from `propext`, `Quot.sound`, `Classical.choice` and the computation of `Quot.lift` (Diaconescu's argument with a quotient of `Prop`).
  `items_ok`: `ChecksGiven` accepts it, at every level oracle. `items_model`: it has one model, in every set theory with the bound 3, with no other
  hypothesis; `items_no_proof_of_all`: no closed term within the bound proves `∀ p : Prop, p` in it. So no hypothesis of the layer is one that Lean's own constants fail.
* What must fail: each axiom with an altered statement, over another type of the name it needs, before its constants, or twice.
* `soundAux_usable`: con-leche's check accepts a proof that names our `soundAux`; `ChecksGiven` does not.
-/

namespace BoundedFragmentTests

open Fragment BoundedFragment ChoiceChecker

/-! ## The texts are Lean's -/

section Meta
open Lean Elab

/-- The differences between a constant of Lean's and a stored one: level parameters, type, kind, rules. -/
def differences (n : Lean.Name) (ci : Fragment.ConstInfo) : CoreM (List String) := do
  let c ← getConstInfo n
  let mut out := []
  if c.levelParams.map toString ≠ ci.lparams then out := "level parameters" :: out
  if exprOf c.type ≠ some ci.type then out := "type" :: out
  match c, ci.kind with
  | .recInfo r, .recursor nP nM nm nI rules =>
    if (r.numParams, r.numMotives, r.numMinors, r.numIndices) ≠ (nP, nM, nm, nI) then out := "telescope" :: out
    if r.rules.map (fun x => (x.ctor.toString, x.nfields, exprOf x.rhs)) ≠ rules.map fun x => (x.ctor, x.nfields, some x.rhs) then
      out := "rules" :: out
  | .ctorInfo r, .ctor i nP nf => if (r.induct.toString, r.numParams, r.numFields) ≠ (i, nP, nf) then out := "constructor" :: out
  | .inductInfo r, .induct nP nI cs _ =>
    if (r.numParams, r.numIndices, r.ctors.map (·.toString)) ≠ (nP, nI, cs) then out := "type former" :: out
  | .axiomInfo _, .assumed => pure ()
  | _, _ => out := "kind" :: out
  return out

/-- The constants a block stores, with Lean's names for them. -/
def parts (S : Fragment.IndSpec) (n r : Lean.Name) (cs : List Lean.Name) : List (Lean.Name × Fragment.ConstInfo) :=
  (n, S.indInfo) :: (r, S.recInfo) :: cs.zip (S.ctors.map S.ctorInfo)

/-! ## Excluded middle, proved in Lean -/

end Meta

namespace Em

inductive Pick (P : Prop → Prop) : Type where
  | mk (y : Prop) (h : P y) : Pick P

theorem sym {α : Type} {a b : α} (h : a = b) : b = a := @Eq.rec α a (fun x _ => @Eq α x a) (Eq.refl a) b h
theorem tr {α : Type} {a b c : α} (h : a = b) (h' : b = c) : a = c := @Eq.rec α b (fun x _ => @Eq α a x) h c h'
theorem ff (h : @Eq Prop True False) : False := @Eq.rec Prop True (fun x _ => x) True.intro False h

/-- Two propositions are related if `p` holds. -/
def r (p : Prop) : Prop → Prop → Prop := fun _ _ => p
def f (p c y : Prop) : Prop := Or (@Eq Prop y c) p
theorem f_resp (p c a b : Prop) (h : r p a b) : @Eq Prop (f p c a) (f p c b) :=
  @propext (f p c a) (f p c b) (Iff.intro (fun _ => @Or.inr (b = c) p h) (fun _ => @Or.inr (a = c) p h))
/-- `f`, lifted to the quotient. -/
def F (p c : Prop) (x : Quot (r p)) : Prop := @Quot.lift Prop (r p) Prop (f p c) (f_resp p c) x
/-- The classes of `c` and `y` are equal only if `y = c` or `p`: read off by the computation of `Quot.lift`, at both ends. -/
theorem exact (p c y : Prop) (e : Quot.mk (r p) c = Quot.mk (r p) y) : f p c y :=
  @Eq.rec (Quot (r p)) (Quot.mk (r p) c) (fun x _ => F p c x) (@Or.inl (c = c) p (Eq.refl c)) (Quot.mk (r p) y) e

def Rep (p : Prop) (x : Quot (r p)) : Type := Pick fun y => Quot.mk (r p) y = x
theorem ne (p : Prop) (x : Quot (r p)) : Nonempty (Rep p x) :=
  @Quot.ind Prop (r p) (fun x => Nonempty (Rep p x))
    (fun a => @Nonempty.intro (Rep p (Quot.mk (r p) a)) (@Pick.mk (fun y => Quot.mk (r p) y = Quot.mk (r p) a) a (Eq.refl (Quot.mk (r p) a)))) x
/-- A proposition chosen in the class `x`. -/
noncomputable def rep (p : Prop) (x : Quot (r p)) : Rep p x := @Classical.choice (Rep p x) (ne p x)
noncomputable def val (P : Prop → Prop) (s : Pick P) : Prop := @Pick.rec P (fun _ => Prop) (fun y _ => y) s
theorem prop (P : Prop → Prop) (s : Pick P) : P (val P s) := @Pick.rec P (fun s => P (val P s)) (fun _ h => h) s
noncomputable def u (p : Prop) (x : Quot (r p)) : Prop := val (fun y => Quot.mk (r p) y = x) (rep p x)
theorem u_spec (p c : Prop) : f p c (u p (Quot.mk (r p) c)) :=
  exact p c (u p (Quot.mk (r p) c)) (sym (prop (fun y => Quot.mk (r p) y = Quot.mk (r p) c) (rep p (Quot.mk (r p) c))))
theorem same (p : Prop) (h : p) : @Eq Prop (u p (Quot.mk (r p) True)) (u p (Quot.mk (r p) False)) :=
  @Eq.rec (Quot (r p)) (Quot.mk (r p) True) (fun x _ => @Eq Prop (u p (Quot.mk (r p) True)) (u p x)) (Eq.refl (u p (Quot.mk (r p) True)))
    (Quot.mk (r p) False) (@Quot.sound Prop (r p) True False h)

/-- **Excluded middle**, from the three axioms. -/
theorem em (p : Prop) : Or p (p → False) :=
  @Or.rec (u p (Quot.mk (r p) True) = True) p (fun _ => Or p (p → False))
    (fun h1 => @Or.rec (u p (Quot.mk (r p) False) = False) p (fun _ => Or p (p → False))
      (fun h2 => Or.inr fun h => ff (tr (sym h1) (tr (same p h) h2))) (fun h => Or.inl h) (u_spec p False))
    (fun h => Or.inl h) (u_spec p True)

end Em

/-- info: 'BoundedFragmentTests.Em.em' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Em.em

/-! ## The list -/

section Quote
open Lean Elab Term

def quoteLevel : Fragment.Level → Lean.Expr
  | .zero => mkConst ``Fragment.Level.zero
  | .succ l => mkApp (mkConst ``Fragment.Level.succ) (quoteLevel l)
  | .max a b => mkApp2 (mkConst ``Fragment.Level.max) (quoteLevel a) (quoteLevel b)
  | .imax a b => mkApp2 (mkConst ``Fragment.Level.imax) (quoteLevel a) (quoteLevel b)
  | .param n => mkApp (mkConst ``Fragment.Level.param) (toExpr n)

def quoteLevels : List Fragment.Level → Lean.Expr
  | [] => mkApp (mkConst ``List.nil [.zero]) (mkConst ``Fragment.Level)
  | l :: ls => mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Fragment.Level) (quoteLevel l) (quoteLevels ls)

def quoteExpr : Fragment.Expr → Lean.Expr
  | .bvar i => mkApp (mkConst ``Fragment.Expr.bvar) (toExpr i)
  | .sort l => mkApp (mkConst ``Fragment.Expr.sort) (quoteLevel l)
  | .const c ls => mkApp2 (mkConst ``Fragment.Expr.const) (toExpr c) (quoteLevels ls)
  | .app f a => mkApp2 (mkConst ``Fragment.Expr.app) (quoteExpr f) (quoteExpr a)
  | .lam A b => mkApp2 (mkConst ``Fragment.Expr.lam) (quoteExpr A) (quoteExpr b)
  | .pi A B => mkApp2 (mkConst ``Fragment.Expr.pi) (quoteExpr A) (quoteExpr B)
  | .letE T v b => mkApp3 (mkConst ``Fragment.Expr.letE) (quoteExpr T) (quoteExpr v) (quoteExpr b)

/-- **A theorem or a definition of Lean's environment**, its statement and its proof as they stand there, as a declaration of the fragment. -/
elab "ofLean% " n:ident : term => do
  let c ← getConstInfo (← realizeGlobalConstNoOverload n)
  let some T := exprOf c.type | throwError "{n}: a type with no counterpart"
  let some lv := c.value? (allowOpaque := true) | throwError "{n}: no value"
  let some v := exprOf lv | throwError "{n}: a value with no counterpart"
  let name := toExpr c.name.toString
  let ps := toExpr (c.levelParams.map toString)
  let info (k : Lean.Expr) := mkApp3 (mkConst ``Fragment.ConstInfo.mk) ps (quoteExpr T) k
  match c with
  | .thmInfo _ => return mkApp3 (mkConst ``Fragment.Decl.thm) name (info (mkConst ``Fragment.ConstKind.assumed)) (quoteExpr v)
  | .defnInfo _ => return mkApp2 (mkConst ``Fragment.Decl.defn) name (info (mkApp (mkConst ``Fragment.ConstKind.defn) (quoteExpr v)))
  | _ => throwError "{n}: neither a theorem nor a definition"

end Quote

def falseS : IndSpec := IndSpec.falseSpec "False" "False.rec" "u"
def trueS : IndSpec where
  name := "True"
  lparams := []
  params := []
  indices := []
  sort := .zero
  ctors := [⟨"True.intro", [], []⟩]
  recName := "True.rec"
  large := true
  elim := "u"
def orS : IndSpec where
  name := "Or"
  lparams := []
  params := [P0, P0]
  indices := []
  sort := .zero
  ctors := [⟨"Or.inl", [.ordinary (.bvar 1)], []⟩, ⟨"Or.inr", [.ordinary (.bvar 0)], []⟩]
  recName := "Or.rec"
  large := false
  elim := "u"
def pickS : IndSpec where
  name := "BoundedFragmentTests.Em.Pick"
  lparams := []
  params := [.pi P0 P0]
  indices := []
  sort := .succ .zero
  ctors := [⟨"BoundedFragmentTests.Em.Pick.mk", [.ordinary (.app (.bvar 1) (.bvar 0)), .ordinary P0], []⟩]
  recName := "BoundedFragmentTests.Em.Pick.rec"
  large := true
  elim := "u"
abbrev iffS : IndSpec := iffSpec "u"
abbrev eqS : IndSpec := eqSpec "u_1" "u"
abbrev nonemptyS : IndSpec := nonemptySpec "u" "v"

section Meta
open Lean Elab

#eval show CoreM Unit from do
  let xs := [(``Classical.choice, choiceCI)] ++ parts nonemptyS ``Nonempty ``Nonempty.rec [``Nonempty.intro] ++
    parts falseS ``False ``False.rec [] ++ parts trueS ``True ``True.rec [``True.intro] ++ parts orS ``Or ``Or.rec [``Or.inl, ``Or.inr] ++
    parts pickS ``Em.Pick ``Em.Pick.rec [``Em.Pick.mk] ++ parts iffS ``Iff ``Iff.rec [``Iff.intro] ++ parts eqS ``Eq ``Eq.rec [``Eq.refl] ++
    [(``propext, propextCI)]
  unless xs.length = 23 do throwError "{xs.length} constants"
  for (n, ci) in xs do
    let ds ← differences n ci
    unless ds.isEmpty do throwError "{n}: not Lean's: {ds}"
  -- controls: each wrong text is told apart
  let wrong := [(``Classical.choice, { choiceCI with type := .pi (.sort (.param "u")) (.bvar 0) }), (``Classical.choice, { choiceCI with lparams := ["v"] }),
    (``Nonempty.rec, { nonemptyS.recInfo with type := nonemptyS.indType }), (``Nonempty.rec, trueS.recInfo),
    (``Nonempty.intro, { (nonemptyS.ctorInfo ⟨"Nonempty.intro", [.ordinary (.bvar 0)], []⟩) with kind := .assumed })]
  for (n, ci) in wrong do
    if (← differences n ci).isEmpty then throwError "control: {n}"

end Meta

/-- The axioms' entries. -/
def propextD : Decl := .defn "propext" propextCI
def soundD : Decl := .defn "Quot.sound" soundCI
def choiceD : Decl := .defn "Classical.choice" choiceCI

/-- **The list**: the axioms spread out in it, each where its constants allow. -/
def items : List Item :=
  [.decl (.ind falseS), .decl (.ind trueS), .decl (.ind nonemptyS), .given [choiceD], .decl (.ind orS), .decl (.ind eqS),
    .decl (ofLean% Em.sym), .decl (ofLean% Em.tr), .decl (ofLean% Em.ff), .given quotBlock, .decl (ofLean% Em.r), .decl (ofLean% Em.f),
    .decl (.ind iffS), .given [propextD], .decl (ofLean% Em.f_resp), .decl (ofLean% Em.F), .decl (ofLean% Em.exact), .decl (.ind pickS),
    .decl (ofLean% Em.Rep), .decl (ofLean% Em.ne), .decl (ofLean% Em.rep), .given [soundD], .decl (ofLean% Em.val), .decl (ofLean% Em.prop),
    .decl (ofLean% Em.u), .decl (ofLean% Em.u_spec), .decl (ofLean% Em.same), .decl (ofLean% Em.em)]

/-- **The list with a proof of excluded middle is accepted.** -/
theorem items_ok [LevelOracle] : ChecksGiven false Env.empty (listOf items) := checksB_sound (n := 60) (by decide +kernel)

/-- Another order: the quotients and `Quot.sound` first, `Classical.choice` last. -/
def items' : List Item :=
  [.decl (.ind eqS), .given quotBlock, .given [soundD], .decl (.ind iffS), .given [propextD], .decl (.ind nonemptyS), .given [choiceD]]

theorem items'_ok [LevelOracle] : ChecksGiven false Env.empty (listOf items') := checksB_sound (n := 60) (by decide +kernel)

/-! ## Its model -/

/-- All lists of `n` numbers below `N`. -/
def tuples (N : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (tuples N n).flatMap fun vs => (List.range N).map (· :: vs)

/-- **Every constant of a list at all level values below `N`.** -/
def grid (N : Nat) (ds : List Decl) : List (Name × List Nat) :=
  (ds.flatMap (·.stores)).flatMap fun p => (tuples N p.2.lparams.length).map (p.1, ·)

/-- The conditions of `CoversAll` that `levelCensus` does not check. -/
def closedB (N : Nat) (A : List (Name × List Nat)) (ds : List Decl) : Bool :=
  (ds.all fun d => match d with
    | .ind S => decide (S.nest = none) && A.all fun p => !decide (p.1 = S.name) || (S.ctors.all fun c => decide ((c.name, p.2) ∈ A)) &&
        (List.range N).all fun e => decide ((S.recName, if S.large then e :: p.2 else p.2) ∈ A)
    | _ => true) &&
  A.all fun p => !decide (p.1 = "Quot.sound") || decide ((soundAux, p.2) ∈ A)

theorem coversAll_of {N : Nat} {A : List (Name × List Nat)} {ds : List Decl} [LevelOracle] (hc : ChecksGiven false Env.empty ds)
    (h1 : levelCensus N A ds = true) (h2 : closedB N A ds = true) :
    CoversAll (fun c vs => (c, vs) ∈ A) N ds ∧ ∀ S, Decl.ind S ∈ ds → S.nest = none := by
  simp only [closedB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h2
  obtain ⟨h2, h3⟩ := h2
  refine ⟨⟨levelCensus_sound h1, fun S hS vs hvs => ?_, fun _ n hn => ?_⟩, fun S hS => ?_⟩
  · have h4 := h2 _ (hc.ind_of_find? hS)
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
      List.mem_range] at h4
    exact (h4.2 _ hvs).resolve_left fun h => h rfl
  · exact (h3 _ hn).resolve_left fun h => h rfl
  · have h4 := h2 _ hS
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
    exact h4.1

/-- The level values: every constant of the list at everything below 3. -/
def itemsAdm : Name → List Nat → Prop := fun c vs => (c, vs) ∈ grid 3 (listOf items)

theorem items_covers [LevelOracle] : CoversAll itemsAdm 3 (listOf items) ∧ ∀ S, Decl.ind S ∈ listOf items → S.nest = none :=
  coversAll_of items_ok (by decide +kernel) (by decide +kernel)

/-- **The list has one model**, in every set theory with the bound 3: every constant, the three axioms among them, is a member of its type at every level
value below 3, and `Quot.lift` computes. -/
theorem items_model [LevelOracle] {V : Type u} [BoundedFragment.IndLib V] (hb : BoundedFragment.SetLib.bound (V := V) = 3) :
    ∃ m : BlockModel V itemsAdm (applyAll (listOf items) Env.empty), IsModel V itemsAdm m.M (constantsOf (listOf items)) ∧ LiftComputes itemsAdm m.M := by
  obtain ⟨m, h1, h2⟩ := model_exists_all V items_ok itemsAdm (by omega) (by rw [hb]; exact items_covers.1) items_covers.2
  refine ⟨m, h1, h2 fun p hp => ⟨.defn p.1 p.2, ?_, by simp [Decl.stores, Decl.apply, Env.add, Env.empty]⟩⟩
  have h : Item.given quotBlock ∈ items := by simp [items]
  exact List.mem_flatMap.2 ⟨_, h, List.mem_map_of_mem hp⟩

/-- **No closed term within the bound proves `∀ p : Prop, p` in it.** -/
theorem items_no_proof_of_all [LevelOracle] {V : Type u} [BoundedFragment.IndLib V] (hb : BoundedFragment.SetLib.bound (V := V) = 3) {φ : Name → Nat} {t T : Expr}
    (hbt : Below itemsAdm 3 φ t) (ht : Infer (applyAll (listOf items) Env.empty) [] t T) :
    ¬ DefEq (applyAll (listOf items) Env.empty) [] T (.pi (.sort .zero) (.bvar 0)) :=
  no_proof_of_all V items_ok (by omega) (by rw [hb]; exact items_covers.1) items_covers.2 (by rw [hb]; exact hbt) ht

/-- **`Classical.choice` can be covered at every level value below any bound**; `choice_levels` says it cannot at another. -/
example (N : Nat) : CIBelow (allBelow N) N "Classical.choice" choiceCI := by
  intro φ ls hls hadm
  match ls, hls with
  | [l], _ =>
    have h1 : l.eval φ < N := hadm _ (by simp)
    refine ⟨?_, And.intro ?_ ?_⟩
    · show Below _ N φ (choiceTy l)
      simp [choiceTy, allBelow, h1]
    · intro _ h; cases h
    · intro _ _ _ _ _ h; cases h

/-! ## What must fail -/

theorem not_given {q : Bool} {E : Env} {gs : List Decl} (h : givenB q E gs = false) : ¬ Given q E gs := fun h' => by
  rw [givenB_iff.2 h'] at h; cases h

/-- The environment after some items. -/
def envOf (xs : List Item) : Env := applyAll (listOf xs) Env.empty

/-- Is the quotient block among them? -/
def blockIn (xs : List Item) : Bool := xs.any fun x => match x with
  | .given gs => isQuotBlock gs
  | .decl _ => false

/-- The entries are given after these items. -/
abbrev GivenAt (xs : List Item) (gs : List Decl) : Prop := Given (blockIn xs) (envOf xs) gs

-- the altered statement: `∀ {α : Sort u}, α`; another level name; `Nonempty` without a field; no `Nonempty` yet; a second time
def freeChoice : Decl := .defn "Classical.choice" { choiceCI with type := .pi (.sort (.param "u")) (.bvar 0) }
def nonemptyS' : IndSpec := { nonemptyS with ctors := [⟨"Nonempty.intro", [], []⟩] }
example : GivenAt [.decl (.ind nonemptyS)] [choiceD] := givenB_iff.1 (by decide +kernel)
example : ¬ GivenAt [.decl (.ind nonemptyS)] [freeChoice] := not_given (by decide +kernel)
example : ¬ GivenAt [.decl (.ind nonemptyS)] [.defn "choice" choiceCI] := not_given (by decide +kernel)
example : ¬ GivenAt [.decl (.ind nonemptyS')] [choiceD] := not_given (by decide +kernel)
example : ¬ GivenAt [] [choiceD] := not_given (by decide +kernel)
example : ¬ GivenAt [.decl (.ind nonemptyS), .given [choiceD]] [choiceD] := not_given (by decide +kernel)

-- `propext`: altered; over an `Iff` with one field; before `Iff`; before `Eq`
def allEqual : Decl := .defn "propext" ⟨[], .pi P0 (.pi P0 (eqE (.succ .zero) P0 (.bvar 1) (.bvar 0))), .assumed⟩
def iffS' : IndSpec := { iffS with ctors := [⟨"Iff.intro", [.ordinary (.pi (.bvar 1) (.bvar 1))], []⟩] }
example : GivenAt [.decl (.ind iffS), .decl (.ind eqS)] [propextD] := givenB_iff.1 (by decide +kernel)
example : ¬ GivenAt [.decl (.ind iffS), .decl (.ind eqS)] [allEqual] := not_given (by decide +kernel)
example : ¬ GivenAt [.decl (.ind iffS'), .decl (.ind eqS)] [propextD] := not_given (by decide +kernel)
example : ¬ GivenAt [.decl (.ind eqS)] [propextD] := not_given (by decide +kernel)
example : ¬ GivenAt [.decl (.ind iffS)] [propextD] := not_given (by decide +kernel)

-- `Quot.sound`: altered (without its hypothesis); before the quotient block; over a block that is not stored whole. The block: before `Eq`; twice
def soundAll : Decl := .defn "Quot.sound" { soundCI with type := .pi (.sort (.param "u")) (.pi (relTy 0) (.pi (.bvar 1) (.pi (.bvar 2)
  (eqTm (.param "u") (quotE (.param "u") (.bvar 3) (.bvar 2)) (mkE (.param "u") (.bvar 3) (.bvar 2) (.bvar 1))
    (mkE (.param "u") (.bvar 3) (.bvar 2) (.bvar 0)))))) }
example : GivenAt [.decl (.ind eqS), .given quotBlock] [soundD] := givenB_iff.1 (by decide +kernel)
example : ¬ GivenAt [.decl (.ind eqS), .given quotBlock] [soundAll] := not_given (by decide +kernel)
example : ¬ GivenAt [.decl (.ind eqS)] [soundD] := not_given (by decide +kernel)
example : ¬ GivenAt [.decl (.ind eqS), .given (quotBlock.take 5)] [soundD] := not_given (by decide +kernel)
example : ¬ GivenAt [] quotBlock := not_given (by decide +kernel)
example : ¬ GivenAt [.decl (.ind eqS), .given quotBlock] quotBlock := not_given (by decide +kernel)

/-- An entry without a value is accepted only as a given one. -/
theorem given_of_assumed [LevelOracle] {q : Bool} {E : Env} {c : Name} {ci : ConstInfo} {ds : List Decl} (h : ChecksGiven q E (.defn c ci :: ds))
    (hk : ci.kind = .assumed) (hc : c ≠ "Quot") : Given q E [.defn c ci] := by
  generalize hl : Decl.defn c ci :: ds = l at h
  cases h with
  | nil => cases hl
  | ok h =>
    cases hl
    obtain ⟨-, -, ⟨v, -, hv, -⟩, -⟩ := h
    rw [hk] at hv; cases hv
  | given h =>
    cases h with
    | propext h1 h2 h3 => cases hl; exact .propext h1 h2 h3
    | quot => injection hl with h1; injection h1 with h2; exact absurd h2 hc
    | sound h0 h1 h2 => cases hl; exact .sound h0 h1 h2
    | choice h1 h2 => cases hl; exact .choice h1 h2

/-- A block at the head of a list. -/
theorem tail_of_ind [LevelOracle] {q : Bool} {E : Env} {S : IndSpec} {ds : List Decl} (h : ChecksGiven q E (.ind S :: ds)) :
    ChecksGiven q (S.install E) ds := by
  generalize hl : Decl.ind S :: ds = l at h
  cases h with
  | nil => cases hl
  | ok _ _ h => cases hl; exact h
  | given h => cases h <;> cases hl

/-- **The whole list is refused** with the altered choice, which would prove everything. -/
theorem freeChoice_refused [LevelOracle] (ds : List Decl) : ¬ ChecksGiven false Env.empty (.ind nonemptyS :: freeChoice :: ds) := fun h =>
  absurd (given_of_assumed (tail_of_ind h) rfl (by decide)) (not_given (by decide +kernel))

/-- A list of declarations alone, stored where the quotient block's constants should be, does not make `Quot.sound` given: the flag says no. -/
example : ¬ Given false (envOf [.decl (.ind eqS), .given quotBlock]) [soundD] := not_given (by decide +kernel)

/-! ## The names of ours -/

/-- The statement of `Quot.sound` at level 1, proved by our `soundAux`, in an environment without the axiom `Quot.sound`. -/
def sneaky : Decl := .thm "sneaky" ⟨[], soundTy (.succ .zero), .assumed⟩ (.const soundAux [.succ .zero])

/-- **con-leche's check alone accepts a proof that names `soundAux`**; the condition `auxFree` of `ChecksGiven` refuses it. -/
theorem soundAux_usable [LevelOracle] : (addQuot (envOf [.decl (.ind eqS)])).find? "Quot.sound" = none ∧
    sneaky.Ok (addQuot (envOf [.decl (.ind eqS)])) ∧ auxFree sneaky = false :=
  ⟨by decide +kernel, okB_sound (n := 30) (by decide +kernel), by decide +kernel⟩

/-- info: 'BoundedFragment.choice_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BoundedFragment.choice_step
/-- info: 'BoundedFragment.model_exists_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BoundedFragment.model_exists_all
/-- info: 'BoundedFragment.no_proof_of_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BoundedFragment.no_proof_of_all
/-- info: 'BoundedFragment.sound_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BoundedFragment.sound_covered
/-- info: 'BoundedFragmentTests.items_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms items_model

end BoundedFragmentTests
