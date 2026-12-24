/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.5.0 (2026-12-03); 0.7.0 (2026-12-21): the four names (`nameCases`). Test tooling, not part
of the core.
-/
import ProvedCore

/-!
# The tests of the annotation comparison

Blocks built from the fragment's own generated terms (as `UnitTests.lean` builds its block
tests), with Lean's prelude's annotation definitions declared first:

* `outParam.{u} : Sort u → Sort u := fun α => α`, `optParam.{u} : (α : Sort u) → α → Sort u :=
  fun α _ => α`, and their must-fail variants;
* `P (γ : dom) : Type` with `P.mk : γ → P γ` and `P.rec.{u}`, at a parameter domain `dom` that
  carries an annotation (`outParam Type`, `optParam Type Prop`) or none (`Type`); its records
  either as Lean writes them (the recursor and its rules with the annotations consumed,
  `blkLean`) or with the generated recursor kept (`blkKept`);
* `W (F : outParam Type → Type) : Type` (an annotation inside a parameter's own Π domain, which
  Lean does not consume) and `R : Type 1` with `R.mk : outParam Type → R` (an annotated field,
  consumed inside the minor premise and in the rule).

Eight controls, each with its expected exit code and, where one is
named, its message; then positive controls and direct checks of `consumeHeadAnn`,
`annConsumedRec` and `annIdentB`. Several facts are also proved below by kernel evaluation.

(0.7.0) The four names judged where they are declared (`annNameWhy`, group `nameCases`): a definition of one
of them that is not the identity, at one, no or two level parameters, used or not, before or after the block;
a theorem, a type former and a constructor of such a name; ill-typed ones, still rejected; the four identities
in Lean's own form, accepted with a block that consumes each; and the control name `myParam`. Two expectations
of 0.5.0 changed with it, both because the declaration of `outParam` itself is now declined: control 3 (the
definition was accepted and the block rejected; now the definition is declined, and the block, whose parameter
`γ : outParam Type` is no longer known to be a sort, is declined before its records are compared) and control 4
(two level parameters: the same).
-/

open Fragment
open Checker.Translate (FDecl FRule FConst)

namespace WidenTests.Ann

def fc (n : Name) (lps : List Name) (T : Expr) : FConst := ⟨n, lps, T⟩
def one : Level := .succ .zero
def two : Level := .succ one
def lu : Level := .param "u"

/-! ## Lean's prelude's annotations, and must-fail variants -/

def outParamTy : Expr := .pi (.sort lu) (.sort lu)
/-- `outParam.{u} : Sort u → Sort u := fun α => α`. -/
def outParamDef : FDecl := .defn (fc "outParam" ["u"] outParamTy) (.lam (.sort lu) (.bvar 0))
/-- (control 3) `outParam := fun α => (fun x => x) α`: δβ-equal to the identity, not its shape. -/
def outParamBeta : FDecl :=
  .defn (fc "outParam" ["u"] outParamTy) (.lam (.sort lu) (.app (.lam (.sort lu) (.bvar 0)) (.bvar 0)))
/-- (control 4) `outParam.{u v} : Sort u → Sort u := fun α => α`: two level parameters. -/
def outParam2 : FDecl := .defn (fc "outParam" ["u", "v"] outParamTy) (.lam (.sort lu) (.bvar 0))
def optParamTy : Expr := .pi (.sort lu) (.pi (.bvar 0) (.sort lu))
/-- `optParam.{u} : (α : Sort u) → α → Sort u := fun α _ => α`. -/
def optParamDef : FDecl := .defn (fc "optParam" ["u"] optParamTy) (.lam (.sort lu) (.lam (.bvar 0) (.bvar 1)))
/-- `T0 : Type := Prop`. -/
def T0 : FDecl := .defn (fc "T0" [] (.sort one)) (.sort .zero)

/-- `outParam.{2} Type`, `outParam.{2, 0} Type`, `optParam.{2} Type Prop`. -/
def outT : Expr := .app (.const "outParam" [two]) (.sort one)
def outT2 : Expr := .app (.const "outParam" [two, .zero]) (.sort one)
def optT : Expr := .app (.app (.const "optParam" [two]) (.sort one)) (.sort .zero)

/-! ## Blocks -/

/-- A one-family block with no indices and no level parameters, in `Sort lvl`, its parameter
domains `params` (innermost first), its constructors `cs`; recursor `I.rec.{u}`. -/
def spec (I : Name) (params : List Expr) (lvl : Level) (cs : List CtorSpec) : IndSpec :=
  { name := I, lparams := [], params := params, indices := [], sort := lvl, ctors := cs,
    recName := I ++ ".rec", large := true, elim := "u" }

def rulesOf (S : IndSpec) (f : Expr → Expr) : List FRule := S.rules.map fun r => ⟨r.ctor, r.nfields, f r.rhs⟩

/-- The block's records, the recursor's type and rules given. -/
def blkWith (S : IndSpec) (recTy : Expr) (rules : List FRule) : FDecl :=
  .induct [⟨fc S.name [] S.indType, S.nP, 0, S.ctors.map (·.name)⟩]
    (S.ctors.map fun c =>
      { c := fc c.name [] (S.ctorType c), induct := S.name, numParams := S.nP, numFields := c.fields.length })
    [⟨fc S.recName ["u"] recTy, S.nP, 1, S.n, 0, S.isK, rules⟩]

/-- As Lean writes it: the recursor's type and rules with Lean's annotations consumed. -/
def blkLean (S : IndSpec) : FDecl :=
  blkWith S (ProvedCore.consumeRecAnn S S.recType) (rulesOf S (ProvedCore.consumeRecAnn S))
/-- The generated recursor, annotations kept (Lean never writes this when something is consumed). -/
def blkKept (S : IndSpec) : FDecl := blkWith S S.recType (rulesOf S id)

def mkP : CtorSpec := ⟨"P.mk", [.ordinary (.bvar 0)], []⟩
def specP (dom : Expr) : IndSpec := spec "P" [dom] one [mkP]
def specW : IndSpec := spec "W" [.pi outT (.sort one)] one [⟨"W.mk", [], []⟩]
def specR : IndSpec := spec "R" [] two [⟨"R.mk", [.ordinary outT], []⟩]

/-- Replace the first binder domain of a Π. -/
def replaceFirstDom (D : Expr) : Expr → Expr
  | .pi _ B => .pi D B
  | e => e

/-- `P.rec.{2} T0 (fun _ => Type) (fun x => Prop) (P.mk T0 X)`, which is `Prop` only by ι
(`P.rec`'s rule for `P.mk`), with `X := ∀ p : Prop, p`. -/
def X : Expr := .pi (.sort .zero) (.bvar 0)
def iotaTy : Expr :=
  Expr.mkAppN (.const "P.rec" [two])
    [.const "T0" [], .lam (.app (.const "P" []) (.const "T0" [])) (.sort one), .lam (.const "T0" []) (.sort .zero),
     Expr.mkAppN (.const "P.mk" []) [.const "T0" [], X]]
/-- A definition of type `iotaTy` with value `X : Prop`: accepted only if ι fires. -/
def iotaP : FDecl := .defn (fc "iotaP" [] iotaTy) X

/-! ## Facts proved by kernel evaluation -/

/-- (control 7) Nothing to consume: the identity, on the recursor and on every rule. -/
theorem consume_free_recType : ProvedCore.consumeRecAnn (specP (.sort one)) (specP (.sort one)).recType =
    (specP (.sort one)).recType := by decide +kernel
theorem consume_free_rules : (specP (.sort one)).rules.map (fun r => ProvedCore.consumeRecAnn (specP (.sort one)) r.rhs) =
    (specP (.sort one)).rules.map (·.rhs) := by decide +kernel
theorem consumed_free : ProvedCore.annConsumedRec (specP (.sort one)) = [] := by decide +kernel
theorem consumed_outParam : ProvedCore.annConsumedRec (specP outT) = ["outParam", "outParam"] := by decide +kernel
theorem consumed_optParam : ProvedCore.annConsumedRec (specP optT) = ["optParam", "optParam"] := by decide +kernel
/-- (control 8) Nothing consumed inside a parameter's own Π domain. -/
theorem consumed_param_pi : ProvedCore.annConsumedRec specW = [] := by decide +kernel
/-- An annotated field: consumed in the minor premise's telescope (rule 2), in the rule's minor
domain (rule 2) and at the rule's field binder (rule 1). -/
theorem consumed_field : ProvedCore.annConsumedRec specR = ["outParam", "outParam", "outParam"] := by decide +kernel
/-- (control 4) An annotation at two levels is not consumed (con-leche's `annEq` asks one). -/
theorem consumed_two_levels : ProvedCore.annConsumedRec (specP outT2) = [] := by decide +kernel

/-! ## Runs -/

def summ (ds : List FDecl) (list : Bool) : ProvedCore.Summary := ProvedCore.summarize (ProvedCore.run ds 1000000) list
def hasSub (s pat : String) : Bool := (s.splitOn pat).length > 1
/-- 0.3.2's recursor message as the first line of a reject (the `(` right after it: nothing appended). -/
def recMsg (I : Name) : String :=
  s!"REJECTED: inductive block {I}: {I}.rec's type is not the recursor generated from the block ("
/-- The annotation message (since 0.9.2 a decline). -/
def annMsg (I n : Name) : String :=
  s!"ASSUMED inductive type {I} (a member of a declined block: the recursor generated for {I} consumes the annotation {n}, which is not stored as the identity on its type argument"
/-- (0.7.0) The reason a declaration of the name `n` is declined, written out here (the text both programs print). -/
def nameWhy (n : Name) : String :=
  s!"{n} is a name Lean's kernel removes from binder types, and it is not declared as the identity on its type argument"

def rejectsWith (ds : List FDecl) (pat : String) : Bool :=
  let s := summ ds false
  s.code == 1 && hasSub s.first pat

def accepts (ds : List FDecl) : Bool := (summ ds false).code == 0

/-- A case that carries what it got in its name when it fails. -/
def named (name : String) (ok : Bool) (s : ProvedCore.Summary) : String × Bool :=
  if ok then (name, true)
  else (s!"{name} (got: {(s!"{s.code} {s.first} {s.detail}".replace "\n" "\\n").replace "\r" "\\r"})", false)

/-- Exit 2, with the exact report line `line` among the `--list` lines. -/
def declinesWith (name : String) (ds : List FDecl) (line : String) : String × Bool :=
  let s := summ ds true
  named name (s.code == 2 && s.first.startsWith "DECLINED: " && s.detail.contains line) s
def acceptsAll (name : String) (ds : List FDecl) (lines : List String) : String × Bool :=
  let s := summ ds true
  named name (s.code == 0 && lines.all fun l => s.detail.contains l) s
def rejectsAt (name : String) (ds : List FDecl) (pat : String) : String × Bool :=
  let s := summ ds true
  named name (s.code == 1 && hasSub s.first pat && !(s.first :: s.detail).any (hasSub · "is a name Lean's kernel removes")) s

/-- The file's recursor for `P` as Lean writes it at the annotation `outT`, with its parameter
domain then replaced by `D`. -/
def blkPLeanRecWith (dom D : Expr) : FDecl :=
  blkWith (specP dom) (replaceFirstDom D (ProvedCore.consumeRecAnn (specP outT) (specP outT).recType))
    (rulesOf (specP outT) (ProvedCore.consumeRecAnn (specP outT)))

/-! ## `annIdentB` directly -/

def envOf (cs : List (Name × ConstInfo)) : Name → Option ConstInfo := fun n => cs.lookup n
def idVal : Expr := .lam (.sort lu) (.bvar 0)
def outCI : ConstInfo := ⟨["u"], outParamTy, .defn idVal⟩
def synTy : Expr := .const "Lean.Syntax" []
def autoTy : Expr := .pi (.sort lu) (.pi synTy (.sort lu))
def autoCI : ConstInfo := ⟨["u"], autoTy, .defn (.lam (.sort lu) (.lam synTy (.bvar 1)))⟩
def missingCI (ps : List Name) : ConstInfo := ⟨ps, synTy, .assumed⟩

def identCases : List (String × Bool) := [
  ("annIdentB-outParam-identity", ProvedCore.annIdentB (envOf [("outParam", outCI)]) "outParam" == true),
  ("annIdentB-semiOutParam-identity", ProvedCore.annIdentB (envOf [("semiOutParam", outCI)]) "semiOutParam" == true),
  ("annIdentB-outParam-two-levels-false",
    ProvedCore.annIdentB (envOf [("outParam", ⟨["u", "v"], outParamTy, .defn idVal⟩)]) "outParam" == false),
  ("annIdentB-outParam-beta-false",
    ProvedCore.annIdentB (envOf [("outParam", ⟨["u"], outParamTy,
      .defn (.lam (.sort lu) (.app (.lam (.sort lu) (.bvar 0)) (.bvar 0)))⟩)]) "outParam" == false),
  ("annIdentB-outParam-assumed-false",
    ProvedCore.annIdentB (envOf [("outParam", ⟨["u"], outParamTy, .assumed⟩)]) "outParam" == false),
  ("annIdentB-outParam-absent-false", ProvedCore.annIdentB (envOf []) "outParam" == false),
  ("annIdentB-not-an-annotation-false", ProvedCore.annIdentB (envOf [("myId", outCI)]) "myId" == false),
  ("annIdentB-outParam-arity-2-value-false",
    ProvedCore.annIdentB (envOf [("outParam", ⟨["u"], optParamTy, .defn (.lam (.sort lu) (.lam (.bvar 0) (.bvar 1)))⟩)])
      "outParam" == false),
  ("annIdentB-optParam-identity",
    ProvedCore.annIdentB (envOf [("optParam", ⟨["u"], optParamTy, .defn (.lam (.sort lu) (.lam (.bvar 0) (.bvar 1)))⟩)])
      "optParam" == true),
  ("annIdentB-autoParam-witness",
    ProvedCore.annIdentB (envOf [("autoParam", autoCI), ("Lean.Syntax.missing", missingCI [])]) "autoParam" == true),
  ("annIdentB-autoParam-no-witness-false", ProvedCore.annIdentB (envOf [("autoParam", autoCI)]) "autoParam" == false),
  ("annIdentB-autoParam-witness-at-a-level-false",
    ProvedCore.annIdentB (envOf [("autoParam", autoCI), ("Lean.Syntax.missing", missingCI ["u"])]) "autoParam" == false)
]

/-! ## `consumeHeadAnn` directly -/

def a0 : Expr := .const "A" []
def headCases : List (String × Bool) := [
  ("consumeHeadAnn-nested",
    ProvedCore.Expr.consumeHeadAnn (.app (.const "outParam" [one]) (.app (.app (.const "optParam" [one]) a0) (.bvar 3)))
      == (a0, ["outParam", "optParam"])),
  ("consumeHeadAnn-semiOutParam", ProvedCore.Expr.consumeHeadAnn (.app (.const "semiOutParam" [one]) a0) == (a0, ["semiOutParam"])),
  ("consumeHeadAnn-autoParam", ProvedCore.Expr.consumeHeadAnn (.app (.app (.const "autoParam" [one]) a0) (.bvar 0)) == (a0, ["autoParam"])),
  ("consumeHeadAnn-no-level-kept",
    ProvedCore.Expr.consumeHeadAnn (.app (.const "outParam" []) a0) == (.app (.const "outParam" []) a0, [])),
  ("consumeHeadAnn-two-levels-kept",
    ProvedCore.Expr.consumeHeadAnn (.app (.const "outParam" [one, one]) a0) == (.app (.const "outParam" [one, one]) a0, [])),
  ("consumeHeadAnn-outParam-two-args-kept",
    ProvedCore.Expr.consumeHeadAnn (.app (.app (.const "outParam" [one]) a0) a0) ==
      (.app (.app (.const "outParam" [one]) a0) a0, [])),
  ("consumeHeadAnn-optParam-one-arg-kept",
    ProvedCore.Expr.consumeHeadAnn (.app (.const "optParam" [one]) a0) == (.app (.const "optParam" [one]) a0, [])),
  ("consumeHeadAnn-other-name-kept",
    ProvedCore.Expr.consumeHeadAnn (.app (.const "Out" [one]) a0) == (.app (.const "Out" [one]) a0, [])),
  ("consumeHeadAnn-under-a-binder-kept",
    ProvedCore.Expr.consumeHeadAnn (.pi a0 (.app (.const "outParam" [one]) a0)) ==
      (.pi a0 (.app (.const "outParam" [one]) a0), []))
]

/-! ## The eight controls, and positive controls -/

def runCases : List (String × Bool) := [
  -- (1) outParam the identity, the file's recursor consumed: accepted, and its rule fires (iotaP)
  ("c1-outParam-consumed-accepted", accepts [outParamDef, T0, blkLean (specP outT), iotaP]),
  ("c1-rule-fires",
    let s := summ [outParamDef, T0, blkLean (specP outT), iotaP] true
    s.code == 0 && s.detail.contains "ACCEPTED definition iotaP" && s.detail.contains "ACCEPTED recursor P.rec"),
  ("c1-consumed-names", ProvedCore.annConsumedRec (specP outT) == ["outParam", "outParam"]),
  ("c1-the-file-recursor-differs-from-the-generated",
    ProvedCore.consumeRecAnn (specP outT) (specP outT).recType != (specP outT).recType),
  -- (2) the file's recursor keeping the annotation: rejected, 0.3.2's message
  ("c2-annotation-kept-rejected", rejectsWith [outParamDef, blkKept (specP outT)] (recMsg "P")),
  -- (3) outParam δβ-equal to the identity but not its shape: (0.7.0) the definition is declined, and the block after
  -- it too (until 0.6.3 the definition was accepted and the block rejected with the annotation message)
  declinesWith "c3-beta-identity-definition-declined" [outParamBeta, blkLean (specP outT)]
    s!"DECLINED definition outParam: {nameWhy "outParam"}",
  ("c3-beta-identity-block-not-accepted",
    let s := summ [outParamBeta, blkLean (specP outT)] true
    s.detail.any (·.startsWith "ASSUMED inductive type P ") && !s.detail.contains "ACCEPTED inductive type P"),
  -- the annotation message itself, on a block whose check never needs the annotation unfolded (an ordinary field);
  -- it is declined after outParam, which is declined where it is declared (until 0.9.1 it was rejected, and con-leche and nanoda accept such files)
  ("c3-consumed-name-not-the-identity-declined",
    let s := summ [outParamBeta, blkLean specR] true
    s.code == 2 && s.detail.any (hasSub · (annMsg "R" "outParam"))),
  -- (4) outParam at two level parameters: (0.7.0) declined where it is declared, identity or not (until 0.6.3 the
  -- block was rejected: an annotation at two levels is not consumed, so the file's consumed recursor differs from
  -- the generated one); annIdentB is false on it (identCases)
  declinesWith "c4-two-levels-definition-declined" [outParam2, blkPLeanRecWith outT2 (.sort one)]
    s!"DECLINED definition outParam: {nameWhy "outParam"}",
  ("c4-two-levels-nothing-consumed", ProvedCore.annConsumedRec (specP outT2) == []),
  -- (5) the recursor differing in another way (its parameter at another universe): 0.3.2's message
  ("c5-parameter-universe-rejected", rejectsWith [outParamDef, blkPLeanRecWith outT (.sort two)] (recMsg "P")),
  -- (6) an optParam parameter: accepted
  ("c6-optParam-accepted", accepts [optParamDef, blkLean (specP optT)]),
  ("c6-optParam-consumed-names", ProvedCore.annConsumedRec (specP optT) == ["optParam", "optParam"]),
  ("c6-optParam-kept-rejected", rejectsWith [optParamDef, blkKept (specP optT)] (recMsg "P")),
  -- (7) consumeRecAnn on terms with no annotation is the identity (also proved above by decide +kernel)
  ("c7-identity-recType", ProvedCore.consumeRecAnn (specP (.sort one)) (specP (.sort one)).recType == (specP (.sort one)).recType),
  ("c7-identity-rules",
    (specP (.sort one)).rules.all fun r => ProvedCore.consumeRecAnn (specP (.sort one)) r.rhs == r.rhs),
  ("c7-identity-nothing-consumed", ProvedCore.annConsumedRec (specP (.sort one)) == []),
  -- (8) nothing consumed inside a parameter's own Π domain: the recursor Lean writes (the inner annotation
  -- kept) accepted; the same with the inner annotation consumed rejected (the false-reject probe: a deeper
  -- consumption would reject Lean's own recursor)
  ("c8-param-pi-nothing-consumed", ProvedCore.annConsumedRec specW == []),
  ("c8-param-pi-as-Lean-writes-accepted", accepts [outParamDef, blkLean specW]),
  ("c8-param-pi-over-consumed-rejected",
    rejectsWith [outParamDef, blkWith specW (replaceFirstDom (.pi (.sort one) (.sort one)) specW.recType) (rulesOf specW id)]
      (recMsg "W")),
  -- positive controls: the same block without annotations accepted; with no outParam declared before it,
  -- an annotated block rejected
  ("pos-no-annotation-accepted", accepts [blkLean (specP (.sort one))]),
  ("pos-no-annotation-kept-is-Lean", accepts [blkKept (specP (.sort one))]),
  ("pos-annotated-field-accepted", accepts [outParamDef, blkLean specR]),
  ("pos-annotated-field-consumed-names", ProvedCore.annConsumedRec specR == ["outParam", "outParam", "outParam"]),
  ("pos-annotated-field-kept-rejected", rejectsWith [outParamDef, blkKept specR] (recMsg "R")),
  ("pos-control-block-alone-accepted", accepts [outParamDef, T0, blkLean (specP outT)])
]

/-! ## (0.7.0) The four names, judged where they are declared -/

def semiOutParamDef : FDecl := .defn (fc "semiOutParam" ["u"] outParamTy) idVal
/-- `Lean.Syntax : Type` with the one constructor `Lean.Syntax.missing` (Lean's own has more, and is a nested block,
which this program declines; `autoParam`'s test asks only for this constant), and the prelude's `autoParam`. -/
def synBlk : FDecl := blkKept (spec "Lean.Syntax" [] one [⟨"Lean.Syntax.missing", [], []⟩])
def autoParamDef : FDecl := .defn (fc "autoParam" ["u"] autoTy) (.lam (.sort lu) (.lam synTy (.bvar 1)))
def semiT : Expr := .app (.const "semiOutParam" [two]) (.sort one)
def autoT : Expr := .app (.app (.const "autoParam" [two]) (.sort one)) (.const "Lean.Syntax.missing" [])

/-- `n.{u} : Sort u → Sort u := fun α => α → α`: well typed, not the identity. -/
def arrDef (n : Name) : FDecl := .defn (fc n ["u"] outParamTy) (.lam (.sort lu) (.pi (.bvar 0) (.bvar 1)))
/-- `n.{u} : (α : Sort u) → α → Sort u := fun α _ => α → α`. -/
def arrDef2 (n : Name) : FDecl :=
  .defn (fc n ["u"] optParamTy) (.lam (.sort lu) (.lam (.bvar 0) (.pi (.bvar 1) (.bvar 2))))
def typeArr : Expr := .pi (.sort one) (.sort one)
/-- `outParam : Type → Type`, no level parameter: `fun α => α → α`, and the identity. -/
def arr0 : FDecl := .defn (fc "outParam" [] typeArr) (.lam (.sort one) (.pi (.bvar 0) (.bvar 1)))
def id0 : FDecl := .defn (fc "outParam" [] typeArr) (.lam (.sort one) (.bvar 0))
/-- `outParam.{u, v} : Sort u → Sort u := fun α => α → α`. -/
def arrLv2 : FDecl := .defn (fc "outParam" ["u", "v"] outParamTy) (.lam (.sort lu) (.pi (.bvar 0) (.bvar 1)))
/-- `n : ∀ p : Prop, p → p`, and a value of another type (`Prop`). -/
def taut : Expr := .pi (.sort .zero) (.pi (.bvar 0) (.bvar 1))
def thmNamed (n : Name) : FDecl := .thm (fc n [] taut) (.lam (.sort .zero) (.lam (.bvar 0) (.bvar 0)))
def thmBad (n : Name) : FDecl := .thm (fc n [] taut) (.sort .zero)
/-- A block whose type former has the name; one whose constructor has it. -/
def specFormer (n : Name) : IndSpec := spec n [] one [⟨n ++ ".mk", [], []⟩]
def specCtor (n : Name) : IndSpec := spec "C0" [] one [⟨"C0.a", [], []⟩, ⟨n, [], []⟩]

def declLine (kind n : Name) : String := s!"DECLINED {kind} {n}: {nameWhy n}"
def assumedLine (kind m n : Name) : String := s!"ASSUMED {kind} {m} (a member of a declined block: {nameWhy n})"

def fourNames : List Name := ["outParam", "semiOutParam", "optParam", "autoParam"]

def nameCases : List (String × Bool) :=
  -- not the identity: declined, used or not
  [declinesWith "name-outParam-arrow-unused-declined" [arrDef "outParam"] (declLine "definition" "outParam"),
   declinesWith "name-semiOutParam-arrow-declined" [arrDef "semiOutParam"] (declLine "definition" "semiOutParam"),
   declinesWith "name-optParam-arrow-declined" [arrDef2 "optParam"] (declLine "definition" "optParam"),
   declinesWith "name-autoParam-arrow-declined" [arrDef2 "autoParam"] (declLine "definition" "autoParam"),
   acceptsAll "name-control-myParam-arrow-accepted" [arrDef "myParam", arrDef2 "myParam2"]
     ["ACCEPTED definition myParam", "ACCEPTED definition myParam2"],
   declinesWith "name-outParam-no-level-arrow-declined" [arr0] (declLine "definition" "outParam"),
   declinesWith "name-outParam-no-level-identity-declined" [id0] (declLine "definition" "outParam"),
   declinesWith "name-outParam-two-levels-arrow-declined" [arrLv2] (declLine "definition" "outParam"),
   declinesWith "name-outParam-two-levels-identity-declined" [outParam2] (declLine "definition" "outParam"),
   -- the arity goes with the name: optParam's own value under the name outParam, and outParam's under optParam
   declinesWith "name-outParam-with-two-arguments-declined"
     [.defn (fc "outParam" ["u"] optParamTy) (.lam (.sort lu) (.lam (.bvar 0) (.bvar 1)))] (declLine "definition" "outParam"),
   declinesWith "name-optParam-with-one-argument-declined" [.defn (fc "optParam" ["u"] outParamTy) idVal]
     (declLine "definition" "optParam"),
   -- where it stands does not matter: after the block, which is accepted
   declinesWith "name-outParam-arrow-last-declined" [blkLean (specP (.sort one)), arrDef "outParam"]
     (declLine "definition" "outParam"),
   ("name-outParam-arrow-last-the-block-before-it-accepted",
     (summ [blkLean (specP (.sort one)), arrDef "outParam"] true).detail.contains "ACCEPTED inductive type P")] ++
  -- a theorem, a type former, a constructor of each name; the recursor's name ends in .rec, so it never is one
  (fourNames.flatMap fun n =>
    [declinesWith s!"name-theorem-{n}-declined" [thmNamed n] (declLine "theorem" n),
     declinesWith s!"name-type-{n}-declined" [blkKept (specFormer n)] (assumedLine "inductive type" n n),
     declinesWith s!"name-constructor-{n}-declined" [blkKept (specCtor n)] (assumedLine "constructor" n n)]) ++
  [acceptsAll "name-control-theorem-type-constructor-myParam-accepted"
     [thmNamed "t.myParam", blkKept (specFormer "myParam"), blkKept (specCtor "C0.myParam")]
     ["ACCEPTED theorem t.myParam", "ACCEPTED inductive type myParam", "ACCEPTED constructor C0.myParam"],
   -- ill typed: rejected with its own reason, the name not mentioned
   rejectsAt "name-ill-typed-definition-rejected" [.defn (fc "outParam" ["u"] outParamTy) (.sort .zero)]
     "REJECTED: definition outParam: the value's type is not the declared type",
   rejectsAt "name-ill-typed-theorem-rejected" [thmBad "outParam"]
     "REJECTED: theorem outParam: the value's type is not the declared type",
   rejectsAt "name-ill-typed-block-rejected" [blkWith (specFormer "outParam") (.sort .zero) (rulesOf (specFormer "outParam") id)]
     "REJECTED: inductive block outParam: outParam.rec's type is not the recursor generated from the block",
   -- Lean's own four, each accepted with a block whose recursor consumes it
   acceptsAll "name-outParam-identity-accepted" [outParamDef, blkLean (specP outT)]
     ["ACCEPTED definition outParam", "ACCEPTED recursor P.rec"],
   acceptsAll "name-semiOutParam-identity-accepted" [semiOutParamDef, blkLean (specP semiT)]
     ["ACCEPTED definition semiOutParam", "ACCEPTED recursor P.rec"],
   acceptsAll "name-optParam-identity-accepted" [optParamDef, blkLean (specP optT)]
     ["ACCEPTED definition optParam", "ACCEPTED recursor P.rec"],
   acceptsAll "name-autoParam-identity-over-Lean.Syntax-accepted" [synBlk, autoParamDef, blkLean (specP autoT)]
     ["ACCEPTED definition autoParam", "ACCEPTED recursor P.rec"],
   ("name-each-of-the-four-consumed", [outT, semiT, optT, autoT].map (fun t => ProvedCore.annConsumedRec (specP t)) ==
     fourNames.map fun n => [n, n]),
   -- autoParam over a type with no stored ".missing": annIdentB's verdict, kept (Lean accepts it: a known wrong refusal)
   declinesWith "name-autoParam-no-witness-declined"
     [blkKept (spec "Syn" [] one [⟨"Syn.mk", [], []⟩]),
      .defn (fc "autoParam" ["u"] (.pi (.sort lu) (.pi (.const "Syn" []) (.sort lu))))
        (.lam (.sort lu) (.lam (.const "Syn" []) (.bvar 1)))] (declLine "definition" "autoParam"),
   -- the test directly: the same verdict as annIdentB once the definition is stored
   ("annNameWhy-other-name-none", ProvedCore.annNameWhy (envOf []) "myParam" [] none == none),
   ("annNameWhy-message", ProvedCore.annNameWhy (envOf []) "optParam" ["u"] (some idVal) == some (nameWhy "optParam")),
   ("annNameWhy-agrees-with-annIdentB",
     let vals : List Expr := [idVal, .lam (.sort lu) (.lam (.bvar 0) (.bvar 1)), .lam (.sort lu) (.lam synTy (.bvar 1)), .sort .zero]
     let envs : List (List (Name × ConstInfo)) := [[], [("Lean.Syntax.missing", missingCI [])]]
     fourNames.all fun n => vals.all fun v => envs.all fun e => [["u"], [], ["u", "v"]].all fun ps =>
       (ProvedCore.annNameWhy (envOf e) n ps (some v)).isNone ==
         ProvedCore.annIdentB (envOf ((n, ⟨ps, outParamTy, .defn v⟩) :: e)) n),
   ("annNameWhy-some-pass-in-that-table",
     (ProvedCore.annNameWhy (envOf [("Lean.Syntax.missing", missingCI [])]) "autoParam" ["u"]
       (some (.lam (.sort lu) (.lam synTy (.bvar 1))))).isNone)]

/-- (name, passed) for every test of this group; the runner fails an empty list. -/
def cases : List (String × Bool) := runCases ++ headCases ++ identCases ++ nameCases

end WidenTests.Ann
