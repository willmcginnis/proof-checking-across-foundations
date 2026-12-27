/-
SPDX-License-Identifier: MIT OR Apache-2.0
Shared by the files on eight operations on numbers, `Nat.div` to `Nat.xor`.
-/
import ProvedCore.Numbers.Eval
import ProvedCore.Numbers.Strings
import ProvedCore.Numbers.Pieces.Gcd.Statement
import ProvedCore.Numbers.Pieces.ShiftLeft.Statement
import ProvedCore.Numbers.Pieces.ShiftRight.Statement
import ProvedCore.Numbers.Pieces.Land.Statement
import ProvedCore.Numbers.Pieces.Lor.Statement
import ProvedCore.Numbers.Pieces.Xor.Statement

/-!
# Does an environment store what a statement asks? A test, with the proof

As `NumEnv.check` (Numbers/Eval.lean) for the first six, this is for the eight others: a yes is a proof of `DivOk w env` and so on, by lookups and
term comparisons. ProvedCoreTests/Numbers/PiecesTests.lean runs it on the libraries of Lean 4.34.1 and 4.36.0, so that no
statement speaks about environments that do not exist. Since 0.19.0 the core uses it (`NumEnv.checkAll`, More.lean).
-/

namespace ProvedCore.Numbers

open Fragment

variable {env : Env}

def boolOk? (look : Look env) : Option (PLift (BoolOk env)) := do
  let ⟨a⟩ ← isInd? look _ _ _ _; let ⟨b⟩ ← isConst? look _ _ _; let ⟨c⟩ ← isConst? look _ _ _
  let ⟨d⟩ ← isRec? look _ _ _ _ _ _
  pure ⟨⟨a, b, c, d⟩⟩

def orderOk? (look : Look env) : Option (PLift (OrderOk env)) := do
  let ⟨a⟩ ← isInd? look _ _ _ _; let ⟨b⟩ ← isConst? look _ _ _; let ⟨c⟩ ← isRec? look _ _ _ _ _ _
  let ⟨d⟩ ← isDef? look _ _ _; let ⟨e⟩ ← isDef? look _ _ _
  let ⟨f⟩ ← isInd? look _ _ _ _; let ⟨g⟩ ← isConst? look _ _ _; let ⟨i⟩ ← isRec? look _ _ _ _ _ _
  let ⟨j⟩ ← isDef? look _ _ _; let ⟨k⟩ ← isDef? look _ _ _; let ⟨l⟩ ← isDef? look _ _ _
  pure ⟨⟨a, b, c, d, e, f, g, i, j, k, l⟩⟩

def decOk34? (look : Look env) : Option (PLift (DecOk env)) := do
  let ⟨x⟩ ← (NumEnv.check look).ble; let ⟨y⟩ ← boolOk? look; let ⟨z⟩ ← orderOk? look
  let ⟨a⟩ ← isDef? look _ _ _; let ⟨b⟩ ← isDef? look _ _ _; let ⟨c⟩ ← isDef? look _ _ _; let ⟨d⟩ ← isDef? look _ _ _
  let ⟨e⟩ ← isInd? look _ _ _ _; let ⟨f⟩ ← isConst? look _ _ _; let ⟨g⟩ ← isConst? look _ _ _
  let ⟨i⟩ ← isRec? look _ _ _ _ _ _; let ⟨j⟩ ← isDef? look _ _ _; let ⟨k⟩ ← isDef? look _ _ _
  let ⟨l⟩ ← isDef? look _ _ _; let ⟨m⟩ ← isDef? look _ _ _
  pure ⟨{ x with
    bind := y.bind, btrue := y.btrue, bfalse := y.bfalse, brecr := y.brecr, bcases := a, bdm := b, bd := c, bdi := d
    dind := e, dfalse := f, dtrue := g, drecr := i, dcases := j, dite := k
    leInd := z.leInd, leMk := z.leMk, leRec := z.leRec, leLe := z.leLe, leInst := z.leInst
    ltInd := z.ltInd, ltMk := z.ltMk, ltRec := z.ltRec, ltLt := z.ltLt, ltInst := z.ltInst, natLt := z.natLt
    decLe := l, decLt := m }⟩

def decOk36? (look : Look env) : Option (PLift (DecOk36 env)) := do
  let ⟨x⟩ ← (NumEnv.check look).ble; let ⟨y⟩ ← boolOk? look; let ⟨z⟩ ← orderOk? look
  let ⟨a⟩ ← isDef? look _ _ _; let ⟨b⟩ ← isInd? look _ _ _ _; let ⟨c⟩ ← isConst? look _ _ _
  let ⟨d⟩ ← isRec? look _ _ _ _ _ _; let ⟨e⟩ ← isDef? look _ _ _; let ⟨f⟩ ← isDef? look _ _ _
  let ⟨g⟩ ← isDef? look _ _ _; let ⟨i⟩ ← isDef? look _ _ _
  pure ⟨{ x, y, z with bcases := a, dind := b, dmk := c, drecr := d, decide := e, dite := f, decLe := g, decLt := i }⟩

def leOk? (look : Look env) : (w : LeansVersion) → Option (PLift (LeOk w env))
  | .v4_34_1 => decOk34? look
  | .v4_36_0 => decOk36? look

def iteOk? (look : Look env) : (w : LeansVersion) → Option (PLift (IteOk w env))
  | .v4_34_1 => do let ⟨x⟩ ← decOk34? look; let ⟨a⟩ ← isDef? look _ _ _; pure ⟨(⟨x, a⟩ : IteOk34 env)⟩
  | .v4_36_0 => do let ⟨x⟩ ← decOk36? look; let ⟨a⟩ ← isDef? look _ _ _; pure ⟨(⟨x, a⟩ : IteOk36 env)⟩

def eqOk? (look : Look env) : (w : LeansVersion) → Option (PLift (EqOk w env))
  | .v4_34_1 => do
    let ⟨x⟩ ← iteOk? look .v4_34_1; let ⟨y⟩ ← (NumEnv.check look).beq
    let ⟨a⟩ ← isDef? look _ _ _; let ⟨b⟩ ← isDef? look _ _ _; let ⟨c⟩ ← isDef? look _ _ _
    pure ⟨({ (x : IteOk34 env), y with nem := a, ne := b, nei := c } : EqOk34 env)⟩
  | .v4_36_0 => do
    let ⟨x⟩ ← iteOk? look .v4_36_0; let ⟨y⟩ ← (NumEnv.check look).beq
    let ⟨a⟩ ← isDef? look _ _ _; let ⟨b⟩ ← isDef? look _ _ _; let ⟨c⟩ ← isDef? look _ _ _; let ⟨d⟩ ← isDef? look _ _ _
    let ⟨e⟩ ← isDef? look _ _ _; let ⟨f⟩ ← isDef? look _ _ _; let ⟨g⟩ ← isDef? look _ _ _
    pure ⟨({ (x : IteOk36 env), y with ne := a, nei := b, bnot := c, bandm := d, bbeq := e, bd := f, bdi := g } : EqOk36 env)⟩

def decideOk? (look : Look env) : (w : LeansVersion) → Option (PLift (DecideOk w env))
  | .v4_34_1 => do let ⟨x⟩ ← eqOk? look .v4_34_1; let ⟨a⟩ ← isDef? look _ _ _; pure ⟨(⟨x, a⟩ : DecideOk34 env)⟩
  | .v4_36_0 => eqOk? look .v4_36_0

def opOk? (look : Look env) (N : OpNames) : Option (PLift (OpOk N env)) := do
  let ⟨a⟩ ← isInd? look _ _ _ _; let ⟨b⟩ ← isConst? look _ _ _; let ⟨c⟩ ← isRec? look _ _ _ _ _ _; let ⟨d⟩ ← isDef? look _ _ _
  let ⟨e⟩ ← isInd? look _ _ _ _; let ⟨f⟩ ← isConst? look _ _ _; let ⟨g⟩ ← isRec? look _ _ _ _ _ _; let ⟨i⟩ ← isDef? look _ _ _
  let ⟨j⟩ ← isDef? look _ _ _; let ⟨k⟩ ← isDef? look _ _ _
  pure ⟨⟨a, b, c, d, e, f, g, i, j, k⟩⟩

def divOk? (look : Look env) (w : LeansVersion) : Option (PLift (DivOk w env)) := do
  let ⟨x⟩ ← (NumEnv.check look).add; let ⟨y⟩ ← (NumEnv.check look).sub; let ⟨a⟩ ← leOk? look w
  let ⟨b⟩ ← opOk? look addN; let ⟨c⟩ ← opOk? look subN
  let ⟨d⟩ ← isDef? look _ _ _; let ⟨e⟩ ← isDef? look _ _ _; let ⟨f⟩ ← isDef? look _ _ _; let ⟨g⟩ ← isDef? look _ _ _
  pure ⟨{ x, y with dec := a, hadd := b, hsub := c, dgm := d, dgf := e, dgo := f, div := g }⟩

def modOk? (look : Look env) (w : LeansVersion) : Option (PLift (ModOk w env)) := do
  let ⟨y⟩ ← (NumEnv.check look).sub; let ⟨a⟩ ← iteOk? look w; let ⟨c⟩ ← opOk? look subN
  let ⟨d⟩ ← isDef? look _ _ _; let ⟨e⟩ ← isDef? look _ _ _; let ⟨f⟩ ← isDef? look _ _ _; let ⟨g⟩ ← isDef? look _ _ _
  let ⟨i⟩ ← isDef? look _ _ _; let ⟨j⟩ ← isDef? look _ _ _
  pure ⟨{ y with ite := a, hsub := c, dgm := d, mm := e, mgf := f, mgo := g, mcore := i, mod := j }⟩

def fixOk? (look : Look env) (w : LeansVersion) : Option (PLift (FixOk w env)) := do
  let ⟨x⟩ ← (NumEnv.check look).add; let ⟨y⟩ ← (NumEnv.check look).ofNat
  let ⟨a⟩ ← isInd? look _ _ _ _; let ⟨b⟩ ← isConst? look _ _ _; let ⟨c⟩ ← isRec? look _ _ _ _ _ _; let ⟨d⟩ ← isDef? look _ _ _
  let ⟨e⟩ ← eqOk? look w; let ⟨f⟩ ← opOk? look addN
  let ⟨g⟩ ← isDef? look _ _ _; let ⟨i⟩ ← isDef? look _ _ _; let ⟨j⟩ ← isDef? look _ _ _
  pure ⟨{ x, y with sind := a, smk := b, srec := c, scases := d, eq := e, hadd := f, fgo := g, feager := i, ffix := j }⟩

def gcdOk? (look : Look env) (w : LeansVersion) : Option (PLift (GcdOk w env)) := do
  let ⟨x⟩ ← modOk? look w; let ⟨y⟩ ← fixOk? look w; let ⟨a⟩ ← opOk? look modN
  let ⟨b⟩ ← isDef? look _ _ _; let ⟨c⟩ ← isDef? look _ _ _
  pure ⟨{ x, y with hmod := a, gu := b, g := c }⟩

def shiftLeftOk? (look : Look env) : Option (PLift (ShiftLeftOk env)) := do
  let ⟨x⟩ ← (NumEnv.check look).mul; let ⟨a⟩ ← opOk? look mulN
  let ⟨b⟩ ← isDef? look _ _ _; let ⟨c⟩ ← isDef? look _ _ _; let ⟨d⟩ ← isDef? look _ _ _
  pure ⟨⟨x, a, b, c, d⟩⟩

def shiftRightOk? (look : Look env) (w : LeansVersion) : Option (PLift (ShiftRightOk w env)) := do
  let ⟨x⟩ ← divOk? look w; let ⟨a⟩ ← opOk? look divN
  let ⟨b⟩ ← isDef? look _ _ _; let ⟨c⟩ ← isDef? look _ _ _; let ⟨d⟩ ← isDef? look _ _ _
  pure ⟨⟨x, a, b, c, d⟩⟩

def bitwiseOk? (look : Look env) (w : LeansVersion) : Option (PLift (BitwiseOk w env)) := do
  let ⟨x⟩ ← divOk? look w; let ⟨y⟩ ← modOk? look w; let ⟨z⟩ ← fixOk? look w; let ⟨a⟩ ← decideOk? look w
  let ⟨b⟩ ← opOk? look divN; let ⟨c⟩ ← opOk? look modN; let ⟨d⟩ ← isDef? look _ _ _; let ⟨e⟩ ← isDef? look _ _ _
  pure ⟨{ x, y, z with decide := a, hdiv := b, hmod := c, bwu := d, bw := e }⟩

def landOk? (look : Look env) (w : LeansVersion) : Option (PLift (LandOk w env)) := do
  let ⟨x⟩ ← bitwiseOk? look w; let ⟨a⟩ ← isDef? look _ _ _; let ⟨b⟩ ← isDef? look _ _ _
  pure ⟨⟨x, a, b⟩⟩

def lorOk? (look : Look env) (w : LeansVersion) : Option (PLift (LorOk w env)) := do
  let ⟨x⟩ ← bitwiseOk? look w; let ⟨a⟩ ← isDef? look _ _ _; let ⟨b⟩ ← isDef? look _ _ _
  pure ⟨⟨x, a, b⟩⟩

def xorOk? (look : Look env) (w : LeansVersion) : Option (PLift (XorOk w env)) := do
  let ⟨x⟩ ← bitwiseOk? look w
  let ⟨a⟩ ← isInd? look _ _ _ _; let ⟨b⟩ ← isConst? look _ _ _; let ⟨c⟩ ← isRec? look _ _ _ _ _ _; let ⟨d⟩ ← isDef? look _ _ _
  let ⟨e⟩ ← isDef? look _ _ _; let ⟨f⟩ ← isDef? look _ _ _; let ⟨g⟩ ← isDef? look _ _ _; let ⟨i⟩ ← isDef? look _ _ _
  pure ⟨⟨x, a, b, c, d, e, f, g, i⟩⟩

end ProvedCore.Numbers
