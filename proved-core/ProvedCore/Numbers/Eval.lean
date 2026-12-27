/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.9.0 (2026-12-23): arithmetic, characters and strings by con-leche's rules.
-/
import ProvedCore.Numbers.Ops
import ProvedCore.Numbers.Drop

/-!
# Computing with numbers, by proved rules

What the core calls. Nothing here knows the core: the terms are any type with a map to con-leche's (`TermLike`; the
identity for `Expr`, `Tm.toExpr` for 0.8.0's terms), a stored constant comes from a lookup that says what it says about
the environment, and ordinary head reduction is two functions passed in (`Step`), in the core's kind of monad (`NM`).

* `NumEnv.check look`: for which operations the environment has the facts that their lemmas ask (compared with `Stored.lean`; for a definition its level parameters and its body, not its type). Any
  other operation is simply not computed. `NumEnv.checkAll` (More.lean) adds eight more, proved in Pieces/.
* `numVal?`: the number a term stands for, by its shape alone.
* `evalNum`: the same after head reduction where the shape is not enough.
* `cmpNum`: two numbers compared (`DefEq` when equal); `evalCmp` the same, after head reduction of either or both sides.
* `boolRed`: `Nat.ble`, `Nat.beq` of two numbers, reduced to `Bool.true` or `Bool.false`.

**What each function costs.** A term shares its parts, so as a tree it can be exponentially larger than it is stored.
* `numValGo` visits at most the number of nodes it is given, and gives back what is left; its type says so (`Rest`).
* `evalNumGo` does the same for everything it does together: each call of it takes at least one from the allowance it was
  given and hands on what remains, so one `evalNum` makes at most `numNodes` calls, each with at most one use of `core`
  or `unfold`, and visits at most `numNodes` nodes in all. With nothing left it looks at nothing (`evalNumGo_zero`), so a
  term whose walk ended on the bound is not split and walked again.
* It is charged to the core's work budget (0.9.0: the size of the number an operation makes too, wherever it is
  met), and a charge past the budget ends the run with the core's own budget
  error (`Budget.charge_stops`, `Step.tick_eq`). A caller cannot leave that out: `Budget.charge` is defined here.
* Free of charge are the first node of each walk that `evalCmp` and `charRed` start, and `numVal?` and `cmpNum`,
  which are pure and visit at most `numNodes` nodes, and twice that.
* A number of more than 1024 bits counts as more than one node (`weight`), and none has more than about `2 * numBits`. That count ends with the allowance: when a number uses up what is left of it, the operations of the same walk that wait
  for that number are still made, and not counted.
* `NumEnv.check` compares stored terms with fixed ones, each comparison no longer than the fixed term;
  `NumEnv.mono` looks at each field.
No walk remembers a shared part it has already read: that would need a hash and an equality of terms from every
caller, with a proof.

The arithmetic is Lean's own (`Nat.add`, `Nat.ble` on machine or GMP numbers); the derivation comes from the
theorems of `Ops.lean` and `Pieces/`, which hold for every number, and costs nothing when the program runs.
-/

namespace ProvedCore.Numbers

open Fragment hiding Infer Red DefEq DefEqLams DefEqIn
open Sw

variable [Switch]

/-! ## The facts about the environment, checked -/

/-- A lookup in `env`, with what it says. -/
abbrev Look (env : Env) := (c : Name) → {o : Option ConstInfo // o = env.find? c}

variable {env : Env}

def isDef? (look : Look env) (c : Name) (ps : List Name) (v : Expr) : Option (PLift (IsDef env c ps v)) :=
  match look c with
  | ⟨some ci, h⟩ =>
    if h' : ci.lparams = ps ∧ ci.value? = some v then some ⟨ci, h.symm, h'.1, h'.2⟩ else none
  | ⟨none, _⟩ => none

def isConst? (look : Look env) (c : Name) (ps : List Name) (T : Expr) : Option (PLift (IsConst env c ps T)) :=
  match look c with
  | ⟨some ci, h⟩ => if h' : ci.lparams = ps ∧ ci.type = T then some ⟨ci, h.symm, h'.1, h'.2⟩ else none
  | ⟨none, _⟩ => none

def isInd? (look : Look env) (c : Name) (ps : List Name) (nP : Nat) (s : Level) :
    Option (PLift (IsInd env c ps nP s)) :=
  match look c with
  | ⟨some ci, h⟩ =>
    match hk : ci.kind with
    | .induct nP' nI cs S =>
      if h' : ci.lparams = ps ∧ ci.type.hasPis nP = true ∧ nP' = nP ∧ nI = 0 ∧ S.sort = s then
        some ⟨ci, cs, S, h.symm, h'.1, h'.2.1, by rw [hk, h'.2.2.1, h'.2.2.2.1], h'.2.2.2.2⟩
      else none
    | _ => none
  | ⟨none, _⟩ => none

def isRec? (look : Look env) (c : Name) (ps : List Name) (T : Expr) (nP nMin : Nat) (rs : List (Name × Nat × Expr)) :
    Option (PLift (IsRec env c ps T nP nMin rs)) :=
  match look c with
  | ⟨some ci, h⟩ =>
    match hk : ci.kind with
    | .recursor nP' nMot nMin' nI rules =>
      if h' : ci.lparams = ps ∧ ci.type = T ∧ nP' = nP ∧ nMot = 1 ∧ nMin' = nMin ∧ nI = 0 ∧
          ∀ r ∈ rs, ∃ rl ∈ rules, rl.ctor = r.1 ∧ rl.nfields = r.2.1 ∧ rl.rhs = r.2.2 ∧ rl.inst = none then
        some ⟨ci, rules, h.symm, h'.1, h'.2.1,
          by rw [hk, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2.1, h'.2.2.2.2.2.1], h'.2.2.2.2.2.2⟩
      else none
    | _ => none
  | ⟨none, _⟩ => none

/-- Every constant of `env` is stored alike in `env'`. -/
def Extends (env env' : Env) : Prop := ∀ c ci, env.find? c = some ci → env'.find? c = some ci

/-- (0.19.0) One more operation, with its lemma: in `env` and in every environment with more constants. -/
structure MoreOp (env : Env) where
  name : Name
  f : Nat → Nat → Nat
  h : ∀ (_ : Switch) (env' : Env), Extends env env' → ∀ {Γ : List Expr} {a b : Expr} {m n : Nat}, IsNum env' Γ a m → IsNum env' Γ b n → IsNum env' Γ (app2 (.const name []) a b) (f m n)

/-- The operations of which `env` has what their lemmas need. -/
structure NumEnv (env : Env) where
  cases : Option (PLift (CasesOk env)) := none
  ofNat : Option (PLift (OfNatOk env)) := none
  add : Option (PLift (AddOk env)) := none
  mul : Option (PLift (MulOk env)) := none
  pred : Option (PLift (PredOk env)) := none
  sub : Option (PLift (SubOk env)) := none
  pow : Option (PLift (PowOk env)) := none
  ble : Option (PLift (BleOk env)) := none
  beq : Option (PLift (BeqOk env)) := none
  /-- (0.19.0) `Nat.div`, `mod`, `gcd`, `land`, `lor`, `xor`, `shiftLeft`, `shiftRight`, those of them that are known (`NumEnv.checkAll`, More.lean). -/
  more : List (MoreOp env) := []

/-- No operation known: nothing is computed. -/
def NumEnv.none : NumEnv env := {}

/-- Check the environment, by lookups and term comparisons. An answer stays true when a constant with a new
name is added (`NumEnv.mono`), so it need not be made again for each declaration. -/
def NumEnv.check (look : Look env) : NumEnv env :=
  let nat : Option (PLift (NatOk env)) := do
    let ⟨a⟩ ← isInd? look "Nat" natIPs 0 natSort
    let ⟨b⟩ ← isConst? look "Nat.zero" natIPs natC0T
    let ⟨c⟩ ← isConst? look "Nat.succ" natIPs natC1T
    let ⟨d⟩ ← isRec? look "Nat.rec" natRPs natRT 0 2 [("Nat.zero", 0, natR0), ("Nat.succ", 1, natR1)]
    pure ⟨⟨a, b, c, d⟩⟩
  let cases : Option (PLift (CasesOk env)) := do
    let ⟨n⟩ ← nat
    let ⟨a⟩ ← isInd? look "PProd" pprodIPs 2 pprodSort
    let ⟨b⟩ ← isConst? look "PProd.mk" pprodIPs pprodC0T
    let ⟨c⟩ ← isRec? look "PProd.rec" pprodRPs pprodRT 2 1 [("PProd.mk", 2, pprodR0)]
    let ⟨d⟩ ← isDef? look "Nat.below" belowPs belowV
    let ⟨e⟩ ← isDef? look "Nat.brecOn.go" brecOnGoPs brecOnGoV
    let ⟨f⟩ ← isDef? look "Nat.brecOn" brecOnPs brecOnV
    let ⟨g⟩ ← isDef? look "Nat.casesOn" casesOnPs casesOnV
    pure ⟨⟨⟨n, a, b, c, d, e, f⟩, g⟩⟩
  let ofNat : Option (PLift (OfNatOk env)) := do
    let ⟨a⟩ ← isInd? look "OfNat" ofNatCIPs 2 ofNatCSort
    let ⟨b⟩ ← isConst? look "OfNat.mk" ofNatCIPs ofNatCC0T
    let ⟨c⟩ ← isRec? look "OfNat.rec" ofNatCRPs ofNatCRT 2 1 [("OfNat.mk", 1, ofNatCR0)]
    let ⟨d⟩ ← isDef? look "OfNat.ofNat" ofNatPs ofNatV
    let ⟨e⟩ ← isDef? look "instOfNatNat" instOfNatNatPs instOfNatNatV
    pure ⟨⟨a, b, c, d, e⟩⟩
  let add : Option (PLift (AddOk env)) := do
    let ⟨k⟩ ← cases
    let ⟨a⟩ ← isDef? look "Nat.add.match_1" addMatchPs addMatchV
    let ⟨b⟩ ← isDef? look "Nat.add._f" addFPs addFV
    let ⟨c⟩ ← isDef? look "Nat.add" addPs addV
    pure ⟨⟨k, a, b, c⟩⟩
  let mul : Option (PLift (MulOk env)) := do
    let ⟨k⟩ ← add
    let ⟨o⟩ ← ofNat
    let ⟨a⟩ ← isDef? look "Nat.mul.match_1" mulMatchPs mulMatchV
    let ⟨b⟩ ← isDef? look "Nat.mul._f" mulFPs mulFV
    let ⟨c⟩ ← isDef? look "Nat.mul" mulPs mulV
    pure ⟨⟨k, o, a, b, c⟩⟩
  let pred : Option (PLift (PredOk env)) := do
    let ⟨k⟩ ← cases
    let ⟨o⟩ ← ofNat
    let ⟨a⟩ ← isDef? look "Nat.pow.match_1" powMatchPs powMatchV
    let ⟨b⟩ ← isDef? look "Nat.pred" predPs predV
    pure ⟨⟨k, o, a, b⟩⟩
  let sub : Option (PLift (SubOk env)) := do
    let ⟨k⟩ ← pred
    let ⟨a⟩ ← isDef? look "Nat.mul.match_1" mulMatchPs mulMatchV
    let ⟨b⟩ ← isDef? look "Nat.sub._f" subFPs subFV
    let ⟨c⟩ ← isDef? look "Nat.sub" subPs subV
    pure ⟨⟨k, a, b, c⟩⟩
  let pow : Option (PLift (PowOk env)) := do
    let ⟨k⟩ ← mul
    let ⟨a⟩ ← isDef? look "Nat.pow.match_1" powMatchPs powMatchV
    let ⟨b⟩ ← isDef? look "Nat.pow._f" powFPs powFV
    let ⟨c⟩ ← isDef? look "Nat.pow" powPs powV
    pure ⟨⟨k, a, b, c⟩⟩
  let ble : Option (PLift (BleOk env)) := do
    let ⟨k⟩ ← cases
    let ⟨a⟩ ← isDef? look "Nat.ble.match_1" bleMatchPs bleMatchV
    let ⟨b⟩ ← isDef? look "Nat.ble._f" bleFPs bleFV
    let ⟨c⟩ ← isDef? look "Nat.ble" blePs bleV
    pure ⟨⟨k, a, b, c⟩⟩
  let beq : Option (PLift (BeqOk env)) := do
    let ⟨k⟩ ← cases
    let ⟨a⟩ ← isDef? look "Nat.beq.match_1" beqMatchPs beqMatchV
    let ⟨b⟩ ← isDef? look "Nat.beq._f" beqFPs beqFV
    let ⟨c⟩ ← isDef? look "Nat.beq" beqPs beqV
    pure ⟨⟨k, a, b, c⟩⟩
  { cases, ofNat, add, mul, pred, sub, pow, ble, beq }

/-! ### The facts stay true when constants are added -/


omit [Switch] in
/-- Adding a constant under a new name. -/
theorem Extends.add {env : Env} {c : Name} (ci : ConstInfo) (h : env.find? c = none) : Extends env (env.add c ci) := by
  intro x cx hx
  rw [Env.find?_add, ite_eq_right (by rintro rfl; simp [h] at hx)]
  exact hx

omit [Switch] in
theorem Extends.trans {e₁ e₂ e₃ : Env} (h : Extends e₁ e₂) (h' : Extends e₂ e₃) : Extends e₁ e₃ :=
  fun c ci hc => h' c ci (h c ci hc)

section
variable {env' : Env} (H : Extends env env')
include H

omit [Switch] in
theorem IsDef.mono {c ps v} : IsDef env c ps v → IsDef env' c ps v := fun ⟨ci, h, r⟩ => ⟨ci, H _ _ h, r⟩
omit [Switch] in
theorem IsConst.mono {c ps T} : IsConst env c ps T → IsConst env' c ps T := fun ⟨ci, h, r⟩ => ⟨ci, H _ _ h, r⟩
omit [Switch] in
theorem IsInd.mono {c ps nP s} : IsInd env c ps nP s → IsInd env' c ps nP s :=
  fun ⟨ci, cs, S, h, r⟩ => ⟨ci, cs, S, H _ _ h, r⟩
omit [Switch] in
theorem IsRec.mono {c ps T nP nMin rs} : IsRec env c ps T nP nMin rs → IsRec env' c ps T nP nMin rs :=
  fun ⟨ci, rules, h, r⟩ => ⟨ci, rules, H _ _ h, r⟩

omit [Switch] in
theorem NatOk.mono (h : NatOk env) : NatOk env' := ⟨h.ind.mono H, h.zero.mono H, h.succ.mono H, h.recr.mono H⟩
omit [Switch] in
theorem RecOk.mono (h : RecOk env) : RecOk env' :=
  ⟨h.toNatOk.mono H, h.pind.mono H, h.pmk.mono H, h.prec.mono H, h.below.mono H, h.go.mono H, h.brec.mono H⟩
omit [Switch] in
theorem CasesOk.mono (h : CasesOk env) : CasesOk env' := ⟨h.toRecOk.mono H, h.cases.mono H⟩
omit [Switch] in
theorem OfNatOk.mono (h : OfNatOk env) : OfNatOk env' :=
  ⟨h.oind.mono H, h.omk.mono H, h.orec.mono H, h.o.mono H, h.oi.mono H⟩
omit [Switch] in
theorem AddOk.mono (h : AddOk env) : AddOk env' := ⟨h.toCasesOk.mono H, h.am.mono H, h.af.mono H, h.a.mono H⟩
omit [Switch] in
theorem MulOk.mono (h : MulOk env) : MulOk env' :=
  ⟨h.toAddOk.mono H, h.toOfNatOk.mono H, h.mm.mono H, h.mf.mono H, h.m.mono H⟩
omit [Switch] in
theorem PredOk.mono (h : PredOk env) : PredOk env' :=
  ⟨h.toCasesOk.mono H, h.toOfNatOk.mono H, h.em.mono H, h.e.mono H⟩
omit [Switch] in
theorem SubOk.mono (h : SubOk env) : SubOk env' := ⟨h.toPredOk.mono H, h.sm.mono H, h.sf.mono H, h.s.mono H⟩
omit [Switch] in
theorem PowOk.mono (h : PowOk env) : PowOk env' := ⟨h.toMulOk.mono H, h.wm.mono H, h.wf.mono H, h.w.mono H⟩
omit [Switch] in
theorem BleOk.mono (h : BleOk env) : BleOk env' := ⟨h.toCasesOk.mono H, h.bm.mono H, h.bf.mono H, h.b.mono H⟩
omit [Switch] in
theorem BeqOk.mono (h : BeqOk env) : BeqOk env' := ⟨h.toCasesOk.mono H, h.qm.mono H, h.qf.mono H, h.q.mono H⟩

/-- What is known of `env` is known of an environment with more constants. -/
def NumEnv.mono (N : NumEnv env) : NumEnv env' where
  cases := N.cases.map fun ⟨h⟩ => ⟨h.mono H⟩
  ofNat := N.ofNat.map fun ⟨h⟩ => ⟨h.mono H⟩
  add := N.add.map fun ⟨h⟩ => ⟨h.mono H⟩
  mul := N.mul.map fun ⟨h⟩ => ⟨h.mono H⟩
  pred := N.pred.map fun ⟨h⟩ => ⟨h.mono H⟩
  sub := N.sub.map fun ⟨h⟩ => ⟨h.mono H⟩
  pow := N.pow.map fun ⟨h⟩ => ⟨h.mono H⟩
  ble := N.ble.map fun ⟨h⟩ => ⟨h.mono H⟩
  beq := N.beq.map fun ⟨h⟩ => ⟨h.mono H⟩
  more := N.more.map fun o => ⟨o.name, o.f, fun sw env'' H' => o.h sw env'' (H.trans H')⟩

end

/-- The names whose arrival can add an operation. When a declaration with one of these names is stored, run
`NumEnv.checkAll`; after any other, `NumEnv.mono` is enough. A definition is stored after everything it mentions, so what
can come last is, for `cases`, `Nat.casesOn` or `Nat.brecOn`; for `ofNat`, `instOfNatNat` or `OfNat.ofNat` (neither
mentions the other); for an operation, itself or one of those four. NumbersTests stores every constant of a file one by
one, in the file's order and with `OfNat.ofNat` last, and compares with a fresh check after each. A name missing here
would lose computed numbers, never give a wrong one. -/
def NumEnv.triggers : List Name := ["Nat.casesOn", "Nat.brecOn", "OfNat.ofNat", "instOfNatNat", "Nat.add", "Nat.mul",
  "Nat.pred", "Nat.sub", "Nat.pow", "Nat.ble", "Nat.beq",
  "Nat.div", "Nat.mod", "Nat.gcd", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight"]

/-! ## Terms with a map to con-leche's -/

/-- A type of terms that maps to con-leche's, seen through constants and applications only. -/
class TermLike (T : Type) where
  toExpr : T → Expr
  const? : (t : T) → Option {p : Name × List Level // toExpr t = .const p.1 p.2}
  app? : (t : T) → Option {p : T × T // toExpr t = .app (toExpr p.1) (toExpr p.2)}
  mkConst : (c : Name) → (ls : List Level) → {t : T // toExpr t = .const c ls}
  mkApp : (f a : T) → {t : T // toExpr t = .app (toExpr f) (toExpr a)}
  /-- (0.19.0) Is it the call of an operation at the number under, as head reduction leaves it? Then its step function, that number and the other side. -/
  recCall? : (t : T) → Option {p : Name × T × T // toExpr t = .app (recCall cNat (toExpr p.2.1) (goR (motC cNat) (.const p.1 []) (toExpr p.2.1))) (toExpr p.2.2)} := fun _ => none
  /-- (0.19.0) The same of a power, which has no other side: its base and the number under. -/
  powCall? : (t : T) → Option {p : T × T // toExpr t = recCallN (toExpr p.2) (goR motN (.app (.const "Nat.pow._f" []) (toExpr p.1)) (toExpr p.2))} := fun _ => none

instance : TermLike Expr where
  toExpr := id
  const? | .const c ls => some ⟨(c, ls), rfl⟩ | _ => none
  app? | .app f a => some ⟨(f, a), rfl⟩ | _ => none
  mkConst c ls := ⟨.const c ls, rfl⟩
  mkApp f a := ⟨.app f a, rfl⟩

open TermLike (toExpr)

/-- What a term looks like to the number functions. -/
inductive Shape (T : Type) [TermLike T] (t : T) where
  | zero (h : toExpr t = cZ)
  | succ (a : T) (h : toExpr t = cS (toExpr a))
  | pred (a : T) (h : toExpr t = .app (.const "Nat.pred" []) (toExpr a))
  | bin (c : Name) (a b : T) (h : toExpr t = app2 (.const c []) (toExpr a) (toExpr b))
  /-- `OfNat.ofNat Nat a (instOfNatNat b)`: how the library writes a numeral. -/
  | ofNat (a b : T) (h : toExpr t = app3 (.const "OfNat.ofNat" [.zero]) cNat (toExpr a) (.app (.const "instOfNatNat" []) (toExpr b)))
  /-- (0.19.0) The call of an operation at the number under it: what is left of a sum, a product or a difference when some is taken off. -/
  | call (F : Name) (b a : T) (h : toExpr t = .app (recCall cNat (toExpr b) (goR (motC cNat) (.const F []) (toExpr b))) (toExpr a))
  | powCall (M b : T) (h : toExpr t = recCallN (toExpr b) (goR motN (.app (.const "Nat.pow._f" []) (toExpr M)) (toExpr b)))
  | other

def shape {T : Type} [TermLike T] (t : T) : Shape T t :=
  match shapeHead t with
  | .other => match TermLike.recCall? t with
    | some ⟨(F, b, a), h⟩ => .call F b a h
    | none => match TermLike.powCall? t with
      | some ⟨(M, b), h⟩ => .powCall M b h
      | none => .other
  | s => s
where
  shapeHead (t : T) : Shape T t :=
  match TermLike.app? t with
  | some ⟨(f, a), h⟩ =>
    match TermLike.app? f with
    | some ⟨(g, b), h'⟩ =>
      match TermLike.const? g with
      | some ⟨(c, []), h''⟩ => .bin c b a (by rw [h, h', h''])
      | some _ => .other
      | none =>
        -- three arguments: only `OfNat.ofNat Nat b (instOfNatNat x)`, with `a` the instance
        match TermLike.app? g, TermLike.app? a with
        | some ⟨(k, ty), h''⟩, some ⟨(i, x), hi⟩ =>
          match TermLike.const? k, TermLike.const? ty, TermLike.const? i with
          | some ⟨(c, ls), hk⟩, some ⟨(d, ms), hd⟩, some ⟨(e, ns), he⟩ =>
            if hc : (c = "OfNat.ofNat" ∧ ls = [.zero]) ∧ (d = "Nat" ∧ ms = []) ∧ (e = "instOfNatNat" ∧ ns = []) then
              .ofNat b x (by rw [h, h', h'', hk, hd, hi, he, hc.1.1, hc.1.2, hc.2.1.1, hc.2.1.2, hc.2.2.1, hc.2.2.2])
            else .other
          | _, _, _ => .other
        | _, _ => .other
    | none =>
      match TermLike.const? f with
      | some ⟨(c, []), h'⟩ =>
        if hc : c = "Nat.succ" then .succ a (by rw [h, h', hc])
        else if hc : c = "Nat.pred" then .pred a (by rw [h, h', hc])
        else .other
      | _ => .other
  | none =>
    match TermLike.const? t with
    | some ⟨(c, []), h⟩ => if hc : c = "Nat.zero" then .zero (by rw [h, hc]) else .other
    | _ => .other

/-! ## The operations by name -/

/-- An operation from numbers to numbers, with its lemma. -/
abbrev NumOp (env : Env) (c : Name) := {f : Nat → Nat → Nat // ∀ {Γ : List Expr} {a b : Expr} {m n : Nat},
  IsNum env Γ a m → IsNum env Γ b n → IsNum env Γ (app2 (.const c []) a b) (f m n)}

/-- An operation from numbers to truth values, with its lemma. -/
abbrev BoolOp (env : Env) (c : Name) := {f : Nat → Nat → Bool // ∀ {Γ : List Expr} {a b : Expr} {m n : Nat},
  IsNum env Γ a m → IsNum env Γ b n → ERed env Γ (app2 (.const c []) a b) (boolE (f m n))}

/-- (0.19.0) `c` among the further operations. -/
def moreOp? (c : Name) : List (MoreOp env) → Option (NumOp env c)
  | [] => none
  | o :: os => if hc : c = o.name then some ⟨o.f, fun ha hb => by subst hc; exact o.h _ env (fun _ _ h => h) ha hb⟩ else moreOp? c os

def numOp? (N : NumEnv env) (c : Name) : Option (NumOp env c) :=
  if hc : c = "Nat.add" then N.add.map fun ⟨h⟩ => ⟨(· + ·), fun ha hb => by subst hc; exact add_num h ha hb⟩
  else if hc : c = "Nat.mul" then N.mul.map fun ⟨h⟩ => ⟨(· * ·), fun ha hb => by subst hc; exact mul_num h ha hb⟩
  else if hc : c = "Nat.sub" then N.sub.map fun ⟨h⟩ => ⟨(· - ·), fun ha hb => by subst hc; exact sub_num h ha hb⟩
  else if hc : c = "Nat.pow" then N.pow.map fun ⟨h⟩ => ⟨(· ^ ·), fun ha hb => by subst hc; exact pow_num h ha hb⟩
  else moreOp? c N.more

/-- (0.19.0) The same by its step function, of the call at the number under: `b` is that number, the second side. -/
def callOp? (N : NumEnv env) (F : Name) : Option {f : Nat → Nat → Nat // ∀ {Γ : List Expr} {a b : Expr} {m n : Nat},
    IsNum env Γ a m → IsNum env Γ b n → IsNum env Γ (.app (recCall cNat b (goR (motC cNat) (.const F []) b)) a) (f m n)} :=
  if hF : F = "Nat.add._f" then N.add.map fun ⟨h⟩ => ⟨(· + ·), fun ha hb => by subst hF; exact add_reaches h hb (Reaches.recCall h.toRecOk _ _ _) ha⟩
  else if hF : F = "Nat.mul._f" then N.mul.map fun ⟨h⟩ => ⟨(· * ·), fun ha hb => by subst hF; exact mul_reaches h hb (Reaches.recCall h.toRecOk _ _ _) ha⟩
  else if hF : F = "Nat.sub._f" then N.sub.map fun ⟨h⟩ => ⟨(· - ·), fun ha hb => by subst hF; exact sub_reaches h hb (Reaches.recCall h.toRecOk _ _ _) ha⟩
  else none

def boolOp? (N : NumEnv env) (c : Name) : Option (BoolOp env c) :=
  if hc : c = "Nat.ble" then N.ble.map fun ⟨h⟩ => ⟨Nat.ble, fun ha hb => by subst hc; exact ble_red h ha hb⟩
  else if hc : c = "Nat.beq" then N.beq.map fun ⟨h⟩ => ⟨Nat.beq, fun ha hb => by subst hc; exact beq_red h ha hb⟩
  else none

/-! ## The number of a term -/

/-- A term's number, in every context. -/
abbrev Num (env : Env) (e : Expr) := {n : Nat // ∀ Γ, IsNum env Γ e n}

/-- How deep `numVal?` walks. A numeral's term is at most 257 successors deep between two levels of base 257. -/
def numDepth : Nat := 6000

/-- How many nodes one `numVal?`, or one `evalNum` with everything it starts, visits at most: a term that shares its
parts can be far larger as a tree. -/
def numNodes : Nat := 200000

/-- The bound on the sides of an addition, multiplication or subtraction that is computed (`n` is within it when it is 0 or `n.log2 ≤ numBits`: `tooBig`), and on
powers (`fits`), so that a short term (`9 ^ 9 ^ 9`) cannot fill the memory. No proof reads it. -/
def numBits : Nat := 1048576

def tooBig (n : Nat) : Bool := n != 0 && numBits < n.log2

/-- Is the operation `c` at `m` and `n` computed? A power when its result is certainly within `numBits` bits; an addition, multiplication or subtraction
when both sides are within the bound. The result may then be larger. -/
def fits (c : Name) (m n : Nat) : Bool :=
  if c = "Nat.pow" then (m == 0 || n ≤ numBits && (m.log2 + 1) * n ≤ numBits)
  else if c = "Nat.shiftLeft" then (m == 0 || n ≤ numBits && m.log2 + 1 + n ≤ numBits)
  else if c = "Nat.gcd" then m.log2 ≤ 65536 && n.log2 ≤ 65536
  else !(tooBig m || tooBig n)

/-- What the number `n` counts beyond its node: its size in units of 1024 bits, so that many operations on numbers near
`numBits` use the allowance up as many nodes do. The comparison comes
first for speed only, once per node of a numeral, and with a small
constant. -/
@[inline] def weight (n : Nat) : Nat := if n < 65536 then 0 else n.log2 / 1024

/-- An answer, and how much of an allowance of `left` nodes remains. -/
structure Rest (left : Nat) (α : Type) where
  rest : Nat
  le : rest ≤ left
  ans : α

/-- What a term counts beyond its node when it is what is left of an operation (`Shape.call`, `Shape.powCall`): to see that, the core compares some hundred nodes, those around the numbers in it; these are the same objects on both sides, and not gone through (`fitDec`, NumStep.lean). -/
def callWork : Nat := 7

/-- The number `t` stands for, by its shape: `Nat.zero`, `Nat.succ`, and the operations in `N`. The third argument is
how many nodes may still be visited; what remains is returned, so that a caller can charge for the walk. A walk that
ends on that bound, or on the depth, has nothing left. -/
def numValGo {T : Type} [TermLike T] (N : NumEnv env) : Nat → (t : T) → (left : Nat) →
    Rest left (Option (Num env (toExpr t)))
  | 0, _, _ => ⟨0, Nat.zero_le _, none⟩
  | _ + 1, _, 0 => ⟨0, Nat.le_refl _, none⟩
  | k + 1, t, left + 1 =>
    match shape t with
    | .zero h => ⟨left, by omega, some ⟨0, fun _ => by rw [h]; exact .zero .refl⟩⟩
    | .succ a h =>
      match numValGo N k a left with
      | ⟨l, hl, none⟩ => ⟨l, by omega, none⟩
      | ⟨l, hl, some ⟨n, hn⟩⟩ => ⟨l - weight n, by omega, some ⟨n + 1, fun Γ => by rw [h]; exact .succ .refl (hn Γ)⟩⟩
    | .pred a h =>
      match N.pred with
      | none => ⟨left, by omega, none⟩
      | some ⟨p⟩ =>
        match numValGo N k a left with
        | ⟨l, hl, none⟩ => ⟨l, by omega, none⟩
        | ⟨l, hl, some ⟨n, hn⟩⟩ => ⟨l - weight n, by omega, some ⟨n - 1, fun Γ => by rw [h]; exact pred_num p (hn Γ)⟩⟩
    | .bin c a b h =>
      match numOp? N c with
      | none => ⟨left, by omega, none⟩
      | some ⟨f, hf⟩ =>
        match numValGo N k a left with
        | ⟨l, hl, none⟩ => ⟨l, by omega, none⟩
        | ⟨l, hl, some ⟨m, hm⟩⟩ =>
          match numValGo N k b l with
          | ⟨l', hl', none⟩ => ⟨l', by omega, none⟩
          | ⟨l', hl', some ⟨n, hn⟩⟩ =>
            if fits c m n then
              let r := f m n
              ⟨l' - weight r, by omega, some ⟨r, fun Γ => by rw [h]; exact hf (hm Γ) (hn Γ)⟩⟩
            else ⟨l', by omega, none⟩
    | .call F b a h =>
      match callOp? N F with
      | none => ⟨left, by omega, none⟩
      | some ⟨f, hf⟩ =>
        match numValGo N k a (left - callWork) with
        | ⟨l, hl, none⟩ => ⟨l, by omega, none⟩
        | ⟨l, hl, some ⟨m, hm⟩⟩ =>
          match numValGo N k b l with
          | ⟨l', hl', none⟩ => ⟨l', by omega, none⟩
          | ⟨l', hl', some ⟨n, hn⟩⟩ =>
            if fits "" m n then
              let r := f m n
              ⟨l' - weight r, by omega, some ⟨r, fun Γ => by rw [h]; exact hf (hm Γ) (hn Γ)⟩⟩
            else ⟨l', by omega, none⟩
    | .powCall M b h =>
      match N.pow with
      | none => ⟨left, by omega, none⟩
      | some ⟨p⟩ =>
        match numValGo N k M (left - callWork) with
        | ⟨l, hl, none⟩ => ⟨l, by omega, none⟩
        | ⟨l, hl, some ⟨m, hm⟩⟩ =>
          match numValGo N k b l with
          | ⟨l', hl', none⟩ => ⟨l', by omega, none⟩
          | ⟨l', hl', some ⟨n, hn⟩⟩ =>
            if fits "Nat.pow" m n then
              let r := m ^ n
              ⟨l' - weight r, by omega, some ⟨r, fun Γ => by rw [h]; exact powCall_num p (hm Γ) (hn Γ)⟩⟩
            else ⟨l', by omega, none⟩
    | .ofNat a b h =>
      match N.ofNat with
      | none => ⟨left, by omega, none⟩
      | some ⟨p⟩ =>
        match numValGo N k a left with
        | ⟨l, hl, none⟩ => ⟨l, by omega, none⟩
        | ⟨l, hl, some ⟨m, hm⟩⟩ =>
          match numValGo N k b l with
          | ⟨l', hl', none⟩ => ⟨l', by omega, none⟩
          | ⟨l', hl', some ⟨n, hn⟩⟩ =>
            if e : m = n then ⟨l', by omega, some ⟨n, fun Γ => by rw [h]; exact ofNat_num p (e ▸ hm Γ) (hn Γ)⟩⟩
            else ⟨l', by omega, none⟩
    | .other => ⟨left, by omega, none⟩

/-- Pure and free of charge: at most `numNodes` nodes. -/
def numVal? {T : Type} [TermLike T] (N : NumEnv env) (t : T) : Option (Num env (toExpr t)) :=
  (numValGo N numDepth t numNodes).ans

/-! ## The work budget -/

/-- How the caller's state holds its work budget: `left` reads it, `spend` takes from it, and `spent` is the error a run
ends with when it is used up. -/
structure Budget (σ ε : Type) where
  left : σ → Nat
  spend : σ → Nat → σ
  spent : ε
  left_spend : ∀ s k, left (spend s k) = left s - k

/-- The core's kind of monad: an error, and a state that an error does not take back. -/
abbrev NM (σ ε : Type) := ExceptT ε (StateM σ)

/-- Spend `k` units. With fewer left, all of them are spent and the run ends with the budget error. -/
def Budget.charge {σ ε : Type} (B : Budget σ ε) (k : Nat) : NM σ ε Unit :=
  ExceptT.mk (modifyGet fun s => if B.left s < k then (.error B.spent, B.spend s (B.left s)) else (.ok (), B.spend s k))

omit [Switch] in
/-- **A charge past the budget ends the run**: whatever was to come after it does not happen, and nothing is left. -/
theorem Budget.charge_stops {σ ε α : Type} (B : Budget σ ε) {k : Nat} {s : σ} (h : B.left s < k) (f : Unit → NM σ ε α) :
    ∃ s', (B.charge k >>= f).run.run s = (.error B.spent, s') ∧ B.left s' = 0 := by
  refine ⟨B.spend s (B.left s), ?_, by rw [B.left_spend, Nat.sub_self]⟩
  simp [Budget.charge, ExceptT.run, ExceptT.mk, bind, ExceptT.bind, StateT.bind, StateT.run, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, ExceptT.bindCont, pure, StateT.pure, h]

omit [Switch] in
/-- Any other charge takes exactly `k`. -/
theorem Budget.charge_takes {σ ε : Type} (B : Budget σ ε) {k : Nat} {s : σ} (h : k ≤ B.left s) :
    ∃ s', (B.charge k).run.run s = (.ok (), s') ∧ B.left s' = B.left s - k := by
  refine ⟨B.spend s k, ?_, B.left_spend s k⟩
  simp [Budget.charge, ExceptT.run, ExceptT.mk, StateT.run, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    Nat.not_lt.mpr h]

section Reducing

/-! The context stands in the types here and is never looked at. It is a function of no argument, `Δ`, and the context is `Δ ()`: so a caller hands over a function that is never called. Until 0.18.0 it was the list itself, which the compiled core made before each question,
every term of its context written out as con-leche's, as a tree; no budget saw that, and a proof about `Int32` took minutes for a few thousand steps. -/

variable {T : Type} [TermLike T] {σ ε : Type} {Δ : Unit → List Expr}

/-- The core's ordinary head reduction, passed in, in two halves: `core` reduces at the head without unfolding a
definition (`whnfCore`), `unfold` unfolds the definition at the head, or finds none. They are apart because an operation
on numbers has to be met between the two. With them comes the core's work budget: `tick` is the core's own step of work,
and `tick_eq` says that it is a charge of one by `budget`. So `budget` is the budget the core itself runs out of, and
going past it here raises the error the core raises. -/
structure Step (env : Env) (Δ : Unit → List Expr) (T : Type) [TermLike T] (σ ε : Type) where
  core : (t : T) → NM σ ε {t' : T // ERed env (Δ ()) (toExpr t) (toExpr t')}
  unfold : (t : T) → NM σ ε (Option {t' : T // ERed env (Δ ()) (toExpr t) (toExpr t')})
  budget : Budget σ ε
  tick : NM σ ε Unit
  tick_eq : tick = budget.charge 1

/-- (0.19.0) `numValGo`, which makes no more of the walk than can be charged after it: at most `extra` nodes more than there are ticks left. A walk that is stopped for that ends the run with the budget error, as its charge would. In 0.18.0 the walk was made whole and then charged,
so that where few ticks were left, in a try after many that gave up, 200,000 nodes were gone through for a handful of ticks, each time. -/
def walkWithin (N : NumEnv env) (B : Budget σ ε) (t : T) (left extra : Nat) : NM σ ε (Rest left (Option (Num env (toExpr t)))) := do
  let ticks := B.left (← get)
  let room := ticks + extra
  if room < left then
    let ⟨l, _, r⟩ := numValGo N numDepth t room
    if l = 0 then B.charge (ticks + 1)
    pure ⟨left - (room - l), by omega, r⟩
  else pure (numValGo N numDepth t left)

/-- `numVal?` with its walk charged and what remains of its allowance returned; the first node is free, so asking a term
that is no number at its head costs nothing. -/
def numValCharged (N : NumEnv env) (B : Budget σ ε) (t : T) : NM σ ε (Rest numNodes (Option (Num env (toExpr t)))) := do
  let r ← walkWithin N B t numNodes 2
  if r.rest + 1 < numNodes then B.charge (numNodes - r.rest - 1)
  pure r

/-- The number `t` stands for, reducing at the head where its shape does not say. The operations are met before they
are unfolded, so a difference of two large numbers costs one subtraction. An operation in `N` with a side that is no
number gives up there and is not unfolded (unfolding would ask about the same side again, twice as much work at every
level); an operation not in `N` is unfolded as any definition. The first argument is there for the recursion alone (each call takes one from the allowance, so `numNodes` of them are enough). `k` bounds the
steps; a number is recognised whole by `numValGo`, so a small bound (64) is enough. (0.19.0) A `Nat.succ` takes none of them: what is left of a number when some are taken off (`Nat.sub`, `Int.negSucc`) is
as many of them as it says, each inside a reduction. `cored` says that `core` has just been applied. The last
argument is the allowance of nodes for all of it together, one of them for the call itself: when a walk has used it up,
the term is given up, not split. -/
def evalNumGo (N : NumEnv env) (step : Step env Δ T σ ε) :
    Nat → (k : Nat) → (walked cored : Bool) → (t : T) → (left : Nat) → NM σ ε (Rest left (Option {n : Nat // IsNum env (Δ ()) (toExpr t) n}))
  | 0, _, _, _, _, left => pure ⟨left, Nat.le_refl _, none⟩
  | _ + 1, _, _, _, _, 0 => pure ⟨0, Nat.le_refl _, none⟩
  | s + 1, k, walked, cored, t, left + 1 => do
    let ⟨l, hl, r⟩ ← if walked then pure ⟨left, Nat.le_refl _, none⟩ else walkWithin N step.budget t left 0
    step.budget.charge (left + 1 - l)
    match r with
    | some ⟨n, h⟩ => pure ⟨l, by omega, some ⟨n, h (Δ ())⟩⟩
    | none =>
      if l = 0 then return ⟨0, Nat.zero_le _, none⟩
      let go : NM σ ε (Rest (left + 1) (Option {n : Nat // IsNum env (Δ ()) (toExpr t) n})) := do
        match k with
        | 0 => pure ⟨l, by omega, none⟩
        | k + 1 =>
          if cored then
            match ← step.unfold t with
            | none => pure ⟨l, by omega, none⟩
            | some ⟨t', h⟩ =>
              let ⟨l', hl', r⟩ ← evalNumGo N step s k false false t' l
              pure ⟨l', by omega, r.map fun ⟨n, hn⟩ => ⟨n, .red h hn⟩⟩
          else
            let ⟨t', h⟩ ← step.core t
            let ⟨l', hl', r⟩ ← evalNumGo N step s k false true t' l
            pure ⟨l', by omega, r.map fun ⟨n, hn⟩ => ⟨n, .red h hn⟩⟩
      match shape t with
      | .succ a h => do
        -- (0.19.0) what is under it takes no step of `k`, and is not walked again: this walk went through it and found no number
        match ← evalNumGo N step s k true false a l with
        | ⟨l', hl', none⟩ => pure ⟨l', by omega, none⟩
        | ⟨l', hl', some ⟨n, hn⟩⟩ =>
          -- (0.9.2) a number of its own, charged like any other
          step.budget.charge (weight n)
          pure ⟨l' - weight n, by omega, some ⟨n + 1, by rw [h]; exact .succ .refl hn⟩⟩
      | .bin c a b h =>
        match numOp? N c with
        | none => go
        | some ⟨f, hf⟩ => do
          match k with
          | 0 => pure ⟨l, by omega, none⟩
          | k + 1 =>
            match ← evalNumGo N step s k false false a l with
            | ⟨l', hl', none⟩ => pure ⟨l', by omega, none⟩
            | ⟨l', hl', some ⟨x, hx⟩⟩ =>
              match ← evalNumGo N step s k false false b l' with
              | ⟨l'', hl'', none⟩ => pure ⟨l'', by omega, none⟩
              | ⟨l'', hl'', some ⟨y, hy⟩⟩ =>
                if fits c x y then
                  let r := f x y
                  step.budget.charge (weight r)
                  pure ⟨l'' - weight r, by omega, some ⟨r, by rw [h]; exact hf hx hy⟩⟩
                else pure ⟨l'', by omega, none⟩
      | .call F b a h =>
        -- (0.19.0) what is left of an operation is one too: its sides are found, not the whole taken apart one `Nat.succ` at a time
        match callOp? N F with
        | none => go
        | some ⟨f, hf⟩ => do
          match k with
          | 0 => pure ⟨l, by omega, none⟩
          | k + 1 =>
            match ← evalNumGo N step s k false false a l with
            | ⟨l', hl', none⟩ => pure ⟨l', by omega, none⟩
            | ⟨l', hl', some ⟨x, hx⟩⟩ =>
              match ← evalNumGo N step s k false false b l' with
              | ⟨l'', hl'', none⟩ => pure ⟨l'', by omega, none⟩
              | ⟨l'', hl'', some ⟨y, hy⟩⟩ =>
                if fits "" x y then
                  let r := f x y
                  step.budget.charge (weight r)
                  pure ⟨l'' - weight r, by omega, some ⟨r, by rw [h]; exact hf hx hy⟩⟩
                else pure ⟨l'', by omega, none⟩
      | _ => go

/-- With no allowance left a term is not looked at: no walk, no reduction, no split. -/
theorem evalNumGo_zero (N : NumEnv env) (step : Step env Δ T σ ε) (s k : Nat) (walked cored : Bool) (t : T) :
    evalNumGo N step s k walked cored t 0 = pure ⟨0, Nat.le_refl _, none⟩ := by
  cases s <;> rw [evalNumGo]

def evalNum (N : NumEnv env) (step : Step env Δ T σ ε) (fuel : Nat) (t : T) :
    NM σ ε (Option {n : Nat // IsNum env (Δ ()) (toExpr t) n}) := do
  return (← evalNumGo N step numNodes fuel false false t numNodes).ans

/-- `Nat.ble a b` and `Nat.beq a b` at numbers, reduced to the constructor of `Bool`. `none` when `t` is neither, or a
side is no number. -/
def boolRed (N : NumEnv env) (step : Step env Δ T σ ε) (fuel : Nat) (t : T) :
    NM σ ε (Option {t' : T // ERed env (Δ ()) (toExpr t) (toExpr t')}) :=
  match shape t with
  | .bin c a b h =>
    match boolOp? N c with
    | none => pure none
    | some ⟨f, hf⟩ => do
      match ← evalNum N step fuel a with
      | none => pure none
      | some ⟨x, hx⟩ =>
        match ← evalNum N step fuel b with
        | none => pure none
        | some ⟨y, hy⟩ =>
          let ⟨r, hr⟩ := TermLike.mkConst (T := T) (if f x y then "Bool.true" else "Bool.false") []
          pure (some ⟨r, by rw [h, hr]; exact hf hx hy⟩)
  | _ => pure none

end Reducing

/-! ## Is it worth asking? (0.9.0)

Two looks at the head alone, so that a term that has nothing to do with numbers costs the core nothing else. No proof
reads them. -/

/-- Is `t` `Nat.ble a b` or `Nat.beq a b`, and the operation known? -/
def boolHead {T : Type} [TermLike T] (N : NumEnv env) (t : T) : Bool := match shape t with
  | .bin c .. => (boolOp? N c).isSome
  | _ => false

/-- What the head says of a term as a number: `Nat.zero` or `Nat.succ`, where `NumEnv.cases` holds; an operation known here; or nothing. -/
inductive NumHead where
  | ctor
  | op
  | other

def numHead {T : Type} [TermLike T] (N : NumEnv env) (t : T) : NumHead := match shape t with
  -- (0.9.2) only when they are the constructors of Lean's `Nat`: a file may declare anything under these names
  | .zero _ => if N.cases.isSome then .ctor else .other
  -- (0.19.0) above what is left of an operation it counts as one: such numbers are compared whole, not one `Nat.succ` at a time
  | .succ a _ => if N.cases.isNone then .other else match shape a with
    | .call F .. => if (callOp? N F).isSome then .op else .ctor
    | .powCall .. => if N.pow.isSome then .op else .ctor
    | _ => .ctor
  | .pred .. => if N.pred.isSome then .op else .other
  | .bin c .. => if (numOp? N c).isSome then .op else .other
  | .ofNat .. => if N.ofNat.isSome then .op else .other
  | .call F .. => if (callOp? N F).isSome then .op else .other
  | .powCall .. => if N.pow.isSome then .op else .other
  | .other => .other

/-- Compare as numbers? Not when both heads are `.ctor`, or both `.other`. For two `.ctor` one step of the ordinary comparison
decides, or takes a `Nat.succ` off each, and a walk of the whole at every step would cost the square of the height. -/
def worthCmp {T : Type} [TermLike T] (N : NumEnv env) (a b : T) : Bool := match numHead N a, numHead N b with
  | .ctor, .ctor => false
  | .other, .other => false
  | _, _ => true

/-- What `evalCmp` finds in one context. -/
inductive NumAns (env : Env) (Γ : List Expr) (a b : Expr) where
  /-- One number: definitionally equal. -/
  | eq (h : EEq env Γ a b)
  /-- Two different numbers, `Nat.zero` and `Nat.succ` read by name. Claims nothing, and says that the two sides differ only where
  these are the constructors of Lean's `Nat` (`NumEnv.cases`): elsewhere two different numbers can be one term (0.9.2). -/
  | ne
  /-- A side is not found to be a number. -/
  | unknown

/-- Two terms compared as numbers, where one is a number by its shape and the other after head reduction. A side whose
walk ended on the node bound has nothing left for the second look, and is given up. (0.19.0) `both`: when neither is a number by its shape, both are reduced; the core asks for that where no variable occurs in them. `cored`: the core has just reduced
both at the head, without unfolding a definition. -/
def evalCmp {T : Type} [TermLike T] {σ ε : Type} {Δ : Unit → List Expr} (N : NumEnv env) (step : Step env Δ T σ ε)
    (fuel : Nat) (a b : T) (cored : Bool := false) (both : Bool := false) : NM σ ε (NumAns env (Δ ()) (toExpr a) (toExpr b)) := do
  let ⟨la, _, ra⟩ ← numValCharged N step.budget a
  let ⟨lb, _, rb⟩ ← numValCharged N step.budget b
  match ra, rb with
  | some ⟨x, hx⟩, some ⟨y, hy⟩ => pure (if h : x = y then .eq ((hx (Δ ())).defEq (h ▸ hy (Δ ()))) else .ne)
  | some ⟨x, hx⟩, none =>
    match (← evalNumGo N step numNodes fuel false cored b lb).ans with
    | some ⟨y, hy⟩ => pure (if h : x = y then .eq ((hx (Δ ())).defEq (h ▸ hy)) else .ne)
    | none => pure .unknown
  | none, some ⟨y, hy⟩ =>
    match (← evalNumGo N step numNodes fuel false cored a la).ans with
    | some ⟨x, hx⟩ => pure (if h : x = y then .eq (hx.defEq (h ▸ hy (Δ ()))) else .ne)
    | none => pure .unknown
  | none, none =>
    if !both then return .unknown
    match (← evalNumGo N step numNodes fuel false cored a la).ans with
    | none => pure .unknown
    | some ⟨x, hx⟩ =>
      match (← evalNumGo N step numNodes fuel false cored b lb).ans with
      | some ⟨y, hy⟩ => pure (if h : x = y then .eq (hx.defEq (h ▸ hy)) else .ne)
      | none => pure .unknown

/-- Two terms compared as numbers. -/
inductive NumCmp (env : Env) (a b : Expr) where
  /-- One number: definitionally equal, in every context. -/
  | eq (h : ∀ Γ, EEq env Γ a b)
  /-- Two different numbers. Claims nothing. -/
  | ne
  /-- A side is not a number by its shape. -/
  | unknown

/-- Pure and free of charge: at most `2 * numNodes` nodes. -/
def cmpNum {T : Type} [TermLike T] (N : NumEnv env) (a b : T) : NumCmp env (toExpr a) (toExpr b) :=
  match numVal? N a with
  | none => .unknown
  | some ⟨x, hx⟩ =>
    match numVal? N b with
    | none => .unknown
    | some ⟨y, hy⟩ => if h : x = y then .eq fun Γ => (hx Γ).defEq (h ▸ hy Γ) else .ne

end ProvedCore.Numbers
