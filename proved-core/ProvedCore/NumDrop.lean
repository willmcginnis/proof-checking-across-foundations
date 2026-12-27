/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.19.0 (2026-12-26). New: a sum, a product, a difference or a power, head-reduced.
-/
import ProvedCore.NumStep
import ProvedCore.Numbers.Drop

/-!
# `Nat.add`, `Nat.mul`, `Nat.sub` and `Nat.pow`, head-reduced

By the theorems of Numbers/Drop.lean. `dropTm t k` is what is left of the number `t` when `k` is taken off, found by how `t` is written: a tick for each part gone into, and where the size of a part has to be known, a walk through it (`numOf`). For a power that is its exponent, read again for each power under it.

* `callRed` reduces what head reduction leaves of an operation, a recursor at the number under, where ι would go through that number from its start; `whnfCore` asks it (`callHead`). `succRed`: one taken off, and the reduct is `Nat.succ` of what is left, or
  `Nat.zero`. The first side of a sum may be any term.
* `subRed` reduces a difference of two numbers, to `Nat.zero` or to what is left of its first side; `dropGo` takes a head reduction where the writing does not say. `whnf` asks it where the definition would be unfolded.

All that `callRed` and `subRed` spend has a share of the budget (`byShape`).
-/

namespace ProvedCore

open Fragment hiding Infer Red DefEq DefEqLams DefEqIn
open Sw
open Numbers (Drop NumEnv IsNum Reaches cNat cZ motC goR)

variable [Switch]

/-- What is left of `t`. -/
abbrev Left (env : Env) (t : Tm) (k : Nat) := {t' : Tm // ∀ Γ, Drop env Γ t.toExpr k t'.toExpr}

/-- The number a term stands for by its shape, the walk charged. -/
def numOf {env : Env} (N : NumEnv env) (t : Tm) : CM env (Option (Numbers.Num env t.toExpr)) := do
  tick
  return (← Numbers.numValCharged N numBudget t).ans

/-- The same, looking at `most` nodes at most, as a tree; and whether that was too few to say. -/
def numOfSmall {env : Env} (N : NumEnv env) (most : Nat) (t : Tm) : CM env (Option (Numbers.Num env t.toExpr) × Bool) := do
  let r ← Numbers.walkWithin N numBudget t most 0
  spend (most - r.rest + 1)
  return (r.ans, r.rest = 0)

/-- What a short look says of a term as a number: not zero, zero, that a part of it is no number at its head, or that it is too long for the look. -/
inductive Look0 where
  | more
  | zero
  | unseen
  | long

/-- Is the number `t` zero? A look at `c` of its parts at most, `d` below one another; it hands back how many of them are left. Nothing is derived from it. -/
def look0 : (d c : Nat) → Tm → Nat × Look0
  | 0, c, _ => (c, .long)
  | _ + 1, 0, _ => (0, .long)
  | d + 1, c + 1, t =>
    let either (a b : Tm) : Nat × Look0 := match look0 d c a with
      | (c, .more) => (c, .more)
      | (c, .zero) => look0 d c b
      | (c, r) => match r, look0 d c b with | _, (c, .more) => (c, .more) | .long, (c, _) => (c, .long) | _, (c, .long) => (c, .long) | _, (c, _) => (c, .unseen)
    let both (a b : Tm) : Nat × Look0 := match look0 d c a with
      | (c, .more) => look0 d c b
      | r => r
    -- by the heads alone: whether it is Lean's sum, and what is left of one, is seen when something is derived
    match t with
    | .const "Nat.zero" [] => (c, .zero)
    | .app (.const "Nat.succ" []) _ => (c, .more)
    | .app (.app (.const n []) a) b => if n = "Nat.add" then either a b else if n = "Nat.mul" then both a b else if n = "Nat.pow" then match look0 d c a with | (c, .zero) => (c, .unseen) | r => r else (c, .unseen)
    | .app (.app (.app (.const "OfNat.ofNat" _) _) a) _ => look0 d c a
    | t => match recCallParts t with
      | some (F, b, a) => if F = "Nat.add._f" then either a b else if F = "Nat.mul._f" then both a b else (c, .unseen)
      | none => match powCallParts t with
        | some (M, _) => match look0 d c M with | (c, .zero) => (c, .unseen) | r => r
        | none => (c, .unseen)

/-- A sum, whose second side `b` is met first; `R` is the recursion at `b`. For one alone, how large `b` is, a walk through all of it, is asked only when a short look does not tell whether it is zero (`look0`), and of more than 2,000 nodes only when none could be taken off it: what is left of a large number is a sum in a sum, as deep as the number is long, and is asked for its first `Nat.succ` again and again; and a sum whose parts are shared can be a tree of `2 ^ 60` nodes. -/
def dropSum {env : Env} (N : NumEnv env) (drop : (t : Tm) → (k : Nat) → CM env (Option (Left env t k))) (h : Numbers.AddOk env) (a b : Tm) (k : Nat) :
    CM env (Option {t' : Tm // ∀ Γ R, Reaches env Γ cNat (.const "Nat.add._f" []) b.toExpr R → Drop env Γ (.app R a.toExpr) (k + 1) t'.toExpr}) := do
  -- `b` has enough
  let first : CM env (Option {t' : Tm // ∀ Γ R, Reaches env Γ cNat (.const "Nat.add._f" []) b.toExpr R → Drop env Γ (.app R a.toExpr) (k + 1) t'.toExpr}) := do
    let some ⟨b', hb⟩ ← drop b (k + 1) | pure none
    if hl : b'.loose = 0 then
      let ⟨r, hr⟩ := mkRecCall "Nat.add._f" b' hl
      let ⟨t, ht⟩ ← share (.app r a)
      pure (some ⟨t, fun Γ R hR => by rw [ht, Tm.toExpr_app, hr]; exact Numbers.add_drop h (hb Γ) hR⟩)
    else pure none
  -- `b` is the number `n`
  let past : Numbers.Num env b.toExpr → CM env (Option {t' : Tm // ∀ Γ R, Reaches env Γ cNat (.const "Nat.add._f" []) b.toExpr R → Drop env Γ (.app R a.toExpr) (k + 1) t'.toExpr}) := fun ⟨n, hn⟩ => do
    if hk : k + 1 ≤ n then first
    else
      let some ⟨a', ha⟩ ← drop a (k - n + 1) | pure none
      pure (some ⟨a', fun Γ R hR => by
        have := Numbers.add_drop_past h (hn Γ) (ha Γ) hR
        rwa [show n + (k - n + 1) = k + 1 by omega] at this⟩)
  if k = 0 then
    let (c, l) := look0 24 24 b
    spend (24 - c)
    match l with
    | .more => return ← first
    | .unseen => return none
    | .long =>
      match ← numOfSmall N 2000 b with
      | (some n, _) => return ← past n
      | (none, false) => return none
      | (none, true) => if let some r ← first then return r
    | .zero => pure ()
  let some n ← numOf N b | pure none
  past n

/-- A product `a * b`: whole copies of `a`, one for each taken off `b`, and then some of the next. -/
def dropProduct {env : Env} (N : NumEnv env) (drop : (t : Tm) → (k : Nat) → CM env (Option (Left env t k))) (h : Numbers.MulOk env) (a b : Tm) (k : Nat) :
    CM env (Option {t' : Tm // ∀ Γ R, Reaches env Γ cNat (.const "Nat.mul._f" []) b.toExpr R → Drop env Γ (.app R a.toExpr) (k + 1) t'.toExpr}) := do
  let left (a' b' : Tm) : CM env (Option {t' : Tm // t'.toExpr = .app (Numbers.recCall cNat a'.toExpr (goR (motC cNat) (.const "Nat.add._f" []) a'.toExpr)) (.app (Numbers.recCall cNat b'.toExpr (goR (motC cNat) (.const "Nat.mul._f" []) b'.toExpr)) a.toExpr)}) := do
    if hl : a'.loose = 0 ∧ b'.loose = 0 then
      let ⟨r, hr⟩ := mkRecCall "Nat.add._f" a' hl.1
      let ⟨s, hs⟩ := mkRecCall "Nat.mul._f" b' hl.2
      let ⟨u, hu⟩ ← share (.app s a)
      let ⟨t, ht⟩ ← share (.app r u)
      pure (some ⟨t, by rw [ht, Tm.toExpr_app, hr, hu, Tm.toExpr_app, hs]⟩)
    else pure none
  if hk : k = 0 then
    -- one alone: how large `a` is does not matter
    let some ⟨b', hb⟩ ← drop b 1 | pure none
    let some ⟨a', ha⟩ ← drop a 1 | pure none
    let some ⟨t, ht⟩ ← left a' b' | pure none
    pure (some ⟨t, fun Γ R hR => by rw [ht, hk]; exact Numbers.mul_drop_one h (hb Γ) (ha Γ) hR⟩)
  else
    let some ⟨m, hm⟩ ← numOf N a | pure none
    if m = 0 then return none
    let some ⟨bj, hj⟩ ← drop b (k / m) | pure none
    let some ⟨b', hb⟩ ← drop bj 1 | pure none
    let some ⟨a', ha⟩ ← drop a (k % m + 1) | pure none
    let some ⟨t, ht⟩ ← left a' b' | pure none
    pure (some ⟨t, fun Γ R hR => by
      have := Numbers.mul_drop h (hm Γ) (hj Γ) (hb Γ) (ha Γ) hR
      rw [show k / m * m + (k % m + 1) = k + 1 by have := Nat.div_add_mod k m; rw [Nat.mul_comm] at this; omega] at this
      rw [ht]; exact this⟩)

/-- A power `M ^ b`: one where `b` is zero, else the product of the power under it and `M`. -/
def dropPower {env : Env} (N : NumEnv env) (drop : (t : Tm) → (k : Nat) → CM env (Option (Left env t k))) (h : Numbers.PowOk env) (M b : Tm) (k : Nat) :
    CM env (Option {t' : Tm // ∀ Γ X, (Numbers.ERed env Γ b.toExpr cZ → Numbers.ERed env Γ X (Numbers.cS cZ)) → (∀ b₁, Numbers.ERed env Γ b.toExpr (Numbers.cS b₁) →
      Numbers.ERed env Γ X (.app (Numbers.app3 (.const "Nat.brecOn" [Numbers.L1]) (motC cNat) M.toExpr (.const "Nat.mul._f" [])) (Numbers.powCall M.toExpr b₁))) → Drop env Γ X (k + 1) t'.toExpr}) := do
  match ← numOf N b with
  | none => pure none
  | some ⟨0, hz⟩ =>
    if hk : k = 0 then pure (some ⟨.const "Nat.zero" [], fun Γ X h0 _ => by subst hk; exact .snoc .refl (h0 (hz Γ).to_zero)⟩) else pure none
  | some ⟨n + 1, _⟩ =>
    -- a power past the bound of `fits` is given up here
    let some ⟨m, _⟩ ← numOf N M | pure none
    if !Numbers.fits "Nat.pow" m (n + 1) then return none
    let some ⟨b₁, hb⟩ ← drop b 1 | pure none
    if hl : M.loose = 0 ∧ b₁.loose = 0 then
      let ⟨p₀, hp₀⟩ := mkPowCall M b₁ hl.1 hl.2
      let ⟨p, hp⟩ ← share p₀
      let some ⟨t', ht⟩ ← dropProduct N drop h.toMulOk p M k | pure none
      pure (some ⟨t', fun Γ X _ hX => .red (hX _ (hb Γ).one) (by rw [← hp₀, ← hp]; exact ht Γ _ (Reaches.brecOn h.toRecOk _ _ _))⟩)
    else pure none

/-- What is left of `t` when `k` is taken off, by its shape. `none`: the shape does not say. The first argument bounds the parts gone into. -/
def dropTm {env : Env} (N : NumEnv env) : Nat → (t : Tm) → (k : Nat) → CM env (Option (Left env t k))
  | _, t, 0 => pure (some ⟨t, fun _ => .refl⟩)
  | 0, _, _ + 1 => pure none
  | d + 1, t, k + 1 => do
    tick
    match Numbers.shape t with
    | .succ a h =>
      let some ⟨a', ha⟩ ← dropTm N d a k | pure none
      pure (some ⟨a', fun Γ => by
        rw [show t.toExpr = Numbers.cS a.toExpr from h]
        have := Drop.trans (.snoc .refl .refl) (ha Γ)
        rwa [show 0 + 1 + k = k + 1 by omega] at this⟩)
    | .bin c a b h =>
      if hc : c = "Nat.add" then
        let some ⟨H⟩ := N.add | pure none
        let some ⟨t', ht⟩ ← dropSum N (dropTm N d) H a b k | pure none
        pure (some ⟨t', fun Γ => by rw [show t.toExpr = _ from h, hc]; exact .red (Numbers.add_op H _ _) (ht Γ _ (Reaches.brecOn H.toRecOk _ _ _))⟩)
      else if hc : c = "Nat.mul" then
        let some ⟨H⟩ := N.mul | pure none
        let some ⟨t', ht⟩ ← dropProduct N (dropTm N d) H a b k | pure none
        pure (some ⟨t', fun Γ => by rw [show t.toExpr = _ from h, hc]; exact .red (Numbers.mul_op H _ _) (ht Γ _ (Reaches.brecOn H.toRecOk _ _ _))⟩)
      else if hc : c = "Nat.sub" then
        let some ⟨H⟩ := N.sub | pure none
        let some ⟨n, hn⟩ ← numOf N b | pure none
        let some ⟨u, hu⟩ ← dropTm N d a n | pure none
        let some ⟨t', ht⟩ ← dropTm N d u (k + 1) | pure none
        pure (some ⟨t', fun Γ => by rw [show t.toExpr = _ from h, hc]; exact .red (Numbers.sub_drop H (hn Γ) (hu Γ)) (ht Γ)⟩)
      else if hc : c = "Nat.pow" then
        let some ⟨H⟩ := N.pow | pure none
        let some ⟨t', ht⟩ ← dropPower N (dropTm N d) H a b k | pure none
        pure (some ⟨t', fun Γ => by rw [show t.toExpr = _ from h, hc]; exact ht Γ _ (Numbers.pow_zero H _) fun _ => Numbers.pow_succ H _⟩)
      else pure none
    | .powCall M b h =>
      let some ⟨H⟩ := N.pow | pure none
      let some ⟨t', ht⟩ ← dropPower N (dropTm N d) H M b k | pure none
      pure (some ⟨t', fun Γ => by rw [show t.toExpr = _ from h]; exact ht Γ _ (Numbers.powCall_zero H _) fun _ => Numbers.powCall_succ H _⟩)
    | .call F b a h =>
      if hF : F = "Nat.add._f" then
        let some ⟨H⟩ := N.add | pure none
        let some ⟨t', ht⟩ ← dropSum N (dropTm N d) H a b k | pure none
        pure (some ⟨t', fun Γ => by rw [show t.toExpr = _ from h, hF]; exact ht Γ _ (Reaches.recCall H.toRecOk _ _ _)⟩)
      else if hF : F = "Nat.mul._f" then
        let some ⟨H⟩ := N.mul | pure none
        let some ⟨t', ht⟩ ← dropProduct N (dropTm N d) H a b k | pure none
        pure (some ⟨t', fun Γ => by rw [show t.toExpr = _ from h, hF]; exact ht Γ _ (Reaches.recCall H.toRecOk _ _ _)⟩)
      else if hF : F = "Nat.sub._f" then
        let some ⟨H⟩ := N.sub | pure none
        let some ⟨n, hn⟩ ← numOf N b | pure none
        let some ⟨u, hu⟩ ← dropTm N d a n | pure none
        let some ⟨t', ht⟩ ← dropTm N d u (k + 1) | pure none
        pure (some ⟨t', fun Γ => by rw [show t.toExpr = _ from h, hF]; exact .red (Numbers.sub_drop_reaches H (hn Γ) (Reaches.recCall H.toRecOk _ _ _) (hu Γ)) (ht Γ)⟩)
      else pure none
    | .ofNat a b h =>
      let some ⟨H⟩ := N.ofNat | pure none
      let some ⟨m, hm⟩ ← numOf N a | pure none
      let some ⟨n, hn⟩ ← numOf N b | pure none
      if e : m = n then
        let some ⟨t', ht⟩ ← dropTm N d b (k + 1) | pure none
        pure (some ⟨t', fun Γ => by rw [show t.toExpr = _ from h]; exact .red (Numbers.ofNat_red' H ((hn Γ).defEq (e ▸ hm Γ))) (ht Γ)⟩)
      else pure none
    | _ => pure none

/-- The parts `dropTm` goes into, one inside the other. -/
def dropDepth : Nat := 6000

/-- `n` taken off `u`, itself what is left of `a` when `k` are: by the shape of `u`, or one by a head reduction and then again. -/
def dropGo {env : Env} {Γ : Ctx} (N : NumEnv env) (wh : (t : Tm) → CM env {t' : Tm // TRed env Γ t t'}) (a : Tm) (k : Nat) :
    (n : Nat) → (u : Tm) → Drop env Γ.toExprs a.toExpr k u.toExpr → CM env (Option {t : Tm // Drop env Γ.toExprs a.toExpr (k + n) t.toExpr})
  | 0, u, hu => pure (some ⟨u, hu⟩)
  | n + 1, u, hu => do
    tick
    match ← dropTm N dropDepth u (n + 1) with
    | some ⟨t, ht⟩ => pure (some ⟨t, hu.trans (ht _)⟩)
    | none =>
      let ⟨u', h⟩ ← wh u
      match hs : u' with
      | .app (.const "Nat.succ" []) t => do
        match ← dropGo N wh a (k + 1) n t (.snoc hu (by rw [hs] at h; exact h)) with
        | some ⟨t, ht⟩ => pure (some ⟨t, by rw [show k + (n + 1) = k + 1 + n by omega]; exact ht⟩)
        | none => pure none
      | _ => pure none

/-- What a run may spend on reducing operations by the shape of their numbers whatever else it does, twice. -/
def numFree : Nat := 4000000

/-- Such work, on its share of the budget (`within`, Basics.lean): where the numbers are written so that a walk through them is long and the ordinary rules need only their heads, it is work for nothing. -/
def byShape {E : Env} {α : Type} (x : CM E (Option α)) : CM E (Option α) := within numFree numFree (·.numCost) (fun s n => { s with numCost := n }) x

/-- (0.19.0) `Nat.sub a b` at two numbers, reduced to `Nat.zero` or to what is left of `a`. `none`: it is not that, or was not found to be, and the ordinary rules follow. The second side is asked first, as they do: when it is no number the first
is not looked at. `core` and `wh` are `whnfCore` and `whnf` at the depth of the caller. -/
def subRed (env : PEnv) (Γ : Ctx) (core wh : (t : Tm) → CM env.env {t' : Tm // TRed env.env Γ t t'}) (e : Tm) : CM env.env (Option {e' : Tm // TRed env.env Γ e e'}) := do
  match he : e with
  | .app (.app (.const "Nat.sub" []) a) b =>
    match env.num.sub with
    | none => pure none
    | some ⟨h⟩ => byShape do
      match ← capped numCap (Numbers.evalNum env.num (numStep env Γ core) numFuel b) with
      | some (some ⟨0, hb⟩) => pure (some ⟨a, by rw [he]; exact Numbers.sub_drop h hb .refl⟩)
      | some (some ⟨n, hb⟩) =>
        match ← capped numCap (Numbers.evalNum env.num (numStep env Γ core) numFuel a) with
        | some (some ⟨m, ha⟩) =>
          if hmn : m ≤ n then pure (some ⟨.const "Nat.zero" [], by
            have := Numbers.sub_num h ha hb
            rw [Nat.sub_eq_zero_of_le hmn] at this
            rw [he]
            exact this.to_zero⟩)
          else do
            match ← capped numCap (dropGo env.num wh a 0 n a .refl) with
            | some (some ⟨t, ht⟩) => pure (some ⟨t, by rw [he]; exact Numbers.sub_drop h hb (by rw [Nat.zero_add] at ht; exact ht)⟩)
            | _ => pure none
        | _ => pure none
      | _ => pure none
  | _ => pure none

/-- May `t` be what head reduction leaves of a sum, a product, a difference or a power: a recursor at the number under? A look at the head and at two places; `callRed` looks at all of it. -/
def callHead {env : Env} (N : NumEnv env) (t : Tm) : Bool := match recCallParts t with
  | some (F, _) => (Numbers.callOp? N F).isSome
  | none => N.pow.isSome && (powCallParts t).isSome

/-- (0.19.0) A sum, a product or a power head-reduced to `Nat.succ` of what is left of it, or to `Nat.zero`, where its shape says that: the first side of a sum may be any term. `none`: the ordinary rules follow. -/
def succRed (env : PEnv) (Γ : Ctx) (e : Tm) : CM env.env (Option {e' : Tm // TRed env.env Γ e e'}) := do
  match ← capped numCap (dropTm env.num dropDepth e 1) with
  | some (some ⟨t, ht⟩) =>
    let ⟨r, hr⟩ ← share (.app (.const "Nat.succ" []) t)
    pure (some ⟨r, by rw [hr]; exact (ht _).one⟩)
  | some none =>
    match ← numOf env.num e with
    | some ⟨0, h⟩ => pure (some ⟨.const "Nat.zero" [], (h _).to_zero⟩)
    | _ => pure none
  | none => pure none

/-- (0.19.0) What head reduction leaves of an operation, reduced without ι going through the number under from its start. Asked after `callHead`; `none`: the ordinary rules follow.

When the whole is read as a number by its shape, by `succRed`: then what is compared with it is compared as a number, and `Nat.succ` of what is left is as good as what ι gives, a sum `a * n + a` or a product `m ^ n * m`. When it is not read, as where shared sums make
a tree of `2 ^ 60` nodes, that sum or product may be the very term that it is compared with, and `Nat.succ` of what is left would be taken apart one by one: then only of a sum, `a + n` with the recursion at `n`, and it is what ι gives, `Nat.succ` of the same at the
number before `n`. (When `n` is zero ι gives `a`.) -/
def callRed (env : PEnv) (Γ : Ctx) (e : Tm) : CM env.env (Option {e' : Tm // TRed env.env Γ e e'}) := byShape do
  if let (some _, _) ← numOfSmall env.num 20000 e then return ← succRed env Γ e
  match Numbers.shape e with
  | .call F b a h =>
    if hF : F = "Nat.add._f" then
      let some ⟨H⟩ := env.num.add | pure none
      match ← capped numCap (dropTm env.num dropDepth b 1) with
      | some (some ⟨b', hb⟩) =>
        if hl : b'.loose = 0 then
          let ⟨r, hr⟩ := mkRecCall "Nat.add._f" b' hl
          let ⟨t, ht⟩ ← share (.app r a)
          let ⟨s, hs⟩ ← share (.app (.const "Nat.succ" []) t)
          pure (some ⟨s, by
            have h1 : Drop env.env Γ.toExprs e.toExpr 1 t.toExpr := by
              rw [show e.toExpr = _ from h, hF, ht, Tm.toExpr_app, hr]
              exact Numbers.add_drop H (k := 0) (hb _) (Reaches.recCall H.toRecOk _ _ _)
            rw [hs]; exact h1.one⟩)
        else pure none
      | _ => pure none
    else pure none
  | _ => pure none

end ProvedCore
