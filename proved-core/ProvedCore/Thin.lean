/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.19.0 (2026-12-26). New: a question asked in the part of its context that it needs.
-/
import ProvedCore.Env
import ProvedCore.Term

/-!
# The smallest context for a question

What is asked of a term depends on the types of the variables that occur in it, of those that occur in these types, and so on, and on no other. Until 0.18.0 a question was asked and kept in the first entries of its context, down to the
outermost variable that the term reaches (`part`). So an unused variable inside that part could make the same term a new question. On the proofs of Lean's library about functions by well-founded recursion, whose
arguments are packed in nested pairs, that was much of the work: of the first 10,451 terms typed for one of them 339 are different once such variables are left out.

In con-leche and nanoda a free variable is a name that carries its type.

`place` finds the variables that are needed and gives the smaller context and the terms as they are there (`Place`); `Place.up` brings an answer back. That a judgement in the smaller context is one in the larger is `Rename.infer`, `Rename.red` and
`Rename.defEq` (RenameRules.lean).

| step | what it costs |
|---|---|
| which variables occur in a term | nothing: each node keeps an overestimate, a bit for a variable (`Tm.used`), one bit for all from 63 on |
| which are needed | a look at each entry of the context up to the last one needed, a tick for every 512; when one from 63 on is, the question is asked as until 0.18.0 |
| the smaller context | a tick for every 64 entries gone through, and those of the terms taken to it; made once for each context and set of variables, and kept (`MemoSt.thinCtxs`), with a number for each entry it has (`Gaps`) and nothing for those it has not |
| a term taken to it, and an answer back | a tick for each part visited, the parts kept (`thinTm`, `thickTm`); a part in which no variable changes its name is left as it is |
| all of it together | no more than half of what the run spends, and `thinFree` / 2 ticks (`within`, Basics.lean): where that runs out, or a walk is deeper than the bound, the question is asked as until 0.18.0 |
-/

namespace ProvedCore

open Fragment hiding Infer Red DefEq DefEqLams DefEqIn
open Sw

variable [Switch] {E : Env}

/-! ## The names -/

omit [Switch] in
/-- The innermost variables, as long as none is left out, keep their names. -/
theorem th_front : ∀ (bs : Gaps) (i : Nat), i < bs.front → th bs i = i
  | .cons g bs, i, h => by
    rw [Gaps.front] at h
    split at h
    · next hg =>
      subst hg
      cases i with
      | zero => rfl
      | succ i => rw [th, th_front bs i (by omega)]
    · omega
  | .nil, _, h => by simp [Gaps.front] at h

omit [Switch] in
/-- A term none of whose variables changes its name. -/
theorem Tm.ren_loose {ρ : Nat → Nat} {m : Nat} (hρ : ∀ i, i < m → ρ i = i) : ∀ (e : Tm) (d : Nat), e.loose ≤ d + m → ren (upn d ρ) e.toExpr = e.toExpr
  | .bvar i, d, h => by
    simp only [Tm.loose] at h
    rw [Tm.toExpr_bvar, ren, upn]
    split
    · rfl
    · rw [hρ _ (by omega)]; congr 1; omega
  | .sort _, _, _ | .const _ _, _, _ => rfl
  | .app f a, d, h => by
    simp only [Tm.loose] at h
    rw [Tm.toExpr_app, ren, ren_loose hρ f d (by omega), ren_loose hρ a d (by omega)]
  | .lam A b, d, h => by
    simp only [Tm.loose] at h
    rw [Tm.toExpr_lam, ren, up_upn, ren_loose hρ A d (by omega), ren_loose hρ b (d + 1) (by omega)]
  | .pi A b, d, h => by
    simp only [Tm.loose] at h
    rw [Tm.toExpr_pi, ren, up_upn, ren_loose hρ A d (by omega), ren_loose hρ b (d + 1) (by omega)]
  | .letE T v b, d, h => by
    simp only [Tm.loose] at h
    rw [Tm.toExpr_letE, ren, up_upn, ren_loose hρ T d (by omega), ren_loose hρ v d (by omega), ren_loose hρ b (d + 1) (by omega)]

/-- The variable that has the name `i`, if the smaller context has it. -/
def unth : (bs : Gaps) → (i : Nat) → Option {j : Nat // th bs j = i}
  | .nil, i => some ⟨i, rfl⟩
  | .cons g bs, i =>
    if h : i < g then none
    else if h' : i = g then some ⟨0, by rw [th, h']⟩
    else match unth bs (i - g - 1) with
      | some ⟨j, hj⟩ => some ⟨j + 1, by rw [th, hj]; omega⟩
      | none => none

/-- `y` as a term of the smaller context: `none` when it has a variable that is not there. (A term made in the core can be deeper than the bound, though each term of a file is not: `thinning` answers that.) -/
def thinGo (bs : Gaps) : Nat → (y : Tm) → (d : Nat) → CM E (Option {x : Tm // y.toExpr = ren (upn d (th bs)) x.toExpr})
  | 0, _, _ => outOfDepth
  | n + 1, y, d => do
    tick
    if hl : y.loose ≤ d + bs.front then return some ⟨y, (Tm.ren_loose (th_front bs) y d hl).symm⟩
    let keep := y.worthTable
    let key := mixHash y.hcode (mixHash bs.hcode (hash d))
    let known := (← get).thinned.getD key []
    match if keep then findThinned bs d y known else none with
    | some r => pure (some r)
    | none =>
      let r₀ : Option {x : Tm // y.toExpr = ren (upn d (th bs)) x.toExpr} ← match hy : y with
        | .bvar i =>
          if h1 : i < d then pure (some ⟨.bvar i, by subst hy; rw [Tm.toExpr_bvar, ren, upn, ite_eq_left h1]⟩)
          else match unth bs (i - d) with
            | some ⟨j, hj⟩ => pure (some ⟨.bvar (j + d), by
                subst hy
                rw [Tm.toExpr_bvar, Tm.toExpr_bvar, ren, upn, ite_eq_right (by omega), Nat.add_sub_cancel, hj]
                congr 1; omega⟩)
            | none => pure none
        | .sort u => pure (some ⟨.sort u, by subst hy; rfl⟩)
        | .const c ls => pure (some ⟨.const c ls, by subst hy; rfl⟩)
        | .app f a => do
          match ← thinGo bs n f d with
          | none => pure none
          | some ⟨f', hf⟩ => match ← thinGo bs n a d with
            | none => pure none
            | some ⟨a', ha⟩ => pure (some ⟨.app f' a', by subst hy; simp only [Tm.toExpr_app, ren, hf, ha]⟩)
        | .lam A b => do
          match ← thinGo bs n A d with
          | none => pure none
          | some ⟨A', hA⟩ => match ← thinGo bs n b (d + 1) with
            | none => pure none
            | some ⟨b', h'⟩ => pure (some ⟨.lam A' b', by subst hy; simp only [Tm.toExpr_lam, ren, up_upn, hA, h']⟩)
        | .pi A b => do
          match ← thinGo bs n A d with
          | none => pure none
          | some ⟨A', hA⟩ => match ← thinGo bs n b (d + 1) with
            | none => pure none
            | some ⟨b', h'⟩ => pure (some ⟨.pi A' b', by subst hy; simp only [Tm.toExpr_pi, ren, up_upn, hA, h']⟩)
        | .letE T v b => do
          match ← thinGo bs n T d with
          | none => pure none
          | some ⟨T', hT⟩ => match ← thinGo bs n v d with
            | none => pure none
            | some ⟨v', hv⟩ => match ← thinGo bs n b (d + 1) with
              | none => pure none
              | some ⟨b', h'⟩ => pure (some ⟨.letE T' v' b', by subst hy; simp only [Tm.toExpr_letE, ren, up_upn, hT, hv, h']⟩)
      match r₀ with
      | none => pure none
      | some ⟨x, hx⟩ =>
        let ⟨t, ht⟩ ← share x
        let r : {x : Tm // y.toExpr = ren (upn d (th bs)) x.toExpr} := ⟨t, by rw [ht]; exact hx⟩
        if keep then modify fun s => { s with thinned := s.thinned.put key ⟨bs, d, r.1, y, r.2⟩ }
        pure (some r)

/-- `x`, a term of the smaller context, as it is in the larger one. -/
def thickGo (bs : Gaps) : Nat → (x : Tm) → (d : Nat) → CM E {y : Tm // y.toExpr = ren (upn d (th bs)) x.toExpr}
  | 0, _, _ => outOfDepth
  | n + 1, x, d => do
    tick
    if hl : x.loose ≤ d + bs.front then return ⟨x, (Tm.ren_loose (th_front bs) x d hl).symm⟩
    let keep := x.worthTable
    let key := mixHash x.hcode (mixHash bs.hcode (hash d))
    let known := (← get).thickened.getD key []
    match if keep then findThickened bs d x known else none with
    | some r => pure r
    | none =>
      let r₀ : {y : Tm // y.toExpr = ren (upn d (th bs)) x.toExpr} ← match hx : x with
        | .bvar i => pure ⟨.bvar (upn d (th bs) i), by subst hx; rfl⟩
        | .sort u => pure ⟨.sort u, by subst hx; rfl⟩
        | .const c ls => pure ⟨.const c ls, by subst hx; rfl⟩
        | .app f a => do
          let ⟨f', hf⟩ ← thickGo bs n f d
          let ⟨a', ha⟩ ← thickGo bs n a d
          pure ⟨.app f' a', by subst hx; simp only [Tm.toExpr_app, ren, hf, ha]⟩
        | .lam A b => do
          let ⟨A', hA⟩ ← thickGo bs n A d
          let ⟨b', h'⟩ ← thickGo bs n b (d + 1)
          pure ⟨.lam A' b', by subst hx; simp only [Tm.toExpr_lam, ren, up_upn, hA, h']⟩
        | .pi A b => do
          let ⟨A', hA⟩ ← thickGo bs n A d
          let ⟨b', h'⟩ ← thickGo bs n b (d + 1)
          pure ⟨.pi A' b', by subst hx; simp only [Tm.toExpr_pi, ren, up_upn, hA, h']⟩
        | .letE T v b => do
          let ⟨T', hT⟩ ← thickGo bs n T d
          let ⟨v', hv⟩ ← thickGo bs n v d
          let ⟨b', h'⟩ ← thickGo bs n b (d + 1)
          pure ⟨.letE T' v' b', by subst hx; simp only [Tm.toExpr_letE, ren, up_upn, hT, hv, h']⟩
      let ⟨t, ht⟩ ← share r₀.1
      let r : {y : Tm // y.toExpr = ren (upn d (th bs)) x.toExpr} := ⟨t, by rw [ht]; exact r₀.2⟩
      if keep then modify fun s => { s with thickened := s.thickened.put key ⟨bs, d, x, r.1, r.2⟩ }
      pure r

def thinTm (bs : Gaps) (y : Tm) : CM E (Option {x : Tm // y.toExpr = ren (th bs) x.toExpr}) := do
  match ← thinGo bs termDepth y 0 with
  | some ⟨x, h⟩ => pure (some ⟨x, by rwa [upn_zero] at h⟩)
  | none => pure none

def thickTm (bs : Gaps) (x : Tm) : CM E {y : Tm // y.toExpr = ren (th bs) x.toExpr} := do
  let ⟨y, h⟩ ← thickGo bs termDepth x 0
  pure ⟨y, by rwa [upn_zero] at h⟩

/-! ## The context -/

/-- Is there an entry that is not needed before the last one that is, and is every one needed below 63? `need`: the variables needed, seen from the first entry of `Γ`. And `w` and how many entries were looked at. -/
def hasGap : Ctx → UInt64 → Bool → Nat → Bool × Nat
  | .nil, _, gap, w => (gap, w)
  | .cons A Γ, need, gap, w =>
    if need == 0 then (gap, w)
    else if need &&& farVars != 0 then (false, w)
    else if need &&& 1 == 0 then hasGap Γ (need >>> 1) true (w + 1)
    else hasGap Γ ((need >>> 1) ||| A.used) gap (w + 1)

/-- One object for equal ones: the parts of `bs` are such objects already, so to look it up is one look. -/
def shareGaps (bs : Gaps) : CM E {bs' : Gaps // bs' = bs} := do
  match pickGaps bs ((← get).gaps.getD bs.hcode []) with
  | some r => pure r
  | none =>
    modify fun s => { s with gaps := s.gaps.put bs.hcode bs }
    pure ⟨bs, rfl⟩

/-- The entries that are needed, each as a term of those further out; `k` of them were left out just before `Γ`. What is left out is one object (`shareGaps`) before a term is taken there, so that the tables of terms compare it with one look. -/
def thinCtxGo : (Γ : Ctx) → UInt64 → (k : Nat) → CM E (Option {p : Ctx × Gaps // ∀ Δ : List Expr, Δ.length = k → Ren (th p.2) p.1.toExprs (Δ ++ Γ.toExprs)})
  | .nil, _, _ => pure (some ⟨(.nil, .nil), fun _ _ => .nil _ _⟩)
  | .cons A Γ, need, k => do
    if need == 0 then pure (some ⟨(.nil, .nil), fun _ _ => .nil _ _⟩)
    else if need &&& 1 == 0 then
      match ← thinCtxGo Γ (need >>> 1) (k + 1) with
      | none => pure none
      | some ⟨p, h⟩ => pure (some ⟨p, fun Δ hΔ => by
          have := h (Δ ++ [A.toExpr]) (by simp [hΔ])
          rwa [List.append_assoc] at this⟩)
    else
      match ← thinCtxGo Γ ((need >>> 1) ||| A.used) 0 with
      | none => pure none
      | some ⟨(G, bs), h⟩ => match ← thinTm bs A with
        | none => pure none
        | some ⟨A', hA⟩ =>
          let ⟨gs, hgs⟩ ← shareGaps (.cons k bs)
          pure (some ⟨(.cons A' G, gs), fun Δ hΔ => by
            subst hgs
            have h1 := (h [] rfl).keep A'.toExpr
            rw [← hA] at h1
            have h2 := Ren.drops h1 Δ
            have h3 : (fun i => up (th bs) i + Δ.length) = th (.cons k bs) := by
              funext i; cases i <;> simp [up, th, hΔ] <;> omega
            rw [h3] at h2
            exact h2⟩)

/-- `thinCtxGo`, looked up first; one object for equal contexts. `w`: how many entries it goes through. They were gone through once to find that out (`place`); here a tick for every 64. -/
def thinCtx (Γ : Ctx) (need : UInt64) (w : Nat) : CM E (Option {p : Ctx × Gaps // Ren (th p.2) p.1.toExprs Γ.toExprs}) := do
  let key := mixHash Γ.hcode need
  match findThinCtx need Γ ((← get).thinCtxs.getD key []) with
  | some r => pure (some r)
  | none =>
    if w ≥ 64 then spend (w / 64)
    match ← thinCtxGo Γ need 0 with
    | none => pure none
    | some ⟨(G, bs), h⟩ =>
      let G' : {G' : Ctx // G' = G} ← match pickCtx G ((← get).ctxs.getD G.hcode []) with
        | some r => pure r
        | none =>
          modify fun s => { s with ctxs := s.ctxs.put G.hcode G }
          pure ⟨G, rfl⟩
      let r : {p : Ctx × Gaps // Ren (th p.2) p.1.toExprs Γ.toExprs} := ⟨(G'.1, bs), by rw [G'.2]; exact h [] rfl⟩
      modify fun s => { s with thinCtxs := s.thinCtxs.put key ⟨need, Γ, r.1.1, r.1.2, r.2⟩ }
      pure (some r)

/-! ## A question's place -/

/-- Where a question about terms of `Γ` is asked: in the first entries of `Γ`, or in those of its entries that are needed. -/
inductive Place (env : Env) (Γ : Ctx) where
  | first (G : Ctx) (h : ∃ Δ, Γ.toExprs = G.toExprs ++ Δ)
  | needed (G : Ctx) (bs : Gaps) (hE : ClosedEnv env) (h : Ren (th bs) G.toExprs Γ.toExprs)

def Place.G {env : Env} {Γ : Ctx} : Place env Γ → Ctx
  | .first G _ => G
  | .needed G _ _ _ => G

/-- `x`, a term of the place, is `y` in `Γ`. -/
def Place.Is {env : Env} {Γ : Ctx} : Place env Γ → Tm → Tm → Prop
  | .first _ _, x, y => y = x
  | .needed _ bs _ _, x, y => y.toExpr = ren (th bs) x.toExpr

/-- An answer brought back. -/
def Place.up {env : Env} {Γ : Ctx} : (P : Place env Γ) → (x : Tm) → CM E {y : Tm // P.Is x y}
  | .first _ _, x => pure ⟨x, rfl⟩
  | .needed _ bs _ _, x => thickTm bs x

theorem Place.infer {env : Env} {Γ : Ctx} : ∀ {P : Place env Γ} {x y X Y : Tm}, P.Is x y → P.Is X Y → TDer env P.G x X → TDer env Γ y Y
  | .first _ hG, _, _, _, _, h1, h2, h => by rw [h1, h2]; exact TDer.weaken h hG
  | .needed _ _ hE hR, _, _, _, _, h1, h2, h => fun o => by rw [h1, h2]; exact Rename.infer hE (h o) hR

theorem Place.red {env : Env} {Γ : Ctx} : ∀ {P : Place env Γ} {x y X Y : Tm}, P.Is x y → P.Is X Y → TRed env P.G x X → TRed env Γ y Y
  | .first _ hG, _, _, _, _, h1, h2, h => by rw [h1, h2]; exact TRed.weaken h hG
  | .needed _ _ hE hR, _, _, _, _, h1, h2, h => fun o => by rw [h1, h2]; exact Rename.red hE (h o) hR

theorem Place.eq {env : Env} {Γ : Ctx} : ∀ {P : Place env Γ} {x y X Y : Tm}, P.Is x y → P.Is X Y → TEq env P.G x X → TEq env Γ y Y
  | .first _ hG, _, _, _, _, h1, h2, h => by rw [h1, h2]; exact TEq.weaken h hG
  | .needed _ _ hE hR, _, _, _, _, h1, h2, h => fun o => by rw [h1, h2]; exact Rename.defEq hE (h o) hR

/-- A place, and two terms of `Γ` as they are there. -/
structure Placed (env : Env) (Γ : Ctx) (a b : Tm) where
  P : Place env Γ
  a' : Tm
  b' : Tm
  ha : P.Is a' a
  hb : P.Is b' b

/-- Work on smaller contexts comes to no more than half of what a run spends and half of this: a question is taken to one as long as that holds with `thinGate`, on what there is with `2 * thinGate`, and its answer brought back on what there is with `thinFree`. -/
def thinFree : Nat := 1000000
def thinGate : Nat := 300000

/-- Work on smaller contexts, on its share of the budget (`within`). Taking a question there pays when questions meet there; in a file where they do not it is work for nothing, and must not take the budget from the rest. -/
def thinning {α : Type} (gate free : Nat) (x : CM E (Option α)) : CM E (Option α) := within gate free (·.thinCost) (fun s n => { s with thinCost := n }) x

/-- An answer brought back. `none`: it is too deep for the walk, or the share of such work ran out; then the question is asked again in the first entries of its context. -/
def Place.back {env : Env} {Γ : Ctx} (P : Place env Γ) (x : Tm) : CM E (Option {y : Tm // P.Is x y}) :=
  if P matches .needed .. then thinning thinFree thinFree (do pure (some (← P.up x))) else do pure (some (← P.up x))

/-- The place of a question about `a` and `b` among the entries that are needed, `w` of the context gone through. -/
def placeThin (env : PEnv) (hE : ClosedEnv env.env) (Γ : Ctx) (a b : Tm) (need : UInt64) (w : Nat) : CM E (Option (Placed env.env Γ a b)) := do
  match ← thinCtx Γ need w with
  | none => pure none
  | some ⟨(G, bs), h⟩ => match ← thinTm bs a with
    | none => pure none
    | some ⟨a', ha⟩ => match ← thinTm bs b with
      | none => pure none
      | some ⟨b', hb⟩ => pure (some ⟨.needed G bs hE h, a', b', ha, hb⟩)

/-- The first entries of `Γ`, down to the outermost variable of `a` and `b`, as the place of a question about them. -/
def placeFirst {env : Env} (Γ : Ctx) (a b : Tm) : CM E (Placed env Γ a b) := do
  let ⟨G, hG⟩ ← part Γ (max a.loose b.loose)
  pure ⟨.first G hG, a, b, rfl, rfl⟩

/-- The place of a question about `a` and `b` (or about one term, given twice). -/
def place (env : PEnv) (Γ : Ctx) (a b : Tm) : CM E (Placed env.env Γ a b) := do
  if let some ⟨hE⟩ := env.closed then
    let s ← get
    if s.room s.thinCost thinGate > 0 then
      let need := a.used ||| b.used
      let (gap, w) := hasGap Γ need false 0
      if gap || w ≥ 512 then
        if let some r ← thinning thinGate (2 * thinGate) (do
            if w ≥ 512 then spend (w / 512)
            if gap then placeThin env hE Γ a b need w else pure none) then return r
  placeFirst Γ a b

end ProvedCore
