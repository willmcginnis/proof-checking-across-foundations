/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.15.0 (2026-12-24). New: structure eta, the rule `Red.etaStruct` applied by the core.
-/
import ProvedCore.StructTerms
import ProvedCore.Iota

/-!
# Structure eta: when the rule applies, and what it gives

`Red.etaStruct` (Switch/Rules.lean) takes a term `t` of a structure type `S.{ls} ps` to `c.{ls} ps t.0 … t.(n-1)`. The core never uses it as a reduction like the others. It asks for it in the
three places where Lean's kernel does (Typing.lean): the major premise of a recursor (`etaMajor`), a comparison with a constructor, and a comparison of two terms of a type without fields (`etaCompare`).

`etaAt` finds out whether the rule applies to `t`, and gives what it says (`EtaAt`): each test owes one premise.

| test | premise |
|---|---|
| the switch is on | `Switch.on = true` |
| `t`'s type, reduced, is headed by a type of the table of structures (`PEnv.structs`) | `Infer`, `Red`, `IsStructure`, no recursive field |
| levels and parameters are as many as the type's | two lengths |
| the type's sort is not 0 with every level parameter at 1 | `LevelOracle.eq … = false`: one value that is not 0 is enough. (At 1 a sort is 0 only when it is 0 at all values, so no use is lost.) |
| each field's type, at a variable, has a sort, at most the structure's (`etaFields`) | `Infer`, `Red`, `le` for each |
| the recursor goes into every sort, or the fields' sorts are 0 | the disjunction |

A test that fails means only that the rule is not used. Nothing here ever says that two terms are different.

**A projection is not expanded** (`isProjection`). In the core `t.k` is `S`'s recursor at `fun f₀ … => f_k` and `t`. If the rule were used on that `t`, the step would give `t.k` again, for ever.
-/

namespace ProvedCore

open Fragment hiding Infer Red DefEq DefEqLams DefEqIn
open Sw
open BoundedFragment.Struct

variable [Switch]

/-- What the rule says at `t`: `t` reduces to the constructor `c` of the structure `S` at the parameters `ps` and at the projections `qs[k] t`. -/
structure EtaAt (env : Env) (Γ : Ctx) (t : Tm) where
  S : IndSpec
  c : CtorSpec
  ls : List Lev
  ps : List Tm
  us : List Lev
  qs : List Tm
  hS : S.ctors = [c]
  hls : ls.length = S.lparams.length
  hps : ps.length = S.nP
  hlen : qs.length = c.fields.length
  hqs : qs.map Tm.toExpr = projectors S c (lvs ls) (ps.map Tm.toExpr) (lvs us)
  h : ∀ o : LevelOracle, @Red _ o env Γ.toExprs t.toExpr (expand S c (lvs ls) (ps.map Tm.toExpr) (lvs us) t.toExpr)

/-- The fields worked out so far: their sorts, their projectors, and the premises of the rule about them. -/
structure EtaFields (env : Env) (Γ : Ctx) (S : IndSpec) (c : CtorSpec) (ls : List Lev) (ps : List Tm) (v : Level) where
  us : List Lev
  qs : List Tm
  hqs : qs.map Tm.toExpr = projectors S c (lvs ls) (ps.map Tm.toExpr) (lvs us)
  hle : ∀ u ∈ lvs us, ProvedCore.Level.le u v = true
  h : ∃ ss : List Expr, ss.length = (lvs us).length ∧
    (∀ o : LevelOracle, ∀ p ∈ (fieldTypes S c (lvs ls) (ps.map Tm.toExpr) (lvs us)).zip ss, @Infer _ o env (typeAt S (lvs ls) (ps.map Tm.toExpr) :: Γ.toExprs) p.1 p.2) ∧
    (∀ o : LevelOracle, ∀ p ∈ ss.zip (lvs us), @Red _ o env (typeAt S (lvs ls) (ps.map Tm.toExpr) :: Γ.toExprs) p.1 (.sort p.2))

def EtaFields.none (env : Env) (Γ : Ctx) (S : IndSpec) (c : CtorSpec) (ls : List Lev) (ps : List Tm) (v : Level) : EtaFields env Γ S c ls ps v where
  us := []
  qs := []
  hqs := rfl
  hle := fun u hu => by simp [lvs] at hu
  h := ⟨[], rfl, fun _ p hp => by simp [fieldTypes, lvs] at hp, fun _ p hp => by simp at hp⟩

omit [Switch] in
theorem lvs_snoc (us : List Lev) (u : Lev) : lvs (us ++ [u]) = lvs us ++ [u.l] := by simp [lvs]

/-- One field more: its type `F` at a variable, the sort `u` of `F`, and its projector `q`. -/
def EtaFields.snoc {env : Env} {Γ : Ctx} {S : IndSpec} {c : CtorSpec} {ls : List Lev} {ps : List Tm} {v : Level} (A : EtaFields env Γ S c ls ps v) (u : Lev) (q F : Tm)
    (hF : F.toExpr = fieldOfVar S c (lvs ls) (ps.map Tm.toExpr) (A.qs.map Tm.toExpr))
    (hq : q.toExpr = projector S c (lvs ls) (ps.map Tm.toExpr) u.l (A.qs.map Tm.toExpr)) (hu : ProvedCore.Level.le u.l v = true)
    (hs : ∃ s : Tm, (∀ o : LevelOracle, @Infer _ o env (typeAt S (lvs ls) (ps.map Tm.toExpr) :: Γ.toExprs) F.toExpr s.toExpr) ∧
      ∀ o : LevelOracle, @Red _ o env (typeAt S (lvs ls) (ps.map Tm.toExpr) :: Γ.toExprs) s.toExpr (.sort u.l)) : EtaFields env Γ S c ls ps v where
  us := A.us ++ [u]
  qs := A.qs ++ [q]
  hqs := by rw [lvs_snoc, projectors_snoc, List.map_append, List.map_singleton, hq, A.hqs]
  hle := fun w hw => by
    rw [lvs_snoc, List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | hw
    · exact A.hle w hw
    · rw [hw]; exact hu
  h := by
    obtain ⟨ss, hl, h1, h2⟩ := A.h
    obtain ⟨s, h3, h4⟩ := hs
    refine ⟨ss ++ [s.toExpr], by simp [hl], fun o p hp => ?_, fun o p hp => ?_⟩
    · rw [lvs_snoc, fieldTypes_snoc, List.zip_append (by rw [fieldTypes_len, hl]), List.mem_append] at hp
      rcases hp with hp | hp
      · exact h1 o p hp
      · rw [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton] at hp
        rw [hp, ← A.hqs, ← hF]
        exact h3 o
    · rw [lvs_snoc, List.zip_append hl, List.mem_append] at hp
      rcases hp with hp | hp
      · exact h2 o p hp
      · rw [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton] at hp
        rw [hp]
        exact h4 o

omit [Switch] in
/-- A level that is not 0 with every parameter at 1 is not equal to 0, for an oracle. -/
theorem oracle_ne_zero [LevelOracle] {l : Level} (h : l.eval (fun _ => 1) ≠ 0) : LevelOracle.eq l .zero = false := by
  cases he : LevelOracle.eq l .zero with
  | false => rfl
  | true => exact absurd ((LevelOracle.eq_iff _ _).1 he fun _ => 1) h

def evalOneAlg : LAlg Nat := ⟨0, (· + 1), Max.max, Fragment.Level.imaxNat, fun _ => 1⟩

omit [Switch] in
theorem evalOneAlg_fold : ∀ l : Level, evalOneAlg.fold l = l.eval fun _ => 1
  | .zero => rfl
  | .succ l => congrArg (· + 1) (evalOneAlg_fold l)
  | .max a b => by
    show Max.max (evalOneAlg.fold a) (evalOneAlg.fold b) = _
    rw [evalOneAlg_fold a, evalOneAlg_fold b]; rfl
  | .imax a b => by
    show Fragment.Level.imaxNat (evalOneAlg.fold a) (evalOneAlg.fold b) = _
    rw [evalOneAlg_fold a, evalOneAlg_fold b]; rfl
  | .param _ => rfl

/-- The value of a level with every parameter at 1, its larger stored parts remembered: `Level.eval` goes through it as a tree. -/
def evalOne (l : Level) : {n : Nat // n = l.eval fun _ => 1} := ⟨(evalOneAlg.go l (LMem.none _)).1.1, (evalOneAlg.go l (LMem.none _)).1.2.trans (evalOneAlg_fold l)⟩

/-- `fun f₀ … f_(n-1) => f_k`. -/
def isField : Nat → Tm → Bool
  | 0, _ => false
  | n + 1, t => go (n + 1) (n + 1) t
where
  go (all : Nat) : Nat → Tm → Bool
    | 0, .bvar i => i < all
    | n + 1, .lam _ b => go all n b
    | _, _ => false

/-- How many fields a structure may have for the rule to be used. The terms for field `k` hold those for the fields before it: as many as the square of the fields, each a few nodes with the field's type. -/
def etaMaxFields : Nat := 256

/-- The fields after those of `A`, `k` of them. The structure's type `ty` is the innermost variable's. -/
def etaFields (env : PEnv) (Γ : Ctx) {S : IndSpec} {c : CtorSpec} {ls : List Lev} {ps : List Tm} {v : Level} (B : StructAt S c ls ps)
    (srt : (A : Tm) → CM env.env {u : Lev // ∃ s, TDer env.env (.cons B.ty Γ) A s ∧ TRed env.env (.cons B.ty Γ) s (.sort u)}) :
    (k : Nat) → EtaFields env.env Γ S c ls ps v → CM env.env (Option (EtaFields env.env Γ S c ls ps v))
  | 0, A => pure (some A)
  | k + 1, A => do
    let ⟨F, hF⟩ ← B.field A.qs
    let ⟨u, hu⟩ ← srt F
    chargeLevels u.l v
    if hle : ProvedCore.Level.leC u.l v = true then
      let ⟨q, hq⟩ ← B.projector u A.qs F hF
      etaFields env Γ B srt k (A.snoc u q F hF hq (LevelFacts.leC_sound hle) (by
        obtain ⟨s, h1, h2⟩ := hu
        simp only [TDer, TRed, Der, DerRed, Ctx.toExprs_cons, B.hty] at h1 h2
        exact ⟨s, h1, h2⟩))
    else pure none

/-- **Does the rule apply to `t`?** `inf`, `wh` and `srt` are the core's `infer`, `whnf` and `sortOf` at one depth. `only0`: only for a type without fields. A type
that cannot be worked out is a failure here (the callers catch it, `attempt`). -/
def etaAt (env : PEnv) (Γ : Ctx) (inf : (e : Tm) → CM env.env {T : Tm // TDer env.env Γ e T}) (wh : (e : Tm) → CM env.env {e' : Tm // TRed env.env Γ e e'})
    (srt : (G : Ctx) → (A : Tm) → CM env.env {u : Lev // ∃ s, TDer env.env G A s ∧ TRed env.env G s (.sort u)}) (only0 : Bool) (t : Tm) : CM env.env (Option (EtaAt env.env Γ t)) := do
  if hon : Switch.on = true then
    tick
    let ⟨tt, h1⟩ ← inf t
    let ⟨tt', h2⟩ ← wh tt
    match hs : Tm.spine tt' with
    | (.const I ls, ps) =>
      chargeArgs ps
      match hp : env.structs[I]? with
      | none => pure none
      | some K =>
        let S := K.S
        let c := K.c
        if only0 && K.nF != 0 then return none
        have hS := env.hstructs I K hp
        match env.find? c.name, env.find? S.recName with
        | some ⟨ce, hce⟩, some ⟨re, hre⟩ =>
          if hl : ls.length = S.lparams.length ∧ ps.length = S.nP ∧ K.nF ≤ etaMaxFields ∧ K.nR = 0 then
            let v := sortAt S.sort S.lparams ls
            chargeWalk v.1
            if hv : (evalOne v.1.l).1 ≠ 0 then
              let B ← StructAt.make S c ls ps ce.ty re.ty
                (by rw [ce.hty]; exact congrArg ConstInfo.type (Option.some.inj (hce.symm.trans hS.is.ctor)))
                (by rw [re.hty]; exact congrArg ConstInfo.type (Option.some.inj (hre.symm.trans hS.is.recursor)))
                (K.nF + K.nR) (by rw [hS.nF, hS.nR])
              match ← etaFields env Γ B (srt (.cons B.ty Γ)) K.nF (EtaFields.none env.env Γ S c ls ps v.1.l) with
              | none => pure none
              | some A =>
                if hn' : A.us.length = K.nF then
                  have hn : A.us.length = c.fields.length := hn'.trans hS.nF
                  if hlarge : S.large = true ∨ ∀ u ∈ lvs A.us, ProvedCore.Level.eqC u .zero = true then
                    pure (some ⟨S, c, ls, ps, A.us, A.qs, hS.is.ctors, hl.1, hl.2.1,
                      by have := congrArg List.length A.hqs; rwa [projectors_len, List.length_map, List.length_map, hn] at this, A.hqs, fun o => by
                        obtain ⟨ss, hss, h3, h4⟩ := A.h
                        refine .etaStruct hon hS.is (List.eq_nil_of_length_eq_zero (hS.nR.symm.trans hl.2.2.2)) ((List.length_map _).trans hl.1) (by rw [List.length_map]; exact hl.2.1) ((List.length_map _).trans hn) (by rw [← v.2]; exact oracle_ne_zero (by rw [← (evalOne v.1.l).2]; exact hv))
                          (fun u hu => by rw [← v.2]; exact LevelFacts.oracle_le (A.hle u hu)) (hlarge.imp id fun h u hu => LevelFacts.oracle_eq (LevelFacts.eqC_sound (h u hu)))
                          (h1 o) ?_ hss (h3 o) (h4 o)
                        have h5 := h2 o
                        rw [Tm.eq_of_spine hs, Tm.toExpr_mkAppN, Tm.toExpr_const, ← hS.name] at h5
                        exact h5⟩)
                  else pure none
                else pure none
            else pure none
          else pure none
        | _, _ => pure none
    | _ => pure none
  else pure none

/-- The expanded term, and its arguments after the parameters. -/
def EtaAt.term {env : Env} {Γ : Ctx} {t : Tm} (A : EtaAt env Γ t) : CM E {e : Tm × List Tm // e.1 = Tm.mkAppN (.const A.c.name A.ls) (A.ps ++ e.2) ∧ e.2.length = A.c.fields.length ∧ TRed env Γ t e.1} := do
  let ⟨e, he, hx⟩ ← expandTm A.c A.ls A.ps A.qs t
  pure ⟨e, he, by have := congrArg List.length hx; simpa [A.hlen] using this, fun o => by
    rw [he, Tm.toExpr_mkAppN, List.map_append, hx, A.hqs]
    exact A.h o⟩

/-! ## The three uses -/

/-- What the uses need of the core, at one depth: `infer`, `whnf`, `sortOf` and `defEq` (asked for a full answer). -/
structure CoreFns (env : PEnv) (Γ : Ctx) where
  inf : (e : Tm) → CM env.env {T : Tm // TDer env.env Γ e T}
  wh : (e : Tm) → CM env.env {e' : Tm // TRed env.env Γ e e'}
  srt : (G : Ctx) → (A : Tm) → CM env.env {u : Lev // ∃ s, TDer env.env G A s ∧ TRed env.env G s (.sort u)}
  eq : (a b : Tm) → CM env.env (R (TEq env.env Γ a b))

/-- Is `I` a structure that the rule may be for: not a proposition as it is declared, and no recursive field? Found out when it was stored (`Kept.eta`): this is asked at every recursor that is stuck. -/
def forEta (env : PEnv) (I : Name) : Option CtorSpec :=
  match env.structs[I]? with
  | some K => if K.eta then some K.c else none
  | none => none

/-- The constructor of a structure of the table, if `t` is headed by one. -/
def structCtor? (env : PEnv) (t : Tm) : Option CtorSpec :=
  match Tm.headOf t with
  | .const c _ => match env.role? c with
    | some en => match en.info.kind with
      | .ctor I _ _ => match forEta env I with
        | some k => if k.name = c then some k else none
        | none => none
      | _ => none
    | none => none
  | _ => none

/-- The switch is off, and here the rule would have been asked. -/
def want {E : Env} : CM E Unit := do
  if !(← get).wanted then modify fun s => { s with wanted := true }

/-- Pairs of arguments, each equal: only `yes` counts. -/
def eqArgs {env : PEnv} {Γ : Ctx} (eq : (a b : Tm) → CM env.env (R (TEq env.env Γ a b))) : (as bs : List Tm) → CM env.env (Option (PLift (TArgs env.env Γ as bs)))
  | [], [] => pure (some ⟨fun _ => .nil⟩)
  | a :: as, b :: bs => do
    match ← eq a b with
    | .yes h => match ← eqArgs eq as bs with
      | some ⟨hs⟩ => pure (some ⟨fun o => .cons (h o) (hs o)⟩)
      | none => pure none
    | _ => pure none
  | _, _ => pure none

/-- Two applications of one constructor, by their levels and arguments. -/
def eqApps {env : PEnv} {Γ : Ctx} (eq : (a b : Tm) → CM env.env (R (TEq env.env Γ a b))) (c c' : Name) (ls ls' : List Lev) (as bs : List Tm) :
    CM env.env (Option (PLift (TEq env.env Γ (.mkAppN (.const c ls) as) (.mkAppN (.const c' ls') bs)))) := do
  if hc : c = c' then
    chargeLevelLists ls ls'
    if hl : ProvedCore.Level.eqListC (lvs ls) (lvs ls') = true then
      match ← eqArgs eq as bs with
      | some ⟨h⟩ => pure (some ⟨fun o => by
          subst hc
          rw [Tm.toExpr_mkAppN, Tm.toExpr_mkAppN]
          exact defEq_mkAppN (.const (LevelFacts.eqList_oracle (LevelFacts.eqListC_sound hl))) (h o)⟩)
      | none => pure none
    else pure none
  else pure none

/-- Lean's `try_eta_struct_core`: `t` against `m`, an application of a structure's constructor to all its arguments. **Not when `t` is headed by that constructor**: the arguments have been compared then, and nested in each other
such comparisons would double at each level. -/
def etaCtor (env : PEnv) (Γ : Ctx) (F : CoreFns env Γ) (t m : Tm) : CM env.env (Option (PLift (TEq env.env Γ t m))) := do
  match structCtor? env m, hs : Tm.spine m with
  | some k, (.const c' ls', args) =>
    match Tm.headOf t with
    | .const d _ => if d = k.name then return none
    | _ => pure ()
    match ← etaAt env Γ F.inf F.wh F.srt false t with
    | none => pure none
    | some A =>
      if A.c.name = c' ∧ args.length = A.ps.length + A.c.fields.length then
        let ⟨(e, xs), he, _, hr⟩ ← A.term
        match ← eqApps F.eq A.c.name c' A.ls ls' (A.ps ++ xs) args with
        | some ⟨h⟩ => pure (some ⟨by rw [Tm.eq_of_spine hs]; rw [he] at hr; exact DerEq.redL hr h⟩)
        | none => pure none
      else pure none
  | _, _ => pure none

/-- Lean's `is_def_eq_unit_like`: two terms of a type without fields. Each is the constructor at the parameters of its type. -/
def etaUnit (env : PEnv) (Γ : Ctx) (F : CoreFns env Γ) (a b : Tm) : CM env.env (Option (PLift (TEq env.env Γ a b))) := do
  if !env.units then return none
  match ← etaAt env Γ F.inf F.wh F.srt true a with
  | none => pure none
  | some A => match ← etaAt env Γ F.inf F.wh F.srt true b with
    | none => pure none
    | some B =>
      let ⟨(_, xs), he, _, hr⟩ ← A.term
      let ⟨(_, ys), he', _, hr'⟩ ← B.term
      match ← eqApps F.eq A.c.name B.c.name A.ls B.ls (A.ps ++ xs) (B.ps ++ ys) with
      | some ⟨h⟩ => pure (some ⟨by rw [he] at hr; rw [he'] at hr'; exact DerEq.redL hr (DerEq.redR hr' h)⟩)
      | none => pure none

/-- **A comparison that nothing else has shown**, by structure eta: with a constructor on either side, then of two terms of a type without fields. `none`: not shown, and that is all it says. It is asked whatever was asked of the
comparison (`Ask`), and also where it is not settled whether the type is a proposition: the type `PUnit.{u}` is one at 0 alone. With the switch off it only notes that it was asked (`want`). In lazy δ's try at the arguments it
has the cap of η (`etaCap`). -/
def etaCompare (env : PEnv) (Γ : Ctx) (F : CoreFns env Γ) (tried : Bool) (cap : Nat) (a b : Tm) : CM env.env (Option (PLift (TEq env.env Γ a b))) := do
  if !Switch.on then
    if env.units || (structCtor? env a).isSome || (structCtor? env b).isSome then want
    pure none
  else
    let x : CM env.env (R (TEq env.env Γ a b)) := do
      if let some ⟨h⟩ ← etaCtor env Γ F a b then return .yes h
      if let some ⟨h⟩ ← etaCtor env Γ F b a then return .yes fun o => .symm (h o)
      if let some ⟨h⟩ ← etaUnit env Γ F a b then return .yes h
      return .unk ""
    match ← if tried then trying cap x else attemptR x with
    | .yes h => pure (some ⟨h⟩)
    | _ => pure none
where
  attemptR {P : Prop} (x : CM env.env (R P)) : CM env.env (R P) := do
    match ← attempt x with
    | .ok r => pure r
    | .error (.limit m) => throw (.limit m)
    | .error _ => pure (.unk "")

/-- **The major premise of a recursor**, when it is reduced and no constructor is in sight (Lean's `to_cnstr_when_structure`): the constructor at its projections, for a step of the recursor `u` whose one premise `prem` is not itself a
projection. -/
def etaMajor (env : PEnv) (Γ : Ctx) (F : CoreFns env Γ) (rules : List TRule) (prem major : Tm) : CM env.env (Option {e : Tm // TRed env.env Γ major e}) := do
  match rules with
  | [r] =>
    if isField r.rule.nfields prem then return none
    match Tm.headOf major with
    | .const d _ => if d = r.rule.ctor then return none
    | _ => pure ()
    match env.role? r.rule.ctor with
    | some en => match en.info.kind with
      | .ctor I _ _ =>
        if (forEta env I).isSome then
          if !Switch.on then
            want
            return none
          match ← attempt (etaAt env Γ F.inf F.wh F.srt false major) with
          | .ok (some A) =>
            let ⟨e, _, _, h⟩ ← A.term
            pure (some ⟨e.1, h⟩)
          | .ok none => pure none
          | .error (.limit m) => throw (.limit m)
          | .error _ => pure none
        else pure none
      | _ => pure none
    | none => pure none
  | _ => pure none

end ProvedCore
