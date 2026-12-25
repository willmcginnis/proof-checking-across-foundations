/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.15.0 (2026-12-24). New: the projections of a structure, as the core's terms.
-/
import ProvedCore.Term

/-!
# The projections of a structure, as the core's terms

The rule for structure eta (`Red.etaStruct`, Switch/Rules.lean) names its terms by the functions of
bounded-fragment/BoundedFragment/Eta/Projectors.lean: `typeAt`, `fieldOfVar`, `projector`, `projectors`, `expand`, on con-leche's
terms. Here is the same construction on the core's own terms, which are shared: each function gives its term with the equation that it is
that one's. What it costs is what `piResidual`, `instL` and `liftN` cost, and a node a tick (`shareNode`).
-/

namespace ProvedCore

open Fragment
open BoundedFragment.Struct

variable [Switch] {E : Env}

/-- A node, shared, for a tick. -/
def shareNode (t : Tm) : CM E {t' : Tm // t' = t} := do tick; share t

/-- `Expr.liftN 1` of each term of a list. -/
def liftAll : (ts : List Tm) → CM E {rs : List Tm // rs.map Tm.toExpr = ts.map fun t => t.toExpr.liftN 1}
  | [] => pure ⟨[], rfl⟩
  | t :: ts => do
    let ⟨r, hr⟩ ← liftN 1 t
    let ⟨rs, hrs⟩ ← liftAll ts
    pure ⟨r :: rs, by simp [hr, hrs]⟩

/-- `atVar` of each term of a list: `q x`, for the variable `x` of one more binder. -/
def atVars : (qs : List Tm) → CM E {rs : List Tm // rs.map Tm.toExpr = qs.map fun q => atVar q.toExpr}
  | [] => pure ⟨[], rfl⟩
  | q :: qs => do
    let ⟨r, hr⟩ ← liftN 1 q
    let ⟨a, ha⟩ ← shareNode (.app r (.bvar 0))
    let ⟨rs, hrs⟩ ← atVars qs
    pure ⟨a :: rs, by simp [ha, hr, hrs, atVar]⟩

/-- `domOf`: the first domain of a `∀`. -/
def tmDomOf (o : Option Tm) : {t : Tm // t.toExpr = domOf (o.map Tm.toExpr)} :=
  match o with
  | some (.pi A _) => ⟨A, rfl⟩
  | some (.bvar _) => ⟨.sort Lev.zero, rfl⟩
  | some (.sort _) => ⟨.sort Lev.zero, rfl⟩
  | some (.const _ _) => ⟨.sort Lev.zero, rfl⟩
  | some (.app _ _) => ⟨.sort Lev.zero, rfl⟩
  | some (.lam _ _) => ⟨.sort Lev.zero, rfl⟩
  | some (.letE _ _ _) => ⟨.sort Lev.zero, rfl⟩
  | none => ⟨.sort Lev.zero, rfl⟩

/-- `doms`: the first `n` domains of a `∀` telescope. -/
def tmDoms : (n : Nat) → (t : Tm) → {l : List Tm // l.map Tm.toExpr = doms n t.toExpr}
  | 0, _ => ⟨[], rfl⟩
  | n + 1, .pi A B => let r := tmDoms n B; ⟨A :: r.1, congrArg (A.toExpr :: ·) r.2⟩
  | _ + 1, .bvar _ => ⟨[], rfl⟩
  | _ + 1, .sort _ => ⟨[], rfl⟩
  | _ + 1, .const _ _ => ⟨[], rfl⟩
  | _ + 1, .app _ _ => ⟨[], rfl⟩
  | _ + 1, .lam _ _ => ⟨[], rfl⟩
  | _ + 1, .letE _ _ _ => ⟨[], rfl⟩

/-- `fun d₀ … => b`, for the domains `ds`. -/
def tmLams (b : Tm) : (ds : List Tm) → CM E {t : Tm // t.toExpr = (ds.map Tm.toExpr).foldr Expr.lam b.toExpr}
  | [] => pure ⟨b, rfl⟩
  | d :: ds => do
    let ⟨r, hr⟩ ← tmLams b ds
    let ⟨t, ht⟩ ← shareNode (.lam d r)
    pure ⟨t, by simp [ht, hr]⟩

/-- A structure's type at levels and parameters, as the core meets it: what is worked out once for all its fields. -/
structure StructAt (S : IndSpec) (c : CtorSpec) (ls : List Lev) (ps : List Tm) where
  /-- `S.{ls} ps` -/
  ty : Tm
  hty : ty.toExpr = typeAt S (lvs ls) (ps.map Tm.toExpr)
  /-- The constructor's type at `ls`. -/
  cty : Tm
  hcty : cty.toExpr = (S.ctorType c).instL S.lparams (lvs ls)
  /-- The recursor's type. -/
  rty : Tm
  hrty : rty.toExpr = S.recType
  /-- The binders of the constructor's premise in the recursor: its fields, and a hypothesis for each recursive one. -/
  nb : Nat
  hnb : nb = c.fields.length + c.recFields.length
  /-- The parameters under one more binder. -/
  up : List Tm
  hup : up.map Tm.toExpr = (ps.map Tm.toExpr).map (Expr.liftN 1 ·)

/-- `ct` and `rt` are the stored types of the constructor and of the recursor. -/
def StructAt.make (S : IndSpec) (c : CtorSpec) (ls : List Lev) (ps : List Tm) (ct rt : Tm) (hct : ct.toExpr = S.ctorType c)
    (hrt : rt.toExpr = S.recType) (nb : Nat) (hnb : nb = c.fields.length + c.recFields.length) : CM E (StructAt S c ls ps) := do
  let ⟨ty, hty⟩ ← shareApps (.const S.name ls) ps
  let ⟨cty, hcty⟩ ← instL S.lparams ls ct
  let ⟨up, hup⟩ ← liftAll ps
  pure ⟨ty, by rw [hty, Tm.toExpr_mkAppN, typeAt]; rfl, cty, by rw [hcty, hct], rt, hrt, nb, hnb, up, by rw [hup, List.map_map]; rfl⟩

variable {S : IndSpec} {c : CtorSpec} {ls : List Lev} {ps : List Tm}

/-- `fieldOfVar`: the type of the next field, under one more variable `x : S ps`. -/
def StructAt.field (A : StructAt S c ls ps) (done : List Tm) :
    CM E {t : Tm // t.toExpr = fieldOfVar S c (lvs ls) (ps.map Tm.toExpr) (done.map Tm.toExpr)} := do
  let ⟨xs, hxs⟩ ← atVars done
  let ⟨r, hr⟩ ← piResidual A.cty (A.up ++ xs)
  let t := tmDomOf r
  pure ⟨t.1, by rw [t.2, hr, A.hcty, List.map_append, A.hup, hxs, fieldOfVar, fieldType, List.map_map, List.map_map]; rfl⟩

/-- The recursor's levels, for a motive into `Sort u`. -/
def recLevs (S : IndSpec) (ls : List Lev) (u : Lev) : {us : List Lev // lvs us = recLevels S (lvs ls) u.l} :=
  if h : S.large = true then ⟨u :: ls, by rw [recLevels, ite_eq_left h]; rfl⟩ else ⟨ls, by rw [recLevels, ite_eq_right h]⟩

/-- `projector`: the projector of the next field, whose type at a variable is `F`, of sort `u`. -/
def StructAt.projector (A : StructAt S c ls ps) (u : Lev) (done : List Tm) (F : Tm)
    (hF : F.toExpr = fieldOfVar S c (lvs ls) (ps.map Tm.toExpr) (done.map Tm.toExpr)) :
    CM E {t : Tm // t.toExpr = BoundedFragment.Struct.projector S c (lvs ls) (ps.map Tm.toExpr) u.l (done.map Tm.toExpr)} := do
  let ⟨mot, hmot⟩ ← shareNode (.lam A.ty F)
  let rl := recLevs S ls u
  let ⟨rt, hrt⟩ ← instL S.recLparams rl.1 A.rty
  let ⟨r, hr⟩ ← piResidual rt (ps ++ [mot])
  let d := tmDomOf r
  let ds := tmDoms A.nb d.1
  let ⟨pr, hpr⟩ ← tmLams (.bvar (A.nb - 1 - done.length)) ds.1
  let ⟨t, ht⟩ ← shareApps (.const S.recName rl.1) (ps ++ [mot, pr])
  have hm : mot.toExpr = motive S c (lvs ls) (ps.map Tm.toExpr) (done.map Tm.toExpr) := by
    rw [hmot, Tm.toExpr_lam, A.hty, hF]; rfl
  pure ⟨t, by
    rw [ht, Tm.toExpr_mkAppN, List.map_append, BoundedFragment.Struct.projector, premise]
    simp only [List.map_cons, List.map_nil, hpr, ds.2, d.2, hr, hrt, A.hrty, A.hnb, List.map_append, rl.2, hm, Tm.toExpr_const, Tm.toExpr_bvar, List.length_map]⟩

/-! ## One field more -/

section Laws
omit [Switch]
variable (S : IndSpec) (c : CtorSpec) (ls : List Level) (ps : List Expr)

theorem projectorsFrom_snoc (u : Level) : ∀ (us : List Level) (done : List Expr),
    projectorsFrom S c ls ps (us ++ [u]) done = projectorsFrom S c ls ps us done ++ [projector S c ls ps u (projectorsFrom S c ls ps us done)]
  | [], _ => rfl
  | v :: us, done => projectorsFrom_snoc u us (done ++ [projector S c ls ps v done])

theorem projectorsFrom_len : ∀ (us : List Level) (done : List Expr), (projectorsFrom S c ls ps us done).length = done.length + us.length
  | [], _ => rfl
  | v :: us, done => by rw [projectorsFrom, projectorsFrom_len us]; simp; omega

theorem projectors_len (us : List Level) : (projectors S c ls ps us).length = us.length := by simp [projectors, projectorsFrom_len]

theorem projectors_snoc (us : List Level) (u : Level) :
    projectors S c ls ps (us ++ [u]) = projectors S c ls ps us ++ [projector S c ls ps u (projectors S c ls ps us)] :=
  projectorsFrom_snoc S c ls ps u us []

theorem fieldTypes_len (us : List Level) : (fieldTypes S c ls ps us).length = us.length := by simp [fieldTypes]

theorem fieldTypes_snoc (us : List Level) (u : Level) :
    fieldTypes S c ls ps (us ++ [u]) = fieldTypes S c ls ps us ++ [fieldOfVar S c ls ps (projectors S c ls ps us)] := by
  have hl := projectors_len S c ls ps us
  rw [fieldTypes, List.length_append, List.length_singleton, List.range_succ, List.map_append, fieldTypes, projectors_snoc]
  congr 1
  · refine List.map_congr_left fun k hk => ?_
    rw [List.take_append_of_le_length (by rw [hl]; exact Nat.le_of_lt (List.mem_range.mp hk))]
  · rw [List.map_singleton, ← hl, List.take_left]

end Laws

/-- `expand`: the constructor at the projections of `t`. -/
def expandTm (c : CtorSpec) (ls : List Lev) (ps qs : List Tm) (t : Tm) :
    CM E {e : Tm × List Tm // e.1 = Tm.mkAppN (.const c.name ls) (ps ++ e.2) ∧ e.2.map Tm.toExpr = (qs.map Tm.toExpr).map fun q => .app q t.toExpr} := do
  let ⟨xs, hxs⟩ ← go qs
  let ⟨e, he⟩ ← shareApps (.const c.name ls) (ps ++ xs)
  pure ⟨(e, xs), he, hxs⟩
where
  go : (qs : List Tm) → CM E {xs : List Tm // xs.map Tm.toExpr = (qs.map Tm.toExpr).map fun q => .app q t.toExpr}
    | [] => pure ⟨[], rfl⟩
    | q :: qs => do
      let ⟨a, ha⟩ ← shareNode (.app q t)
      let ⟨as, has⟩ ← go qs
      pure ⟨a :: as, by simp [ha, has]⟩

end ProvedCore
