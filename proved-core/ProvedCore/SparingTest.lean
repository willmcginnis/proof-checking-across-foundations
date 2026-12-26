/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.16.0 (2026-12-24). New: are the projections of a file written sparingly? A test that gives the proof.
-/
import ProvedCore.SparingDefs
import ProvedCore.StructEta
import ProvedCore.EtaFile
import ProvedCore.Term

/-!
# The test for the bound

A yes speaks of a file's constants at a bound and at the level values covered there, and both are counted on the checked declarations, in which the reader has written out the projections. `SparingFile` (SparingDefs.lean) is the condition under which no
other accepted reading of the file covers more. `sparing?` goes through the declarations of a file, after a yes, and finds out whether it holds, with the proof. Nothing is asked of the reader, and a yes does not depend on the answer.

* `headRed` and `findTy` are the reader's `whnf` and `infer` (`Rewrite.lean`) once more, each branch one clause of `Step` or `Finds`;
* `projTest` looks at one projection record: it finds the type of the structure's term, builds `Struct.projectors` as the core's terms (`StructTerms.lean`) with the sorts found for the fields, and compares the one asked for with what the reader wrote;
* `walk` goes down a record and its term together. A term with no projection in it is not gone through (`NoProj`): what its record says is sparing whatever the context (`sparing_of_noProj`). What was looked at before in the same context is remembered; equal contexts are one object (`shareLCtx`), so asking whether two are the same is one step.

Each term of a declaration (its type, its value, each constructor's type) has a work budget of its own. Running out of it, or finding a projection that is not the one made here, is only "not shown".
-/

namespace ProvedCore

open Fragment
open BoundedFragmentLink (Step Finds Sparing SparingDecl SparingFile)
open BoundedFragment.Struct (typeAt projectors projectorsFrom fieldOfVar)
open Checker.Translate (LocalDecl)
open ExportFile (Tables TermRec DeclRec Each)

/-! ## Contexts -/

/-- A context as the core has it: each variable's type and, for a `let`, its value; innermost first. -/
abbrev LCtx := List (Tm × Option Tm)

def LCtx.ld (Δ : LCtx) : List LocalDecl := Δ.map fun d => ⟨d.1.toExpr, d.2.map Tm.toExpr⟩

theorem LCtx.get {Δ : LCtx} {i : Nat} {d : Tm × Option Tm} (h : Δ[i]? = some d) : Δ.ld[i]? = some ⟨d.1.toExpr, d.2.map Tm.toExpr⟩ := by
  simp [LCtx.ld, h]

theorem step_mkAppN {env : Env} {Δ : List LocalDecl} : ∀ (as : List Expr) {f f' : Expr}, Step env Δ f f' → Step env Δ (.mkAppN f as) (.mkAppN f' as)
  | [], _, _, h => h
  | a :: as, _, _, h => by rw [Expr.mkAppN_cons, Expr.mkAppN_cons]; exact step_mkAppN as (.appFn h)

/-! ## Reduction at the head, and the type found -/

/-- `Rewrite.whnf`, with `Step`. -/
def headRed (env : PEnv) : Nat → (Δ : LCtx) → (e : Tm) → CM env.env {e' : Tm // Step env.env Δ.ld e.toExpr e'.toExpr}
  | 0, _, _ => outOfDepth
  | n + 1, Δ, e => do
    tick
    chargeSpine e
    match hs : Tm.spine e with
    | (.lam A b, a :: rest) =>
      chargeArgs rest
      let ⟨b', hb⟩ ← inst b a
      let ⟨r, hr⟩ ← shareApps b' rest
      let ⟨r', hr'⟩ ← headRed env n Δ r
      pure ⟨r', by
        rw [hr, Tm.toExpr_mkAppN, hb] at hr'
        rw [Tm.eq_of_spine hs, Tm.toExpr_mkAppN]
        exact .trans (step_mkAppN (rest.map Tm.toExpr) .beta) hr'⟩
    | (.letE _ v b, args) =>
      chargeArgs args
      let ⟨b', hb⟩ ← inst b v
      let ⟨r, hr⟩ ← shareApps b' args
      let ⟨r', hr'⟩ ← headRed env n Δ r
      pure ⟨r', by
        rw [hr, Tm.toExpr_mkAppN, hb] at hr'
        rw [Tm.eq_of_spine hs, Tm.toExpr_mkAppN]
        exact .trans (step_mkAppN _ .zeta) hr'⟩
    | (.bvar i, args) =>
      chargePast i
      match hi : Δ[i]? with
      | some (A, some v) =>
        chargeArgs args
        let ⟨v', hv⟩ ← liftN (i + 1) v
        let ⟨r, hr⟩ ← shareApps v' args
        let ⟨r', hr'⟩ ← headRed env n Δ r
        pure ⟨r', by
          rw [hr, Tm.toExpr_mkAppN, hv] at hr'
          rw [Tm.eq_of_spine hs, Tm.toExpr_mkAppN]
          exact .trans (step_mkAppN _ (.letVar (LCtx.get hi))) hr'⟩
      | _ => pure ⟨e, .refl⟩
    | (.const c us, args) =>
      match env.find? c with
      | none => pure ⟨e, .refl⟩
      | some ⟨en, hen⟩ =>
        if hl : us.length = en.info.lparams.length then
          match hv : en.val with
          | some v =>
            chargeArgs args
            let ⟨v', hv'⟩ ← instL en.info.lparams us v
            let ⟨r, hr⟩ ← shareApps v' args
            let ⟨r', hr'⟩ ← headRed env n Δ r
            pure ⟨r', by
              rw [hr, Tm.toExpr_mkAppN, hv'] at hr'
              rw [Tm.eq_of_spine hs, Tm.toExpr_mkAppN]
              have h1 : en.info.value? = some v.toExpr := by have := en.hval; rw [hv] at this; exact this.symm
              exact .trans (step_mkAppN _ (.delta hen h1 ((List.length_map _).trans hl))) hr'⟩
          | none =>
            match hk : en.info.kind with
            | .recursor nP nMot nMin nI rs =>
              if ht : nP + nMot + nMin + nI < args.length then
                let ⟨m, hm⟩ ← headRed env n Δ (args.getD (nP + nMot + nMin + nI) (.bvar 0))
                chargeSpine m
                match hms : Tm.spine m with
                | (.const cj usj, margs) =>
                  match findRule en.rules cj with
                  | none => pure ⟨e, .refl⟩
                  | some ⟨rl, hrl, hcj⟩ =>
                    if rl.rule.nfields ≤ margs.length then
                      chargeArgs args
                      chargeArgs margs
                      let ⟨rhs, hrhs⟩ ← instL en.info.lparams us rl.rhs
                      let ⟨r, hr⟩ ← shareApps rhs (args.take (nP + nMot + nMin) ++ margs.drop (margs.length - rl.rule.nfields))
                      let ⟨r2, hr2⟩ ← shareApps r (args.drop (nP + nMot + nMin + nI + 1))
                      let ⟨r', hr'⟩ ← headRed env n Δ r2
                      pure ⟨r', by
                        have hk' : en.info.kind = .recursor nP nMot nMin nI (en.rules.map TRule.rule) := by rw [hk, en.hrules, hk]; rfl
                        rw [hr2, Tm.toExpr_mkAppN, hr, Tm.toExpr_mkAppN, hrhs, rl.h] at hr'
                        rw [Tm.eq_of_spine hs, Tm.toExpr_mkAppN, ← List.take_append_drop (nP + nMot + nMin + nI + 1) args, List.map_append, Expr.mkAppN_append]
                        refine .trans (step_mkAppN _ ?_) hr'
                        rw [List.map_append, List.map_take, List.map_drop]
                        have hg : ((args.take (nP + nMot + nMin + nI + 1)).map Tm.toExpr).getD (nP + nMot + nMin + nI) (.bvar 0) =
                            (args.getD (nP + nMot + nMin + nI) (.bvar 0)).toExpr := by
                          rw [← getD_map_toExpr, List.map_take, getD_take _ _ (Nat.lt_succ_self _)]; rfl
                        have h2 := Step.iota (Δ := Δ.ld) (args := (args.take (nP + nMot + nMin + nI + 1)).map Tm.toExpr) (us := lvs us) (usj := lvs usj) (margs := margs.map Tm.toExpr)
                          (n := margs.length - rl.rule.nfields) hen hk' ((List.length_map _).trans hl)
                          (by rw [hg]; rw [Tm.eq_of_spine hms, Tm.toExpr_mkAppN] at hm; exact hm) (List.mem_map_of_mem hrl) hcj
                        rw [List.map_take, List.take_take, Nat.min_eq_left (by omega)] at h2
                        rw [List.map_take]
                        exact h2⟩
                    else pure ⟨e, .refl⟩
                | _ => pure ⟨e, .refl⟩
              else pure ⟨e, .refl⟩
            | _ => pure ⟨e, .refl⟩
        else pure ⟨e, .refl⟩
    | _ => pure ⟨e, .refl⟩

/-- `Rewrite.infer`, with `Finds`. -/
def findTy (env : PEnv) : Nat → (Δ : LCtx) → (e : Tm) → CM env.env {T : Tm // Finds env.env Δ.ld e.toExpr T.toExpr}
  | 0, _, _ => outOfDepth
  | n + 1, Δ, .bvar i => do
    tick
    chargePast i
    match hi : Δ[i]? with
    | some d =>
      let ⟨T, hT⟩ ← liftN (i + 1) d.1
      pure ⟨T, by rw [hT]; exact .bvar (LCtx.get hi)⟩
    | none => decline "a variable without a binder"
  | _ + 1, _, .sort u => do
    tick
    pure ⟨.sort (.succ u), .sort⟩
  | _ + 1, _, .const c ls => do
    tick
    match env.find? c with
    | none => decline "a constant that is not stored"
    | some ⟨en, hen⟩ =>
      if hl : ls.length = en.info.lparams.length then
        let ⟨T, hT⟩ ← instL en.info.lparams ls en.ty
        pure ⟨T, by rw [hT, en.hty]; exact .const hen ((List.length_map _).trans hl)⟩
      else decline "a constant at another number of levels"
  | n + 1, Δ, .app f a => do
    tick
    let ⟨tf, h1⟩ ← findTy env n Δ f
    let ⟨tp, h2⟩ ← headRed env termDepth Δ tf
    match tp, h2 with
    | .pi _ B, h2 =>
      let ⟨T, hT⟩ ← inst B a
      pure ⟨T, by rw [hT]; exact .app h1 h2⟩
    | _, _ => decline "an application whose function's type is not a Π"
  | n + 1, Δ, .lam A b => do
    tick
    let ⟨B, h⟩ ← findTy env n ((A, none) :: Δ) b
    let ⟨r, hr⟩ ← share (.pi A B)
    pure ⟨r, by rw [hr]; exact .lam h⟩
  | n + 1, Δ, .pi A B => do
    tick
    let ⟨s, h1⟩ ← findTy env n Δ A
    let ⟨s', h2⟩ ← headRed env termDepth Δ s
    match s', h2 with
    | .sort u, h2 =>
      let ⟨t, h3⟩ ← findTy env n ((A, none) :: Δ) B
      let ⟨t', h4⟩ ← headRed env termDepth ((A, none) :: Δ) t
      match t', h4 with
      | .sort v, h4 => pure ⟨.sort (.imax u v), .pi h1 h2 h3 h4⟩
      | _, _ => decline "a Π whose codomain is not a type"
    | _, _ => decline "a Π whose domain is not a type"
  | n + 1, Δ, .letE A v b => do
    tick
    let ⟨B, h⟩ ← findTy env n ((A, some v) :: Δ) b
    let ⟨r, hr⟩ ← inst B v
    pure ⟨r, by rw [hr]; exact .letE h⟩

/-! ## One projection -/

/-- The sorts found for the first `k` fields' types, at most the structure's sort `v`, and the projectors made with them. -/
structure ProjFields (S : IndSpec) (c : CtorSpec) (ls : List Lev) (ps : List Tm) (v : Level) where
  us : List Lev
  qs : List Tm
  hqs : qs.map Tm.toExpr = projectors S c (lvs ls) (ps.map Tm.toExpr) (lvs us)
  hle : ∀ u ∈ lvs us, ProvedCore.Level.le u v = true

/-- `k` fields more: each one's type at a variable `x : S ps`, its sort as it is found (`findTy`), its projector. -/
def projFields (env : PEnv) (Δ : LCtx) {S : IndSpec} {c : CtorSpec} {ls : List Lev} {ps : List Tm} {v : Level} (B : StructAt S c ls ps) :
    (k : Nat) → ProjFields S c ls ps v → CM env.env (Option (ProjFields S c ls ps v))
  | 0, A => pure (some A)
  | k + 1, A => do
    let ⟨F, hF⟩ ← B.field A.qs
    let ⟨s, _⟩ ← findTy env termDepth ((B.ty, none) :: Δ) F
    let ⟨s', _⟩ ← headRed env termDepth ((B.ty, none) :: Δ) s
    match s' with
    | .sort u =>
      chargeLevels u.l v
      if hle : ProvedCore.Level.leC u.l v = true then
        let ⟨q, hq⟩ ← B.projector u A.qs F hF
        projFields env Δ B k
          { us := A.us ++ [u]
            qs := A.qs ++ [q]
            hqs := by rw [lvs_snoc, projectors_snoc, List.map_append, List.map_singleton, hq, A.hqs]
            hle := fun w hw => by
              rw [lvs_snoc, List.mem_append, List.mem_singleton] at hw
              rcases hw with hw | hw
              · exact A.hle w hw
              · rw [hw]; exact LevelFacts.leC_sound hle }
      else pure none
    | _ => pure none

/-- The projectors are made one after the other: those for the first levels do not change when there are more. -/
theorem projectors_prefix (S : IndSpec) (c : CtorSpec) (ls : List Level) (ps : List Expr) (us : List Level) : ∀ vs : List Level,
    ∃ rest, projectors S c ls ps (us ++ vs) = projectors S c ls ps us ++ rest
  | [] => ⟨[], by simp⟩
  | v :: vs => by
    obtain ⟨rest, h⟩ := projectors_prefix S c ls ps (us ++ [v]) vs
    rw [List.append_assoc, List.singleton_append] at h
    exact ⟨_, by rw [h, projectors_snoc, List.append_assoc]⟩

/-- What the clause `Sparing.proj` asks, but for the structure's term itself: `q` is projector `k` of a type found for `E`. -/
structure ProjOk (env : Env) (Δ : List LocalDecl) (I : Name) (k : Nat) (q E : Expr) : Prop where
  h : ∃ S c ls ps us tt, S.name = I ∧ BoundedFragment.IsStructure env S c ∧ ls.length = S.lparams.length ∧ ps.length = S.nP ∧ us.length = c.fields.length ∧
    Finds env Δ E tt ∧ Step env Δ tt (typeAt S ls ps) ∧
    (∀ u ∈ us, ∀ φ, Level.eval φ u ≤ Level.eval φ (S.sort.subst S.lparams ls)) ∧ (S.large = true ∨ ∀ u ∈ us, ∀ φ, Level.eval φ u = 0) ∧
    (projectors S c ls ps us)[k]? = some q

/-- Is `q E` written as projection `k` of the structure whose recursor stands at the head of `q`? -/
def projTest (env : PEnv) (Δ : LCtx) (I : Name) (k : Nat) (q E : Tm) : CM env.env (Option (PLift (ProjOk env.env Δ.ld I k q.toExpr E.toExpr))) := do
  let ⟨tt, h1⟩ ← findTy env termDepth Δ E
  let ⟨tt', h2⟩ ← headRed env termDepth Δ tt
  chargeSpine tt'
  match hs : Tm.spine tt' with
  | (.const J ls, ps) =>
    match hp : env.structs[J]? with
    | none => pure none
    | some K =>
      let S := K.S
      let c := K.c
      have hS := env.hstructs J K hp
      match env.find? c.name, env.find? S.recName with
      | some ⟨ce, hce⟩, some ⟨re, hre⟩ =>
        if hl : ls.length = S.lparams.length ∧ ps.length = S.nP ∧ k < K.nF ∧ J = I then
          have hk : k < c.fields.length := hS.nF ▸ hl.2.2.1
          let v := sortAt S.sort S.lparams ls
          let B ← StructAt.make S c ls ps ce.ty re.ty
            (by rw [ce.hty]; exact congrArg ConstInfo.type (Option.some.inj (hce.symm.trans hS.is.ctor)))
            (by rw [re.hty]; exact congrArg ConstInfo.type (Option.some.inj (hre.symm.trans hS.is.recursor)))
            (K.nF + K.nR) (by rw [hS.nF, hS.nR])
          match ← projFields env Δ B (k + 1) (v := v.1.l) ⟨[], [], rfl, fun u hu => by simp [lvs] at hu⟩ with
          | none => pure none
          | some A =>
            match hq : A.qs[k]? with
            | none => pure none
            | some q' =>
              if hn : A.us.length = k + 1 then
                if hlarge : S.large = true ∨ ∀ u ∈ lvs A.us, ProvedCore.Level.eqC u .zero = true then
                  let ⟨b, hb⟩ ← synEq q' q
                  if hbt : b = true then
                    pure (some ⟨⟨S, c, lvs ls, ps.map Tm.toExpr, lvs A.us ++ List.replicate (c.fields.length - (k + 1)) .zero, tt.toExpr, hS.name.trans hl.2.2.2, hS.is,
                      (List.length_map _).trans hl.1, (List.length_map _).trans hl.2.1, by
                        rw [List.length_append, List.length_replicate]; simp only [lvs, List.length_map, hn]; omega,
                      h1, by
                        rw [Tm.eq_of_spine hs, Tm.toExpr_mkAppN, Tm.toExpr_const, ← hS.name] at h2
                        exact h2,
                      fun u hu φ => by
                        rcases List.mem_append.1 hu with hu | hu
                        · have := ProvedCore.Level.le_sound (A.hle u hu) φ
                          rwa [v.2] at this
                        · rw [List.eq_of_mem_replicate hu]; exact Nat.zero_le _,
                      hlarge.imp id fun h u hu φ => by
                        rcases List.mem_append.1 hu with hu | hu
                        · exact (ProvedCore.Level.eq_sound (LevelFacts.eqC_sound (h u hu)) φ).trans rfl
                        · rw [List.eq_of_mem_replicate hu]; rfl, by
                        obtain ⟨rest, hr⟩ := projectors_prefix S c (lvs ls) (ps.map Tm.toExpr) (lvs A.us) (List.replicate (c.fields.length - (k + 1)) .zero)
                        have h3 : (A.qs.map Tm.toExpr)[k]? = some q.toExpr := by rw [List.getElem?_map, hq, hb hbt]; rfl
                        rw [hr, ← A.hqs, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h3).1]
                        exact h3⟩⟩)
                  else pure none
                else pure none
              else pure none
        else pure none
      | _, _ => pure none
  | _ => pure none

/-- `projTest`, for a report. That it does not show it says no more than that: the reason inside is not a reason why there is another reading. Only the end of the work budget or of the depth is a fact, and is told. -/
def projTestAt (env : PEnv) (Δ : LCtx) (I : Name) (k : Nat) (q E : Tm) : CM env.env (Option (PLift (ProjOk env.env Δ.ld I k q.toExpr E.toExpr))) := do
  match ← attempt (projTest env Δ I k q E) with
  | .ok r => pure r
  | .error (.limit m) => throw (.limit s!"projection {k} of {I}; {m}")
  | .error _ => pure none

/-! ## Which terms have a projection in them -/

/-- For one record: does `a` say of its parts what it says of it, that there is no projection? -/
def clean (a : Array Bool) : TermRec → Bool
  | .app f x => !a.getD f true && !a.getD x true
  | .lam _ _ t b => !a.getD t true && !a.getD b true
  | .forallE _ _ t b => !a.getD t true && !a.getD b true
  | .letE _ _ t v b => !a.getD t true && !a.getD v true && !a.getD b true
  | .proj _ _ _ => false
  | _ => true

/-- `mark[i]` is false only when no projection stands in term `i`. -/
structure NoProj (T : Tables) where
  mark : Array Bool
  h : ∀ (i : Nat) (t : TermRec), T.terms[i]? = some t → mark.getD i true = false → clean mark t = true

def testBelow (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => p n && testBelow p n

theorem testBelow_all {p : Nat → Bool} : ∀ {n : Nat}, testBelow p n = true → ∀ i < n, p i = true
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    rw [testBelow, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact testBelow_all h.2 i hi
    · exact h.1

/-- One pass over the records, then a second that tests it. (In a file in order the test never fails; if it did, every term would be gone through.) -/
def NoProj.make (T : Tables) : NoProj T :=
  let a := T.terms.foldl (init := Array.mkEmpty T.terms.size) fun (a : Array Bool) t => a.push (!clean a t)
  if h : testBelow (fun i => a.getD i true || (match T.terms[i]? with | some t => clean a t | none => true)) T.terms.size = true then
    ⟨a, fun i t ht ha => by
      have h1 := testBelow_all h i (Array.getElem?_eq_some_iff.1 ht).1
      simpa [ha, ht] using h1⟩
  else ⟨#[], fun i t _ ha => by simp at ha⟩

/-- **A term without a projection is written sparingly**, in every context: it is all the record says. -/
theorem sparing_of_noProj {T : Tables} (P : NoProj T) {env : Env} {i : Nat} {e : Expr} (h : T.TermSays i e) : P.mark.getD i true = false → ∀ Δ, Sparing T env Δ i e := by
  induction h with
  | bvar ht => exact fun _ _ => .bvar ht
  | sort ht hu => exact fun _ _ => .sort ht hu
  | const ht hn hu => exact fun _ _ => .const ht hn hu
  | natVal ht => exact fun _ _ => .natVal ht
  | strVal ht => exact fun _ _ => .strVal ht
  | app ht _ _ ih1 ih2 =>
    intro hm Δ
    have h := P.h _ _ ht hm
    simp only [clean, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact .app ht (ih1 h.1 Δ) (ih2 h.2 Δ)
  | lam ht _ _ ih1 ih2 =>
    intro hm Δ
    have h := P.h _ _ ht hm
    simp only [clean, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact .lam ht (ih1 h.1 Δ) (ih2 h.2 _)
  | forallE ht _ _ ih1 ih2 =>
    intro hm Δ
    have h := P.h _ _ ht hm
    simp only [clean, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact .forallE ht (ih1 h.1 Δ) (ih2 h.2 _)
  | letE ht _ _ _ ih1 ih2 ih3 =>
    intro hm Δ
    have h := P.h _ _ ht hm
    simp only [clean, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact .letE ht (ih1 h.1.1 Δ) (ih2 h.1.2 Δ) (ih3 h.2 _)
  | proj ht _ _ _ _ _ _ _ =>
    intro hm
    have h := P.h _ _ ht hm
    simp [clean] at h

/-! ## What a record says of the term written for it -/

/-- A record without parts. -/
def isLeaf : TermRec → Bool
  | .bvar _ => true
  | .sort _ => true
  | .const _ _ => true
  | .natVal _ => true
  | .strVal _ => true
  | _ => false

theorem sparing_leaf {T : Tables} {env : Env} {Δ : List LocalDecl} {i : Nat} {e : Expr} (h : T.TermSays i e) {t : TermRec} (ht : T.terms[i]? = some t) (hl : isLeaf t = true) : Sparing T env Δ i e := by
  cases h with
  | bvar h' => exact .bvar h'
  | sort h' hu => exact .sort h' hu
  | const h' hn hu => exact .const h' hn hu
  | natVal h' => exact .natVal h'
  | strVal h' => exact .strVal h'
  | app h' _ _ => rw [ht] at h'; cases h'; cases hl
  | lam h' _ _ => rw [ht] at h'; cases h'; cases hl
  | forallE h' _ _ => rw [ht] at h'; cases h'; cases hl
  | letE h' _ _ _ => rw [ht] at h'; cases h'; cases hl
  | proj h' _ _ _ _ _ _ => rw [ht] at h'; cases h'; cases hl

theorem headOf_app (f a : Expr) : headOf (.app f a) = headOf f := by
  have key : ∀ (e : Expr) (acc acc' : List Expr), (spineAux e acc).1 = (spineAux e acc').1 := by
    intro e
    induction e with
    | app f a ih _ => intro acc acc'; exact ih _ _
    | _ => intros; rfl
  exact key f _ _

theorem mkAppN_const_spine (c : Name) (ls : List Level) : ∀ as : List Expr, headOf (Expr.mkAppN (.const c ls) as) = .const c ls := by
  have key : ∀ (as : List Expr) (f : Expr), headOf (Expr.mkAppN f as) = headOf f := by
    intro as
    induction as with
    | nil => intro _; rfl
    | cons a as ih => intro f; rw [Expr.mkAppN_cons, ih]; exact headOf_app f a
  exact fun as => key as _

/-- Two applications of constants, equal: the constants are. -/
theorem mkAppN_const_inj {c d : Name} {ls ms : List Level} {as bs : List Expr} (h : Expr.mkAppN (.const c ls) as = Expr.mkAppN (.const d ms) bs) : Expr.const c ls = Expr.const d ms := by
  rw [← mkAppN_const_spine c ls as, h, mkAppN_const_spine]

/-- **The term is made as its record is.** Of a projection: it is an application of the structure's recursor to the term that the record of `s` says. -/
theorem says_inv {T : Tables} {i : Nat} {e : Expr} (h : T.TermSays i e) {t : TermRec} (ht : T.terms[i]? = some t) : match t with
    | .app f a => ∃ F A, e = .app F A ∧ T.TermSays f F ∧ T.TermSays a A
    | .lam _ _ t b => ∃ A B, e = .lam A B ∧ T.TermSays t A ∧ T.TermSays b B
    | .forallE _ _ t b => ∃ A B, e = .pi A B ∧ T.TermSays t A ∧ T.TermSays b B
    | .letE _ _ t v b => ∃ A V B, e = .letE A V B ∧ T.TermSays t A ∧ T.TermSays v V ∧ T.TermSays b B
    | .proj n _ s => ∃ I levels as S, e = .app (.mkAppN (.const (I ++ ".rec") levels) as) S ∧ T.NameSays n I ∧ T.TermSays s S
    | _ => True := by
  cases h with
  | bvar h' => rw [ht] at h'; cases h'; trivial
  | sort h' _ => rw [ht] at h'; cases h'; trivial
  | const h' _ _ => rw [ht] at h'; cases h'; trivial
  | natVal h' => rw [ht] at h'; cases h'; trivial
  | strVal h' => rw [ht] at h'; cases h'; trivial
  | app h' h1 h2 => rw [ht] at h'; cases h'; exact ⟨_, _, rfl, h1, h2⟩
  | lam h' h1 h2 => rw [ht] at h'; cases h'; exact ⟨_, _, rfl, h1, h2⟩
  | forallE h' h1 h2 => rw [ht] at h'; cases h'; exact ⟨_, _, rfl, h1, h2⟩
  | letE h' h1 h2 h3 => rw [ht] at h'; cases h'; exact ⟨_, _, _, rfl, h1, h2, h3⟩
  | proj h' hn _ hs _ _ _ =>
    rw [ht] at h'; cases h'
    rename_i k _ _ _ _ _ _ levels params motive binders _ _ _ _
    exact ⟨_, levels, params ++ [motive, ExportFile.lams binders (.bvar (binders.length - 1 - k))], _, by simp [Expr.mkAppN_append], hn, hs⟩

/-! ## Down a record and its term -/

/-- What was found of a record's term in a context. -/
structure SeenS (T : Tables) (env : Env) where
  Δ : LCtx
  i : Nat
  e : Tm
  h : Sparing T env Δ.ld i e.toExpr

/-- Are two contexts the same? One object at once, at every step: the end of a list may be shared where its beginning is not. -/
def lctxDec : (a b : LCtx) → Decidable (a = b)
  | a, b => withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ =>
    match a, b with
    | [], [] => .isTrue rfl
    | (x, u) :: xs, (y, v) :: ys =>
      match tmDec x y with
      | .isTrue h => match optDec u v with
        | .isTrue h' => match lctxDec xs ys with
          | .isTrue h'' => .isTrue (by rw [h, h', h''])
          | .isFalse h'' => .isFalse (by simp [h''])
        | .isFalse h' => .isFalse (by simp [h'])
      | .isFalse h => .isFalse (by simp [h])
    | [], _ :: _ => .isFalse (by simp)
    | _ :: _, [] => .isFalse (by simp)
where
  optDec : (u v : Option Tm) → Decidable (u = v)
    | none, none => .isTrue rfl
    | some u, some v => match tmDec u v with
      | .isTrue h => .isTrue (by rw [h])
      | .isFalse h => .isFalse (by simp [h])
    | none, some _ => .isFalse (by simp)
    | some _, none => .isFalse (by simp)

def findSeen {T : Tables} {env : Env} (Δ : LCtx) (i : Nat) (e : Tm) : List (SeenS T env) → Option (PLift (Sparing T env Δ.ld i e.toExpr))
  | [] => none
  | x :: xs =>
    if h : x.i = i then match tmDec x.e e with
      | .isTrue h1 => match lctxDec x.Δ Δ with
        | .isTrue h2 => some ⟨by have := x.h; rw [h, h1, h2] at this; exact this⟩
        | .isFalse _ => findSeen Δ i e xs
      | .isFalse _ => findSeen Δ i e xs
    else findSeen Δ i e xs

/-- What the walk remembers: what was looked at, and the contexts met, one object for equal ones. Both by hash. -/
structure WalkSt (T : Tables) (env : Env) where
  seen : Tbl (SeenS T env) := {}
  ctxs : Tbl LCtx := {}

/-- The monad of the walk: the core's, with a table of what was looked at. -/
abbrev WalkM (T : Tables) (env : Env) := StateT (WalkSt T env) (CM env)

def pickLCtx (Δ : LCtx) : List LCtx → Option {Δ' : LCtx // Δ' = Δ}
  | [] => none
  | x :: xs => match lctxDec x Δ with
    | .isTrue h => some ⟨x, h⟩
    | .isFalse _ => pickLCtx Δ xs

/-- The one object for the context `Δ`, whose hash is `key`. The end of `Δ` is such an object already, so to compare it with one of the table is one step. -/
def shareLCtx {T : Tables} {env : Env} (key : UInt64) (Δ : LCtx) : WalkM T env {Δ' : LCtx // Δ' = Δ} := do
  match pickLCtx Δ ((← get).ctxs.getD key []) with
  | some r => pure r
  | none => modify fun s => { s with ctxs := s.ctxs.put key Δ }; pure ⟨Δ, rfl⟩

/-- The name with the ending `.rec`. -/
theorem rec_inj {I J : Name} (h : I ++ ".rec" = J ++ ".rec") : I = J := by
  have := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at this
  exact String.toList_inj.1 (List.append_cancel_right this)

/-- "Not shown", and why. -/
def notShown {T : Tables} {env : Env} {α : Type} (why : String) : WalkM T env α := liftM (decline why : CM env α)

/-- One record and its term; `go` is the walk for the parts, `key` a hash of the context. -/
def walkStep {T : Tables} (env : PEnv) (go : (Δ : LCtx) → (key : UInt64) → (i : Nat) → (e : Tm) → T.TermSays i e.toExpr → WalkM T env.env (PLift (Sparing T env.env Δ.ld i e.toExpr)))
    (Δ : LCtx) (key : UInt64) (i : Nat) : (e : Tm) → T.TermSays i e.toExpr → (t : TermRec) → T.terms[i]? = some t → WalkM T env.env (PLift (Sparing T env.env Δ.ld i e.toExpr))
  | .app F A, h, .app f a, ht => do
    have hi : T.TermSays f F.toExpr ∧ T.TermSays a A.toExpr := by obtain ⟨_, _, he, h1, h2⟩ := says_inv h ht; cases he; exact ⟨h1, h2⟩
    let ⟨h1⟩ ← go Δ key f F hi.1
    let ⟨h2⟩ ← go Δ key a A hi.2
    pure ⟨.app ht h1 h2⟩
  | .lam A B, h, .lam _ _ t b, ht => do
    have hi : T.TermSays t A.toExpr ∧ T.TermSays b B.toExpr := by obtain ⟨_, _, he, h1, h2⟩ := says_inv h ht; cases he; exact ⟨h1, h2⟩
    let ⟨h1⟩ ← go Δ key t A hi.1
    let key' := mixHash (mixHash 3 key) A.hcode
    let ⟨Δ', hΔ⟩ ← shareLCtx key' ((A, none) :: Δ)
    let ⟨h2⟩ ← go Δ' key' b B hi.2
    pure ⟨.lam ht h1 (by rw [hΔ] at h2; exact h2)⟩
  | .pi A B, h, .forallE _ _ t b, ht => do
    have hi : T.TermSays t A.toExpr ∧ T.TermSays b B.toExpr := by obtain ⟨_, _, he, h1, h2⟩ := says_inv h ht; cases he; exact ⟨h1, h2⟩
    let ⟨h1⟩ ← go Δ key t A hi.1
    let key' := mixHash (mixHash 3 key) A.hcode
    let ⟨Δ', hΔ⟩ ← shareLCtx key' ((A, none) :: Δ)
    let ⟨h2⟩ ← go Δ' key' b B hi.2
    pure ⟨.forallE ht h1 (by rw [hΔ] at h2; exact h2)⟩
  | .letE A V B, h, .letE _ _ t v b, ht => do
    have hi : T.TermSays t A.toExpr ∧ T.TermSays v V.toExpr ∧ T.TermSays b B.toExpr := by
      obtain ⟨_, _, _, he, h1, h2, h3⟩ := says_inv h ht; cases he; exact ⟨h1, h2, h3⟩
    let ⟨h1⟩ ← go Δ key t A hi.1
    let ⟨h2⟩ ← go Δ key v V hi.2.1
    let key' := mixHash (mixHash (mixHash 5 key) A.hcode) V.hcode
    let ⟨Δ', hΔ⟩ ← shareLCtx key' ((A, some V) :: Δ)
    let ⟨h3⟩ ← go Δ' key' b B hi.2.2
    pure ⟨.letE ht h1 h2 (by rw [hΔ] at h3; exact h3)⟩
  | .app q E, h, .proj nm k s, ht => do
    (chargeSpine q : CM env.env Unit)
    match hsp : Tm.spine q with
    | (.const R _, _) =>
      have hi : (∃ I, T.NameSays nm I ∧ I ++ ".rec" = R) ∧ T.TermSays s E.toExpr := by
        obtain ⟨I, lv, as, S, he, h1, h2⟩ := says_inv h ht
        rw [Tm.toExpr_app] at he
        injection he with he1 he2
        rw [Tm.eq_of_spine hsp, Tm.toExpr_mkAppN, Tm.toExpr_const] at he1
        exact ⟨⟨I, h1, (Expr.const.inj (mkAppN_const_inj he1)).1.symm⟩, he2 ▸ h2⟩
      let ⟨h1⟩ ← go Δ key s E hi.2
      let I := (R.dropEnd 4).toString
      if hR : I ++ ".rec" = R then
        match ← (projTestAt env Δ I k q E : CM env.env _) with
        | some ⟨h2⟩ => pure ⟨by
            obtain ⟨S, c, ls, ps, us, tt, hn, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h2.h
            obtain ⟨J, hJ, hJR⟩ := hi.1
            have : J = S.name := (rec_inj (hJR.trans hR.symm)).trans hn.symm
            exact .proj ht h1 (this ▸ hJ) h3 h4 h5 h6 h7 h8 h9 h10 h11⟩
        | none => notShown s!"projection {k} of {I}"
      else notShown "a projection without a recursor"
    | _ => notShown "a projection without a recursor"
  | _, h, t, ht => if hl : isLeaf t = true then pure ⟨sparing_leaf h ht hl⟩ else notShown "a term that is not its record's"

/-- **Is the term `e`, which record `i` says, written sparingly in the context `Δ`?** `key` is a hash of `Δ`. A failure means "not shown". -/
def walk {T : Tables} (P : NoProj T) (env : PEnv) : Nat → (Δ : LCtx) → (key : UInt64) → (i : Nat) → (e : Tm) → T.TermSays i e.toExpr → WalkM T env.env (PLift (Sparing T env.env Δ.ld i e.toExpr))
  | 0, _, _, _, _, _ => liftM (outOfDepth : CM env.env _)
  | n + 1, Δ, key, i, e, h => do
    if hm : P.mark.getD i true = false then return ⟨sparing_of_noProj P h hm _⟩
    (tick : CM env.env Unit)
    let k := mixHash key (mixHash (hash i) e.hcode)
    match findSeen Δ i e ((← get).seen.getD k []) with
    | some r => pure r
    | none =>
      match ht : T.terms[i]? with
      | none => notShown "a term that has no record"
      | some t =>
        let r ← walkStep env (walk P env n) Δ key i e h t ht
        modify fun s => { s with seen := s.seen.put k ⟨Δ, i, e, r.down⟩ }
        pure r

/-- The same of a stored term: in no context, on a budget of its own. -/
def walkTop {T : Tables} (P : NoProj T) (env : PEnv) (budget : Nat) (i : Nat) (e : Expr) (h : T.TermSays i e) : Except String (PLift (Sparing T env.env [] i e)) :=
  if hm : P.mark.getD i true = false then .ok ⟨sparing_of_noProj P h hm _⟩ else
  -- (0.18.0) the conversion's pool goes on: what the walk makes that is equal to a part of `e` is that part's object, and comparing the two costs one step
  let (t, s) := convGo e env.pool.start
  match runCM budget ((walk P env termDepth [] 7 i t.1 (by rw [t.2]; exact h)).run' {}) (SPool.stop s) with
  | .ok ⟨r⟩ => .ok ⟨by rw [t.2] at r; exact r⟩
  | .error e => .error e.msg

/-! ## A declaration, and the file -/

/-- The constructors of a block, their types read with the type former stored. -/
def ctorsTest {T : Tables} (P : NoProj T) (env : PEnv) (budget : Nat) (X : Checker.Translate.FIndType) : (cs : List ExportFile.CtorRec) → (Cs : List Checker.Translate.FCtor) → Each (T.CtorSays X) cs Cs →
    Except String (PLift (Each (fun c C => Sparing T env.env [] c.const.type C.c.type) cs Cs))
  | [], [], _ => .ok ⟨.nil⟩
  | c :: cs, C :: Cs, h => do
    have hi : T.TermSays c.const.type C.c.type ∧ Each (T.CtorSays X) cs Cs := by cases h with | cons h1 h2 => exact ⟨h1.1.2.2, h2⟩
    let ⟨h1⟩ ← walkTop P env budget c.const.type C.c.type hi.1
    let ⟨h2⟩ ← ctorsTest P env budget X cs Cs hi.2
    pure ⟨.cons h1 h2⟩
  | [], _ :: _, _ => .error "constructors that are not the record's"
  | _ :: _, [], _ => .error "constructors that are not the record's"

/-- One record's declaration, in the environment of the ones before it. -/
def declTest {T : Tables} (P : NoProj T) (env : PEnv) (budget : Nat) : (d : DeclRec) → (r : Rec) → T.DeclSays d r → Except String (PLift (SparingDecl T env.env d r))
  | .defnD c v _ .safe _, .decl (.defn C V), h => do
    have hi : T.TermSays c.type C.type ∧ T.TermSays v V := by cases h with | defn h1 h2 => exact ⟨h1.2.2, h2⟩
    let ⟨h1⟩ ← walkTop P env budget c.type C.type hi.1
    let ⟨h2⟩ ← walkTop P env budget v V hi.2
    pure ⟨.defn h1 h2⟩
  | .opaqueD c v false _, .decl (.defn C V), h => do
    have hi : T.TermSays c.type C.type ∧ T.TermSays v V := by cases h with | opaq h1 h2 => exact ⟨h1.2.2, h2⟩
    let ⟨h1⟩ ← walkTop P env budget c.type C.type hi.1
    let ⟨h2⟩ ← walkTop P env budget v V hi.2
    pure ⟨.opaq h1 h2⟩
  | .thmD c v _, .decl (.thm C V), h => do
    have hi : T.TermSays c.type C.type ∧ T.TermSays v V := by cases h with | thm h1 h2 => exact ⟨h1.2.2, h2⟩
    let ⟨h1⟩ ← walkTop P env budget c.type C.type hi.1
    let ⟨h2⟩ ← walkTop P env budget v V hi.2
    pure ⟨.thm h1 h2⟩
  | .axiomD _ false, .ax _, _ => .ok ⟨.ax⟩
  | .indD [t] cs rs, .decl (.induct [X] Cs Rs), h => do
    have hi : T.TermSays t.const.type X.c.type ∧ Each (T.CtorSays X) cs Cs := by cases h with | ind h1 h2 _ => exact ⟨h1.1.2.2, h2⟩
    match hS : specOfE [X] Cs Rs with
    | .ok S =>
      let ⟨h1⟩ ← walkTop P env budget t.const.type X.c.type hi.1
      let ⟨h2⟩ ← ctorsTest P (env.addInd S) budget X cs Cs hi.2
      pure ⟨.ind hS h1 h2⟩
    | .error e => .error e.msg
  | _, _, _ => .error "a declaration that is not its record's"

/-- The name of a record, for the report. -/
def Rec.nameOf : Rec → Name
  | .decl d => declOf d
  | .ax c => c.name
  | .quot _ => "Quot"

/-- What was shown of the first records of a file, last first: with it, what is shown of the others is shown of all. -/
def fileTestGo {T : Tables} (P : NoProj T) (budget : Nat) (all : List DeclRec) (alls : List Rec) : (env : PEnv) → (ds : List DeclRec) → (rs : List Rec) → T.DeclsSay ds rs →
    (SparingFile T env.env ds rs → SparingFile T Env.empty all alls) → Except (Name × String) (PLift (SparingFile T Env.empty all alls))
  | _, [], [], _, k => .ok ⟨k .nil⟩
  | env, a :: b :: c :: d :: ds, .quot cs :: rs, h, k =>
    have hi : T.DeclsSay ds rs := by
      cases h with
      | one h _ => cases h
      | quot _ _ _ _ h => exact h
      | quot' _ _ _ _ h => exact h
    fileTestGo P budget all alls (env.store (.quot cs)) ds rs hi fun h => k (.quot (by rw [env.store_env] at h; exact h))
  | env, d :: ds, r :: rs, h, k =>
    if hd : r.isQuot = true then .error ("Quot", "quotient constants that are not the records'") else
    have hi : T.DeclSays d r ∧ T.DeclsSay ds rs := by
      cases h with
      | one h1 h2 => exact ⟨h1, h2⟩
      | quot _ _ _ _ _ => exact absurd rfl hd
      | quot' _ _ _ _ _ => exact absurd rfl hd
    match declTest P env budget d r hi.1 with
    | .ok ⟨h1⟩ => fileTestGo P budget all alls (env.store r) ds rs hi.2 fun h => k (.one h1 (by rw [env.store_env] at h; exact h))
    | .error why => .error (r.nameOf, why)
  | _, [], r :: _, _, _ => .error (r.nameOf, "a declaration without a record")
  | _, _ :: _, [], _, _ => .error ("", "a record without a declaration")

/-- **Are all projections of the file written sparingly?** With the proof; or the first declaration of which it is not shown, and why. -/
def sparing? (f : ExportFile.File) (recs : List Rec) (h : f.Says recs) (budget : Nat) : Except (Name × String) (PLift (SparingFile f.tables Env.empty f.tables.decls.toList recs)) :=
  fileTestGo (NoProj.make f.tables) budget _ _ PEnv.empty _ _ h.decls id

end ProvedCore
