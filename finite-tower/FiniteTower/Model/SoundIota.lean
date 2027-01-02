/-
SPDX-License-Identifier: Apache-2.0
Changed copy, by way of Fragment/Sound.lean, of con-leche's whitepaper/Fragment/Sound.lean (github.com/leanprover/con-leche at 4d39834,
Apache License 2.0). Part of finite-tower 0.4.0.
-/
import FiniteTower.Model.SoundBase

/-!
# Soundness of the ι rules

con-leche's lemmas (Fragment/Sound.lean, its section on ι), without those on nested blocks. A certified type is a part of the slot's type (`SubTySem`).
-/

namespace FiniteTower
open Fragment
open TowerLib TowerIndLib

universe u

variable {V : Type u} [TowerLib V] {adm : Name → List Nat → Prop} {env : Env} {m : EnvModel V adm env} {φ : Name → Nat}

/-! ## ι -/

/-- **Certificates give fit**: arguments typed against the telescope's
domains fit it.  The inferred types are types, and the domains are
(`WellDenoted` records it), so neither side of a certificate's comparison is
the point and the conditional claim applies. -/
theorem teleFit_of_certs {Γ : List Expr} {ρ : Nat → V} (hs : Sat adm m.M φ Γ ρ) :
    ∀ {T : Expr} {spine tys doms : List Expr},
      WellDenoted adm m.M φ ρ T → (∀ a ∈ spine, WellDenoted adm m.M φ ρ a) →
      Expr.piDomains T spine = some doms → tys.length = doms.length →
      (∀ p ∈ spine.zip tys, InferSem m φ Γ p.1 p.2) →
      (∀ p ∈ tys.zip doms, SubTySem m φ Γ p.1 p.2) →
      TeleFit m.M φ ρ T spine := by
  intro T spine
  induction spine generalizing T with
  | nil => intros; exact trivial
  | cons a as ih =>
    intro tys doms hT hsp hdoms hlen hI hD
    cases T with
    | pi A B =>
      simp only [Expr.piDomains, Option.map_eq_some_iff] at hdoms
      obtain ⟨ds, hds, rfl⟩ := hdoms
      cases tys with
      | nil => simp at hlen
      | cons ta ts =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        rw [WellDenoted_pi] at hT
        obtain ⟨hwa, hwta, hTta, hmem⟩ := hI (a, ta) (by simp) ρ hs
        have ha := hD (ta, A) (by simp) ρ hs hwta hT.1 hTta (IsTy_of_mem_typeU hT.2.1) _ hmem
        refine ⟨ha, ih ((WellDenoted_inst0 adm m.M φ hwa).mpr (hT.2.2.1 _ ha))
          (fun b hb => hsp b (List.mem_cons_of_mem a hb)) hds hlen ?_ ?_⟩
        · intro p hp
          exact hI p (by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ hp)
        · intro p hp
          exact hD p (by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ hp)
    | _ => simp [Expr.piDomains] at hdoms

/-- The residual of a well-denoted telescope along a fitting spine is
well-denoted. -/
theorem WellDenoted_piResidual {ρ : Nat → V} :
    ∀ {T : Expr} {as : List Expr} {R : Expr},
      WellDenoted adm m.M φ ρ T → (∀ a ∈ as, WellDenoted adm m.M φ ρ a) →
      TeleFit m.M φ ρ T as → Expr.piResidual T as = some R → WellDenoted adm m.M φ ρ R
  | T, [], _, hT, _, _, h => by simp at h; subst h; exact hT
  | .pi A B, a :: as, R, hT, has, hfit, h => by
    rw [Expr.piResidual_pi_cons] at h
    obtain ⟨hmem, hfit'⟩ := hfit
    rw [WellDenoted_pi] at hT
    exact WellDenoted_piResidual
      ((WellDenoted_inst0 adm m.M φ (has a List.mem_cons_self)).mpr (hT.2.2.1 _ hmem))
      (fun b hb => has b (List.mem_cons_of_mem a hb)) hfit' h
  | .bvar _, _ :: _, _, _, _, _, h => by simp [Expr.piResidual] at h
  | .sort _, _ :: _, _, _, _, _, h => by simp [Expr.piResidual] at h
  | .const _ _, _ :: _, _, _, _, _, h => by simp [Expr.piResidual] at h
  | .app _ _, _ :: _, _, _, _, _, h => by simp [Expr.piResidual] at h
  | .lam _ _, _ :: _, _, _, _, _, h => by simp [Expr.piResidual] at h

/-- The point applied to any values is the point. -/
theorem appList_pt_sound : ∀ vs : List V, appList (pt : V) vs = pt
  | [] => rfl
  | v :: vs => by rw [appList_cons, app_pt, appList_pt_sound vs]

/-- **A spine that is not the point fits its head's telescope, with no
certificate** (the argument of the paper's ι rule, iterated).  At each step
the application is not the point, so neither is its head
(`app_pt`); the invariant's application clause (`AppliesTo`) then puts
the argument in the domain of the head's graph, and the head's membership
in its type — a function space, not the point — makes that the type's
domain (`AppliesTo.mem`), the binder's.
This is why `Red.iota` carries no certificate on the recursor's
telescope: the reduction claims nothing of a redex that is the point. -/
theorem teleFit_of_ne_pt {ρ : Nat → V} :
    ∀ {xs : List Expr} {f T : Expr},
      WellDenoted adm m.M φ ρ T → interp m.M φ ρ f ∈ˢ interp m.M φ ρ T →
      T.hasPis xs.length = true →
      WellDenoted adm m.M φ ρ (Expr.mkAppN f xs) → interp m.M φ ρ (Expr.mkAppN f xs) ≠ pt →
      TeleFit m.M φ ρ T xs := by
  intro xs
  induction xs with
  | nil => intros; exact trivial
  | cons x xs ih =>
    intro f T hT hf hpis hw hn
    cases T with
    | pi A B =>
      rw [Expr.mkAppN_cons] at hw hn
      have hw1 := (WellDenoted_mkAppN m.M φ hw).1
      have hn1 : interp m.M φ ρ (.app f x) ≠ pt := by
        intro h
        apply hn
        rw [interp_mkAppN_appList, h, appList_pt_sound]
      rw [WellDenoted_app] at hw1
      rw [interp_pi] at hf
      have hxA := hw1.2.2.mem (mem_piSet_of_mem_piV hf (fn_ne_pt hn1))
      rw [WellDenoted_pi] at hT
      refine ⟨hxA, ih ((WellDenoted_inst0 adm m.M φ hw1.2.1).mpr (hT.2.2.1 _ hxA)) ?_
        (Expr.hasPis_inst x B 0 _ (by simpa using hpis)) hw hn⟩
      rw [interp_inst0, interp_app]
      exact app_mem_piV hf hxA
    | _ => simp [Expr.hasPis] at hpis

/-- A fit of a prefix extends by one argument lying in the domain the
prefix leaves. -/
theorem teleFit_snoc {ρ : Nat → V} {y D B : Expr} :
    ∀ {T : Expr} {xs : List Expr}, TeleFit m.M φ ρ T xs →
      Expr.piResidual T xs = some (.pi D B) →
      interp m.M φ ρ y ∈ˢ interp m.M φ ρ D → TeleFit m.M φ ρ T (xs ++ [y])
  | T, [], _, h, hy => by
    simp at h; subst h; exact ⟨hy, trivial⟩
  | .pi A B₀, x :: xs, hfit, h, hy => by
    rw [Expr.piResidual_pi_cons] at h
    exact ⟨hfit.1, teleFit_snoc hfit.2 h hy⟩
  | .bvar _, _ :: _, h, _, _ => h.elim
  | .sort _, _ :: _, h, _, _ => h.elim
  | .const _ _, _ :: _, h, _, _ => h.elim
  | .app _ _, _ :: _, h, _, _ => h.elim
  | .lam _ _, _ :: _, h, _, _ => h.elim

/-- **The major denotes its reduct.**  In an application of
a head `f` of type `T` to a spine `xs` and a major `maj` that is not the
point, with a reduct `maj'` of the major that meets the major's binder:
the two denote alike.  The head applied to `xs` is not the point, so it
is a graph, whose domain is the binder's — a type.  If the major is not
the point, its reduction's claim applies; if it is, the binder's domain
holds the point, so it is a truth value, and the reduct is the point
too.  This is the case of a recursion on proofs (`Acc`-style), where
the major itself may be the point and the reduction's claim says
nothing of it. -/
theorem major_eq {Γ : List Expr} {ρ : Nat → V} {T f maj maj' : Expr} {xs : List Expr}
    (hs : Sat adm m.M φ Γ ρ) (hT : WellDenoted adm m.M φ ρ T) (hf : interp m.M φ ρ f ∈ˢ interp m.M φ ρ T)
    (hw : WellDenoted adm m.M φ ρ (.app (Expr.mkAppN f xs) maj))
    (hn : interp m.M φ ρ (.app (Expr.mkAppN f xs) maj) ≠ pt)
    (hred : RedSem m φ Γ maj maj')
    (hfit : TeleFitV m.M φ ρ T ((xs ++ [maj']).map (interp m.M φ ρ))) :
    interp m.M φ ρ maj = interp m.M φ ρ maj' := by
  rw [List.map_append, List.map_singleton] at hfit
  obtain ⟨A, B, ρ', hb, hfitxs, hv⟩ := teleFitV_snoc m.M φ hfit
  have hmemB := mem_piBodyV m.M φ hf hfitxs hb
  have hwB := WellDenoted_piBodyV m.M φ hT hfitxs hb
  rw [WellDenoted_pi] at hwB
  rw [interp_pi] at hmemB
  rw [WellDenoted_app] at hw
  obtain ⟨-, hwmaj, hap⟩ := hw
  have hF := fn_ne_pt hn
  rw [interp_mkAppN_appList] at hap hF
  have hmaj := hap.mem (mem_piSet_of_mem_piV hmemB hF)
  exact (IsTy_of_mem_typeU hwB.2.1).eq_of_ne_pt hmaj hv fun h _ => (hred ρ hs hwmaj h).2

/-- The conditional comparisons of a spine, on values. -/
theorem cmp_vals {Γ : List Expr} {ρ : Nat → V} (hs : Sat adm m.M φ Γ ρ) {as bs : List Expr}
    (ha : ∀ a ∈ as, WellDenoted adm m.M φ ρ a) (hb : ∀ b ∈ bs, WellDenoted adm m.M φ ρ b)
    (h : ∀ p ∈ as.zip bs, DefEqSem m φ Γ p.1 p.2) :
    ∀ p ∈ (as.map (interp m.M φ ρ)).zip (bs.map (interp m.M φ ρ)),
      p.1 ≠ pt → p.2 ≠ pt → p.1 = p.2 := by
  intro p hp h1 h2
  rw [List.zip_map] at hp
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hp
  exact h (a, b) hab ρ hs (ha a (List.of_mem_zip hab).1) (hb b (List.of_mem_zip hab).2) h1 h2

/-! ## A constructor of a family in `Prop` is the point (task #342 F3) -/

/-- **Walking a type along fitting terms**: the head applied to the
terms lies in the residual (`Expr.piResidual`), and the residual is a
type. -/
theorem mem_piResidual {ρ : Nat → V} :
    ∀ {T : Expr} {as : List Expr} {R : Expr} {f : V},
      WellDenoted adm m.M φ ρ T → IsTy (interp m.M φ ρ T) → f ∈ˢ interp m.M φ ρ T →
      (∀ a ∈ as, WellDenoted adm m.M φ ρ a) →
      TeleFit m.M φ ρ T as → Expr.piResidual T as = some R →
      appList f (as.map (interp m.M φ ρ)) ∈ˢ interp m.M φ ρ R ∧ IsTy (interp m.M φ ρ R)
  | T, [], R, f, _, hty, hf, _, _, h => by
    simp at h; subst h; exact ⟨hf, hty⟩
  | .pi A B, a :: as, R, f, hT, _, hf, has, hfit, h => by
    rw [Expr.piResidual_pi_cons] at h
    obtain ⟨hmem, hfit'⟩ := hfit
    rw [WellDenoted_pi] at hT
    have hwa := has a List.mem_cons_self
    rw [interp_pi] at hf
    have hfa := app_mem_piV hf hmem
    have := mem_piResidual ((WellDenoted_inst0 adm m.M φ hwa).mpr (hT.2.2.1 _ hmem))
      (by rw [interp_inst0]; exact hT.2.2.2 _ hmem)
      (by rw [interp_inst0]; exact hfa)
      (fun b hb => has b (List.mem_cons_of_mem a hb)) hfit' h
    simpa only [List.map_cons, appList_cons] using this
  | .bvar _, _ :: _, _, _, _, _, _, _, _, h => by simp [Expr.piResidual] at h
  | .sort _, _ :: _, _, _, _, _, _, _, _, h => by simp [Expr.piResidual] at h
  | .const _ _, _ :: _, _, _, _, _, _, _, _, h => by simp [Expr.piResidual] at h
  | .app _ _, _ :: _, _, _, _, _, _, _, _, h => by simp [Expr.piResidual] at h
  | .lam _ _, _ :: _, _, _, _, _, _, _, _, h => by simp [Expr.piResidual] at h

/-- **A member of a family whose sort evaluates to zero is the point.**
The family `I`'s stored type, walked along the application's
arguments, leaves `Sort u`, and `u` evaluates to `0`.  The application
is a type (`hty`), so not the point; so it fits `I`'s telescope
(`teleFit_of_ne_pt`) and lies in `Sort 0`, the truth values, whose
members are the point.  (A fibre outside the telescope is not reached:
the fit is derived, not assumed.) -/
theorem eq_pt_of_mem_sortZero {ρ : Nat → V} {I : Name} {Ii : ConstInfo} {lsI : List Level}
    {zs : List Expr} {u : Level} {y : V}
    (hI : env.find? I = some Ii) (hlsI : lsI.length = Ii.lparams.length)
    (hpisI : Ii.type.hasPis zs.length = true)
    (hsort : Expr.piResidual (Ii.type.instL Ii.lparams lsI) zs = some (.sort u))
    (hu : Level.eval φ u = 0)
    (hw : WellDenoted adm m.M φ ρ (Expr.mkAppN (.const I lsI) zs))
    (hty : IsTy (interp m.M φ ρ (Expr.mkAppN (.const I lsI) zs)))
    (hy : y ∈ˢ interp m.M φ ρ (Expr.mkAppN (.const I lsI) zs)) : y = pt := by
  obtain ⟨hadm, hzs⟩ := WellDenoted_mkAppN m.M φ hw
  have hT := m.type_ok I Ii hI φ ρ lsI hlsI hadm
  have hfit := teleFit_of_ne_pt hT.1 (by rw [interp_const]; exact hT.2.2)
    (by rw [Expr.hasPis_instL]; exact hpisI) hw hty.ne_pt
  obtain ⟨hmem, -⟩ := mem_piResidual hT.1 hT.2.1 hT.2.2 hzs hfit hsort
  rw [interp_sort, hu, mem_typeU_zero] at hmem
  rw [interp_mkAppN_appList, interp_const] at hy
  exact eq_pt_of_mem_univ_zero hmem hy

/-- **A constructor of a family whose sort evaluates to zero denotes the
point**.  The
constructor applied to arguments that fit its stored type, whose
residual is the family `I` at some parameters and indices, at a level
where `I`'s sort evaluates to zero: the application lies in that
residual, a type of `Sort 0`, so it is the point
(`eq_pt_of_mem_sortZero`).  No argument of the application is read
beyond its fit: at such a level the constructor's arguments are not
constrained by its value. -/
theorem ctorApp_eq_pt_of_sortZero {ρ : Nat → V} {cj : Name} {usj : List Level} {cij : ConstInfo}
    {margs : List Expr} {I : Name} {Ii : ConstInfo} {lsI : List Level} {zs : List Expr} {u : Level}
    (hcij : env.find? cj = some cij) (husj : usj.length = cij.lparams.length) (hadm : adm cj (usj.map (Level.eval φ)))
    (hmargs : ∀ a ∈ margs, WellDenoted adm m.M φ ρ a)
    (hfit : TeleFit m.M φ ρ (cij.type.instL cij.lparams usj) margs)
    (hres : Expr.piResidual (cij.type.instL cij.lparams usj) margs =
      some (Expr.mkAppN (.const I lsI) zs))
    (hI : env.find? I = some Ii) (hlsI : lsI.length = Ii.lparams.length)
    (hpisI : Ii.type.hasPis zs.length = true)
    (hsort : Expr.piResidual (Ii.type.instL Ii.lparams lsI) zs = some (.sort u))
    (hu : Level.eval φ u = 0) :
    interp m.M φ ρ (Expr.mkAppN (.const cj usj) margs) = pt := by
  have hT := m.type_ok cj cij hcij φ ρ usj husj hadm
  obtain ⟨hmem, hty⟩ := mem_piResidual hT.1 hT.2.1 hT.2.2 hmargs hfit hres
  have hw := WellDenoted_piResidual hT.1 hmargs hfit hres
  rw [interp_mkAppN_appList, interp_const]
  exact eq_pt_of_mem_sortZero hI hlsI hpisI hsort hu hw hty hmem

namespace Red

/-- **ι, the semantic core** of `iota_core` and
`iota_core_strict`, at the constructor's parameter count `nP` and a
right-hand side `rhs`, given the environment's law in the form both ι
laws take once instantiated (`hlaw`), and — at every valuation where
the redex is well-denoted and not the point — the invariant of the
reduced major and the two telescope fits (`hcore`), however obtained:
from certificates (`iota_core`) or from the major's domain being strict
(`iota_core_strict`).  The index comparisons are passed on in their
conditional form; the major's denotation is its reduct's with no β
certificate (`major_eq`). -/
theorem iota_core_sem {Γ : List Expr} {c : Name} {us : List Level} {ci : ConstInfo}
    {args : List Expr} {major : Expr} {cj : Name} {usj : List Level}
    {cij : ConstInfo} {margs : List Expr} {rhs : Expr}
    {nP numBefore majorIdx : Nat}
    {residual : Expr} {I : Name} {lsI : List Level} {rps ridx : List Expr}
    (hnB : numBefore ≤ majorIdx)
    (hfind : env.find? c = some ci)
    (hus : us.length = ci.lparams.length)
    (hlen : args.length = majorIdx + 1)
    (hpis : ci.type.hasPis (majorIdx + 1) = true)
    (hmaj : RedSem m φ Γ (args.getD majorIdx (Expr.bvar 0)) major)
    (hmeq : major = Expr.mkAppN (Expr.const cj usj) margs)
    (hcij : env.find? cj = some cij)
    (husj : usj.length = cij.lparams.length)
    (hpis' : cij.type.hasPis margs.length = true)
    (hcore : ∀ ρ : Nat → V, Sat adm m.M φ Γ ρ →
      WellDenoted adm m.M φ ρ (Expr.mkAppN (Expr.const c us) args) →
      interp m.M φ ρ (Expr.mkAppN (Expr.const c us) args) ≠ pt →
      WellDenoted adm m.M φ ρ major ∧
      TeleFit m.M φ ρ (ci.type.instL ci.lparams us) (args.take majorIdx ++ [major]) ∧
      TeleFit m.M φ ρ (cij.type.instL cij.lparams usj) margs)
    (hres : Expr.piResidual (cij.type.instL cij.lparams usj) margs = some residual)
    (hshape : residual = Expr.mkAppN (Expr.const I lsI) (rps ++ ridx))
    (hrps : rps.length = nP)
    (hX : ∀ p ∈ ridx.zip ((args.take majorIdx).drop numBefore), DefEqSem m φ Γ p.1 p.2)
    (hlaw : ∀ ρ : Nat → V, Sat adm m.M φ Γ ρ → (∀ a ∈ args, WellDenoted adm m.M φ ρ a) →
      (∀ a ∈ margs, WellDenoted adm m.M φ ρ a) →
      TeleFitV m.M φ ρ (ci.type.instL ci.lparams us)
        ((args.take majorIdx).map (interp m.M φ ρ) ++
          [appList (m.M cj (usj.map (Level.eval φ))) (margs.map (interp m.M φ ρ))]) →
      TeleFitV m.M φ ρ (cij.type.instL cij.lparams usj) (margs.map (interp m.M φ ρ)) →
      (∀ (B : Expr) (ρ' : Nat → V) (I : Name) (lsI : List Level) (rps ridx : List Expr),
        piBodyV ρ (cij.type.instL cij.lparams usj) (margs.map (interp m.M φ ρ)) = some (B, ρ') →
        B = Expr.mkAppN (.const I lsI) (rps ++ ridx) → rps.length = nP →
        ∀ p ∈ (ridx.map (interp m.M φ ρ')).zip
          (((args.take majorIdx).map (interp m.M φ ρ)).drop numBefore),
          p.1 ≠ pt → p.2 ≠ pt → p.1 = p.2) →
      appList (m.M c (us.map (Level.eval φ)))
          ((args.take majorIdx).map (interp m.M φ ρ) ++
            [appList (m.M cj (usj.map (Level.eval φ))) (margs.map (interp m.M φ ρ))]) ≠ pt →
      appList (m.M c (us.map (Level.eval φ)))
          ((args.take majorIdx).map (interp m.M φ ρ) ++
            [appList (m.M cj (usj.map (Level.eval φ))) (margs.map (interp m.M φ ρ))])
        = appList (interp m.M φ ρ rhs)
            (((args.take majorIdx).map (interp m.M φ ρ)).take numBefore ++
              (margs.map (interp m.M φ ρ)).drop nP) ∧
      WellDenoted adm m.M φ ρ rhs ∧
      SpineOk (interp m.M φ ρ rhs)
        (((args.take majorIdx).map (interp m.M φ ρ)).take numBefore ++
          (margs.map (interp m.M φ ρ)).drop nP)) :
    RedSem m φ Γ (Expr.mkAppN (Expr.const c us) args)
      (Expr.mkAppN rhs (args.take numBefore ++ margs.drop nP)) := by
  intro ρ hs hw hn
  subst hmeq
  obtain ⟨hadm, hargs⟩ := WellDenoted_mkAppN m.M φ hw
  have hsplit := List.take_append_getD (Expr.bvar 0) args _ hlen
  have hwxs : ∀ a ∈ args.take majorIdx, WellDenoted adm m.M φ ρ a :=
    fun a ha => hargs a (List.mem_of_mem_take ha)
  obtain ⟨hwmajor, hfit, hfit'⟩ := hcore ρ hs hw hn
  obtain ⟨hadmj, hmargs⟩ := WellDenoted_mkAppN m.M φ hwmajor
  have hsub : Expr.mkAppN (Expr.const c us) args =
      .app (Expr.mkAppN (Expr.const c us) (args.take majorIdx)) (args.getD majorIdx (Expr.bvar 0)) := by
    conv => lhs; rw [hsplit]
    rw [Expr.mkAppN_append]; rfl
  have hmajv : interp m.M φ ρ (Expr.mkAppN (Expr.const cj usj) margs)
      = appList (m.M cj (usj.map (Level.eval φ))) (margs.map (interp m.M φ ρ)) := by
    rw [interp_mkAppN_appList, interp_const]
  have hlenmaj : (args.take majorIdx ++ [Expr.mkAppN (Expr.const cj usj) margs]).length
      = majorIdx + 1 := by
    simp only [List.length_append, List.length_take, List.length_singleton, hlen]; omega
  have hfitV := teleFitV_of_teleFit m.M φ ρ
    (by rw [Expr.hasPis_instL, hlenmaj]; exact hpis) hfit
  have hfitV' := teleFitV_of_teleFit m.M φ ρ (by rw [Expr.hasPis_instL]; exact hpis') hfit'
  -- the major denotes its reduct (`major_eq`)
  have hcT := m.type_ok c ci hfind φ ρ us hus hadm
  have hemaj := major_eq (f := Expr.const c us) hs hcT.1
    (by rw [interp_const]; exact hcT.2.2) (hsub ▸ hw) (hsub ▸ hn)
    hmaj hfitV
  rw [List.map_append, List.map_singleton, hmajv] at hfitV
  -- the index comparisons, in their conditional form
  have hwres : WellDenoted adm m.M φ ρ residual :=
    WellDenoted_piResidual (m.type_ok _ cij hcij φ ρ usj husj hadmj).1 hmargs hfit' hres
  rw [hshape] at hwres
  obtain ⟨-, hwridx⟩ := WellDenoted_mkAppN m.M φ hwres
  have hX' : ∀ (B : Expr) (ρ' : Nat → V) (I' : Name) (lsI' : List Level) (rps' ridx' : List Expr),
      piBodyV ρ (cij.type.instL cij.lparams usj) (margs.map (interp m.M φ ρ)) = some (B, ρ') →
      B = Expr.mkAppN (.const I' lsI') (rps' ++ ridx') → rps'.length = nP →
      ∀ p ∈ (ridx'.map (interp m.M φ ρ')).zip
        (((args.take majorIdx).map (interp m.M φ ρ)).drop numBefore),
        p.1 ≠ pt → p.2 ≠ pt → p.1 = p.2 := by
    intro B ρ' I' lsI' rps' ridx' hB hBs hrps'
    have hRB := piResidual_of_piBodyV m.M φ ρ hres hB
    rw [hshape, hBs, Expr.instChain_mkAppN, Expr.instChain_const] at hRB
    obtain ⟨-, -, hargs_eq⟩ := Expr.mkAppN_const_inj hRB
    rw [List.map_append] at hargs_eq
    have hridx : ridx = ridx'.map (Expr.instChain · margs) :=
      List.append_inj_right hargs_eq (by simp [hrps, hrps'])
    rw [piBodyV_env hB]
    have hmap : ridx'.map (interp m.M φ (consList (margs.map (interp m.M φ ρ)).reverse ρ))
        = ridx.map (interp m.M φ ρ) := by
      rw [hridx, List.map_map]
      apply List.map_congr_left
      intro r _
      simp [Function.comp, interp_instChain]
    rw [hmap, ← List.map_drop]
    exact cmp_vals hs (fun a ha => hwridx a (List.mem_append_right _ ha))
      (fun a ha => hwxs a (List.mem_of_mem_drop ha)) hX
  -- the environment's ι law
  have hvsub : interp m.M φ ρ (Expr.mkAppN (Expr.const c us) args)
      = appList (m.M c (us.map (Level.eval φ)))
        ((args.take majorIdx).map (interp m.M φ ρ)
          ++ [appList (m.M cj (usj.map (Level.eval φ))) (margs.map (interp m.M φ ρ))]) := by
    conv => lhs; rw [hsplit]
    rw [interp_mkAppN_appList, interp_const, List.map_append, List.map_singleton, hemaj, hmajv]
  obtain ⟨heq, hwrhs, hspine⟩ :=
    hlaw ρ hs hargs hmargs hfitV hfitV' hX' (hvsub ▸ hn)
  have hvals : (args.take numBefore ++ margs.drop nP).map (interp m.M φ ρ)
      = ((args.take majorIdx).map (interp m.M φ ρ)).take numBefore
        ++ (margs.map (interp m.M φ ρ)).drop nP := by
    rw [List.map_append, ← List.map_take, ← List.map_drop, List.take_take,
      Nat.min_eq_left hnB]
  refine ⟨?_, ?_⟩
  · apply WellDenoted_mkAppN_of_spineOk m.M φ ρ hwrhs
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hargs a (List.mem_of_mem_take ha)
      · exact hmargs a (List.mem_of_mem_drop ha)
    · rw [hvals]; exact hspine
  · rw [hvsub, interp_mkAppN_appList, hvals]
    exact heq


/-- Removing the last argument of a fitting spine preserves its fit. -/
theorem iota_core_fit_prefix {ρ : Nat → V} {T : Expr} {xs : List Expr} {y : Expr}
    (hfit : TeleFit m.M φ ρ T (xs ++ [y])) : TeleFit m.M φ ρ T xs := by
  induction xs generalizing T with
  | nil => exact trivial
  | cons x xs ih =>
    cases T with
    | pi A B => exact ⟨hfit.1, ih hfit.2⟩
    | _ => exact hfit.elim

/-- **ι, the common part** of `iota_sound` and `iotaNested_sound`:
`iota_core_sem` with the certificates of `Red.iota`.  The recursor's
spine up to the major needs none: the redex is not the point, so it
fits the recursor's telescope (`teleFit_of_ne_pt`, task #347).  The
major's own slot certificate gives the reduced major's invariant and
its slot; the constructor's telescope certificate gives the
constructor's fit. -/
theorem iota_core {Γ : List Expr} {c : Name} {us : List Level} {ci : ConstInfo}
    {args : List Expr} {major : Expr} {cj : Name} {usj : List Level}
    {cij : ConstInfo} {margs : List Expr} {rhs : Expr}
    {dM bM tM : Expr} {doms' tys' : List Expr} {nP numBefore majorIdx : Nat}
    {residual : Expr} {I : Name} {lsI : List Level} {rps ridx : List Expr}
    (hnB : numBefore ≤ majorIdx)
    (hfind : env.find? c = some ci)
    (hus : us.length = ci.lparams.length)
    (hlen : args.length = majorIdx + 1)
    (hpis : ci.type.hasPis (majorIdx + 1) = true)
    (hmaj : RedSem m φ Γ (args.getD majorIdx (Expr.bvar 0)) major)
    (hmeq : major = Expr.mkAppN (Expr.const cj usj) margs)
    (hcij : env.find? cj = some cij)
    (husj : usj.length = cij.lparams.length)
    (hpis' : cij.type.hasPis margs.length = true)
    (hresM : Expr.piResidual (ci.type.instL ci.lparams us) (args.take majorIdx) = some (.pi dM bM))
    (hIM : InferSem m φ Γ major tM) (hDM : SubTySem m φ Γ tM dM)
    (hdoms' : Expr.piDomains (cij.type.instL cij.lparams usj) margs = some doms')
    (htys' : tys'.length = doms'.length)
    (hI' : ∀ p ∈ margs.zip tys', InferSem m φ Γ p.1 p.2)
    (hD' : ∀ p ∈ tys'.zip doms', SubTySem m φ Γ p.1 p.2)
    (hres : Expr.piResidual (cij.type.instL cij.lparams usj) margs = some residual)
    (hshape : residual = Expr.mkAppN (Expr.const I lsI) (rps ++ ridx))
    (hrps : rps.length = nP)
    (hX : ∀ p ∈ ridx.zip ((args.take majorIdx).drop numBefore), DefEqSem m φ Γ p.1 p.2)
    (hlaw : ∀ ρ : Nat → V, Sat adm m.M φ Γ ρ → (∀ a ∈ args, WellDenoted adm m.M φ ρ a) →
      (∀ a ∈ margs, WellDenoted adm m.M φ ρ a) →
      TeleFitV m.M φ ρ (ci.type.instL ci.lparams us)
        ((args.take majorIdx).map (interp m.M φ ρ) ++
          [appList (m.M cj (usj.map (Level.eval φ))) (margs.map (interp m.M φ ρ))]) →
      TeleFitV m.M φ ρ (cij.type.instL cij.lparams usj) (margs.map (interp m.M φ ρ)) →
      (∀ (B : Expr) (ρ' : Nat → V) (I : Name) (lsI : List Level) (rps ridx : List Expr),
        piBodyV ρ (cij.type.instL cij.lparams usj) (margs.map (interp m.M φ ρ)) = some (B, ρ') →
        B = Expr.mkAppN (.const I lsI) (rps ++ ridx) → rps.length = nP →
        ∀ p ∈ (ridx.map (interp m.M φ ρ')).zip
          (((args.take majorIdx).map (interp m.M φ ρ)).drop numBefore),
          p.1 ≠ pt → p.2 ≠ pt → p.1 = p.2) →
      appList (m.M c (us.map (Level.eval φ)))
          ((args.take majorIdx).map (interp m.M φ ρ) ++
            [appList (m.M cj (usj.map (Level.eval φ))) (margs.map (interp m.M φ ρ))]) ≠ pt →
      appList (m.M c (us.map (Level.eval φ)))
          ((args.take majorIdx).map (interp m.M φ ρ) ++
            [appList (m.M cj (usj.map (Level.eval φ))) (margs.map (interp m.M φ ρ))])
        = appList (interp m.M φ ρ rhs)
            (((args.take majorIdx).map (interp m.M φ ρ)).take numBefore ++
              (margs.map (interp m.M φ ρ)).drop nP) ∧
      WellDenoted adm m.M φ ρ rhs ∧
      SpineOk (interp m.M φ ρ rhs)
        (((args.take majorIdx).map (interp m.M φ ρ)).take numBefore ++
          (margs.map (interp m.M φ ρ)).drop nP)) :
    RedSem m φ Γ (Expr.mkAppN (Expr.const c us) args)
      (Expr.mkAppN rhs (args.take numBefore ++ margs.drop nP)) := by
  refine iota_core_sem hnB hfind hus hlen hpis hmaj hmeq hcij husj hpis' ?_ hres hshape hrps hX hlaw
  intro ρ hs hw hn
  obtain ⟨hadm, hargs⟩ := WellDenoted_mkAppN m.M φ hw
  have hcT := m.type_ok c ci hfind φ ρ us hus hadm
  have hfit := teleFit_of_ne_pt hcT.1 (by rw [interp_const]; exact hcT.2.2)
    (by rw [Expr.hasPis_instL, hlen]; exact hpis) hw hn
  rw [List.take_append_getD (Expr.bvar 0) args _ hlen] at hfit
  have hfitxs := iota_core_fit_prefix hfit
  obtain ⟨hwmajor, hwtM, hTtM, hmemM⟩ := hIM ρ hs
  refine ⟨hwmajor, teleFit_snoc hfitxs hresM ?_, ?_⟩
  · have hwR := WellDenoted_piResidual hcT.1
      (fun a ha => hargs a (List.mem_of_mem_take ha)) hfitxs hresM
    rw [WellDenoted_pi] at hwR
    exact hDM ρ hs hwtM hwR.1 hTtM (IsTy_of_mem_typeU hwR.2.1) _ hmemM
  · subst hmeq
    obtain ⟨hadmj, hmargs⟩ := WellDenoted_mkAppN m.M φ hwmajor
    have hcjT := m.type_ok cj cij hcij φ ρ usj husj hadmj
    exact teleFit_of_certs hs hcjT.1 hmargs hdoms' htys' hI' hD'

/-- The domain a fitting spine's last argument meets holds it. -/
theorem teleFit_snoc_mem {ρ : Nat → V} {y D B : Expr} :
    ∀ {T : Expr} {xs : List Expr}, TeleFit m.M φ ρ T (xs ++ [y]) →
      Expr.piResidual T xs = some (.pi D B) → interp m.M φ ρ y ∈ˢ interp m.M φ ρ D
  | T, [], hfit, h => by
    simp at h; subst h; exact hfit.1
  | .pi A B₀, x :: xs, hfit, h => by
    rw [Expr.piResidual_pi_cons] at h
    exact teleFit_snoc_mem hfit.2 h
  | .bvar _, _ :: _, h, _ => h.elim
  | .sort _, _ :: _, h, _ => h.elim
  | .const _ _, _ :: _, h, _ => h.elim
  | .app _ _, _ :: _, h, _ => h.elim
  | .lam _ _, _ :: _, h, _ => h.elim

/-- The unreduced major is well-denoted and belongs to the domain left by the prefix. -/
theorem iota_core_major {ρ : Nat → V} {c : Name} {us : List Level} {ci : ConstInfo}
    {args : List Expr} {majorIdx : Nat} {dM bM : Expr}
    (hfind : env.find? c = some ci) (hus : us.length = ci.lparams.length)
    (hlen : args.length = majorIdx + 1) (hpis : ci.type.hasPis (majorIdx + 1) = true)
    (hresM : Expr.piResidual (ci.type.instL ci.lparams us) (args.take majorIdx) = some (.pi dM bM))
    (hw : WellDenoted adm m.M φ ρ (Expr.mkAppN (Expr.const c us) args))
    (hn : interp m.M φ ρ (Expr.mkAppN (Expr.const c us) args) ≠ pt) :
    TeleFit m.M φ ρ (ci.type.instL ci.lparams us) (args.take majorIdx) ∧
    WellDenoted adm m.M φ ρ (args.getD majorIdx (Expr.bvar 0)) ∧
    interp m.M φ ρ (args.getD majorIdx (Expr.bvar 0)) ∈ˢ interp m.M φ ρ dM := by
  obtain ⟨hadm, hargs⟩ := WellDenoted_mkAppN m.M φ hw
  have hcT := m.type_ok c ci hfind φ ρ us hus hadm
  have hfit := teleFit_of_ne_pt hcT.1 (by rw [interp_const]; exact hcT.2.2)
    (by rw [Expr.hasPis_instL, hlen]; exact hpis) hw hn
  rw [List.take_append_getD (Expr.bvar 0) args _ hlen] at hfit hargs
  exact ⟨iota_core_fit_prefix hfit, hargs _ (by simp), teleFit_snoc_mem hfit hresM⟩

/-- **ι with no telescope certificate at all, where the major's domain
is strict** (the case of a family that is never a proposition).  If the
domain the major meets holds no point at the valuation — the case of an
inductive family whose sort is never `Prop` at the instance, whose
fibres are sets of tagged tuples — then a redex that is not the point
has a major that is not the point (the major lies in that domain,
`teleFit_of_ne_pt`), so the major's reduction claim applies; the
reduced major, a constructor application that is not the point, fits
the constructor's telescope by the same argument.  No certificate is
needed for the recursor's spine, the major or the constructor's
spine.  The strictness is a semantic hypothesis here (a sort above
`Prop` also holds truth values, so the universe does not give it);
`strict_dom` supplies it from the environment law
`EnvModel.ind_fib` and one level test (`Red.iotaStrict`). -/
theorem iota_core_strict {Γ : List Expr} {c : Name} {us : List Level} {ci : ConstInfo}
    {args : List Expr} {major : Expr} {cj : Name} {usj : List Level}
    {cij : ConstInfo} {margs : List Expr} {rhs : Expr}
    {dM bM : Expr} {nP numBefore majorIdx : Nat}
    {residual : Expr} {I : Name} {lsI : List Level} {rps ridx : List Expr}
    (hnB : numBefore ≤ majorIdx)
    (hfind : env.find? c = some ci)
    (hus : us.length = ci.lparams.length)
    (hlen : args.length = majorIdx + 1)
    (hpis : ci.type.hasPis (majorIdx + 1) = true)
    (hmaj : RedSem m φ Γ (args.getD majorIdx (Expr.bvar 0)) major)
    (hmeq : major = Expr.mkAppN (Expr.const cj usj) margs)
    (hcij : env.find? cj = some cij)
    (husj : usj.length = cij.lparams.length)
    (hpis' : cij.type.hasPis margs.length = true)
    (hresM : Expr.piResidual (ci.type.instL ci.lparams us) (args.take majorIdx) = some (.pi dM bM))
    (hstrict : ∀ ρ : Nat → V, Sat adm m.M φ Γ ρ →
      WellDenoted adm m.M φ ρ (Expr.mkAppN (Expr.const c us) args) →
      interp m.M φ ρ (Expr.mkAppN (Expr.const c us) args) ≠ pt →
      Strict (interp m.M φ ρ dM))
    (hres : Expr.piResidual (cij.type.instL cij.lparams usj) margs = some residual)
    (hshape : residual = Expr.mkAppN (Expr.const I lsI) (rps ++ ridx))
    (hrps : rps.length = nP)
    (hX : ∀ p ∈ ridx.zip ((args.take majorIdx).drop numBefore), DefEqSem m φ Γ p.1 p.2)
    (hlaw : ∀ ρ : Nat → V, Sat adm m.M φ Γ ρ → (∀ a ∈ args, WellDenoted adm m.M φ ρ a) →
      (∀ a ∈ margs, WellDenoted adm m.M φ ρ a) →
      TeleFitV m.M φ ρ (ci.type.instL ci.lparams us)
        ((args.take majorIdx).map (interp m.M φ ρ) ++
          [appList (m.M cj (usj.map (Level.eval φ))) (margs.map (interp m.M φ ρ))]) →
      TeleFitV m.M φ ρ (cij.type.instL cij.lparams usj) (margs.map (interp m.M φ ρ)) →
      (∀ (B : Expr) (ρ' : Nat → V) (I : Name) (lsI : List Level) (rps ridx : List Expr),
        piBodyV ρ (cij.type.instL cij.lparams usj) (margs.map (interp m.M φ ρ)) = some (B, ρ') →
        B = Expr.mkAppN (.const I lsI) (rps ++ ridx) → rps.length = nP →
        ∀ p ∈ (ridx.map (interp m.M φ ρ')).zip
          (((args.take majorIdx).map (interp m.M φ ρ)).drop numBefore),
          p.1 ≠ pt → p.2 ≠ pt → p.1 = p.2) →
      appList (m.M c (us.map (Level.eval φ)))
          ((args.take majorIdx).map (interp m.M φ ρ) ++
            [appList (m.M cj (usj.map (Level.eval φ))) (margs.map (interp m.M φ ρ))]) ≠ pt →
      appList (m.M c (us.map (Level.eval φ)))
          ((args.take majorIdx).map (interp m.M φ ρ) ++
            [appList (m.M cj (usj.map (Level.eval φ))) (margs.map (interp m.M φ ρ))])
        = appList (interp m.M φ ρ rhs)
            (((args.take majorIdx).map (interp m.M φ ρ)).take numBefore ++
              (margs.map (interp m.M φ ρ)).drop nP) ∧
      WellDenoted adm m.M φ ρ rhs ∧
      SpineOk (interp m.M φ ρ rhs)
        (((args.take majorIdx).map (interp m.M φ ρ)).take numBefore ++
          (margs.map (interp m.M φ ρ)).drop nP)) :
    RedSem m φ Γ (Expr.mkAppN (Expr.const c us) args)
      (Expr.mkAppN rhs (args.take numBefore ++ margs.drop nP)) := by
  refine iota_core_sem hnB hfind hus hlen hpis hmaj hmeq hcij husj hpis' ?_ hres hshape hrps hX hlaw
  intro ρ hs hw hn
  obtain ⟨hfitxs, hwmaj0, hmajD⟩ := iota_core_major hfind hus hlen hpis hresM hw hn
  have hmajne := ne_pt_of_mem_strict (hstrict ρ hs hw hn) hmajD
  obtain ⟨hwmajor, hmajeq⟩ := hmaj ρ hs hwmaj0 hmajne
  refine ⟨hwmajor, teleFit_snoc hfitxs hresM (hmajeq ▸ hmajD), ?_⟩
  subst hmeq
  have hadmj := (WellDenoted_mkAppN m.M φ hwmajor).1
  have hcjT := m.type_ok cj cij hcij φ ρ usj husj hadmj
  exact teleFit_of_ne_pt hcjT.1 (by rw [interp_const]; exact hcjT.2.2)
    (by rw [Expr.hasPis_instL]; exact hpis') hwmajor (hmajeq ▸ hmajne)

/-- **ι with no major-slot certificate, the semantic core** (task #342
F1, generalising F3's `iota_core_prop`).  The constructor's telescope
keeps its certificate; the reduced major's slot needs none, given at
every valuation where the redex is well-denoted and not the point,
the constructor's spine fits and the unreduced major (which lies in
the major's domain `dM`) is the point: then the constructor
application is the point (`hcase`).  Where the unreduced major is not
the point its reduction claim gives the reduct; where it is, the
reduct is the point too.  `iota_core_prop` supplies `hcase` from a sort
that is zero everywhere (F3); `Red.iotaSlot` from the environment's
slot law (`EnvModel.rec_rules_slot`, `slot_of_law`, F2). -/
theorem iota_core_slot {Γ : List Expr} {c : Name} {us : List Level} {ci : ConstInfo}
    {args : List Expr} {major : Expr} {cj : Name} {usj : List Level}
    {cij : ConstInfo} {margs : List Expr} {rhs : Expr}
    {dM bM : Expr} {doms' tys' : List Expr} {nP numBefore majorIdx : Nat}
    {residual : Expr} {I : Name} {lsI : List Level} {rps ridx : List Expr}
    (hnB : numBefore ≤ majorIdx)
    (hfind : env.find? c = some ci)
    (hus : us.length = ci.lparams.length)
    (hlen : args.length = majorIdx + 1)
    (hpis : ci.type.hasPis (majorIdx + 1) = true)
    (hmaj : RedSem m φ Γ (args.getD majorIdx (Expr.bvar 0)) major)
    (hmeq : major = Expr.mkAppN (Expr.const cj usj) margs)
    (hcij : env.find? cj = some cij)
    (husj : usj.length = cij.lparams.length) (hadm : adm cj (usj.map (Level.eval φ)))
    (hpis' : cij.type.hasPis margs.length = true)
    (hresM : Expr.piResidual (ci.type.instL ci.lparams us) (args.take majorIdx) = some (.pi dM bM))
    (hdoms' : Expr.piDomains (cij.type.instL cij.lparams usj) margs = some doms')
    (htys' : tys'.length = doms'.length)
    (hI' : ∀ p ∈ margs.zip tys', InferSem m φ Γ p.1 p.2)
    (hD' : ∀ p ∈ tys'.zip doms', SubTySem m φ Γ p.1 p.2)
    (hres : Expr.piResidual (cij.type.instL cij.lparams usj) margs = some residual)
    (hshape : residual = Expr.mkAppN (Expr.const I lsI) (rps ++ ridx))
    (hrps : rps.length = nP)
    (hcase : ∀ ρ : Nat → V, Sat adm m.M φ Γ ρ →
      WellDenoted adm m.M φ ρ (Expr.mkAppN (Expr.const c us) args) →
      interp m.M φ ρ (Expr.mkAppN (Expr.const c us) args) ≠ pt →
      (∀ a ∈ margs, WellDenoted adm m.M φ ρ a) →
      TeleFit m.M φ ρ (cij.type.instL cij.lparams usj) margs →
      interp m.M φ ρ (args.getD majorIdx (Expr.bvar 0)) ∈ˢ interp m.M φ ρ dM →
      interp m.M φ ρ (args.getD majorIdx (Expr.bvar 0)) = pt →
      interp m.M φ ρ (Expr.mkAppN (Expr.const cj usj) margs) = pt)
    (hX : ∀ p ∈ ridx.zip ((args.take majorIdx).drop numBefore), DefEqSem m φ Γ p.1 p.2)
    (hlaw : ∀ ρ : Nat → V, Sat adm m.M φ Γ ρ → (∀ a ∈ args, WellDenoted adm m.M φ ρ a) →
      (∀ a ∈ margs, WellDenoted adm m.M φ ρ a) →
      TeleFitV m.M φ ρ (ci.type.instL ci.lparams us)
        ((args.take majorIdx).map (interp m.M φ ρ) ++
          [appList (m.M cj (usj.map (Level.eval φ))) (margs.map (interp m.M φ ρ))]) →
      TeleFitV m.M φ ρ (cij.type.instL cij.lparams usj) (margs.map (interp m.M φ ρ)) →
      (∀ (B : Expr) (ρ' : Nat → V) (I : Name) (lsI : List Level) (rps ridx : List Expr),
        piBodyV ρ (cij.type.instL cij.lparams usj) (margs.map (interp m.M φ ρ)) = some (B, ρ') →
        B = Expr.mkAppN (.const I lsI) (rps ++ ridx) → rps.length = nP →
        ∀ p ∈ (ridx.map (interp m.M φ ρ')).zip
          (((args.take majorIdx).map (interp m.M φ ρ)).drop numBefore),
          p.1 ≠ pt → p.2 ≠ pt → p.1 = p.2) →
      appList (m.M c (us.map (Level.eval φ)))
          ((args.take majorIdx).map (interp m.M φ ρ) ++
            [appList (m.M cj (usj.map (Level.eval φ))) (margs.map (interp m.M φ ρ))]) ≠ pt →
      appList (m.M c (us.map (Level.eval φ)))
          ((args.take majorIdx).map (interp m.M φ ρ) ++
            [appList (m.M cj (usj.map (Level.eval φ))) (margs.map (interp m.M φ ρ))])
        = appList (interp m.M φ ρ rhs)
            (((args.take majorIdx).map (interp m.M φ ρ)).take numBefore ++
              (margs.map (interp m.M φ ρ)).drop nP) ∧
      WellDenoted adm m.M φ ρ rhs ∧
      SpineOk (interp m.M φ ρ rhs)
        (((args.take majorIdx).map (interp m.M φ ρ)).take numBefore ++
          (margs.map (interp m.M φ ρ)).drop nP)) :
    RedSem m φ Γ (Expr.mkAppN (Expr.const c us) args)
      (Expr.mkAppN rhs (args.take numBefore ++ margs.drop nP)) := by
  refine iota_core_sem hnB hfind hus hlen hpis hmaj hmeq hcij husj hpis' ?_ hres hshape hrps hX hlaw
  intro ρ hs hw hn
  obtain ⟨hfitxs, hwmaj0, hmajD⟩ := iota_core_major hfind hus hlen hpis hresM hw hn
  have hmargs : ∀ a ∈ margs, WellDenoted adm m.M φ ρ a := by
    intro a ha
    have hl : margs.length = tys'.length := by rw [htys', Expr.length_of_piDomains hdoms']
    obtain ⟨t, ht⟩ := List.exists_mem_zip_of_length hl a ha
    exact (hI' (a, t) ht ρ hs).1
  have hcjT := m.type_ok cj cij hcij φ ρ usj husj hadm
  have hfit' := teleFit_of_certs hs hcjT.1 hmargs hdoms' htys' hI' hD'
  subst hmeq
  refine ⟨?_, teleFit_snoc hfitxs hresM ?_, hfit'⟩
  · have hp : (cij.type.instL cij.lparams usj).hasPis margs.length = true := by
      rw [Expr.hasPis_instL]; exact hpis'
    refine WellDenoted_mkAppN_of_spineOk m.M φ ρ hadm hmargs ?_
    exact spineOk_of_teleFitV m.M φ hcjT.1 (by rw [interp_const]; exact hcjT.2.2)
      (teleFitV_of_teleFit m.M φ ρ hp hfit')
  · by_cases hm0 : interp m.M φ ρ (args.getD majorIdx (Expr.bvar 0)) = pt
    · rw [hcase ρ hs hw hn hmargs hfit' hmajD hm0, ← hm0]
      exact hmajD
    · rw [← (hmaj ρ hs hwmaj0 hm0).2]
      exact hmajD

/-- **ι with no major-slot certificate** (task #342 F3; #342 v2 §11.4
case 3: the family may be `Prop`, the motive may not).  The
constructor's telescope keeps its full-grade certificate (every
parameter and field, #349); the reduced major's slot needs none.  The
redex is not the point, so the whole unreduced spine fits the
recursor's telescope (`teleFit_of_ne_pt`) and the unreduced major lies
in its domain `dM`.  If the unreduced major is not the point, its
reduction claim gives the reduct's value.  If it is, then at this
valuation either `dM` is strict — impossible, it holds the point — or
the constructor's family `I` has a sort that evaluates to zero, and then
the reduced constructor application is the point too
(`ctorApp_eq_pt_of_sortZero`), a member of `dM`.

The disjunction `hcase` is the semantic interface: `Red.iotaProp`
supplies its right side at every valuation (the family's sort is `0`
at every valuation, a level test).  It is a corollary of
`iota_core_slot`, whose case split `Red.iotaSlot` supplies from the
environment's fibre law (strict where the family's sort is not
zero), the rule for a family that may be `Prop` at some valuations only
(`Quot.{u}`, `PUnit.{u}`).  The index comparisons are passed on in their conditional
form, as in `iota_core`; the slot does not use them. -/
theorem iota_core_prop {Γ : List Expr} {c : Name} {us : List Level} {ci : ConstInfo}
    {args : List Expr} {major : Expr} {cj : Name} {usj : List Level}
    {cij : ConstInfo} {margs : List Expr} {rhs : Expr}
    {dM bM : Expr} {doms' tys' : List Expr} {nP numBefore majorIdx : Nat}
    {residual : Expr} {I : Name} {lsI : List Level} {rps ridx : List Expr}
    {Ii : ConstInfo} {u : Level}
    (hnB : numBefore ≤ majorIdx)
    (hfind : env.find? c = some ci)
    (hus : us.length = ci.lparams.length)
    (hlen : args.length = majorIdx + 1)
    (hpis : ci.type.hasPis (majorIdx + 1) = true)
    (hmaj : RedSem m φ Γ (args.getD majorIdx (Expr.bvar 0)) major)
    (hmeq : major = Expr.mkAppN (Expr.const cj usj) margs)
    (hcij : env.find? cj = some cij)
    (husj : usj.length = cij.lparams.length) (hadm : adm cj (usj.map (Level.eval φ)))
    (hpis' : cij.type.hasPis margs.length = true)
    (hresM : Expr.piResidual (ci.type.instL ci.lparams us) (args.take majorIdx) = some (.pi dM bM))
    (hdoms' : Expr.piDomains (cij.type.instL cij.lparams usj) margs = some doms')
    (htys' : tys'.length = doms'.length)
    (hI' : ∀ p ∈ margs.zip tys', InferSem m φ Γ p.1 p.2)
    (hD' : ∀ p ∈ tys'.zip doms', SubTySem m φ Γ p.1 p.2)
    (hres : Expr.piResidual (cij.type.instL cij.lparams usj) margs = some residual)
    (hshape : residual = Expr.mkAppN (Expr.const I lsI) (rps ++ ridx))
    (hrps : rps.length = nP)
    (hI : env.find? I = some Ii) (hlsI : lsI.length = Ii.lparams.length)
    (hpisI : Ii.type.hasPis (rps ++ ridx).length = true)
    (hsort : Expr.piResidual (Ii.type.instL Ii.lparams lsI) (rps ++ ridx) = some (.sort u))
    (hcase : ∀ ρ : Nat → V, Sat adm m.M φ Γ ρ → (∀ a ∈ args, WellDenoted adm m.M φ ρ a) →
      Strict (interp m.M φ ρ dM) ∨ Level.eval φ u = 0)
    (hX : ∀ p ∈ ridx.zip ((args.take majorIdx).drop numBefore), DefEqSem m φ Γ p.1 p.2)
    (hlaw : ∀ ρ : Nat → V, Sat adm m.M φ Γ ρ → (∀ a ∈ args, WellDenoted adm m.M φ ρ a) →
      (∀ a ∈ margs, WellDenoted adm m.M φ ρ a) →
      TeleFitV m.M φ ρ (ci.type.instL ci.lparams us)
        ((args.take majorIdx).map (interp m.M φ ρ) ++
          [appList (m.M cj (usj.map (Level.eval φ))) (margs.map (interp m.M φ ρ))]) →
      TeleFitV m.M φ ρ (cij.type.instL cij.lparams usj) (margs.map (interp m.M φ ρ)) →
      (∀ (B : Expr) (ρ' : Nat → V) (I : Name) (lsI : List Level) (rps ridx : List Expr),
        piBodyV ρ (cij.type.instL cij.lparams usj) (margs.map (interp m.M φ ρ)) = some (B, ρ') →
        B = Expr.mkAppN (.const I lsI) (rps ++ ridx) → rps.length = nP →
        ∀ p ∈ (ridx.map (interp m.M φ ρ')).zip
          (((args.take majorIdx).map (interp m.M φ ρ)).drop numBefore),
          p.1 ≠ pt → p.2 ≠ pt → p.1 = p.2) →
      appList (m.M c (us.map (Level.eval φ)))
          ((args.take majorIdx).map (interp m.M φ ρ) ++
            [appList (m.M cj (usj.map (Level.eval φ))) (margs.map (interp m.M φ ρ))]) ≠ pt →
      appList (m.M c (us.map (Level.eval φ)))
          ((args.take majorIdx).map (interp m.M φ ρ) ++
            [appList (m.M cj (usj.map (Level.eval φ))) (margs.map (interp m.M φ ρ))])
        = appList (interp m.M φ ρ rhs)
            (((args.take majorIdx).map (interp m.M φ ρ)).take numBefore ++
              (margs.map (interp m.M φ ρ)).drop nP) ∧
      WellDenoted adm m.M φ ρ rhs ∧
      SpineOk (interp m.M φ ρ rhs)
        (((args.take majorIdx).map (interp m.M φ ρ)).take numBefore ++
          (margs.map (interp m.M φ ρ)).drop nP)) :
    RedSem m φ Γ (Expr.mkAppN (Expr.const c us) args)
      (Expr.mkAppN rhs (args.take numBefore ++ margs.drop nP)) := by
  refine iota_core_slot hnB hfind hus hlen hpis hmaj hmeq hcij husj hadm hpis' hresM
    hdoms' htys' hI' hD' hres hshape hrps ?_ hX hlaw
  intro ρ hs hw _ hmargs hfit' hmem h0
  rcases hcase ρ hs (WellDenoted_mkAppN m.M φ hw).2 with hstr | hz
  · exact absurd h0 (ne_pt_of_mem_strict hstr hmem)
  · subst hshape
    exact ctorApp_eq_pt_of_sortZero hcij husj hadm hmargs hfit' hres hI hlsI hpisI hsort hz

/-- Recover the argument fit of a stored constant by following its application
chain. Membership in each successive function space suffices for the walk. -/
theorem iota_rules_const_fit {ρ : Nat → V} {c : Name} {ls : List Level}
    {ci : ConstInfo} {xs : List Expr} (hc : env.find? c = some ci)
    (hl : ls.length = ci.lparams.length) (hp : ci.type.hasPis xs.length = true)
    (hw : WellDenoted adm m.M φ ρ (Expr.mkAppN (.const c ls) xs))
    (hn : interp m.M φ ρ (Expr.mkAppN (.const c ls) xs) ≠ pt) :
    TeleFit m.M φ ρ (ci.type.instL ci.lparams ls) xs := by
  have hadm := (WellDenoted_mkAppN m.M φ hw).1
  have hf : interp m.M φ ρ (.const c ls) ∈ˢ interp m.M φ ρ (ci.type.instL ci.lparams ls) :=
    (m.type_ok c ci hc φ ρ ls hl hadm).2.2
  have hpis : (ci.type.instL ci.lparams ls).hasPis xs.length = true := by
    rw [Expr.hasPis_instL]; exact hp
  clear hp
  generalize Expr.const c ls = f at hw hn hf
  generalize ci.type.instL ci.lparams ls = T at hf hpis ⊢
  induction xs generalizing f T with
  | nil => exact trivial
  | cons a xs ih =>
    cases T with
    | pi A B =>
      rw [Expr.mkAppN_cons] at hw hn
      have hstep := (WellDenoted_mkAppN m.M φ hw).1
      rw [WellDenoted_app] at hstep
      have hne : interp m.M φ ρ f ≠ pt := by
        intro he
        apply hn
        rw [interp_mkAppN_appList, interp_app, he, app_pt, appList_pt_sound]
      rw [interp_pi] at hf
      have ha := hstep.2.2.mem (mem_piSet_of_mem_piV hf hne)
      refine ⟨ha, ih (.app f a) hw hn (B.inst a) ?_ (Expr.hasPis_inst a B 0 _ (by simpa using hpis))⟩
      rw [interp_app, interp_inst0]
      exact app_mem_piV hf ha
    | _ => simp [Expr.hasPis] at hpis

/-- **A well-denoted family application that is not the point has the
fibre its stored sort says** (task #342 F1): its arguments fit the
former's telescope (`teleFit_of_ne_pt`), so the environment's fibre law
(`EnvModel.ind_fib`) applies. -/
theorem app_fib {ρ : Nat → V} {I : Name} {ls : List Level} {zs : List Expr} {ci : ConstInfo}
    {nP nI : Nat} {cs : List Name} {S : IndSpec}
    (hI : env.find? I = some ci) (hk : ci.kind = .induct nP nI cs S)
    (hls : ls.length = ci.lparams.length) (hz : zs.length = nP + nI)
    (hpisI : ci.type.hasPis (nP + nI) = true)
    (hw : WellDenoted adm m.M φ ρ (Expr.mkAppN (Expr.const I ls) zs))
    (hne : interp m.M φ ρ (Expr.mkAppN (Expr.const I ls) zs) ≠ pt) :
    Fib (Level.eval φ (S.sort.subst ci.lparams ls) == 0)
      (interp m.M φ ρ (Expr.mkAppN (Expr.const I ls) zs)) := by
  have hadm := (WellDenoted_mkAppN m.M φ hw).1
  have hp : (ci.type.instL ci.lparams ls).hasPis zs.length = true := by
    rw [Expr.hasPis_instL, hz]; exact hpisI
  have hfit := iota_rules_const_fit hI hls (by rw [hz]; exact hpisI) hw hne
  have hfib := m.ind_fib I ci nP nI cs S hI hk φ ρ ls _ hls hadm (by simp [hz])
    (teleFitV_of_teleFit m.M φ ρ hp hfit)
  rw [interp_mkAppN_appList, interp_const]
  exact hfib

/-- **The major's domain has the fibre its family's sort says** (task
#342 F1): where the domain the recursor's telescope leaves for the
major is a stored inductive family at its parameters and indices, at
every valuation where the redex is well-denoted and not the point.  The
redex not being the point puts the spine before the major in the
recursor's telescope (`teleFit_of_ne_pt`), so the domain is well-denoted
and a type, hence not the point (`app_fib`). -/
theorem dom_fib {Γ : List Expr} {c : Name} {us : List Level} {ci : ConstInfo}
    {args : List Expr} {majorIdx : Nat} {dM bM : Expr}
    {I₀ : Name} {ls₀ : List Level} {dargs : List Expr} {ci₀ : ConstInfo}
    {nP₀ nI₀ : Nat} {cs₀ : List Name} {S₀ : IndSpec}
    (hfind : env.find? c = some ci)
    (hus : us.length = ci.lparams.length)
    (hlen : args.length = majorIdx + 1)
    (hpis : ci.type.hasPis (majorIdx + 1) = true)
    (hresM : Expr.piResidual (ci.type.instL ci.lparams us) (args.take majorIdx) = some (.pi dM bM))
    (hdM : dM = Expr.mkAppN (Expr.const I₀ ls₀) dargs)
    (hI₀ : env.find? I₀ = some ci₀) (hk₀ : ci₀.kind = .induct nP₀ nI₀ cs₀ S₀)
    (hls₀ : ls₀.length = ci₀.lparams.length) (hd₀ : dargs.length = nP₀ + nI₀)
    (hpis₀ : ci₀.type.hasPis (nP₀ + nI₀) = true) :
    ∀ ρ : Nat → V, Sat adm m.M φ Γ ρ →
      WellDenoted adm m.M φ ρ (Expr.mkAppN (Expr.const c us) args) →
      interp m.M φ ρ (Expr.mkAppN (Expr.const c us) args) ≠ pt →
      Fib (Level.eval φ (S₀.sort.subst ci₀.lparams ls₀) == 0) (interp m.M φ ρ dM) := by
  intro ρ _ hw hn
  obtain ⟨hadm, hargs⟩ := WellDenoted_mkAppN m.M φ hw
  have hsplit := List.take_append_getD (Expr.bvar 0) args _ hlen
  have hwxs : ∀ a ∈ args.take majorIdx, WellDenoted adm m.M φ ρ a :=
    fun a ha => hargs a (List.mem_of_mem_take ha)
  have hwT := (m.type_ok c ci hfind φ ρ us hus hadm).1
  -- the recursor's fit up to the major, from the redex not being the point
  have hfitxs : TeleFit m.M φ ρ (ci.type.instL ci.lparams us) (args.take majorIdx) := by
    have hsub : Expr.mkAppN (Expr.const c us) args =
        .app (Expr.mkAppN (Expr.const c us) (args.take majorIdx))
          (args.getD majorIdx (Expr.bvar 0)) := by
      conv => lhs; rw [hsplit]
      rw [Expr.mkAppN_append]; rfl
    have hw' := hsub ▸ hw
    have hn' := hsub ▸ hn
    rw [WellDenoted_app] at hw'
    refine iota_rules_const_fit hfind hus ?_ hw'.1 (fn_ne_pt hn')
    exact Expr.hasPis_of_succ _ _ (by
      have : (args.take majorIdx).length = majorIdx := by simp [hlen]
      rw [this]; exact hpis)
  -- the major's domain is well-denoted and a type
  have hwR := WellDenoted_piResidual hwT hwxs hfitxs hresM
  rw [WellDenoted_pi] at hwR
  obtain ⟨hwD, hTyD, -, -⟩ := hwR
  subst hdM
  exact app_fib hI₀ hk₀ hls₀ hd₀ hpis₀ hwD (IsTy_of_mem_typeU hTyD).ne_pt

/-- **The major's domain is strict at a never-`Prop` family** (task
#342 F1): `dom_fib` where the family's stored sort is `≥ 1` at every
valuation (one oracle test). -/
theorem strict_dom [LevelOracle] {Γ : List Expr} {c : Name} {us : List Level} {ci : ConstInfo}
    {args : List Expr} {majorIdx : Nat} {dM bM : Expr}
    {I₀ : Name} {ls₀ : List Level} {dargs : List Expr} {ci₀ : ConstInfo}
    {nP₀ nI₀ : Nat} {cs₀ : List Name} {S₀ : IndSpec}
    (hfind : env.find? c = some ci)
    (hus : us.length = ci.lparams.length)
    (hlen : args.length = majorIdx + 1)
    (hpis : ci.type.hasPis (majorIdx + 1) = true)
    (hresM : Expr.piResidual (ci.type.instL ci.lparams us) (args.take majorIdx) = some (.pi dM bM))
    (hdM : dM = Expr.mkAppN (Expr.const I₀ ls₀) dargs)
    (hI₀ : env.find? I₀ = some ci₀) (hk₀ : ci₀.kind = .induct nP₀ nI₀ cs₀ S₀)
    (hls₀ : ls₀.length = ci₀.lparams.length) (hd₀ : dargs.length = nP₀ + nI₀)
    (hpis₀ : ci₀.type.hasPis (nP₀ + nI₀) = true)
    (hlvl : LevelOracle.le (.succ .zero) (S₀.sort.subst ci₀.lparams ls₀) = true) :
    ∀ ρ : Nat → V, Sat adm m.M φ Γ ρ →
      WellDenoted adm m.M φ ρ (Expr.mkAppN (Expr.const c us) args) →
      interp m.M φ ρ (Expr.mkAppN (Expr.const c us) args) ≠ pt →
      Strict (interp m.M φ ρ dM) := by
  intro ρ hs hw hn
  have hfib := dom_fib hfind hus hlen hpis hresM hdM hI₀ hk₀ hls₀ hd₀ hpis₀ ρ hs hw hn
  have hne : Level.eval φ (S₀.sort.subst ci₀.lparams ls₀) ≠ 0 := by
    have := (LevelOracle.le_iff _ _).mp hlvl φ
    simp only [Level.eval_succ, Level.eval_zero] at this
    omega
  rwa [show (Level.eval φ (S₀.sort.subst ci₀.lparams ls₀) == 0) = false by simpa using hne] at hfib

/-- **The slot case of `iota_core_slot`, from the environment's slot
law** (task #342 F2): the redex is not the point, so the whole spine
fits the recursor's telescope (`teleFit_of_ne_pt`); where the major is
the point, `RecRuleSlotLaw` makes the recursor's application — the
redex, which is not the point — or the constructor the point.  No
premise relates the major's domain to the constructor's family: on the
generated recursors that link is the installer's (`IndSpec.rec_rule_slot`,
`rec_rule_slotN`, `rec_rule_slot1N`). -/
theorem slot_of_law {Γ : List Expr} {c : Name} {us : List Level} {ci : ConstInfo}
    {args : List Expr} {majorIdx : Nat} {dM : Expr} {rl : RecRule}
    {usj : List Level} {cij : ConstInfo} {margs : List Expr}
    (hfind : env.find? c = some ci)
    (hus : us.length = ci.lparams.length)
    (hlen : args.length = majorIdx + 1)
    (hpis : ci.type.hasPis (majorIdx + 1) = true)
    (husj : usj.length = cij.lparams.length) (hadm : adm rl.ctor (usj.map (Level.eval φ)))
    (hlaw : RecRuleSlotLaw adm m.M c ci majorIdx rl cij)
    (hlv : rl.inst = none →
      usj.map (Level.eval φ) = (us.drop (us.length - usj.length)).map (Level.eval φ)) :
    ∀ ρ : Nat → V, Sat adm m.M φ Γ ρ →
      WellDenoted adm m.M φ ρ (Expr.mkAppN (Expr.const c us) args) →
      interp m.M φ ρ (Expr.mkAppN (Expr.const c us) args) ≠ pt →
      (∀ a ∈ margs, WellDenoted adm m.M φ ρ a) →
      TeleFit m.M φ ρ (cij.type.instL cij.lparams usj) margs →
      interp m.M φ ρ (args.getD majorIdx (Expr.bvar 0)) ∈ˢ interp m.M φ ρ dM →
      interp m.M φ ρ (args.getD majorIdx (Expr.bvar 0)) = pt →
      interp m.M φ ρ (Expr.mkAppN (Expr.const rl.ctor usj) margs) = pt := by
  intro ρ _ hw hn _ _ _ h0
  have hadmc := (WellDenoted_mkAppN m.M φ hw).1
  have hp : (ci.type.instL ci.lparams us).hasPis args.length = true := by
    rw [Expr.hasPis_instL, hlen]; exact hpis
  have hfitV := teleFitV_of_teleFit m.M φ ρ hp
    (iota_rules_const_fit hfind hus (by rw [hlen]; exact hpis) hw hn)
  have hsplit := List.take_append_getD (Expr.bvar 0) args _ hlen
  have hvals : args.map (interp m.M φ ρ) = (args.take majorIdx).map (interp m.M φ ρ) ++ [pt] := by
    conv => lhs; rw [hsplit]
    rw [List.map_append, List.map_singleton, h0]
  rw [hvals] at hfitV
  have hv : interp m.M φ ρ (Expr.mkAppN (Expr.const c us) args)
      = appList (m.M c (us.map (Level.eval φ))) ((args.take majorIdx).map (interp m.M φ ρ) ++ [pt]) := by
    rw [interp_mkAppN_appList, interp_const, hvals]
  rcases hlaw φ ρ us usj _ (margs.map (interp m.M φ ρ)) hus husj hadmc hadm
      (by simp [hlen]) hfitV hlv with h | h
  · exact absurd (hv.trans h) hn
  · rw [interp_mkAppN_appList, interp_const]; exact h

/-- **ι by K, with no certificate at all** (task #349).  Given the K
law (`RecRuleLawK`), a K redex reduces to the right-hand side applied
to the recursor's parameters, motives and minors, with no major-slot
certificate, no constructor certificate, no parameter or index
comparison, and no reduction of the major: the redex is not the point,
so the whole spine — the major included — fits the recursor's
telescope (`teleFit_of_ne_pt`), which is all the law asks; the reduct
does not mention the major.  The checker's K type check (the
fabricated constructor's type against the major's) decides whether the
step is taken, as in Lean's kernel, and no claim consumes it. -/
theorem iotaK_core_sem {Γ : List Expr} {c : Name} {us : List Level} {ci : ConstInfo}
    {args : List Expr} {rl : RecRule} {numBefore majorIdx : Nat}
    (hfind : env.find? c = some ci)
    (hus : us.length = ci.lparams.length)
    (hlen : args.length = majorIdx + 1)
    (hpis : ci.type.hasPis (majorIdx + 1) = true)
    (hlaw : RecRuleLawK adm m.M c ci numBefore majorIdx rl) :
    RedSem m φ Γ (Expr.mkAppN (Expr.const c us) args)
      (Expr.mkAppN (rl.rhs.instL ci.lparams us) (args.take numBefore)) := by
  intro ρ _ hw hn
  obtain ⟨hadm, hargs⟩ := WellDenoted_mkAppN m.M φ hw
  have hp : (ci.type.instL ci.lparams us).hasPis args.length = true := by
    rw [Expr.hasPis_instL, hlen]; exact hpis
  have hfit := iota_rules_const_fit hfind hus (by rw [hlen]; exact hpis) hw hn
  have hfitV := teleFitV_of_teleFit m.M φ ρ hp hfit
  have hv : interp m.M φ ρ (Expr.mkAppN (Expr.const c us) args)
      = appList (m.M c (us.map (Level.eval φ))) (args.map (interp m.M φ ρ)) := by
    rw [interp_mkAppN_appList, interp_const]
  obtain ⟨heq, hwr, hsp⟩ :=
    hlaw φ ρ us (args.map (interp m.M φ ρ)) hus hadm (by simp [hlen]) hfitV (hv ▸ hn)
  have hvals : (args.take numBefore).map (interp m.M φ ρ)
      = (args.map (interp m.M φ ρ)).take numBefore := List.map_take ..
  refine ⟨WellDenoted_mkAppN_of_spineOk m.M φ ρ hwr
    (fun a ha => hargs a (List.mem_of_mem_take ha)) (by rw [hvals]; exact hsp), ?_⟩
  rw [hv, heq, interp_mkAppN_appList, hvals]

/-- Read a constructor certificate at a satisfying environment. Each
inferred argument belongs to its slot by inclusion, and is well-denoted
even when the constructor application denotes the point. -/
theorem iota_rules_fields {Γ : List Expr} {ρ : Nat → V} {cj : Name}
    {usj : List Level} {cij : ConstInfo} {margs tys doms : List Expr}
    (hs : Sat adm m.M φ Γ ρ) (hcij : env.find? cj = some cij)
    (husj : usj.length = cij.lparams.length) (hadm : adm cj (usj.map (Level.eval φ)))
    (hdoms : Expr.piDomains (cij.type.instL cij.lparams usj) margs = some doms)
    (hlen : tys.length = doms.length)
    (hI : ∀ p ∈ margs.zip tys, InferSem m φ Γ p.1 p.2)
    (hD : ∀ p ∈ tys.zip doms, SubTySem m φ Γ p.1 p.2) :
    adm cj (usj.map (Level.eval φ)) ∧
    (∀ a ∈ margs, WellDenoted adm m.M φ ρ a) ∧
    TeleFit m.M φ ρ (cij.type.instL cij.lparams usj) margs := by
  refine ⟨hadm, ?_⟩
  have hT := (m.type_ok cj cij hcij φ ρ usj husj hadm).1
  generalize cij.type.instL cij.lparams usj = T at hT hdoms ⊢
  induction margs generalizing T tys doms with
  | nil => exact ⟨by simp, trivial⟩
  | cons a as ih =>
    cases T with
    | pi A B =>
      simp only [Expr.piDomains, Option.map_eq_some_iff] at hdoms
      obtain ⟨ds, hds, rfl⟩ := hdoms
      cases tys with
      | nil => simp at hlen
      | cons ta ts =>
        rw [WellDenoted_pi] at hT
        obtain ⟨hwa, hwta, hty, ha⟩ := hI (a, ta) (by simp) ρ hs
        have hmem := hD (ta, A) (by simp) ρ hs hwta hT.1 hty (IsTy_of_mem_typeU hT.2.1) _ ha
        have hB := (WellDenoted_inst0 adm m.M φ hwa).mpr (hT.2.2.1 _ hmem)
        obtain ⟨hargs, hfit⟩ := ih (tys := ts) (doms := ds) (T := B.inst a) (hdoms := hds)
          (by simpa using hlen)
          (fun p hp => hI p (List.mem_cons_of_mem _ hp))
          (fun p hp => hD p (List.mem_cons_of_mem _ hp)) hB
        refine ⟨?_, hmem, hfit⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hwa
        · exact hargs b hb
    | _ => simp [Expr.piDomains] at hdoms

/-- Apply a plain recursor rule by splitting on the unreduced major.
Only the point case needs external evidence about the fields. In that
case the slot law identifies the constructor value. Otherwise the major
reduction itself gives both the value and the constructor application. -/
theorem iota_rules_apply [LevelOracle] {Γ : List Expr} {c : Name} {us : List Level} {ci : ConstInfo}
    {numParams numMotives numMinors numIndices : Nat} {rules : List RecRule}
    {args : List Expr} {major : Expr} {cj : Name} {usj : List Level}
    {cij : ConstInfo} {margs : List Expr} {rl : RecRule}
    {dM bM : Expr} {numBefore majorIdx : Nat}
    {residual : Expr} {I : Name} {lsI : List Level} {rps ridx : List Expr}
    (hnB : numBefore = numParams + numMotives + numMinors)
    (hmI : majorIdx = numParams + numMotives + numMinors + numIndices)
    (hfind : env.find? c = some ci)
    (hkind : ci.kind = .recursor numParams numMotives numMinors numIndices rules)
    (hus : us.length = ci.lparams.length)
    (hlen : args.length = majorIdx + 1)
    (hpis : ci.type.hasPis (majorIdx + 1) = true)
    (hmaj : RedSem m φ Γ (args.getD majorIdx (Expr.bvar 0)) major)
    (hmeq : major = Expr.mkAppN (Expr.const cj usj) margs)
    (hrl : rl ∈ rules) (hctor : rl.ctor = cj) (hinst : rl.inst = none)
    (hcij : env.find? cj = some cij)
    (husj : usj.length = cij.lparams.length)
    (hmlen : margs.length = numParams + rl.nfields)
    (hpis' : cij.type.hasPis (numParams + rl.nfields) = true)
    (hresM : Expr.piResidual (ci.type.instL ci.lparams us) (args.take majorIdx) = some (.pi dM bM))
    (hpoint : ∀ ρ : Nat → V, Sat adm m.M φ Γ ρ →
      WellDenoted adm m.M φ ρ (Expr.mkAppN (Expr.const c us) args) →
      interp m.M φ ρ (Expr.mkAppN (Expr.const c us) args) ≠ pt →
      interp m.M φ ρ (args.getD majorIdx (Expr.bvar 0)) ∈ˢ interp m.M φ ρ dM →
      interp m.M φ ρ (args.getD majorIdx (Expr.bvar 0)) = pt →
      adm cj (usj.map (Level.eval φ)) ∧
      (∀ a ∈ margs, WellDenoted adm m.M φ ρ a) ∧
      TeleFit m.M φ ρ (cij.type.instL cij.lparams usj) margs)
    (hlv : Level.eqList usj (us.drop (us.length - usj.length)) = true)
    (hP : ∀ p ∈ (margs.take numParams).zip (args.take numParams), DefEqSem m φ Γ p.1 p.2)
    (hres : Expr.piResidual (cij.type.instL cij.lparams usj) margs = some residual)
    (hshape : residual = Expr.mkAppN (Expr.const I lsI) (rps ++ ridx))
    (hrps : rps.length = numParams)
    (hX : ∀ p ∈ ridx.zip ((args.take majorIdx).drop numBefore), DefEqSem m φ Γ p.1 p.2) :
    RedSem m φ Γ (Expr.mkAppN (Expr.const c us) args)
      (Expr.mkAppN (rl.rhs.instL ci.lparams us) (args.take numBefore ++ margs.drop numParams)) := by
  subst hctor hmeq
  intro ρ hs hw hn
  obtain ⟨hadmc, hargs⟩ := WellDenoted_mkAppN m.M φ hw
  have hsplit := List.take_append_getD (Expr.bvar 0) args _ hlen
  have hfit := iota_rules_const_fit hfind hus (by rw [hlen]; exact hpis) hw hn
  have hp : (ci.type.instL ci.lparams us).hasPis args.length = true := by
    rw [Expr.hasPis_instL, hlen]; exact hpis
  have hfitV := teleFitV_of_teleFit m.M φ ρ hp hfit
  rw [hsplit] at hfit
  have hmem := teleFit_snoc_mem hfit hresM
  have hp' : cij.type.hasPis margs.length = true := by rw [hmlen]; exact hpis'
  have hmajor :
      adm rl.ctor (usj.map (Level.eval φ)) ∧
      (∀ a ∈ margs, WellDenoted adm m.M φ ρ a) ∧
      TeleFit m.M φ ρ (cij.type.instL cij.lparams usj) margs ∧
      interp m.M φ ρ (args.getD majorIdx (Expr.bvar 0)) =
        interp m.M φ ρ (Expr.mkAppN (.const rl.ctor usj) margs) := by
    by_cases h0 : interp m.M φ ρ (args.getD majorIdx (Expr.bvar 0)) = pt
    · obtain ⟨hadm, hmargs, hfit'⟩ := hpoint ρ hs hw hn hmem h0
      have hlaw := m.rec_rules_slot c ci numParams numMotives numMinors numIndices rules
        hfind hkind rl hrl cij hcij
      rw [← hmI] at hlaw
      have he := slot_of_law hfind hus hlen hpis husj hadm hlaw
        (fun _ => (Level.eqList_iff _ _).mp hlv φ) ρ hs hw hn hmargs hfit' hmem h0
      exact ⟨hadm, hmargs, hfit', h0.trans he.symm⟩
    · have hwmaj : WellDenoted adm m.M φ ρ (args.getD majorIdx (Expr.bvar 0)) := by
        rw [hsplit] at hargs
        exact hargs _ (by simp)
      obtain ⟨hwctor, he⟩ := hmaj ρ hs hwmaj h0
      obtain ⟨hadm, hmargs⟩ := WellDenoted_mkAppN m.M φ hwctor
      exact ⟨hadm, hmargs, iota_rules_const_fit hcij husj hp' hwctor (he ▸ h0), he⟩
  obtain ⟨hadm, hmargs, hfit', hemaj⟩ := hmajor
  have hfitV' := teleFitV_of_teleFit m.M φ ρ (by rw [Expr.hasPis_instL]; exact hp') hfit'
  have hvals : args.map (interp m.M φ ρ) =
      (args.take majorIdx).map (interp m.M φ ρ) ++
        [appList (m.M rl.ctor (usj.map (Level.eval φ))) (margs.map (interp m.M φ ρ))] := by
    conv => lhs; rw [hsplit]
    rw [List.map_append, List.map_singleton, hemaj, interp_mkAppN_appList, interp_const]
  rw [hvals] at hfitV
  have hv := interp_mkAppN_appList m.M φ ρ (Expr.const c us) args
  rw [interp_const, hvals] at hv
  have hwxs : ∀ a ∈ args.take majorIdx, WellDenoted adm m.M φ ρ a :=
    fun a ha => hargs a (List.mem_of_mem_take ha)
  -- the index comparisons, in their conditional form
  have hwres : WellDenoted adm m.M φ ρ residual :=
    WellDenoted_piResidual (m.type_ok _ cij hcij φ ρ usj husj hadm).1 hmargs hfit' hres
  rw [hshape] at hwres
  obtain ⟨-, hwridx⟩ := WellDenoted_mkAppN m.M φ hwres
  have hX' : ∀ (B : Expr) (ρ' : Nat → V) (I' : Name) (lsI' : List Level) (rps' ridx' : List Expr),
      piBodyV ρ (cij.type.instL cij.lparams usj) (margs.map (interp m.M φ ρ)) = some (B, ρ') →
      B = Expr.mkAppN (.const I' lsI') (rps' ++ ridx') → rps'.length = numParams →
      ∀ p ∈ (ridx'.map (interp m.M φ ρ')).zip
        (((args.take majorIdx).map (interp m.M φ ρ)).drop numBefore),
        p.1 ≠ pt → p.2 ≠ pt → p.1 = p.2 := by
    intro B ρ' I' lsI' rps' ridx' hB hBs hrps'
    have hRB := piResidual_of_piBodyV m.M φ ρ hres hB
    rw [hshape, hBs, Expr.instChain_mkAppN, Expr.instChain_const] at hRB
    obtain ⟨-, -, hargs_eq⟩ := Expr.mkAppN_const_inj hRB
    rw [List.map_append] at hargs_eq
    have hridx : ridx = ridx'.map (Expr.instChain · margs) :=
      List.append_inj_right hargs_eq (by simp [hrps, hrps'])
    rw [piBodyV_env hB]
    have hmap : ridx'.map (interp m.M φ (consList (margs.map (interp m.M φ ρ)).reverse ρ))
        = ridx.map (interp m.M φ ρ) := by
      rw [hridx, List.map_map]
      apply List.map_congr_left
      intro r _
      simp [Function.comp, interp_instChain]
    rw [hmap, ← List.map_drop]
    exact cmp_vals hs (fun a ha => hwridx a (List.mem_append_right _ ha))
      (fun a ha => hwxs a (List.mem_of_mem_drop ha)) hX
  have hP' : ∀ p ∈ ((margs.map (interp m.M φ ρ)).take numParams).zip
      (((args.take majorIdx).map (interp m.M φ ρ)).take numParams),
      p.1 ≠ pt → p.2 ≠ pt → p.1 = p.2 := by
    rw [← List.map_take, ← List.map_take, List.take_take, Nat.min_eq_left (by omega)]
    exact cmp_vals hs (fun a ha => hmargs a (List.mem_of_mem_take ha))
      (fun a ha => hargs a (List.mem_of_mem_take ha)) hP
  have hlaw := m.rec_rules c ci numParams numMotives numMinors numIndices rules
    hfind hkind rl hrl hinst cij hcij
  rw [← hmI, ← hnB] at hlaw
  obtain ⟨heq, hwrhs, hspine⟩ := hlaw φ ρ us usj _ _ hus husj hadmc hadm
    (by simp [hlen]) (by simp [hmlen]) hfitV hfitV'
    ((Level.eqList_iff _ _).mp hlv φ) hP' hX' (hv ▸ hn)
  have hrhs : (args.take numBefore ++ margs.drop numParams).map (interp m.M φ ρ)
      = ((args.take majorIdx).map (interp m.M φ ρ)).take numBefore
        ++ (margs.map (interp m.M φ ρ)).drop numParams := by
    rw [List.map_append, ← List.map_take, ← List.map_drop, List.take_take,
      Nat.min_eq_left (by omega)]
  refine ⟨?_, ?_⟩
  · apply WellDenoted_mkAppN_of_spineOk m.M φ ρ hwrhs
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hargs a (List.mem_of_mem_take ha)
      · exact hmargs a (List.mem_of_mem_drop ha)
    · rw [hrhs]; exact hspine
  · rw [hv, interp_mkAppN_appList, hrhs]
    exact heq

/-- **ι**: `iota_core` with the environment's `RecRuleLaw`;
the parameter comparisons are passed on in their conditional form. -/
theorem iota_sound [LevelOracle] {Γ : List Expr} {c : Name} {us : List Level} {ci : ConstInfo}
    {numParams numMotives numMinors numIndices : Nat} {rules : List RecRule}
    {args : List Expr} {major : Expr} {cj : Name} {usj : List Level}
    {cij : ConstInfo} {margs : List Expr} {rl : RecRule}
    {dM bM tM : Expr} {doms' tys' : List Expr} {numBefore majorIdx : Nat}
    {residual : Expr} {I : Name} {lsI : List Level} {rps ridx : List Expr}
    (hnB : numBefore = numParams + numMotives + numMinors)
    (hmI : majorIdx = numParams + numMotives + numMinors + numIndices)
    (hfind : env.find? c = some ci)
    (hkind : ci.kind = .recursor numParams numMotives numMinors numIndices rules)
    (hus : us.length = ci.lparams.length)
    (hlen : args.length = majorIdx + 1)
    (hpis : ci.type.hasPis (majorIdx + 1) = true)
    (hmaj : RedSem m φ Γ (args.getD majorIdx (Expr.bvar 0)) major)
    (hmeq : major = Expr.mkAppN (Expr.const cj usj) margs)
    (hrl : rl ∈ rules) (hctor : rl.ctor = cj) (hinst : rl.inst = none)
    (hcij : env.find? cj = some cij)
    (husj : usj.length = cij.lparams.length)
    (hmlen : margs.length = numParams + rl.nfields)
    (hpis' : cij.type.hasPis (numParams + rl.nfields) = true)
    (hresM : Expr.piResidual (ci.type.instL ci.lparams us) (args.take majorIdx) = some (.pi dM bM))
    (hIM : InferSem m φ Γ major tM) (hDM : SubTySem m φ Γ tM dM)
    (hdoms' : Expr.piDomains (cij.type.instL cij.lparams usj) margs = some doms')
    (htys' : tys'.length = doms'.length)
    (hI' : ∀ p ∈ margs.zip tys', InferSem m φ Γ p.1 p.2)
    (hD' : ∀ p ∈ tys'.zip doms', SubTySem m φ Γ p.1 p.2)
    (hlv : Level.eqList usj (us.drop (us.length - usj.length)) = true)
    (hP : ∀ p ∈ (margs.take numParams).zip (args.take numParams), DefEqSem m φ Γ p.1 p.2)
    (hres : Expr.piResidual (cij.type.instL cij.lparams usj) margs = some residual)
    (hshape : residual = Expr.mkAppN (Expr.const I lsI) (rps ++ ridx))
    (hrps : rps.length = numParams)
    (hX : ∀ p ∈ ridx.zip ((args.take majorIdx).drop numBefore), DefEqSem m φ Γ p.1 p.2) :
    RedSem m φ Γ (Expr.mkAppN (Expr.const c us) args)
      (Expr.mkAppN (rl.rhs.instL ci.lparams us) (args.take numBefore ++ margs.drop numParams)) := by
  -- The slot law handles point majors. Inference supplies constructor admission.
  refine iota_rules_apply hnB hmI hfind hkind hus hlen hpis hmaj hmeq hrl hctor hinst hcij
    husj hmlen hpis' hresM ?_ hlv hP hres hshape hrps hX
  intro ρ hs _ _ _ _
  have hwmajor := (hIM ρ hs).1
  rw [hmeq] at hwmajor
  have hadm := (WellDenoted_mkAppN m.M φ hwmajor).1
  exact iota_rules_fields hs hcij husj hadm hdoms' htys' hI' hD'

/-- **ι on a family in `Prop`** (`Red.iotaProp`): `iota_core_prop` with
the environment's `RecRuleLaw`; the oracle's `u = 0` is the right side
of its case split at every valuation. -/
theorem iotaProp_sound [LevelOracle] {Γ : List Expr} {c : Name} {us : List Level} {ci : ConstInfo}
    {numParams numMotives numMinors numIndices : Nat} {rules : List RecRule}
    {args : List Expr} {major : Expr} {cj : Name} {usj : List Level}
    {cij : ConstInfo} {margs : List Expr} {rl : RecRule}
    {dM bM : Expr} {doms' tys' : List Expr} {numBefore majorIdx : Nat}
    {residual : Expr} {I : Name} {lsI : List Level} {rps ridx : List Expr}
    {Ii : ConstInfo} {u : Level}
    (hnB : numBefore = numParams + numMotives + numMinors)
    (hmI : majorIdx = numParams + numMotives + numMinors + numIndices)
    (hfind : env.find? c = some ci)
    (hkind : ci.kind = .recursor numParams numMotives numMinors numIndices rules)
    (hus : us.length = ci.lparams.length)
    (hlen : args.length = majorIdx + 1)
    (hpis : ci.type.hasPis (majorIdx + 1) = true)
    (hmaj : RedSem m φ Γ (args.getD majorIdx (Expr.bvar 0)) major)
    (hmeq : major = Expr.mkAppN (Expr.const cj usj) margs)
    (hrl : rl ∈ rules) (hctor : rl.ctor = cj) (hinst : rl.inst = none)
    (hcij : env.find? cj = some cij)
    (husj : usj.length = cij.lparams.length) (hadm : adm cj (usj.map (Level.eval φ)))
    (hmlen : margs.length = numParams + rl.nfields)
    (hpis' : cij.type.hasPis (numParams + rl.nfields) = true)
    (hresM : Expr.piResidual (ci.type.instL ci.lparams us) (args.take majorIdx) = some (.pi dM bM))
    (hdoms' : Expr.piDomains (cij.type.instL cij.lparams usj) margs = some doms')
    (htys' : tys'.length = doms'.length)
    (hI' : ∀ p ∈ margs.zip tys', InferSem m φ Γ p.1 p.2)
    (hD' : ∀ p ∈ tys'.zip doms', SubTySem m φ Γ p.1 p.2)
    (hlv : Level.eqList usj (us.drop (us.length - usj.length)) = true)
    (hP : ∀ p ∈ (margs.take numParams).zip (args.take numParams), DefEqSem m φ Γ p.1 p.2)
    (hres : Expr.piResidual (cij.type.instL cij.lparams usj) margs = some residual)
    (hshape : residual = Expr.mkAppN (Expr.const I lsI) (rps ++ ridx))
    (hrps : rps.length = numParams)
    (hX : ∀ p ∈ ridx.zip ((args.take majorIdx).drop numBefore), DefEqSem m φ Γ p.1 p.2)
    (hI : env.find? I = some Ii) (hlsI : lsI.length = Ii.lparams.length)
    (hpisI : Ii.type.hasPis (rps ++ ridx).length = true)
    (hsort : Expr.piResidual (Ii.type.instL Ii.lparams lsI) (rps ++ ridx) = some (.sort u))
    (hu : LevelOracle.eq u .zero = true) :
    RedSem m φ Γ (Expr.mkAppN (Expr.const c us) args)
      (Expr.mkAppN (rl.rhs.instL ci.lparams us) (args.take numBefore ++ margs.drop numParams)) := by
  -- The slot law also covers this case independently of the family's sort.
  refine iota_rules_apply hnB hmI hfind hkind hus hlen hpis hmaj hmeq hrl hctor hinst hcij
    husj hmlen hpis' hresM ?_ hlv hP hres hshape hrps hX
  intro ρ hs _ _ _ _
  exact iota_rules_fields hs hcij husj hadm hdoms' htys' hI' hD'

/-- **ι with no major-slot certificate and no level test**
(`Red.iotaSlot`, task #342 F1/F2): `iota_core_slot` with the slot case
from the environment's slot law (`slot_of_law`) and the environment's
`RecRuleLaw`. -/
theorem iotaSlot_sound [LevelOracle] {Γ : List Expr} {c : Name} {us : List Level} {ci : ConstInfo}
    {numParams numMotives numMinors numIndices : Nat} {rules : List RecRule}
    {args : List Expr} {major : Expr} {cj : Name} {usj : List Level}
    {cij : ConstInfo} {margs : List Expr} {rl : RecRule}
    {dM bM : Expr} {doms' tys' : List Expr} {numBefore majorIdx : Nat}
    {residual : Expr} {I : Name} {lsI : List Level} {rps ridx : List Expr}
    (hnB : numBefore = numParams + numMotives + numMinors)
    (hmI : majorIdx = numParams + numMotives + numMinors + numIndices)
    (hfind : env.find? c = some ci)
    (hkind : ci.kind = .recursor numParams numMotives numMinors numIndices rules)
    (hus : us.length = ci.lparams.length)
    (hlen : args.length = majorIdx + 1)
    (hpis : ci.type.hasPis (majorIdx + 1) = true)
    (hmaj : RedSem m φ Γ (args.getD majorIdx (Expr.bvar 0)) major)
    (hmeq : major = Expr.mkAppN (Expr.const cj usj) margs)
    (hrl : rl ∈ rules) (hctor : rl.ctor = cj) (hinst : rl.inst = none)
    (hcij : env.find? cj = some cij)
    (husj : usj.length = cij.lparams.length) (hadm : adm cj (usj.map (Level.eval φ)))
    (hmlen : margs.length = numParams + rl.nfields)
    (hpis' : cij.type.hasPis (numParams + rl.nfields) = true)
    (hresM : Expr.piResidual (ci.type.instL ci.lparams us) (args.take majorIdx) = some (.pi dM bM))
    (hdoms' : Expr.piDomains (cij.type.instL cij.lparams usj) margs = some doms')
    (htys' : tys'.length = doms'.length)
    (hI' : ∀ p ∈ margs.zip tys', InferSem m φ Γ p.1 p.2)
    (hD' : ∀ p ∈ tys'.zip doms', SubTySem m φ Γ p.1 p.2)
    (hlv : Level.eqList usj (us.drop (us.length - usj.length)) = true)
    (hP : ∀ p ∈ (margs.take numParams).zip (args.take numParams), DefEqSem m φ Γ p.1 p.2)
    (hres : Expr.piResidual (cij.type.instL cij.lparams usj) margs = some residual)
    (hshape : residual = Expr.mkAppN (Expr.const I lsI) (rps ++ ridx))
    (hrps : rps.length = numParams)
    (hX : ∀ p ∈ ridx.zip ((args.take majorIdx).drop numBefore), DefEqSem m φ Γ p.1 p.2) :
    RedSem m φ Γ (Expr.mkAppN (Expr.const c us) args)
      (Expr.mkAppN (rl.rhs.instL ci.lparams us) (args.take numBefore ++ margs.drop numParams)) := by
  refine iota_rules_apply hnB hmI hfind hkind hus hlen hpis hmaj hmeq hrl hctor hinst hcij
    husj hmlen hpis' hresM ?_ hlv hP hres hshape hrps hX
  intro ρ hs _ _ _ _
  exact iota_rules_fields hs hcij husj hadm hdoms' htys' hI' hD'

/-- **ι, case 2** (task #342 F1): `iota_core_strict` with the
domain's strictness from `strict_dom` and the environment's
`RecRuleLaw`; no certificate. -/
theorem iotaStrict_sound [LevelOracle] {Γ : List Expr} {c : Name} {us : List Level} {ci : ConstInfo}
    {numParams numMotives numMinors numIndices : Nat} {rules : List RecRule}
    {args : List Expr} {major : Expr} {cj : Name} {usj : List Level}
    {cij : ConstInfo} {margs : List Expr} {rl : RecRule}
    {dM bM : Expr} {I₀ : Name} {ls₀ : List Level} {dargs : List Expr} {ci₀ : ConstInfo}
    {nP₀ nI₀ : Nat} {cs₀ : List Name} {S₀ : IndSpec} {numBefore majorIdx : Nat}
    {residual : Expr} {I : Name} {lsI : List Level} {rps ridx : List Expr}
    (hnB : numBefore = numParams + numMotives + numMinors)
    (hmI : majorIdx = numParams + numMotives + numMinors + numIndices)
    (hfind : env.find? c = some ci)
    (hkind : ci.kind = .recursor numParams numMotives numMinors numIndices rules)
    (hus : us.length = ci.lparams.length)
    (hlen : args.length = majorIdx + 1)
    (hpis : ci.type.hasPis (majorIdx + 1) = true)
    (hmaj : RedSem m φ Γ (args.getD majorIdx (Expr.bvar 0)) major)
    (hmeq : major = Expr.mkAppN (Expr.const cj usj) margs)
    (hrl : rl ∈ rules) (hctor : rl.ctor = cj) (hinst : rl.inst = none)
    (hcij : env.find? cj = some cij)
    (husj : usj.length = cij.lparams.length)
    (hmlen : margs.length = numParams + rl.nfields)
    (hpis' : cij.type.hasPis (numParams + rl.nfields) = true)
    (hresM : Expr.piResidual (ci.type.instL ci.lparams us) (args.take majorIdx) = some (.pi dM bM))
    (hdM : dM = Expr.mkAppN (Expr.const I₀ ls₀) dargs)
    (hI₀ : env.find? I₀ = some ci₀) (hk₀ : ci₀.kind = .induct nP₀ nI₀ cs₀ S₀)
    (hls₀ : ls₀.length = ci₀.lparams.length) (hd₀ : dargs.length = nP₀ + nI₀)
    (hpis₀ : ci₀.type.hasPis (nP₀ + nI₀) = true)
    (hlvl : LevelOracle.le (.succ .zero) (S₀.sort.subst ci₀.lparams ls₀) = true)
    (hlv : Level.eqList usj (us.drop (us.length - usj.length)) = true)
    (hP : ∀ p ∈ (margs.take numParams).zip (args.take numParams), DefEqSem m φ Γ p.1 p.2)
    (hres : Expr.piResidual (cij.type.instL cij.lparams usj) margs = some residual)
    (hshape : residual = Expr.mkAppN (Expr.const I lsI) (rps ++ ridx))
    (hrps : rps.length = numParams)
    (hX : ∀ p ∈ ridx.zip ((args.take majorIdx).drop numBefore), DefEqSem m φ Γ p.1 p.2) :
    RedSem m φ Γ (Expr.mkAppN (Expr.const c us) args)
      (Expr.mkAppN (rl.rhs.instL ci.lparams us) (args.take numBefore ++ margs.drop numParams)) := by
  refine iota_rules_apply hnB hmI hfind hkind hus hlen hpis hmaj hmeq hrl hctor hinst hcij
    husj hmlen hpis' hresM ?_ hlv hP hres hshape hrps hX
  intro ρ hs hw hn hmem h0
  have hstrict := strict_dom hfind hus hlen hpis hresM hdM hI₀ hk₀ hls₀ hd₀ hpis₀ hlvl ρ hs hw hn
  exact absurd h0 (ne_pt_of_mem_strict hstrict hmem)

/-- **ι by K** (`Red.iotaK`, task #342 F2): `iotaK_core_sem` with the
environment's K law (`EnvModel.rec_rules_k`).  K's type check is not
read. -/
theorem iotaK_sound {Γ : List Expr} {c : Name} {us : List Level} {ci : ConstInfo}
    {numParams numMotives numMinors numIndices : Nat} {rules : List RecRule}
    {args : List Expr} {rl : RecRule}
    (hfind : env.find? c = some ci)
    (hkind : ci.kind = .recursor numParams numMotives numMinors numIndices rules)
    (hus : us.length = ci.lparams.length)
    (hlen : args.length = numParams + numMotives + numMinors + numIndices + 1)
    (hpis : ci.type.hasPis (numParams + numMotives + numMinors + numIndices + 1) = true)
    (hrl : rl ∈ rules) (hk : rl.k = true) :
    RedSem m φ Γ (Expr.mkAppN (Expr.const c us) args)
      (Expr.mkAppN (rl.rhs.instL ci.lparams us) (args.take (numParams + numMotives + numMinors))) :=
  iotaK_core_sem hfind hus hlen hpis
    (m.rec_rules_k c ci numParams numMotives numMinors numIndices rules hfind hkind rl hrl hk)

end Red

end FiniteTower
