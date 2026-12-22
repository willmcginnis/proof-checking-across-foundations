/-
SPDX-License-Identifier: Apache-2.0
Copied from con-leche (github.com/leanprover/con-leche), whitepaper/Fragment/IotaRead.lean at commit
4d3983423b57b7aa127118e1677517e5b40b959e,
Apache License 2.0, a copy in zf-stages/LICENSE-con-leche;
by way of bounded-fragment 0.1.0 (bounded-fragment/BoundedFragment/IotaRead.lean); part of zf-stages 0.1.0.
CHANGED: classic file in namespace ZfStages, over the stage interface; class-free names are imported from the unchanged
`Fragment.IotaRead`. The section takes `hE : EnvShape env` and `hD : DeclShape (.ind S)`, as in `InstallInd.lean`; the
local hypothesis upstream calls `hD` is `hDt`. Every other statement is con-leche's text.
-/

import ZfStages.InstallIota
import Fragment.IotaRead

/-!
# The rules read off a recursor's own type

`RuleHolds` (`IsModel.lean`) reads a recursor's rule off the
recursor's type: the minor premise of the rule's position among the
minors of the recursor's motive (`minorsOf`), its fields, and its
conclusion's arguments as the indices and the major.  This file shows
that the generated recursor of a plain block satisfies it in the model
the checker's installation builds (`IndSpec.rule_holds`).

The syntactic half computes the reading on the generated type: the
motive is the binder after the parameters (`motivePos_recType`), the
minors of it are the block's minor premises in order
(`minorsOf_recType`), so rule `j`, the rule of constructor `j`, reads
minor premise `j`; behind its fields and its induction hypotheses
(`conclV_mkPis`) the conclusion is the motive at the constructor's
index expressions and the constructor applied.

The semantic half: values fitting the recursor's first binders split
as the parameters, the motive and the minors; values fitting the minor
premise's fields fit the constructor's fields at the recursor's
parameters (`Reader.fits_fieldCtx`); the conclusion's arguments read
as the constructor's index values and its value at the fields
(`Reader₂.read_concl_args`); and the ι equation at the constructor
value is `rec_rule_core` (`InstallIota.lean`), which holds
unconditionally.
-/

namespace ZfStages
open Fragment
open ZfStages.SetLib ZfStages.IndLib

universe u

/-! ## The readings on generated telescopes

Class-free, so not copied (imported from the unchanged `Fragment.IotaRead`): the readings of `Expr.piCount`,
`Expr.piConcl`, `Expr.piDom?`, `Expr.head`, `Expr.args`, `Expr.headVar?` on generated telescopes and spines,
`Expr.piBodyV_mkPis_at`, `Level.ofNat` and its lemmas, `IndSpec.recCtx_reverse_minor`, `IndSpec.minorTy_shape`,
`IndSpec.motivePos_recType`, `IndSpec.minorsOf_recType`. -/

/-- `conclV` behind a context: every binder read as the point. -/
theorem conclV_mkPis {V : Type u} [SetLib V] : ∀ (Γ : List Expr) (b : Expr) (ρ : Nat → V),
    conclV ρ (Expr.mkPis Γ b) = conclV (consList (List.replicate Γ.length pt) ρ) b
  | [], _, _ => rfl
  | A :: Γ, b, ρ => by rw [Expr.mkPis_cons, conclV_mkPis Γ]; rfl

/-- `conclV` at an application spine headed by a variable: the spine
itself. -/
theorem conclV_mkAppN_bvar {V : Type u} [SetLib V] (ρ : Nat → V) (k : Nat) (as : List Expr) :
    conclV ρ (Expr.mkAppN (.bvar k) as) = (Expr.mkAppN (.bvar k) as, ρ) := by
  rcases Expr.mkAppN_bvar_cases k as with h | ⟨f, a, h⟩ <;> rw [h] <;> rfl

/-! ## The plain recursor -/

namespace IndSpec
open Fragment.IndSpec

variable {V : Type u} [IndLib V] [LevelOracle] {env : Env} {S : IndSpec}

variable (hpl : S.nest = none) (hs : Env.Scoped env) (m : EnvModel V env) (hok : S.Ok env)
  (hE : EnvShape env) (hD : DeclShape (.ind S))
include hpl hs m hok hE hD

/-- **The generated recursor's rules hold, read off its type**
(`RuleHolds`, `IsModel.lean`), in the model of the installed block. -/
theorem rule_holds (vals : List Nat) (hvals : vals.length = S.recLparams.length)
    {i : Nat} {rl : RecRule} (hrl : S.rules[i]? = some rl) :
    RuleHolds (IndSpec.M₃ (S := S) m.M) (valOf S.recLparams vals) (IndSpec.M₃ (S := S) m.M S.recName vals) S.recType
      (S.nP + 1 + S.n) i rl := by
  intro mot q hmot hq xs ys D B C ρq ρc hxs hfit hDt hys hfitD hC
  have hS := hok.scoped
  generalize hφdef : valOf S.recLparams vals = φ at hfit hfitD ⊢
  -- the rule: constructor `i`'s
  have hi : i < S.n := by
    have := (List.getElem?_eq_some_iff.mp hrl).1; simpa [rules] using this
  obtain ⟨c, hc⟩ : ∃ c, S.ctors[i]? = some c :=
    ⟨S.ctors.getD i ⟨"", [], []⟩, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl⟩
  have hcD : S.ctors.getD i ⟨"", [], []⟩ = c := by rw [List.getD_eq_getElem?_getD, hc]; rfl
  have hcm : c ∈ S.ctors := List.mem_of_getElem? hc
  have hrl' : rl = ⟨c.name, c.fields.length, S.ruleRhs c i, none, S.isK⟩ := by
    simp only [rules, List.getElem?_map, List.getElem?_range hi, Option.map_some, hcD,
      Option.some.injEq] at hrl
    exact hrl.symm
  subst hrl'
  -- the minor premise read: `i`'s
  rw [motivePos_recType] at hmot
  cases hmot
  rw [minorsOf_recType, List.getElem?_map, List.getElem?_range hi, Option.map_some,
    Option.some.injEq] at hq
  subst hq
  -- the values before the indices: the parameters, the motive, the minors
  obtain ⟨ps, m', mins, rfl, hps, hmins⟩ : ∃ (ps : List V) (m' : V) (mins : List V),
      xs = ps.reverse ++ [m'] ++ mins.reverse ∧ ps.length = S.nP ∧ mins.length = S.n := by
    obtain ⟨m', rest, hd⟩ : ∃ m' rest, xs.drop S.nP = m' :: rest := by
      cases hd : xs.drop S.nP with
      | nil => have := congrArg List.length hd; simp [hxs] at this; omega
      | cons m' rest => exact ⟨m', rest, rfl⟩
    have hrest : rest.length = S.n := by
      have := congrArg List.length hd; simp [hxs] at this; omega
    refine ⟨(xs.take S.nP).reverse, m', rest.reverse, ?_, by simp [hxs]; omega, by simp [hrest]⟩
    rw [List.reverse_reverse, List.reverse_reverse, List.append_assoc, List.singleton_append, ← hd,
      List.take_append_drop]
  have R₃ := reader₃ hok m.M φ
  rw [recType_eq] at hfit hDt
  have hsplit : S.recCtx = (S.famVars (S.n + 1) :: S.indicesAt (S.n + 1)) ++
      (S.minorsCtx ++ [S.motiveTy] ++ S.params) := by simp [recCtx]
  rw [hsplit, Expr.mkPis_append, TeleFitV_mkPis _ _ (by simp [hps, hmins, length_minorsCtx, nP]; omega)]
    at hfit
  rw [show (ps.reverse ++ [m'] ++ mins.reverse).reverse = mins ++ [m'] ++ ps by simp] at hfit
  rw [FitsVals_append _ _ (by simp [hmins, length_minorsCtx]),
    FitsVals_append _ _ (by simp [hmins, length_minorsCtx])] at hfit
  obtain ⟨hpF, hmF, hmn⟩ := hfit
  simp only [FitsVals_cons, FitsVals_nil_nil, true_and, consList_nil] at hmF
  have hp := (R₃.R.fits_params hS).mp hpF
  -- the minor premise's domain and the values before it
  obtain ⟨minsE, hminsE⟩ : ∃ l, l = (mins.reverse.take i).reverse := ⟨_, rfl⟩
  have hlE : minsE.length = i := by simp [hminsE, hmins]; omega
  have htake : (ps.reverse ++ [m'] ++ mins.reverse).take (S.nP + 1 + i) =
      (minsE ++ [m'] ++ ps).reverse := by
    rw [show S.nP + 1 + i = (ps.reverse ++ [m']).length + i by simp [hps],
      List.take_length_add_append, hminsE]
    simp
  rw [htake] at hDt
  have hpos : S.recCtx.reverse[S.nP + 1 + i]? = some (S.minorTy c i) := by
    rw [recCtx_reverse_minor hi, hcD]
  obtain ⟨B', hB'⟩ := Expr.piBodyV_mkPis_at hpos (vs := (minsE ++ [m'] ++ ps).reverse)
    (by simp [hlE, hps]; omega) base
  rw [hB', List.reverse_reverse] at hDt
  simp only [Option.some.injEq, Prod.mk.injEq, Expr.pi.injEq] at hDt
  obtain ⟨⟨rfl, -⟩, rfl⟩ := hDt
  have hρq : consList (minsE ++ [m'] ++ ps) base = consList (minsE ++ [m']) (consList ps base) := by
    simp [consList_append]
  have hos : (minsE ++ [m']).length = i + 1 := by simp [hlE]
  -- the fields
  have hys' : ys.length = c.fields.length := hys
  rw [minorTy_shape] at hfitD
  obtain ⟨fs, hfsdef⟩ : ∃ l, l = ys.reverse := ⟨_, rfl⟩
  have hfs := ((TeleFitV_mkPis_append _ _ (Γ := S.fieldCtxAt c (i + 1)) (vs := ys) (ws := [])
    (by simp [hys', length_fieldCtxAt])).mp
    (by rw [List.append_nil]; exact hfitD)).1
  rw [← hfsdef] at hfs
  have hf : fs.length = c.fields.length := by simp [hfsdef, hys']
  rw [hρq] at hfs
  unfold fieldCtxAt at hfs
  rw [FitsVals_liftCtx_liftN _ _ _ _ _ hos] at hfs
  have hwd := (R₃.R.idxFit_of_wd hS hcm (wd_ctorType hs m hok hE hD hcm φ base)
    (ty_ctorType hs m hok hE hD hcm φ base) hpl hps hp).1
  have hiff := R₃.R.fits_fieldCtx hS hpl (hS.2.2.2.1 c hcm).1 hps hp hwd (vs := fs)
  have hfitF := hiff.1.mp hfs
  have hidx := hiff.2 hfitF
  -- the conclusion: the constructor's index values, then its value
  rw [minorTy_shape, piBodyV_mkPis (by simp [hys', length_fieldCtxAt]), Option.map_some,
    conclV_mkPis, conclV_mkAppN_bvar, Option.some.injEq, Prod.mk.injEq] at hC
  obtain ⟨rfl, rfl⟩ := hC
  rw [Expr.args_mkAppN, Expr.args_bvar, List.nil_append, ← hfsdef, hρq]
  dsimp only
  rw [Nat.add_assoc (c.recFields.length + c.fields.length) i 1,
    R₃.read_concl_args hS hok.freshI hc (by simp [length_ihCtx]) hf hos hps hp hfitF hidx]
  -- the ι equation at the constructor value
  have hφ : Level.substVal φ S.recLparams (vals.map Level.ofNat) = φ := by
    rw [← hφdef]; exact Level.substVal_ofNat _ _ hvals
  have hm : m' ∈ˢ interp (IndSpec.M₃ (S := S) m.M) (Level.substVal φ S.recLparams (vals.map Level.ofNat))
      (consList ps base) S.motiveTy := by rw [hφ]; exact hmF
  have hp' : FitsVals m.M (S.ψ (S.lparams.map (Level.substVal φ S.recLparams (vals.map Level.ofNat))))
      base S.params ps := by rw [hφ]; exact hp
  have hmn' : FitsVals (IndSpec.M₃ (S := S) m.M) (Level.substVal φ S.recLparams (vals.map Level.ofNat))
      (cons m' (consList ps base)) S.minorsCtx mins := by
    rw [hφ]; simpa [consList_append] using hmn
  have hfitF' : IndSpec.FitsFields (S := S) m.M (S.lparams.map (Level.substVal φ S.recLparams (vals.map Level.ofNat)))
      (IndSpec.Fam (S := S) m.M (S.lparams.map (Level.substVal φ S.recLparams (vals.map Level.ofNat))) ps)
      ps c.fields fs := by rw [hφ]; exact hfitF
  have core := (rec_rule_core hpl hs m hok hE hD φ base (us := vals.map Level.ofNat) (by simpa using hvals)
    hc hps hmins hf hp' hm hmn' hfitF').1
  rw [Level.map_eval_ofNat, hφ, interp_instL, hφ] at core
  rw [List.take_left' (by simp [hps, hmins]; omega), List.drop_left' (by simp [hps])] at core
  simpa [hfsdef, List.append_assoc] using core

end IndSpec

end ZfStages
