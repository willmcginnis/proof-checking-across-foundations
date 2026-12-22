/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment, the link package bounded-fragment/link/.
New in link 0.4.2: from "no closed term has the type
`∀ p : Prop, p`" to "no closed term has the type `False`", for an environment that stores its own `False`.
It imports only the core package (no Mathlib).

-/
import BoundedFragment.Below

/-!
# The subject's own `False`

The no-proof-of-False statements speak of `∀ p : Prop, p`, which needs no declared constant. A subject may
also declare an inductive proposition `False`; a closed term of that type is not literally covered by them.
It is covered through the block's recursor: from `t : False`,
`False.rec.{0} (fun _ : False => ∀ p : Prop, p) t` has a type that β-reduces to `∀ p : Prop, p`.

* `FalseStored env`: `env` stores `False : Prop` and its recursor `False.rec.{u}` at the type
  `∀ (motive : False → Sort u) (t : False), motive t` (decidable, so a subject's instance is one kernel
  evaluation; it says nothing about how the block was checked);
* `infer_False_constant`: then the constant `False` is inferred the type `Prop`;
* `no_proof_of_False_constant_of`: if moreover `0 < N`, `False` is admitted at `[]` and `False.rec` at `[0]`,
  and no closed term `Below` `N` is inferred a type definitionally equal to `∀ p : Prop, p`, then none is
  inferred a type definitionally equal to the constant `False`.
-/

namespace BoundedFragmentLink

/-- The environment stores `False` and `False.rec` at the types an empty inductive proposition has; it does not
say they come from an inductive block. The types: `False : Prop` and
`False.rec.{u} : ∀ (motive : False → Sort u) (t : False), motive t` (names, level parameters and types of the
two stored constants; nothing else). -/
def FalseStored (env : Fragment.Env) : Prop :=
  (env.find? "False").map (fun ci => (ci.lparams, ci.type)) = some ([], .sort .zero) ∧
    (env.find? "False.rec").map (fun ci => (ci.lparams, ci.type)) =
      some (["u"], .pi (.pi (.const "False" []) (.sort (.param "u")))
        (.pi (.const "False" []) (.app (.bvar 1) (.bvar 0))))

/-- `FalseStored` is decided by the two lookups. -/
instance (env : Fragment.Env) : Decidable (FalseStored env) :=
  instDecidableAnd

section

variable [Fragment.LevelOracle] {env : Fragment.Env}

/-- A stored constant whose level parameters and type are known is inferred that type, instantiated. -/
theorem infer_const_of_map {c : Fragment.Name} {ps : List Fragment.Name} {A : Fragment.Expr}
    (h : (env.find? c).map (fun ci => (ci.lparams, ci.type)) = some (ps, A)) (Γ : List Fragment.Expr)
    (ls : List Fragment.Level) (hl : ls.length = ps.length) :
    Fragment.Infer env Γ (.const c ls) (A.instL ps ls) := by
  obtain ⟨ci, hc, hp⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  exact .const hc hl

/-- The constant `False` is a proposition: it is inferred the type `Prop`. -/
theorem infer_False_constant (hF : FalseStored env) (Γ : List Fragment.Expr) :
    Fragment.Infer env Γ (.const "False" []) (.sort .zero) :=
  infer_const_of_map hF.1 Γ [] rfl

/-- **From `∀ p : Prop, p` to the declared `False`.** Let `env` store `False` and `False.rec` (`FalseStored`),
with `False` admitted at `[]` and `False.rec` at `[0]`, and `0 < N`. If no closed term `Below` `N` at a
valuation is inferred a type definitionally equal to `∀ p : Prop, p` (`H`), then no closed term `t` `Below`
`N` at a valuation `φ` is inferred a type `T` definitionally equal (`Fragment.DefEq`) to the constant
`False`: `False.rec.{0} (fun _ : False => ∀ p : Prop, p) t` would contradict `H`. -/
theorem no_proof_of_False_constant_of {adm : Fragment.Name → List Nat → Prop} {N : Nat} (hN : 0 < N)
    (hF : FalseStored env) (hadm : adm "False" []) (hrec : adm "False.rec" [0])
    (H : ∀ (φ : Fragment.Name → Nat) (t T : Fragment.Expr), BoundedFragment.Below adm N φ t →
      Fragment.Infer env [] t T → Fragment.DefEq env [] T (.pi (.sort .zero) (.bvar 0)) → False)
    (φ : Fragment.Name → Nat) (t T : Fragment.Expr) (hb : BoundedFragment.Below adm N φ t)
    (ht : Fragment.Infer env [] t T) (hd : Fragment.DefEq env [] T (.const "False" [])) : False := by
  -- the recursor at level 0 (`e`: its stored type, instantiated)
  have e : (Fragment.Expr.pi (.pi (.const "False" []) (.sort (.param "u")))
      (.pi (.const "False" []) (.app (.bvar 1) (.bvar 0)))).instL ["u"] [.zero] =
        .pi (.pi (.const "False" []) (.sort .zero))
          (.pi (.const "False" []) (.app (.bvar 1) (.bvar 0))) := by
    decide +kernel
  have h1 := infer_const_of_map hF.2 [] [.zero] rfl
  rw [e] at h1
  -- the motive `fun _ : False => ∀ p : Prop, p`, inferred `False → Sort (imax 1 0)`
  have hm : Fragment.Infer env [] (.lam (.const "False" []) (.pi (.sort .zero) (.bvar 0)))
      (.pi (.const "False" []) (.sort (.imax (.succ .zero) .zero))) :=
    .lam (infer_False_constant hF []) .refl (.pi .sort .refl (.bvar (A := .sort .zero) rfl) .refl)
  have hme : Fragment.DefEq env [] (.pi (.const "False" []) (.sort (.imax (.succ .zero) .zero)))
      (.pi (.const "False" []) (.sort .zero)) :=
    .pi .refl (.sort ((Fragment.LevelOracle.eq_iff _ _).2 fun _ => rfl))
  have h2 := Fragment.Infer.app h1 .refl hm hme
  have h3 := Fragment.Infer.app h2 .refl ht hd
  refine H φ (.app (.app (.const "False.rec" [.zero])
    (.lam (.const "False" []) (.pi (.sort .zero) (.bvar 0)))) t) _ ?_ h3 ?_
  · exact BoundedFragment.below_app.2 ⟨BoundedFragment.below_app.2 ⟨BoundedFragment.below_const.2 hrec,
      BoundedFragment.below_lam.2 ⟨BoundedFragment.below_const.2 hadm,
        BoundedFragment.below_pi.2 ⟨BoundedFragment.below_sort.2 hN, BoundedFragment.below_bvar.2 trivial⟩⟩⟩, hb⟩
  · exact .redL .beta .refl

end

end BoundedFragmentLink
