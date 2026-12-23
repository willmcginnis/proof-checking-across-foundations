/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment, the link package bounded-fragment/link/.
New in link 0.6.1: `0 = 1` as Lean writes it is no theorem of a file with a yes, if the file has the String-kept subject's own `Nat`,
`Eq`, `OfNat`, `OfNat.ofNat` and `instOfNatNat`.
-/
import BoundedFragmentLinkTests.EveryFileControls

/-!
# `0 = 1`, as Lean writes it

Lean writes the numerals of `(0 : Nat) = 1` as `@OfNat.ofNat Nat 0 (instOfNatNat 0)` and `@OfNat.ofNat Nat 1 (instOfNatNat 1)`: a
definition applied to its arguments, no constructor term. So `Good.no_false`, which is about a statement as it is written, says
nothing of this equation. What excludes it, in a file with the five declarations named below, is `Good.no_constant_proves`, through `Good.no_proof`: `OfNat.ofNat` and `instOfNatNat`
unfold, the recursor of `OfNat` computes, and the statement is definitionally equal to the equation between `Nat.zero` and
`Nat.succ Nat.zero`, which is a `FalseStatement`.

* `no_yes_with_zero_eq_one`: no file with the String-kept subject's own `Nat`, `Eq`, `OfNat`, `OfNat.ofNat` and `instOfNatNat` gets
  a yes with a theorem that states `0 = 1` so written, whatever else is in the file, whatever the proof and the budget are;
* `stringKept_has_them`: those five are the subject's own (an export of real Lean, read as `proved-core` reads it: a projection as
  an application of the recursor, a number literal as a constructor term).
-/

namespace BoundedFragmentLinkTests.EveryFileZeroOne

open Fragment Checker.Translate ProvedCore BoundedFragmentLink
open BoundedFragmentLinkTests.EveryFileControls (natBlock eqBlock nat_natural eq_equality)

universe w

def nat : Expr := .const "Nat" []
def zero : Expr := .const "Nat.zero" []
def one : Expr := .app (.const "Nat.succ" []) zero

/-- `class OfNat (α : Type u) (_ : Nat) where ofNat : α`. -/
def ofNatBlock : IndSpec := ⟨⟨"OfNat", ["u"], [nat, .sort (.succ (.param "u"))], [], .succ (.param "u"),
  [⟨"OfNat.mk", [.ordinary (.bvar 1)], []⟩], "OfNat.rec", true, "u_1"⟩, none⟩

/-- `OfNat α n`, for variables. -/
def ofNatAt (α n : Nat) : Expr := .app (.app (.const "OfNat" [.param "u"]) (.bvar α)) (.bvar n)

/-- `OfNat.ofNat`, its projection through the recursor. -/
def ofNatInfo : ConstInfo := ⟨["u"], .pi (.sort (.succ (.param "u"))) (.pi nat (.pi (ofNatAt 1 0) (.bvar 2))),
  .defn (.lam (.sort (.succ (.param "u"))) (.lam nat (.lam (ofNatAt 1 0)
    (.app (.app (.app (.app (.app (.const "OfNat.rec" [.succ (.param "u"), .param "u"]) (.bvar 2)) (.bvar 1))
      (.lam (ofNatAt 2 1) (.bvar 3))) (.lam (.bvar 2) (.bvar 0))) (.bvar 0)))))⟩

/-- `instOfNatNat n : OfNat Nat n := ⟨n⟩`. -/
def instInfo : ConstInfo := ⟨[], .pi nat (.app (.app (.const "OfNat" [.zero]) nat) (.bvar 0)),
  .defn (.lam nat (.app (.app (.app (.const "OfNat.mk" [.zero]) nat) (.bvar 0)) (.bvar 0)))⟩

/-- The five are in a list of declarations. -/
structure Has (ds : List Decl) : Prop where
  nat : Decl.ind natBlock ∈ ds
  eq : Decl.ind eqBlock ∈ ds
  ofNat : Decl.ind ofNatBlock ∈ ds
  proj : Decl.defn "OfNat.ofNat" ofNatInfo ∈ ds
  inst : Decl.defn "instOfNatNat" instInfo ∈ ds

/-- **The String-kept subject has all five.** -/
theorem stringKept_has_them : Has (fileDecls StringKept.decls) := by
  have h : ((fileDecls StringKept.decls).contains (.ind natBlock) && (fileDecls StringKept.decls).contains (.ind eqBlock) &&
      (fileDecls StringKept.decls).contains (.ind ofNatBlock) &&
      (fileDecls StringKept.decls).contains (.defn "OfNat.ofNat" ofNatInfo) &&
      (fileDecls StringKept.decls).contains (.defn "instOfNatNat" instInfo)) = true := by decide +kernel
  simp only [Bool.and_eq_true, List.contains_iff_mem] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- The numeral `n` as Lean writes it: `@OfNat.ofNat Nat n (instOfNatNat n)`. -/
def lit (n : Expr) : Expr := .app (.app (.app (.const "OfNat.ofNat" [.zero]) nat) n) (.app (.const "instOfNatNat" []) n)

/-- **`0 = 1`, as Lean writes it.** -/
def zeroEqOne : Expr := .mkAppN (.const "Eq" [.succ .zero]) [nat, lit zero, lit one]

/-- The same equation between constructor terms. -/
def zeroEqOneEvaluated : Expr := .mkAppN (.const "Eq" [.succ .zero]) [nat, zero, one]

section

variable [o : LevelOracle] {E : Fragment.Env}

-- stated for every level oracle on purpose, as in NoProofOfFalse.lean
set_option linter.concreteInstances false

/-- **The numeral reduces to its constructor term.** -/
theorem lit_red (hO : E.find? "OfNat" = some ofNatBlock.indInfo)
    (hM : E.find? "OfNat.mk" = some (ofNatBlock.ctorInfo ⟨"OfNat.mk", [.ordinary (.bvar 1)], []⟩))
    (hR : E.find? "OfNat.rec" = some ofNatBlock.recInfo) (hP : E.find? "OfNat.ofNat" = some ofNatInfo)
    (hI : E.find? "instOfNatNat" = some instInfo) {n : Expr} (hn : n = zero ∨ n = one) : Red E [] (lit n) n := by
  have hle : LevelOracle.le (.succ .zero) (.succ .zero) = true := (LevelOracle.le_iff _ _).2 fun _ => Nat.le_refl _
  have heq : Fragment.Level.eqList [.zero] [.zero] = true := (Fragment.Level.eqList_iff _ _).2 fun _ => rfl
  rcases hn with rfl | rfl
  all_goals
    refine .trans (.appFn (.appFn (.appFn (.delta hP rfl rfl)))) (.trans (.appFn (.appFn .beta)) (.trans (.appFn .beta)
      (.trans .beta ?_)))
    refine .trans (.iotaStrict (c := "OfNat.rec") (us := [.succ .zero, .zero]) (numParams := 2) (numMotives := 1)
      (numMinors := 1) (numIndices := 0) (args := [_, _, _, _, _]) (cj := "OfNat.mk") (usj := [.zero]) (margs := [_, _, _])
      (I₀ := "OfNat") (ls₀ := [.zero]) (dargs := [_, _]) (I := "OfNat") (lsI := [.zero]) (rps := [_, _]) (ridx := [])
      hR rfl rfl rfl rfl (.trans (.appFn (.delta hI rfl rfl)) .beta) rfl (List.mem_singleton.2 rfl) rfl rfl hM rfl rfl rfl rfl
      rfl hO rfl rfl rfl rfl hle heq ?_ rfl rfl rfl ?_) ?_
    · intro p hp
      simp at hp
      rcases hp with rfl | rfl <;> exact .refl
    · intro p hp
      simp at hp
    · exact .trans (.appFn (.appFn (.appFn (.appFn .beta)))) (.trans (.appFn (.appFn (.appFn .beta)))
        (.trans (.appFn (.appFn .beta)) (.trans (.appFn .beta) (.trans .beta .beta))))

end

/-- **No theorem of a file `Good` holds of, with these five declarations, states `0 = 1` as Lean writes it.** -/
theorem no_zero_eq_one {N : Nat} {V : Type w} [BoundedChain.IndLibB N V] {ds : List FDecl} (g : Good N V ds)
    (h : Has (fileDecls ds)) {c : FConst} {v : Expr} (hm : FDecl.thm c v ∈ ds) : c.type ≠ zeroEqOne := by
  intro ht
  let o : LevelOracle := classicalOracle
  have hck := g.checked o
  have ind : ∀ {S : IndSpec}, Decl.ind S ∈ fileDecls ds → S.nest = none → ∀ {c ci}, ((c, ci) = (S.recName, S.recInfo) ∨
      (∃ d ∈ S.ctors, (c, ci) = (d.name, S.ctorInfo d)) ∨ (c, ci) = (S.name, S.indInfo)) → (fileEnv ds).find? c = some ci :=
    fun hS hp _ _ hx => hck.find?_of_stores hS ((mem_stores_plain hp).2 hx)
  have dfn : ∀ {c ci}, Decl.defn c ci ∈ fileDecls ds → (fileEnv ds).find? c = some ci := fun hd =>
    hck.find?_of_stores hd (by simp [Decl.stores, Decl.apply, Env.add, Env.empty])
  have fN : (fileEnv ds).find? "Nat" = some natBlock.indInfo := ind h.nat rfl (.inr (.inr rfl))
  have fZ : (fileEnv ds).find? "Nat.zero" = some (natBlock.ctorInfo ⟨"Nat.zero", [], []⟩) :=
    ind h.nat rfl (.inr (.inl ⟨_, List.mem_cons_self, rfl⟩))
  have fS : (fileEnv ds).find? "Nat.succ" = some (natBlock.ctorInfo ⟨"Nat.succ", [.reflexive [] []], []⟩) :=
    ind h.nat rfl (.inr (.inl ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩))
  have fE : (fileEnv ds).find? "Eq" = some eqBlock.indInfo := ind h.eq rfl (.inr (.inr rfl))
  have hl : ∀ {n : Expr}, n = zero ∨ n = one → Red (fileEnv ds) [] (lit n) n := fun hn =>
    lit_red (ind h.ofNat rfl (.inr (.inr rfl))) (ind h.ofNat rfl (.inr (.inl ⟨_, List.mem_cons_self, rfl⟩)))
      (ind h.ofNat rfl (.inl rfl)) (dfn h.proj) (dfn h.inst) hn
  -- the evaluated equation is a false statement, and a type
  have hF : FalseStatement (fileDecls ds) zeroEqOneEvaluated :=
    .equality (S := eqBlock) h.eq eq_equality (numeral_apart (m := 0) (n := 1) h.nat nat_natural (by decide))
  have tN : Infer (fileEnv ds) [] nat (.sort (.succ .zero)) := .const (ls := []) fN rfl
  have tZ : Infer (fileEnv ds) [] zero nat := .const (ls := []) fZ rfl
  have tO : Infer (fileEnv ds) [] one nat := .app (A := nat) (B := nat) (.const (ls := []) fS rfl) .refl tZ .refl
  have hty : IsType (fileEnv ds) zeroEqOneEvaluated :=
    ⟨_, .zero, .app (A := nat) (B := .sort .zero) (.app (A := nat) (B := .pi nat (.sort .zero))
      (.app (A := .sort (.succ .zero)) (B := .pi (.bvar 0) (.pi (.bvar 1) (.sort .zero)))
        (.const (ls := [.succ .zero]) fE rfl) .refl tN .refl) .refl tZ .refl) .refl tO .refl, .refl⟩
  -- the theorem is covered at 0, so what its statement uses is, `Eq` at level 1 among it
  have hst : constantsOf (fileDecls ds) c.name ⟨c.lparams, c.type, .assumed⟩ :=
    ⟨.thm c.name ⟨c.lparams, c.type, .assumed⟩ v, List.mem_flatMap.2 ⟨_, hm, by simp [toDecls]⟩, by
      simp [Decl.stores, Decl.apply, Env.add, Env.empty]⟩
  have hinst : ∀ ls, c.type.instL c.lparams ls = zeroEqOne := fun ls => by rw [ht]; rfl
  obtain ⟨P, hP, hc⟩ := g.covered _ _ hst
  have hb := ((hP (.thm c.name ⟨c.lparams, c.type, .assumed⟩ v) (List.mem_flatMap.2 ⟨_, hm, by simp [toDecls]⟩)).1
    (fun _ => 0) (c.lparams.map fun _ => .zero) (by simp) (by simpa [List.map_map, Function.comp_def] using hc)).1
  rw [show (⟨c.lparams, c.type, .assumed⟩ : ConstInfo).type.instL _ _ = zeroEqOne from hinst _] at hb
  obtain ⟨⟨⟨bE, bN⟩, ⟨-, bZ⟩, -⟩, ⟨-, bO⟩, -⟩ := hb
  have hbE : BoundedFragment.Below (Covered ds N) N (fun _ => 0) zeroEqOneEvaluated :=
    ⟨⟨⟨⟨P, hP, bE⟩, ⟨P, hP, bN⟩⟩, ⟨P, hP, bZ⟩⟩, ⟨P, hP, bO.1⟩, ⟨P, hP, bO.2⟩⟩
  refine g.no_constant_proves hst hF hty hbE ?_
  rw [show (⟨c.lparams, c.type, .assumed⟩ : ConstInfo).type.instL _ _ = zeroEqOne from hinst _]
  exact .app (.app .refl (.redL (hl (.inl rfl)) .refl)) (.redL (hl (.inr rfl)) .refl)

/-- **No file with these five declarations gets a yes with a theorem that states `0 = 1`, as Lean writes it.** -/
theorem no_yes_with_zero_eq_one (decls : List FDecl) (budget : Nat) (c : FConst) (v : Expr) (h : Has (fileDecls decls))
    (hm : FDecl.thm c v ∈ decls) (ht : c.type = zeroEqOne) : (checkFile verifyBounds decls budget).bound? = none :=
  Option.eq_none_iff_forall_ne_some.2 fun N hy => by
    obtain ⟨-, hN, hg⟩ := verify_yes decls budget N hy
    exact @no_zero_eq_one N _ (classesUpTo4 N hN) _ hg h _ _ hm ht

end BoundedFragmentLinkTests.EveryFileZeroOne

#print axioms BoundedFragmentLinkTests.EveryFileZeroOne.stringKept_has_them
#print axioms BoundedFragmentLinkTests.EveryFileZeroOne.no_zero_eq_one
#print axioms BoundedFragmentLinkTests.EveryFileZeroOne.no_yes_with_zero_eq_one
