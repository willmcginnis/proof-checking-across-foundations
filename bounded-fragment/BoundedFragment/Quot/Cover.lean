/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment 0.3.0. New (not a copy).
-/
import BoundedFragment.Quot.Decls
import BoundedFragment.Below

/-!
# Covered level values, one pair more

The model is asked about a set of pairs of a constant and level values (`adm`) that is closed: what a covered constant is built from is covered.
`declsBelow_adjoin`: a closed set stays closed under one more pair, if what that constant is built from is covered at it. So the **largest** closed
set has every such pair. `cover_sound`, `cover_mk`: the two cases the quotient layer asks for.
-/

namespace BoundedFragment
open Fragment

variable {P : Name → List Nat → Prop} {N : Nat} {ds : List Decl}

/-- `Below` grows with the set of covered pairs. -/
theorem below_of_imp {Q : Name → List Nat → Prop} (h : ∀ c vs, P c vs → Q c vs) {φ : Name → Nat} : ∀ e : Expr, Below P N φ e → Below Q N φ e
  | .bvar _, _ => trivial
  | .sort _, hb => hb
  | .const _ _, hb => h _ _ hb
  | .app f a, hb => ⟨below_of_imp h f hb.1, below_of_imp h a hb.2⟩
  | .lam A b, hb => ⟨below_of_imp h A hb.1, below_of_imp h b hb.2⟩
  | .pi A b, hb => ⟨below_of_imp h A hb.1, below_of_imp h b hb.2⟩
  | .letE T v b, hb => ⟨below_of_imp h T hb.1, below_of_imp h v hb.2.1, below_of_imp h b hb.2.2⟩

/-- One constant's stored syntax is within the bound at one list of level values. -/
def BelowAt (P : Name → List Nat → Prop) (N : Nat) (ci : ConstInfo) (vs : List Nat) : Prop :=
  ∀ (φ : Name → Nat) (ls : List Level), ls.length = ci.lparams.length → ls.map (Level.eval φ) = vs →
    Below P N φ (ci.type.instL ci.lparams ls) ∧ (∀ v, ci.value? = some v → Below P N φ (v.instL ci.lparams ls)) ∧
    (∀ nP nM nm nI rules, ci.kind = .recursor nP nM nm nI rules → ∀ rl ∈ rules, Below P N φ (rl.rhs.instL ci.lparams ls))

/-- **A closed set stays closed under one more pair `c, vs`**, if what the declarations store as `c` stands alone (it is no part of an inductive
block and no theorem) and is within the bound at `vs`. -/
theorem declsBelow_adjoin (h : DeclsBelow P N ds) {c : Name} {vs : List Nat}
    (hc : ∀ d ∈ ds, ∀ p ∈ d.stores, p.1 = c → d = .defn c p.2 ∧ BelowAt P N p.2 vs)
    (hcon : ∀ S, Decl.ind S ∈ ds → S.name ≠ c) :
    DeclsBelow (fun n us => P n us ∨ (n = c ∧ us = vs)) N ds := by
  have hm : ∀ n us, P n us → P n us ∨ (n = c ∧ us = vs) := fun _ _ => .inl
  have one : ∀ d ∈ ds, ∀ p ∈ d.stores, CIBelow P N p.1 p.2 → CIBelow (fun n us => P n us ∨ (n = c ∧ us = vs)) N p.1 p.2 := by
    intro d hd p hp hb φ ls hls hadm
    obtain ⟨h1, h2, h3⟩ : _ ∧ _ ∧ _ := hadm.elim (hb φ ls hls) fun hn => (hc d hd p hp hn.1).2 φ ls hls hn.2
    exact ⟨below_of_imp hm _ h1, fun v hv => below_of_imp hm _ (h2 v hv),
      fun nP nM nm nI rules hk rl hrl => below_of_imp hm _ (h3 nP nM nm nI rules hk rl hrl)⟩
  have self : ∀ (n : Name) (ci : ConstInfo), (n, ci) ∈ (Env.empty.add n ci).consts := fun n ci => List.mem_singleton.2 rfl
  intro d hd
  have hb := h d hd
  cases d with
  | defn n ci => exact one _ hd (n, ci) (self n ci) hb
  | thm n ci v =>
    refine ⟨one _ hd (n, ci) (self n ci) hb.1, fun φ ls hls hadm => ?_⟩
    rcases hadm with ha | ⟨rfl, -⟩
    · exact below_of_imp hm _ (hb.2 φ ls hls ha)
    · exact absurd (hc _ hd (n, ci) (self n ci) rfl).1 (by simp)
  | ind S =>
    refine ⟨fun p hp => one _ hd p hp (hb.1 p hp), fun us hus k hk => ?_⟩
    rcases hus with ha | ⟨hn, -⟩
    · exact .inl (hb.2 us ha k hk)
    · exact absurd hn (hcon S hd)
  | hole _ _ _ => exact hb.elim

/-- **Where `Quot.sound` is covered, its statement in the quotient block can be**: the two store one type. -/
theorem cover_sound (hs : CIBelow P N "Quot.sound" soundCI) {n : Nat} (hn : P "Quot.sound" [n]) : BelowAt P N soundCI [n] :=
  fun φ ls hls he => hs φ ls hls (he ▸ hn)

/-- **Where `Quot.lift` is covered, `Quot.mk` can be**. -/
theorem cover_mk (hl : CIBelow P N "Quot.lift" liftCI) {n v : Nat} (hn : P "Quot.lift" [n, v]) : BelowAt P N mkCI [n] := by
  intro φ ls hls he
  match ls, hls with
  | [l], _ =>
    have hl' := (hl (fun x => if x = "v" then v else n) [.param "u", .param "v"] rfl hn).1
    obtain ⟨h1, h2, -, -, -, ⟨h3, h4⟩, -⟩ := hl'
    have e : l.eval φ = n := by simpa using he
    have e' : [l].map (Level.eval φ) = [n] := by simp [e]
    have h1' : n < N := h1
    have h3' : P "Quot" [n] := h3.1
    have h0 : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) h1'
    have ht : Below P N φ (mkTy l) := ⟨show l.eval φ < N by rw [e]; exact h1', ⟨trivial, trivial, h0⟩, trivial,
      ⟨show P "Quot" ([l].map (Level.eval φ)) by rw [e']; exact h3', trivial⟩, trivial⟩
    refine ⟨ht, And.intro ?_ ?_⟩
    · intro _ h; cases h
    · intro _ _ _ _ _ h; cases h

/-- **The largest set of covered pairs** (the union of all closed ones) covers the statement of `Quot.sound` wherever it covers `Quot.sound`: what
`sound_step` asks. `hone`: the list stores `soundAux` once, as the quotient block does. -/
theorem covered_soundAux (hmem : Decl.defn "Quot.sound" soundCI ∈ ds)
    (hone : ∀ d ∈ ds, ∀ p ∈ d.stores, p.1 = soundAux → d = .defn soundAux soundCI) (hcon : ∀ S, Decl.ind S ∈ ds → S.name ≠ soundAux) {n : Nat}
    (h : ∃ P, DeclsBelow P N ds ∧ P "Quot.sound" [n]) : ∃ P, DeclsBelow P N ds ∧ P soundAux [n] := by
  obtain ⟨P, hP, hn⟩ := h
  refine ⟨_, declsBelow_adjoin hP (c := soundAux) (vs := [n]) (fun d hd p hp hpc => ?_) hcon, .inr ⟨rfl, rfl⟩⟩
  have hd' := hone d hd p hp hpc
  subst hd'
  obtain rfl : p = (soundAux, soundCI) := List.mem_singleton.1 hp
  exact ⟨rfl, cover_sound (hP _ hmem) hn⟩

/-- The same for `Quot.mk`, wherever `Quot.lift` is covered: so `LiftComputes` speaks of every covered use of `Quot.lift`. -/
theorem covered_mk (hmem : Decl.defn "Quot.lift" liftCI ∈ ds)
    (hone : ∀ d ∈ ds, ∀ p ∈ d.stores, p.1 = "Quot.mk" → d = .defn "Quot.mk" mkCI) (hcon : ∀ S, Decl.ind S ∈ ds → S.name ≠ "Quot.mk") {n v : Nat}
    (h : ∃ P, DeclsBelow P N ds ∧ P "Quot.lift" [n, v]) : ∃ P, DeclsBelow P N ds ∧ P "Quot.mk" [n] := by
  obtain ⟨P, hP, hn⟩ := h
  refine ⟨_, declsBelow_adjoin hP (c := "Quot.mk") (vs := [n]) (fun d hd p hp hpc => ?_) hcon, .inr ⟨rfl, rfl⟩⟩
  have hd' := hone d hd p hp hpc
  subst hd'
  obtain rfl : p = ("Quot.mk", mkCI) := List.mem_singleton.1 hp
  exact ⟨rfl, cover_mk (hP _ hmem) hn⟩

end BoundedFragment
