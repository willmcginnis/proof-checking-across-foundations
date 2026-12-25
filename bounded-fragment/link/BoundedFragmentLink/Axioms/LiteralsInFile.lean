/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the link package bounded-fragment/link/ 0.12.0 (first written for 0.10.1). New: what the numbers and strings of an accepted file mean.
-/
import BoundedFragmentLink.Axioms.OneModel
import ProvedCore.VerifyBytes

/-!
# A number of the file is that number, in the model of the file's constants

Lean's kernel gives a number the type `Nat` and takes `n` for `Nat.succ` applied `n` times to `Nat.zero`; it gives a string the type `String` and takes it for `String.ofList` of its characters, each `Char.ofNat` of its code. These are
constants of Lean's own library. The checked declarations have terms built from the file's constants of these names, and for numbers above 256 shorter ones (`natLitTerm`). `FileLiterals`, for every number and string of the file:

* the constants are Lean's own (`LeansOwn`, ProvedCore/KernelNames.lean: compared with the library of Lean 4.34.1 or 4.36.0, two export files, to be read there);
* it is below `numberMax`, or has at most `stringMax` characters: Lean's kernel counts the characters of a string in 32 bits, and refuses numbers above a size;
* the term has the type `Nat` or `String`, by con-leche's rules, and in the model `M` its value is in the value of that type;
* its value in `M` is that of what the kernel takes the number or the string for.

It is proved from the yes: `verifyBytes` asks for the constants, with a proof (`KernelNamesOk`), and for Lean's `Nat.add` and `Nat.mul` where a number above 256 is written (`LeansArithmetic`); by con-leche's rules the short and the long
term for a number are then equal (`Numbers.numLit_num`).
-/

namespace BoundedFragmentLink

open Fragment ProvedCore

universe w

/-- The type of a string. -/
def stringT : Expr := .const "String" []

/-- What Lean's kernel takes a list of characters for. -/
def kernelChars : List Char → Expr
  | [] => .app (.const "List.nil" [.zero]) (.const "Char" [])
  | c :: cs => .app (.app (.app (.const "List.cons" [.zero]) (.const "Char" [])) (.app (.const "Char.ofNat" []) (natSuccChain c.toNat))) (kernelChars cs)

/-- What Lean's kernel takes the string `s` for: `String.ofList` of the list of its characters, each `Char.ofNat` of its code, the code being `Nat.succ` so many times at `Nat.zero`. -/
def kernelString (s : String) : Expr := .app (.const "String.ofList" []) (kernelChars s.toList)

open BoundedFragment.SetLib in
/-- **Every number and every string of the file is what Lean's kernel takes it for**: the constants it is built from are Lean's own, the term for it has the type `Nat` or `String`, and in the model `M` it has the value of that number or
string. -/
def FileLiterals (N : Nat) (V : Type w) [BoundedChain.IndLibB N V] (T : ExportFile.Tables) (fs : List Rec) (M : Name → List Nat → V) : Prop :=
  letI : BoundedFragment.IndLib V := BoundedFragment.IndLib.ofIndLibB N V
  (∀ (i n : Nat) (e : Expr), T.terms[i]? = some (.natVal n) → T.TermSays i e →
    n < numberMax ∧ LeansOwn fs "Nat" ∧ (∀ o : LevelOracle, @Infer o (fileEnvA fs) [] e natT) ∧
    ∀ (φ : Name → Nat) (ρ : Nat → V), BoundedFragment.interp M φ ρ e ∈ˢ BoundedFragment.interp M φ ρ natT ∧ BoundedFragment.interp M φ ρ e = BoundedFragment.interp M φ ρ (natSuccChain n)) ∧
  (∀ (i : Nat) (s : String) (e : Expr), T.terms[i]? = some (.strVal s) → T.TermSays i e →
    s.toList.length ≤ stringMax ∧ LeansOwn fs "Nat" ∧ (∀ n ∈ stringNames, LeansOwn fs n) ∧ (∀ o : LevelOracle, @Infer o (fileEnvA fs) [] e stringT) ∧
    ∀ (φ : Name → Nat) (ρ : Nat → V), BoundedFragment.interp M φ ρ e ∈ˢ BoundedFragment.interp M φ ρ stringT ∧ BoundedFragment.interp M φ ρ e = BoundedFragment.interp M φ ρ (kernelString s))

/-! ## The two terms for a number -/

section
variable [LevelOracle] {env : Env}
-- stated for every level oracle on purpose, as in EveryFile.lean
set_option linter.concreteInstances false

theorem infer_isConst {c : Name} {T : Expr} (h : Numbers.IsConst env c [] T) (hT : T.instL [] [] = T) : Infer env [] (.const c []) T := by
  obtain ⟨ci, hf, hl, rfl⟩ := h
  have h1 : Infer env [] (.const c []) (ci.type.instL ci.lparams []) := .const hf (by rw [hl]; rfl)
  rwa [hl, hT] at h1

theorem infer_chain (h : NatTypes env) : ∀ n, Infer env [] (natSuccChain n) natT
  | 0 => infer_isConst h.zero rfl
  | n + 1 => .app (infer_isConst (T := .pi natT natT) h.succ rfl) .refl (infer_chain h n) .refl

theorem infer_bin {c : Name} (h : Numbers.IsConst env c [] natBinT) {a b : Expr} (ha : Infer env [] a natT) (hb : Infer env [] b natT) :
    Infer env [] (.app (.app (.const c []) a) b) natT :=
  .app (B := natT) (.app (B := .pi natT natT) (infer_isConst h rfl) .refl ha .refl) .refl hb .refl

theorem infer_natLitTerm (h : NatTypes env) (n : Nat) (ha : natLitSmall < n → LeansArithmetic env) : Infer env [] (natLitTerm n) natT := by
  by_cases hn : natLitSmall < n
  · have ha := ha hn
    rw [natLitTerm_large hn]
    exact infer_bin ha.addT (infer_bin ha.mulT (infer_chain h _) (infer_natLitTerm h _ fun _ => ha)) (infer_chain h _)
  · rw [natLitTerm_small (Nat.not_lt.1 hn)]
    exact infer_chain h n
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by unfold natLitSmall; omega)

theorem infer_isConst1 {c u : Name} {T T' : Expr} {l : Level} (h : Numbers.IsConst env c [u] T) (hT : T.instL [u] [l] = T') : Infer env [] (.const c [l]) T' := by
  obtain ⟨ci, hf, hl, rfl⟩ := h
  have h1 : Infer env [] (.const c [l]) (ci.type.instL ci.lparams [l]) := .const hf (by rw [hl]; rfl)
  rwa [hl, hT] at h1

theorem infer_charsLit (h : NatTypes env) (hs : StringTypes env) : ∀ cs : List Char, (∀ c ∈ cs, natLitSmall < c.toNat → LeansArithmetic env) → Infer env [] (Numbers.charsLit cs) (listT charT .zero)
  | [], _ => .app (A := .sort (.succ .zero)) (B := listT (.bvar 0) .zero) (infer_isConst1 hs.nil rfl) .refl (infer_isConst hs.char rfl) .refl
  | c :: cs, ha => by
    have h1 := infer_charsLit h hs cs fun c hc => ha c (List.mem_cons_of_mem _ hc)
    have h2 : Infer env [] (Numbers.charLit c) charT := by
      rw [Numbers.charLit, numLit_eq]
      exact .app (B := charT) (infer_isConst (T := .pi natT charT) hs.ofNat rfl) .refl (infer_natLitTerm h _ (ha c List.mem_cons_self)) .refl
    exact .app (B := listT charT .zero) (.app (B := .pi (listT charT .zero) (listT charT .zero))
      (.app (A := .sort (.succ .zero)) (B := .pi (.bvar 0) (.pi (listT (.bvar 1) .zero) (listT (.bvar 2) .zero))) (infer_isConst1 hs.cons rfl) .refl (infer_isConst hs.char rfl) .refl) .refl h2 .refl) .refl h1 .refl

theorem infer_strLit (h : NatTypes env) (hs : StringTypes env) (s : String) (ha : ∀ c ∈ s.toList, natLitSmall < c.toNat → LeansArithmetic env) : Infer env [] (Numbers.strLit s) stringT :=
  .app (B := stringT) (infer_isConst (T := .pi (listT charT .zero) stringT) hs.ofList rfl) .refl (infer_charsLit h hs _ ha) .refl

end

theorem below_chain {adm : Name → List Nat → Prop} {N : Nat} {φ : Name → Nat} (hz : adm "Nat.zero" []) (hs : adm "Nat.succ" []) : ∀ n, BoundedFragment.Below adm N φ (natSuccChain n)
  | 0 => hz
  | n + 1 => ⟨hs, below_chain hz hs n⟩

theorem below_natLitTerm {adm : Name → List Nat → Prop} {N : Nat} {φ : Name → Nat} (hz : adm "Nat.zero" []) (hs : adm "Nat.succ" []) (n : Nat)
    (ha : natLitSmall < n → adm "Nat.add" [] ∧ adm "Nat.mul" []) : BoundedFragment.Below adm N φ (natLitTerm n) := by
  by_cases hn : natLitSmall < n
  · have ha := ha hn
    rw [natLitTerm_large hn]
    exact ⟨⟨ha.1, ⟨ha.2, below_chain hz hs _⟩, below_natLitTerm hz hs _ fun _ => ha⟩, below_chain hz hs _⟩
  · rw [natLitTerm_small (Nat.not_lt.1 hn)]
    exact below_chain hz hs n
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by unfold natLitSmall; omega)

theorem below_charsLit {adm : Name → List Nat → Prop} {N : Nat} {φ : Name → Nat} (hz : adm "Nat.zero" []) (hs : adm "Nat.succ" []) (hc : adm "Char" []) (hn : adm "List.nil" [0]) (hk : adm "List.cons" [0])
    (ho : adm "Char.ofNat" []) : ∀ cs : List Char, (∀ c ∈ cs, natLitSmall < c.toNat → adm "Nat.add" [] ∧ adm "Nat.mul" []) → BoundedFragment.Below adm N φ (Numbers.charsLit cs)
  | [], _ => ⟨hn, hc⟩
  | c :: cs, ha => by
    refine ⟨⟨⟨hk, hc⟩, ho, ?_⟩, below_charsLit hz hs hc hn hk ho cs fun c hc => ha c (List.mem_cons_of_mem _ hc)⟩
    rw [numLit_eq]
    exact below_natLitTerm hz hs _ (ha c List.mem_cons_self)

open BoundedFragment in
/-- **The short term for a number has the value of the long one**, where the arithmetic is Lean's. -/
theorem natLitTerm_value {V : Type w} [BoundedFragment.IndLib V] {adm : Name → List Nat → Prop} {env : Env} (m : EnvModel V adm env) (hE : EnvBelow adm (SetLib.bound (V := V)) env)
    (h : NatTypes env) (hz : adm "Nat.zero" []) (hs : adm "Nat.succ" []) (n : Nat) (hbig : natLitSmall < n → LeansArithmetic env ∧ adm "Nat.add" [] ∧ adm "Nat.mul" []) (φ : Name → Nat) (ρ : Nat → V) :
    interp m.M φ ρ (natLitTerm n) = interp m.M φ ρ (natSuccChain n) := by
  by_cases hn : natLitSmall < n
  · let _ : LevelOracle := classicalOracle
    obtain ⟨ha, hadd⟩ := hbig hn
    have hb1 := below_natLitTerm (N := SetLib.bound (V := V)) (φ := φ) hz hs n fun _ => hadd
    have hb2 := below_chain (N := SetLib.bound (V := V)) (φ := φ) hz hs n
    obtain ⟨w1, -, hT, m1⟩ := infer_sound (m := m) hE (infer_natLitTerm h n fun _ => ha) ctxBelow_nil hb1 ρ (Sat_nil m.M φ ρ)
    obtain ⟨w2, -, -, m2⟩ := infer_sound (m := m) hE (infer_chain h n) ctxBelow_nil hb2 ρ (Sat_nil m.M φ ρ)
    have hd : DefEq env [] (natLitTerm n) (natSuccChain n) := by
      have := Sw.defEq_to_fragment rfl ((Numbers.numLit_num (Γ := []) ha.mul n).defEq (Numbers.succChain_num n) classicalOracle)
      rwa [numLit_eq, succChain_eq] at this
    exact hT.eq_of_ne_pt m1 m2 (defeq_sound (m := m) hE hd ctxBelow_nil (belowTy_of_below hb1) (belowTy_of_below hb2) ρ (Sat_nil m.M φ ρ) w1 w2)
  · rw [natLitTerm_small (Nat.not_lt.1 hn)]

/-! ## The file -/

-- `letI` (inlined), as in `goodWith_of_fileOk`
set_option linter.style.haveILetI false in
theorem fileLiterals (N : Nat) (V : Type w) [BoundedChain.IndLibB N V] (f : ExportFile.File) (fs : List Rec) (hlit : KernelNamesOk f fs)
    (hcov : ∀ c ci, constantsOf (fileDeclsA fs) c ci → CoveredA fs N c (ci.lparams.map fun _ => 0)) :
    letI : BoundedFragment.IndLib V := BoundedFragment.IndLib.ofIndLibB N V
    ∀ m : BoundedFragment.BlockModel V (CoveredA fs N) (fileEnvA fs), BoundedFragment.EnvBelow (CoveredA fs N) (BoundedFragment.SetLib.bound (V := V)) (fileEnvA fs) → FileLiterals N V f.tables fs m.M := by
  letI : BoundedFragment.IndLib V := BoundedFragment.IndLib.ofIndLibB N V
  intro m hE
  have adm : ∀ {c : Name} {ps : List Name} {T : Expr}, Numbers.IsConst (fileEnvA fs) c ps T → CoveredA fs N c (ps.map fun _ => 0) := by
    rintro c ps T ⟨ci, hf, rfl, -⟩
    rw [fileEnvA, applyAll_eq] at hf
    obtain ⟨d, hd, hm⟩ := storesAll_lookup_some (ds := fileDeclsA fs) (n := c) (e := ci) (by simpa [Env.find?, Env.empty] using hf)
    obtain ⟨l₁, l₂, hl', -⟩ := List.lookup_eq_some_iff.1 hm
    exact hcov c ci ⟨d, hd, by rw [hl']; simp⟩
  have big : ∀ {i : Nat} {t : ExportFile.TermRec}, f.tables.terms[i]? = some t → t.big = true → LeansArithmetic (fileEnvA fs) ∧ CoveredA fs N "Nat.add" [] ∧ CoveredA fs N "Nat.mul" [] :=
    fun hi hb => let h := hlit.big _ _ hi hb; ⟨h, adm h.addT, adm h.mulT⟩
  refine ⟨fun i n e hi he => ?_, fun i s e hi he => ?_⟩
  · cases he with
    | natVal h =>
      rw [hi] at h; cases h
      obtain ⟨hmax, own, ht⟩ := hlit.number i n hi
      have hb : natLitSmall < n → LeansArithmetic (fileEnvA fs) ∧ CoveredA fs N "Nat.add" [] ∧ CoveredA fs N "Nat.mul" [] := fun hn => big hi (by simpa [ExportFile.TermRec.big] using hn)
      have hi := fun o => @infer_natLitTerm o _ ht n fun hn => (hb hn).1
      exact ⟨hmax, own, hi, fun φ ρ => ⟨@BoundedFragment.closed_infer V _ _ _ classicalOracle m.toEnvModel φ hE _ _ (hi _) (below_natLitTerm (adm ht.zero) (adm ht.succ) n fun hn => (hb hn).2) ρ,
        natLitTerm_value m.toEnvModel hE ht (adm ht.zero) (adm ht.succ) n hb φ ρ⟩⟩
    | _ h => rw [hi] at h; cases h
  · cases he with
    | strVal h =>
      rw [hi] at h; cases h
      obtain ⟨hmax, own, ht, own', hs⟩ := hlit.string i s hi
      have hb : ∀ c ∈ s.toList, natLitSmall < c.toNat → LeansArithmetic (fileEnvA fs) ∧ CoveredA fs N "Nat.add" [] ∧ CoveredA fs N "Nat.mul" [] := fun c hc hn =>
        big hi (List.any_eq_true.2 ⟨c, hc, by simpa using hn⟩)
      have hi := fun o => @infer_strLit o _ ht hs s fun c hc hn => (hb c hc hn).1
      have h2 : ∀ (φ : Name → Nat) (ρ : Nat → V) (cs : List Char), (∀ c ∈ cs, natLitSmall < c.toNat → LeansArithmetic (fileEnvA fs) ∧ CoveredA fs N "Nat.add" [] ∧ CoveredA fs N "Nat.mul" []) →
          BoundedFragment.interp m.M φ ρ (Numbers.charsLit cs) = BoundedFragment.interp m.M φ ρ (kernelChars cs) := by
        intro φ ρ cs
        induction cs with
        | nil => intro _; rfl
        | cons c cs ih =>
          intro h
          rw [Numbers.charsLit, kernelChars, Numbers.charLit, numLit_eq]
          simp only [BoundedFragment.interp_app]
          rw [ih fun c hc => h c (List.mem_cons_of_mem _ hc), natLitTerm_value m.toEnvModel hE ht (adm ht.zero) (adm ht.succ) c.toNat (h c List.mem_cons_self)]
      refine ⟨hmax, own, own', hi, fun φ ρ => ⟨@BoundedFragment.closed_infer V _ _ _ classicalOracle m.toEnvModel φ hE _ _ (hi _) ⟨adm hs.ofList, ?_⟩ ρ, ?_⟩⟩
      · exact below_charsLit (adm ht.zero) (adm ht.succ) (adm hs.char) (adm hs.nil) (adm hs.cons) (adm hs.ofNat) _ fun c hc hn => (hb c hc hn).2
      · rw [Numbers.strLit, kernelString, BoundedFragment.interp_app, BoundedFragment.interp_app, h2 φ ρ _ hb]
    | _ h => rw [hi] at h; cases h

end BoundedFragmentLink
