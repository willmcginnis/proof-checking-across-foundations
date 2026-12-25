/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the link package bounded-fragment/link/. The proof of `LeftOutBindersStatement`.
-/
import BoundedFragmentLinkTests.LeftOutBindersStatement
import BoundedFragmentLinkTests.Axioms.PropextFile

/-!
# The proof of `LeftOutBindersStatement`

* `box_says`: what the records of `boxFile` say, term by term, with the two-binder term for `s.0`.
* `box_accepted`: con-leche's check of the two declarations; what needs a reduction, the type of `bad`'s value, is written out by hand (`wrong_ty`).
* `value`: in every model, by the recursor's rule, the term's value at `Box.mk` of a true proposition is the function on the truth values that is constantly true.
* `graph_not_truth`: in `ZFSet` that function, a graph, has two members, so it is no truth value; and it is not the point. So it is neither the field nor a proof.
-/

namespace BoundedFragmentLinkTests.LeftOut

open Fragment Checker.Translate ProvedCore ProvedCore.ExportFile BoundedFragmentLink

/-! ## What the records say -/

section Says

abbrev bT : Tables := boxFile.tables

def boxNames : List Lean.Name :=
  [.anonymous, .str .anonymous "Box", .str (.str .anonymous "Box") "mk", .str (.str .anonymous "Box") "rec", .str .anonymous "u", .str .anonymous "motive",
    .str .anonymous "t", .str .anonymous "a", .str .anonymous "bad", .str .anonymous "s"]

theorem name_zero {a : Lean.Name} (h : bT.NameIs 0 a) : a = .anonymous := by cases h; rfl

theorem name_one {a : Lean.Name} (h : bT.NameIs 1 a) : a = .str .anonymous "Box" := by
  cases h with
  | str h hP =>
    simp [bT, File.tables, boxFile] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [name_zero hP]
  | num h _ => simp [bT, File.tables, boxFile] at h

theorem name_mem {i : Nat} {a : Lean.Name} (h : bT.NameIs i a) : a ∈ boxNames := by
  cases h with
  | anonymous => simp [boxNames]
  | @str i p s P h hP =>
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [bT, File.tables, boxFile] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
      first
      | (rw [name_zero hP]; simp [boxNames])
      | (rw [name_one hP]; simp [boxNames])
  | @num i p n P h _ => rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [bT, File.tables, boxFile] at h

theorem names_apart : ∀ a ∈ boxNames, ∀ b ∈ boxNames, nameText a = nameText b → a = b := by decide +kernel

theorem n1 : bT.NameSays 1 "Box" := ⟨.str .anonymous "Box", .str (p := 0) rfl .anonymous, by decide +kernel⟩
theorem n2 : bT.NameSays 2 "Box.mk" := ⟨.str (.str .anonymous "Box") "mk", .str (p := 1) rfl (.str (p := 0) rfl .anonymous), by decide +kernel⟩
theorem n3 : bT.NameSays 3 "Box.rec" := ⟨.str (.str .anonymous "Box") "rec", .str (p := 1) rfl (.str (p := 0) rfl .anonymous), by decide +kernel⟩
theorem n4 : bT.NameSays 4 "u" := ⟨.str .anonymous "u", .str (p := 0) rfl .anonymous, by decide +kernel⟩
theorem n8 : bT.NameSays 8 "bad" := ⟨.str .anonymous "bad", .str (p := 0) rfl .anonymous, by decide +kernel⟩

/-- `Box.mk` at the nearest variable. -/
def mk0 : Expr := .app (.const "Box.mk" []) (.bvar 0)
def mot : Expr := .pi box (.sort (.param "u"))
/-- The recursor's premise: one binder. -/
def minor : Expr := .pi prop (.app (.bvar 1) mk0)
def recTy : Expr := .pi mot (.pi minor (.pi box (.app (.bvar 2) (.bvar 0))))
def ruleR : Expr := .lam mot (.lam minor (.lam prop (.app (.bvar 1) (.bvar 0))))

open Loose (TermSays)

theorem t0 : TermSays bT 0 (.sort (.succ .zero)) := .sort (u := 1) rfl (.succ (a := 0) rfl .zero)
theorem t1 : TermSays bT 1 prop := .sort (u := 0) rfl .zero
theorem t2 : TermSays bT 2 box := .const (n := 1) (us := []) rfl n1 .nil
theorem t3 : TermSays bT 3 (.pi prop box) := .forallE (x := 7) (bi := .default) (t := 1) (b := 2) rfl t1 t2
theorem t4 : TermSays bT 4 (.sort (.param "u")) := .sort (u := 2) rfl (.param (n := 4) rfl n4)
theorem t5 : TermSays bT 5 mot := .forallE (x := 6) (bi := .default) (t := 2) (b := 4) rfl t2 t4
theorem t6 : TermSays bT 6 (.bvar 1) := .bvar rfl
theorem t7 : TermSays bT 7 (.const "Box.mk" []) := .const (n := 2) (us := []) rfl n2 .nil
theorem t8 : TermSays bT 8 (.bvar 0) := .bvar rfl
theorem t9 : TermSays bT 9 mk0 := .app (f := 7) (a := 8) rfl t7 t8
theorem t10 : TermSays bT 10 (.app (.bvar 1) mk0) := .app (f := 6) (a := 9) rfl t6 t9
theorem t11 : TermSays bT 11 minor := .forallE (x := 7) (bi := .default) (t := 1) (b := 10) rfl t1 t10
theorem t12 : TermSays bT 12 (.bvar 2) := .bvar rfl
theorem t13 : TermSays bT 13 (.app (.bvar 2) (.bvar 0)) := .app (f := 12) (a := 8) rfl t12 t8
theorem t14 : TermSays bT 14 (.pi box (.app (.bvar 2) (.bvar 0))) := .forallE (x := 6) (bi := .default) (t := 2) (b := 13) rfl t2 t13
theorem t15 : TermSays bT 15 (.pi minor (.pi box (.app (.bvar 2) (.bvar 0)))) := .forallE (x := 2) (bi := .default) (t := 11) (b := 14) rfl t11 t14
theorem t16 : TermSays bT 16 recTy := .forallE (x := 5) (bi := .implicit) (t := 5) (b := 15) rfl t5 t15
theorem t17 : TermSays bT 17 (.app (.bvar 1) (.bvar 0)) := .app (f := 6) (a := 8) rfl t6 t8
theorem t18 : TermSays bT 18 (.lam prop (.app (.bvar 1) (.bvar 0))) := .lam (x := 7) (bi := .default) (t := 1) (b := 17) rfl t1 t17
theorem t19 : TermSays bT 19 (.lam minor (.lam prop (.app (.bvar 1) (.bvar 0)))) := .lam (x := 2) (bi := .default) (t := 11) (b := 18) rfl t11 t18
theorem t20 : TermSays bT 20 ruleR := .lam (x := 5) (bi := .default) (t := 5) (b := 19) rfl t5 t19
theorem t21 : TermSays bT 21 (.pi prop prop) := .forallE (x := 7) (bi := .default) (t := 1) (b := 1) rfl t1 t1
theorem t22 : TermSays bT 22 (.pi box (.pi prop prop)) := .forallE (x := 9) (bi := .default) (t := 2) (b := 21) rfl t2 t21

/-- `Box` is a structure without parameters, with one field, and the premise of its recursor has one binder. -/
theorem box_structure : bT.Structure "Box" 0 1 1 :=
  ⟨0, _, _, _, 11, rfl, n1, rfl, rfl, rfl, .next (b := 15) rfl (.here (t := 11) rfl), .next (b := 10) rfl (.stop (t := .app 6 9) rfl (by simp))⟩

/-- The record `s.0`, by the clause without the binder count. -/
theorem t23 : TermSays bT 23 wrongProjection := by
  have h := TermSays.proj (T := bT) (i := 23) (n := 1) (k := 0) (s := 8) (levels := [.succ .zero]) (params := []) (motive := .lam box (.pi prop prop)) (binders := [prop, prop])
    rfl n1 box_structure t8 (by decide) rfl
  rw [show ("Box" : Name) ++ ".rec" = "Box.rec" by decide +kernel] at h
  exact h

theorem t24 : TermSays bT 24 (.lam box wrongProjection) := .lam (x := 9) (bi := .default) (t := 2) (b := 23) rfl t2 t23

def boxTy : FIndType := ⟨⟨"Box", [], .sort (.succ .zero)⟩, 0, 0, ["Box.mk"]⟩
def boxMk : FCtor := ⟨⟨"Box.mk", [], .pi prop box⟩, "Box", 0, 1, some 0, some "Box"⟩
def boxRec : FRec := ⟨⟨"Box.rec", ["u"], recTy⟩, 0, 1, 1, 0, false, [⟨"Box.mk", 1, ruleR⟩]⟩

theorem boxBlock_eq : boxBlock = .induct [boxTy] [boxMk] [boxRec] := rfl

theorem box_says : Loose.Says boxFile boxRecs where
  decls := by
    refine .one ?_ (.one ?_ .nil)
    · rw [boxBlock_eq]
      refine .ind ⟨⟨n1, .nil, t0⟩, rfl, rfl, .cons n2 .nil, rfl⟩ (.cons ⟨⟨n2, .nil, t3⟩, ?_, rfl, rfl, rfl, ⟨_, rfl, n1⟩, rfl⟩ .nil)
        (.cons ⟨⟨n3, .cons n4 .nil, t16⟩, rfl, rfl, rfl, rfl, rfl, .cons ⟨n2, rfl, t20⟩ .nil, rfl⟩ .nil)
      decide +kernel
    · exact .defn ⟨n8, .nil, t22⟩ t24
  apart := fun _ _ a b ha hb h => names_apart a (name_mem ha) b (name_mem hb) h

/-- The file has no number and no string. -/
theorem box_terms : ∀ t ∈ bT.terms, (∀ n, t ≠ .natVal n) ∧ (∀ s, t ≠ .strVal s) ∧ t.big = false := by
  intro t ht
  simp only [bT, File.tables, boxFile, List.filterMap_cons, List.filterMap_nil, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by simp, rfl⟩

theorem box_names : KernelNamesOk boxFile boxRecs where
  names := fun n h h' => absurd h' ((by decide +kernel : ∀ n ∈ kernelNames, n ∉ boxRecs.flatMap Rec.declares) n h)
  nested := by decide +kernel
  number := fun _ n h => absurd rfl ((box_terms _ (Array.mem_of_getElem? h)).1 n)
  string := fun _ s h => absurd rfl ((box_terms _ (Array.mem_of_getElem? h)).2.1 s)
  big := fun _ t h hb => by rw [(box_terms _ (Array.mem_of_getElem? h)).2.2] at hb; cases hb

end Says

/-! ## The check of the declarations -/

section Check

open BoundedFragmentLinkTests.PropextFile (typeOf typeOf_sound has_type has_sort spec_of)

def mkSpec : CtorSpec := ⟨"Box.mk", [.ordinary prop], []⟩
def boxS : IndSpec := ⟨⟨"Box", [], [], [], .succ .zero, [mkSpec], "Box.rec", true, "u"⟩, none⟩

theorem box_spec : specOfE [boxTy] [boxMk] [boxRec] = .ok boxS := spec_of (by decide +kernel)

theorem box_ann : annConsumedRec boxS = [] := by decide +kernel

theorem box_matches : BlockMatches [boxTy] [boxMk] [boxRec] boxS := by
  refine ⟨boxTy, boxRec, rfl, rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel, rfl, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro c hc
  obtain rfl : c = mkSpec := by simpa [boxS] using hc
  exact ⟨boxMk, by simp [boxMk, mkSpec], rfl, by decide +kernel⟩

abbrev B0 : Fragment.Env := Env.empty
abbrev B1 : Fragment.Env := (Decl.ind boxS).apply B0
def badTy : Expr := .pi box (.pi prop prop)
def badV : Expr := .lam box wrongProjection

variable [o : LevelOracle]

-- stated for every level oracle on purpose, as in EveryFileTwo.lean
set_option linter.concreteInstances false

theorem box_ok : IndOk B0 boxS := by
  have hnp : boxS.NeverProp := (LevelOracle.le_iff _ _).2 fun φ => by simp [boxS, Level.eval]
  show boxS.Ok B0
  refine ⟨by decide +kernel, by decide +kernel, ⟨by simp [boxS], by simp [boxS], by decide +kernel, ?_, by decide +kernel, by decide +kernel,
    fun N h => by cases h⟩, has_type (by decide +kernel), ?_, fun _ h => absurd hnp h, has_type (by decide +kernel)⟩
  · intro c hc
    obtain rfl : c = mkSpec := by simpa [boxS] using hc
    refine ⟨?_, ?_, rfl, by simp [mkSpec]⟩
    · intro i f h
      rcases i with _ | i <;> simp [mkSpec] at h
      subst h
      exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
    · intro i f h
      rcases i with _ | i <;> simp [mkSpec] at h
      subst h
      intro j g hg _
      simp [mkSpec] at hg
  · intro c hc
    obtain rfl : c = mkSpec := by simpa [boxS] using hc
    refine ⟨has_sort (by decide +kernel), ?_, ?_, has_type (by decide +kernel)⟩
    · intro i A h
      rcases i with _ | i
      · obtain rfl : A = prop := by simpa [mkSpec, IndSpec.fieldCtx, IndSpec.fieldDom] using h.symm
        exact ⟨_, .succ .zero, .sort, .refl, .inr ((LevelOracle.le_iff _ _).2 fun φ => Nat.le_refl _), fun _ h => absurd hnp h⟩
      · simp [mkSpec, IndSpec.fieldCtx] at h
    · intro i tele es h
      rcases i with _ | i <;> simp [mkSpec] at h

/-- **The wrong term is well typed**: the premise's type is `Prop → Prop` once the motive is applied. -/
theorem wrong_ty : Infer B1 [box] wrongProjection (.app (.lam box (.pi prop prop)) (.bvar 0)) := by
  have hbox : Infer B1 [box] box (.sort (.succ .zero)) := typeOf_sound (by decide +kernel)
  have h0 : Infer B1 [box] (.const "Box.rec" [.succ .zero]) (recTy.instL ["u"] [.succ .zero]) := typeOf_sound (by decide +kernel)
  have h1 : Infer B1 [box] (.lam box (.pi prop prop)) (.pi box (.sort (.imax (.succ .zero) (.succ .zero)))) := .lam hbox .refl (.pi .sort .refl .sort .refl)
  have h2 : Infer B1 [box] (.lam prop (.lam prop (.bvar 1))) (.pi prop (.pi prop prop)) := .lam .sort .refl (.lam .sort .refl (.bvar (A := prop) rfl))
  have a1 := Infer.app h0 .refl h1 (.pi .refl (.sort ((LevelOracle.eq_iff _ _).2 fun φ => rfl)))
  have a2 := Infer.app (B := .pi box (.app (.lam box (.pi prop prop)) (.bvar 0))) a1 .refl h2 (.pi .refl (.symm (.redL .beta .refl)))
  exact Infer.app (B := .app (.lam box (.pi prop prop)) (.bvar 0)) a2 .refl (.bvar (i := 0) (A := box) rfl) .refl

theorem bad_ok : DefOk B1 "bad" ⟨[], badTy, .defn badV⟩ :=
  ⟨by decide +kernel, has_sort (by decide +kernel), ⟨badV, _, rfl, .lam (typeOf_sound (e := box) (T := .sort (.succ .zero)) (by decide +kernel)) .refl wrong_ty,
    .pi .refl (.redL .beta .refl), by decide +kernel⟩, by decide +kernel⟩

end Check

theorem box_fileOk : FileOk false Env.empty boxRecs := by
  have cons1 : ∀ (o : LevelOracle) (E : Fragment.Env) (d : Decl), @Decl.Ok o E d → @Checks o E [d] := fun o E d h => .cons h .nil
  have hd : toDecls boxBlock .accepted = [.ind boxS] := toDecls_ind box_spec
  refine .cons (f := .decl boxBlock) ⟨fun o => ?_, ⟨boxS, box_spec, box_matches⟩, ⟨⟨boxS, box_spec, by rw [box_ann]; simp⟩, by decide +kernel⟩, fun h => by cases h⟩ ?_
  · rw [hd]; exact cons1 o _ _ (@box_ok o)
  rw [show recDecls (.decl boxBlock) = [.ind boxS] from hd]
  exact .cons (f := .decl (.defn _ _)) ⟨fun o => cons1 o _ _ (@bad_ok o), trivial, by simp only [AnnOk]; decide +kernel, fun h => by cases h⟩ .nil

/-- What the file stores. -/
theorem box_decls : fileDeclsA boxRecs = [.ind boxS, .defn "bad" ⟨[], badTy, .defn badV⟩] := by
  show toDecls boxBlock .accepted ++ _ = _
  rw [show toDecls boxBlock .accepted = [.ind boxS] from toDecls_ind box_spec]
  rfl

/-- The level values the file reaches from 0. -/
def boxPairs : List (Name × List Nat) := [("Box", []), ("Box.mk", []), ("Box.rec", [0]), ("Box.rec", [1]), ("bad", [])]

theorem box_accepted : Accepted boxRecs :=
  ⟨box_fileOk, boxPairs, by rw [box_decls]; decide +kernel, by rw [box_decls]; decide +kernel⟩

/-! ## The value of the term, in every model -/

section Value

open BoundedFragment BoundedFragment.SetLib

universe u

variable {V : Type u} [BoundedFragment.SetLib V]

/-- **At `Box.mk` of a true proposition the term's value is the function that is constantly that proposition**: the recursor's rule, at the motive and the premise the term has. -/
theorem value (hb : 1 ≤ bound (V := V)) (M : Name → List Nat → V) (φ : Name → Nat) (ρ : Nat → V)
    (hmk : M "Box.mk" [] ∈ˢ piV (typeU 0) fun _ => M "Box" [])
    (hr : BoundedFragment.RuleHolds M (valOf ["u"] [1]) (M "Box.rec" [1]) recTy 2 0 ⟨"Box.mk", 1, ruleR, none, false⟩) :
    BoundedFragment.interp M φ (cons (app (M "Box.mk" []) one) ρ) wrongProjection = lamV (typeU 0) fun _ => one := by
  have hone : (one : V) ∈ˢ typeU 0 := mem_typeU_zero.2 one_mem_univ_zero
  have hP : (typeU 0 : V) ∈ˢ typeU 1 := typeU_mem_typeU_succ 0 hb
  have hPP : piV (typeU 0 : V) (fun _ => typeU 0) ∈ˢ typeU 1 := piV_mem_typeU (u := 1) (v := 1) hb hb hP fun _ _ => hP
  have hu : valOf ["u"] [1] "u" = 1 := by decide +kernel
  have hm : lamV (M "Box" []) (fun _ => piV (typeU 0 : V) fun _ => typeU 0) ∈ˢ piV (M "Box" []) fun _ => typeU (valOf ["u"] [1] "u") := by
    rw [hu]; exact lamV_mem (fun _ _ => hPP) fun _ _ => IsTy_typeU 1 hb
  have hk : lamV (typeU 0 : V) (fun a => lamV (typeU 0) fun _ => a) ∈ˢ
      piV (typeU 0) fun a => app (lamV (M "Box" []) fun _ => piV (typeU 0 : V) fun _ => typeU 0) (app (M "Box.mk" []) a) := by
    rw [piV_congr (B' := fun _ => piV (typeU 0 : V) fun _ => typeU 0) fun a ha => app_lamV (F := fun _ => piV (typeU 0 : V) fun _ => typeU 0) (app_mem_piV hmk ha)]
    exact lamV_mem (fun a ha => lamV_mem (fun _ _ => ha) fun _ _ => IsTy_typeU 0 (Nat.zero_le _)) fun _ _ => IsTy_piV
  have h := hr 0 1 (by decide +kernel) (by decide +kernel)
    [lamV (M "Box" []) fun _ => piV (typeU 0 : V) fun _ => typeU 0, lamV (typeU 0 : V) fun a => lamV (typeU 0) fun _ => a] [one] _ _ _ _ _
    rfl ⟨hm, hk, BoundedFragment.TeleFitV_nil _ _ _ _⟩ rfl rfl ⟨hone, BoundedFragment.TeleFitV_nil _ _ _ _⟩ rfl
  have h2 : app (app (app (BoundedFragment.interp M (valOf ["u"] [1]) base ruleR) (lamV (M "Box" []) fun _ => piV (typeU 0 : V) fun _ => typeU 0))
      (lamV (typeU 0 : V) fun a => lamV (typeU 0) fun _ => a)) one = lamV (typeU 0) fun _ => one := by
    unfold ruleR
    rw [BoundedFragment.interp_lam, app_lamV (show _ ∈ˢ BoundedFragment.interp M _ _ mot from hm), BoundedFragment.interp_lam,
      app_lamV (show _ ∈ˢ BoundedFragment.interp M _ _ minor from hk), BoundedFragment.interp_lam, app_lamV (show _ ∈ˢ BoundedFragment.interp M _ _ prop from hone)]
    exact app_lamV hone
  exact h.trans h2

end Value

/-! ## It is neither the field nor a proof -/

/-- The set theory `zf3` as the fragment reads it. -/
noncomputable abbrev zfLib : BoundedFragment.SetLib ZFSet.{4} := (@BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{4} zf3).toSetLib

open BoundedFragment.SetLib in
/-- **A function on the truth values is no truth value**: as a set of pairs it has two members. -/
theorem graph_not_truth : ¬ @Mem _ zfLib (@graph _ zfLib (fun _ => @one _ zfLib) (@typeU _ zfLib 0)) (@univ _ zfLib 0) := by
  let _ := zfLib
  intro h
  have h1 := mem_univ_zero.1 h
  have key : ∀ x : ZFSet.{4}, x ∈ˢ (typeU 0 : ZFSet.{4}) → ZFSet.pair x (one : ZFSet.{4}) = pt := fun x hx =>
    h1 _ (show ZFSet.pair x (one : ZFSet.{4}) ∈ Route3.graphS (fun _ => (one : ZFSet.{4})) (typeU 0) from Route3.kpair_mem_graphS.2 ⟨hx, rfl⟩)
  have h2 := (key one (mem_typeU_zero.2 one_mem_univ_zero)).trans (key (truthVal False) (mem_typeU_zero.2 (truthVal_mem_univ_zero False))).symm
  exact one_ne_truthVal_false (ZFSet.pair_inj.1 h2).1

open BoundedFragment.SetLib in
theorem box_not_fields (M : Name → List Nat → ZFSet.{4}) (hM : @ModelOf 3 ZFSet.{4} zf3 boxRecs M) : ¬ @Loose.FileProjections boxFile.tables 3 ZFSet.{4} zf3 boxRecs M := by
  let _ := zf3
  let _ : BoundedFragment.IndLib ZFSet.{4} := BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{4}
  intro hF
  obtain ⟨hok, A, hlev, hcov⟩ := box_accepted
  have g := goodWith_of_fileOk 3 ZFSet.{4} boxRecs A hok hlev hcov
  have hSd : Decl.ind boxS ∈ fileDeclsA boxRecs := by rw [box_decls]; simp
  have hbd : Decl.defn "bad" ⟨[], badTy, .defn badV⟩ ∈ fileDeclsA boxRecs := by rw [box_decls]; simp
  -- the constants, where they are stored and covered
  have cI : constantsOf (fileDeclsA boxRecs) "Box" boxS.indInfo := ⟨_, hSd, (mem_stores_plain rfl).2 (.inr (.inr rfl))⟩
  have cK : constantsOf (fileDeclsA boxRecs) "Box.mk" (boxS.ctorInfo mkSpec) := ⟨_, hSd, (mem_stores_plain rfl).2 (.inr (.inl ⟨mkSpec, by simp [boxS], rfl⟩))⟩
  have cR : constantsOf (fileDeclsA boxRecs) "Box.rec" boxS.recInfo := ⟨_, hSd, (mem_stores_plain rfl).2 (.inl rfl)⟩
  have cB : constantsOf (fileDeclsA boxRecs) "bad" ⟨[], badTy, .defn badV⟩ := ⟨_, hbd, BoundedFragment.mem_stores_defn.2 rfl⟩
  have vR : CoveredA boxRecs 3 "Box.rec" [1] := g.covered_rec boxS hSd [] (g.covered _ _ cI) 1 (by decide)
  have hmk : M "Box.mk" [] ∈ˢ piV (typeU 0) fun _ => M "Box" [] := (hM.1 _ _ cK [] rfl (g.covered _ _ cK)).1
  have hr : BoundedFragment.RuleHolds M (valOf ["u"] [1]) (M "Box.rec" [1]) recTy 2 0 ⟨"Box.mk", 1, ruleR, none, false⟩ := by
    have h := (hM.1 _ _ cR [1] rfl vR).2
    rw [show boxS.recInfo.kind = .recursor 0 1 1 0 [⟨"Box.mk", 1, ruleR, none, false⟩] by decide +kernel, show boxS.recInfo.type = recTy by decide +kernel,
      show boxS.recInfo.lparams = ["u"] by decide +kernel] at h
    exact h 0 _ rfl
  have hval := value (V := ZFSet.{4}) (show 1 ≤ 3 by decide) M (fun _ => 0) (fun _ => pt) hmk hr
  have hs : app (M "Box.mk" []) one ∈ˢ M "Box" [] := app_mem_piV hmk (mem_typeU_zero.2 one_mem_univ_zero)
  have hne : lamV (typeU 0 : ZFSet.{4}) (fun _ => one) ≠ pt := lamV_ne_pt_of (mem_typeU_zero.2 one_mem_univ_zero) (ne_pt_of_mem_univ_zero one_mem_univ_zero)
  -- what the statement about projections says of `bad`'s value at that element
  obtain ⟨S, c, f, E, us, as, vs, h1, -, h2, -, -, -, h3, h4, -, h5, -, h6, -, h7⟩ :=
    hF "bad" [] badV (.defnValue (C := ⟨"bad", [], badTy⟩) (by simp [boxRecs, badTy, badV])) (fun _ => 0) (g.covered _ _ cB) (fun _ => pt) wrongProjection _
      (.lamBody hs .whole) 23 1 0 8 rfl t23
  obtain rfl : S = boxS := by rw [box_decls] at h1; simpa using h1
  obtain rfl : c = mkSpec := by simpa [boxS] using h2.symm
  obtain rfl : us = [] := List.eq_nil_of_length_eq_zero h5
  obtain rfl : as = [] := List.eq_nil_of_length_eq_zero h3
  obtain ⟨v, rfl⟩ : ∃ v, vs = [v] := List.length_eq_one_iff.1 h4
  have hv : v ∈ˢ (typeU 0 : ZFSet.{4}) := by
    have h := h6 (fun _ => pt)
    rw [show (boxS.ctorType mkSpec).instL boxS.lparams [] = .pi prop box by decide +kernel] at h
    exact h.1
  rw [hval] at h7
  rcases h7 with h | ⟨P, hP, h⟩
  · obtain rfl : v = _ := by simpa using h
    rw [mem_typeU_zero, lamV_eq_graph hne] at hv
    exact graph_not_truth hv
  · exact hne (eq_pt_of_mem_univ_zero hP h)

/-- **`boxFile`: everything a yes asks but the binder count, and its projection is not the field.** -/
theorem leftOutBinders : LeftOutBindersStatement where
  inOrder := by decide +kernel
  reads := box_says
  names := box_names
  accepted := box_accepted
  not_fields := box_not_fields

end BoundedFragmentLinkTests.LeftOut
