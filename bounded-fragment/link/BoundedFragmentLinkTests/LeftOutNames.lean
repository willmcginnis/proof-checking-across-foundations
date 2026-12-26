/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the link package bounded-fragment/link/. The proof of `LeftOutNamesStatement`.
-/
import BoundedFragmentLinkTests.LeftOutNamesStatement

namespace BoundedFragmentLinkTests.LeftOut

open Fragment Checker.Translate ProvedCore ProvedCore.ExportFile BoundedFragmentLink

/-! ## Reading the two tables -/

/-- A list giving a name at every possible index suffices to check separation. -/
private theorem apart_of_list (T : Tables) (ns : List Lean.Name)
    (size : T.names.size + 1 = ns.length)
    (rows : ∀ i : Fin ns.length, T.NameIs i ns[i.val])
    (inj : ∀ a ∈ ns, ∀ b ∈ ns, nameText a = nameText b → a = b) :
    ∀ i j a b, T.NameIs i a → T.NameIs j b → nameText a = nameText b → a = b := by
  have mem : ∀ i a, T.NameIs i a → a ∈ ns := by
    intro i a ha
    have hi : i < ns.length := size ▸ Nat.lt_succ_of_le ha.le
    rw [ha.unique (rows ⟨i, hi⟩)]
    exact List.getElem_mem hi
  exact fun i j a b ha hb => inj a (mem i a ha) b (mem j b hb)

private theorem names_read : namesFile.Says namesRecs where
  decls := by
    have t : namesFile.tables.NameSays 1 "~" :=
      ⟨.str .anonymous "~", .str (p := 0) rfl .anonymous, by decide⟩
    have a : namesFile.tables.NameSays 3 "Nat.add" :=
      ⟨.str (.str .anonymous "Nat") "add", .str (p := 2) rfl (.str (p := 0) rfl .anonymous), by decide⟩
    have u : namesFile.tables.TermSays 0 (.sort (.succ .zero)) :=
      .sort (u := 1) rfl (.succ (a := 0) rfl .zero)
    exact .one (.defn ⟨t, .nil, u⟩ (.sort (u := 0) rfl .zero))
      (.one (.defn ⟨a, .nil, u⟩ (.const rfl t .nil)) .nil)
  apart := by
    refine apart_of_list _ [.anonymous, .str .anonymous "~", .str .anonymous "Nat",
      .str (.str .anonymous "Nat") "add"] rfl ?_ (by decide)
    simp only [List.length_cons, List.length_nil, Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨.anonymous, .str (p := 0) rfl .anonymous, .str (p := 0) rfl .anonymous,
      .str (p := 2) rfl (.str (p := 0) rfl .anonymous), trivial⟩

private theorem numbers_read : numbersFile.Says numbersRecs where
  decls := by
    have t : numbersFile.tables.NameSays 1 "~" :=
      ⟨.str .anonymous "~", .str (p := 0) rfl .anonymous, by decide⟩
    have z : numbersFile.tables.NameSays 3 "Nat.zero" :=
      ⟨.str (.str .anonymous "Nat") "zero", .str (p := 2) rfl (.str (p := 0) rfl .anonymous), by decide⟩
    have s : numbersFile.tables.NameSays 4 "Nat.succ" :=
      ⟨.str (.str .anonymous "Nat") "succ", .str (p := 2) rfl (.str (p := 0) rfl .anonymous), by decide⟩
    have e : numbersFile.tables.NameSays 5 "zero_is_one" :=
      ⟨.str .anonymous "zero_is_one", .str (p := 0) rfl .anonymous, by decide⟩
    have p : numbersFile.tables.TermSays 1 (.sort .zero) := .sort (u := 0) rfl .zero
    have T : numbersFile.tables.TermSays 2 tilde := .const rfl t .nil
    have v : numbersFile.tables.TermSays 3 (.bvar 0) := .bvar rfl
    have P : numbersFile.tables.TermSays 8 (.pi tilde (.sort .zero)) :=
      .forallE (x := 6) (bi := .default) rfl T p
    have h : numbersFile.tables.TermSays 11 (.app (.bvar 0) (natLitTerm 0)) :=
      .app (a := 9) rfl v (.natVal rfl)
    have b : numbersFile.tables.TermSays 13 (.app (.bvar 1) (natLitTerm 1)) :=
      .app (f := 12) (a := 10) rfl (.bvar rfl) (.natVal rfl)
    refine .one (.defn ⟨t, .nil, .sort (u := 1) rfl (.succ (a := 0) rfl .zero)⟩ p) ?_
    refine .one (.defn ⟨z, .nil, T⟩ (.forallE (x := 6) (bi := .default) rfl p v)) ?_
    refine .one (.defn ⟨s, .nil, .forallE (x := 6) (bi := .default) rfl T T⟩
      (.lam (x := 6) (bi := .default) (b := 6) rfl T (.const rfl z .nil))) ?_
    exact .one (.thm ⟨e, .nil, .forallE (x := 7) (bi := .default) (b := 14) rfl P
      (.forallE (x := 8) (bi := .default) rfl h b)⟩
      (.lam (x := 7) (bi := .default) (b := 16) rfl P (.lam (x := 8) (bi := .default) rfl h v))) .nil
  apart := by
    refine apart_of_list _ [.anonymous, .str .anonymous "~", .str .anonymous "Nat",
      .str (.str .anonymous "Nat") "zero", .str (.str .anonymous "Nat") "succ",
      .str .anonymous "zero_is_one", .str .anonymous "p", .str .anonymous "P", .str .anonymous "h"]
      rfl ?_ (by decide)
    simp only [List.length_cons, List.length_nil, Fin.forall_fin_succ, Fin.forall_fin_zero]
    have n : numbersFile.tables.NameIs 2 (.str .anonymous "Nat") := .str (p := 0) rfl .anonymous
    exact ⟨.anonymous, .str (p := 0) rfl .anonymous, n, .str (p := 2) rfl n, .str (p := 2) rfl n,
      .str (p := 0) rfl .anonymous, .str (p := 0) rfl .anonymous, .str (p := 0) rfl .anonymous,
      .str (p := 0) rfl .anonymous, trivial⟩

private theorem names_terms {i : Nat} {t : TermRec} (h : namesFile.tables.terms[i]? = some t) :
    t = .sort 1 ∨ t = .sort 0 ∨ t = .const 1 [] := by
  have ht := Array.mem_of_getElem? h
  change t ∈ #[.sort 1, .sort 0, .const 1 []] at ht
  simpa using ht

private theorem names_rest : AllButNames namesFile namesRecs where
  nested := by
    intro n hn
    simp [namesRecs, Rec.declares] at hn
    rcases hn with rfl | rfl <;> decide
  number := by
    intro i n h
    have := names_terms h
    simp at this
  string := by
    intro i s h
    have := names_terms h
    simp at this
  big := by
    intro i t h hb
    rcases names_terms h with rfl | rfl | rfl <;> cases hb

/-! ## Checking the declarations -/

private def type1 : Expr := .sort (.succ .zero)
private def tildeInfo : ConstInfo := ⟨[], type1, .defn prop⟩
private def zeroInfo : ConstInfo := ⟨[], tilde, .defn (.pi prop (.bvar 0))⟩
private def succInfo : ConstInfo := ⟨[], .pi tilde tilde, .defn (.lam tilde (.const "Nat.zero" []))⟩

private def E₁ := Fragment.Env.empty.add "~" tildeInfo
private def E₂ := E₁.add "Nat.zero" zeroInfo
private def E₃ := E₂.add "Nat.succ" succInfo

private theorem tilde_ok : RecOk false Fragment.Env.empty (.decl (.defn ⟨"~", [], type1⟩ prop)) := by
  refine ⟨fun o => .cons ?_ .nil, trivial, rfl, by simp⟩
  exact ⟨rfl, ⟨_, _, .sort (u := .succ .zero), .refl⟩,
    ⟨_, _, rfl, .sort (u := .zero), .refl, by decide⟩, by decide⟩

private theorem add_ok : RecOk false E₁ (.decl (.defn ⟨"Nat.add", [], type1⟩ tilde)) := by
  refine ⟨fun o => .cons ?_ .nil, trivial, rfl, by simp⟩
  exact ⟨by decide, ⟨_, _, .sort (u := .succ .zero), .refl⟩,
    ⟨_, _, rfl, .const (ci := tildeInfo) rfl rfl, .refl, by decide⟩, by decide⟩

private theorem names_accepted : Accepted namesRecs :=
  ⟨.cons tilde_ok (.cons add_ok .nil), [("~", []), ("Nat.add", [])], by decide +kernel, by decide +kernel⟩

private def numbersLevels : List (Name × List Nat) :=
  [("~", []), ("Nat.zero", []), ("Nat.succ", []), ("zero_is_one", [])]

private theorem numbers_census : BoundedFragment.levelCensus 3 numbersLevels (fileDeclsA numbersRecs) = true :=
  by decide +kernel

private theorem numbers_covered : coversZero numbersLevels (fileDeclsA numbersRecs) = true :=
  by decide +kernel

section
variable [LevelOracle]
set_option linter.concreteInstances false

private theorem imax_zero (u : Level) : LevelOracle.eq (.imax u .zero) .zero = true :=
  (LevelOracle.eq_iff _ _).2 fun φ => by simp [Level.eval, Level.imaxNat]

private theorem zero_check : DefOk E₁ "Nat.zero" zeroInfo := by
  have hv : Infer E₁ [] (.pi prop (.bvar 0)) (.sort (.imax (.succ .zero) .zero)) :=
    .pi .sort .refl (.bvar (A := prop) rfl) .refl
  have ht : Red E₁ [] tilde prop := .delta (ci := tildeInfo) (v := prop) rfl rfl rfl
  exact ⟨by decide, ⟨_, _, .const (ci := tildeInfo) rfl rfl, .refl⟩,
    ⟨_, _, rfl, hv, .symm (.redL ht (.symm (.sort (imax_zero _)))), by decide⟩, by decide⟩

private theorem succ_check : DefOk E₂ "Nat.succ" succInfo := by
  have ht (Γ : List Expr) : Infer E₂ Γ tilde type1 := .const (ci := tildeInfo) rfl rfl
  have hz : Infer E₂ [tilde] (.const "Nat.zero" []) tilde := .const (ci := zeroInfo) rfl rfl
  exact ⟨by decide, ⟨_, _, .pi (ht _) .refl (ht _) .refl, .refl⟩,
    ⟨_, _, rfl, .lam (ht _) .refl hz, .refl, by decide⟩, by decide⟩

private def predTy : Expr := .pi tilde prop
private def atZero : Expr := .app (.bvar 0) (.const "Nat.zero" [])
private def stmt : Expr :=
  .pi predTy (.pi atZero (.app (.bvar 1) (.app (.const "Nat.succ" []) (.const "Nat.zero" []))))
private def witness : Expr := .lam predTy (.lam atZero (.bvar 0))
private def predLevel : Level := .imax (.succ .zero) (.succ .zero)

/-- The constant function declared under the successor name reduces at zero. -/
private theorem one_red (Γ : List Expr) :
    Red E₃ Γ (.app (.const "Nat.succ" []) (.const "Nat.zero" [])) (.const "Nat.zero" []) := by
  have hs : Red E₃ Γ (.const "Nat.succ" []) (.lam tilde (.const "Nat.zero" [])) :=
    .delta (ci := succInfo) (v := .lam tilde (.const "Nat.zero" [])) rfl rfl rfl
  exact .trans (.appFn hs) (.beta (b := .const "Nat.zero" []))

private theorem infer_pred : Infer E₃ [] predTy (.sort predLevel) :=
  .pi (.const (ci := tildeInfo) rfl rfl) .refl .sort .refl

private theorem infer_zero (Γ : List Expr) : Infer E₃ Γ (.const "Nat.zero" []) tilde :=
  .const (ci := zeroInfo) rfl rfl

private theorem infer_atZero : Infer E₃ [predTy] atZero prop :=
  .app (A := tilde) (B := prop) (.bvar (A := predTy) rfl) .refl (infer_zero _) .refl

private theorem infer_stmt : Infer E₃ [] stmt (.sort (.imax predLevel (.imax .zero .zero))) := by
  have one : Infer E₃ [atZero, predTy] (.app (.const "Nat.succ" []) (.const "Nat.zero" [])) tilde :=
    .app (A := tilde) (B := tilde) (.const (ci := succInfo) rfl rfl) .refl (infer_zero _) .refl
  exact .pi infer_pred .refl (.pi infer_atZero .refl
    (.app (A := tilde) (B := prop) (.bvar (A := predTy) rfl) .refl one .refl) .refl) .refl

private theorem witness_check : ThmOk E₃ "zero_is_one" ⟨[], stmt, .assumed⟩ witness := by
  have hv : Infer E₃ [] witness (.pi predTy (.pi atZero (.app (.bvar 1) (.const "Nat.zero" [])))) :=
    .lam infer_pred .refl (.lam infer_atZero .refl (.bvar (A := atZero) rfl))
  have he : DefEq E₃ [] (.pi predTy (.pi atZero (.app (.bvar 1) (.const "Nat.zero" [])))) stmt :=
    .pi .refl (.pi .refl (.app .refl (.symm (.redL (one_red _) .refl))))
  have hl : LevelOracle.eq (.imax predLevel (.imax .zero .zero)) .zero = true :=
    (LevelOracle.eq_iff _ _).2 fun φ => by simp [Level.eval, Level.imaxNat]
  exact ⟨rfl, ⟨by decide, ⟨_, _, infer_stmt, .refl⟩,
    ⟨_, _, rfl, hv, he, by decide⟩, by decide⟩, ⟨_, _, infer_stmt, .refl, hl⟩⟩

end

private theorem numbers_ok : FileOk false Fragment.Env.empty numbersRecs := by
  unfold numbersRecs
  rw [natLitTerm_small (n := 0) (by decide), natLitTerm_small (n := 1) (by decide)]
  refine .cons tilde_ok (.cons ?_ (.cons ?_ (.cons ?_ .nil)))
  · exact ⟨fun o => .cons (@zero_check o) .nil, trivial, rfl, by simp [Rec.isQuot]⟩
  · exact ⟨fun o => .cons (@succ_check o) .nil, trivial, rfl, by simp [Rec.isQuot]⟩
  · exact ⟨fun o => .cons (@witness_check o) .nil, trivial, rfl, by simp [Rec.isQuot]⟩

private theorem numbers_accepted : Accepted numbersRecs :=
  ⟨numbers_ok, numbersLevels, numbers_census, numbers_covered⟩

/-! ## The two literals in the model -/

private theorem no_nat : ¬ LeansOwn numbersRecs "Nat" := by
  rintro ⟨_, _, _, _, part, _, _, _, hn, _, declared⟩
  obtain ⟨r, hr, hd⟩ := List.mem_flatMap.mp hn
  have h := declared r hr
  cases r with
  | ax c =>
    rcases h with h | ⟨v, h⟩ <;> simp [numbersRecs] at h
    obtain ⟨rfl, _⟩ := h
    simp [Rec.declares] at hd
  | quot cs => simp [Declared, numbersRecs] at h
  | decl d =>
    simp [Declared, numbersRecs] at h
    rcases h with rfl | rfl | rfl | rfl <;> simp [Rec.declares] at hd

private theorem no_literals (M) (_ : @ModelOf 3 ZFSet.{4} at3 numbersRecs M) :
    ¬ @FileLiterals 3 ZFSet.{4} at3 numbersFile.tables numbersRecs M := by
  intro h
  exact no_nat (h.1 9 0 (natLitTerm 0) rfl (.natVal rfl)).2.1

private theorem same_value (M) (hm : @ModelOf 3 ZFSet.{4} at3 numbersRecs M) (φ ρ) :
    @BoundedFragment.interp _ (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{4} (I := at3)).toSetLib M φ ρ (natLitTerm 0) =
    @BoundedFragment.interp _ (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{4} (I := at3)).toSetLib M φ ρ (natLitTerm 1) := by
  let _ := (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{4} (I := at3)).toSetLib
  have zero : constantsOf (fileDeclsA numbersRecs) "Nat.zero" zeroInfo :=
    ⟨.defn "Nat.zero" zeroInfo, .tail _ (.head _), BoundedFragment.mem_stores_defn.mpr rfl⟩
  have succ : constantsOf (fileDeclsA numbersRecs) "Nat.succ" succInfo :=
    ⟨.defn "Nat.succ" succInfo, .tail _ (.tail _ (.head _)), BoundedFragment.mem_stores_defn.mpr rfl⟩
  have hz : CoveredA numbersRecs 3 "Nat.zero" [] :=
    ⟨_, BoundedFragment.levelCensus_sound numbers_census, by decide⟩
  have hs : CoveredA numbersRecs 3 "Nat.succ" [] :=
    ⟨_, BoundedFragment.levelCensus_sound numbers_census, by decide⟩
  have mem : BoundedFragment.SetLib.Mem (M "Nat.zero" []) (M "~" []) :=
    (hm.1 _ _ zero [] rfl hz).1
  have eq : M "Nat.succ" [] = BoundedFragment.SetLib.lamV (M "~" []) (fun _ => M "Nat.zero" []) :=
    (hm.1 _ _ succ [] rfl hs).2
  rw [natLitTerm_small (n := 0) (by decide), natLitTerm_small (n := 1) (by decide)]
  change M "Nat.zero" [] = BoundedFragment.SetLib.app (M "Nat.succ" []) (M "Nat.zero" [])
  rw [eq, BoundedFragment.SetLib.app_lamV mem]

/-! ## Following a dependency into the library text -/

/-- The only name whose text is a single tilde. -/
private theorem tilde_name {n : Lean.Name} (h : nameText n = "~") :
    n = .str .anonymous "~" := by
  have dot (a b : String) : a ++ "." ++ b ≠ "~" := by
    intro he
    have hd : '.' ∈ (a ++ "." ++ b).toList := by simp
    rw [he] at hd
    exact absurd hd (by decide)
  cases n with
  | anonymous => exact absurd h (by decide)
  | str p s =>
    cases p with
    | anonymous =>
      change ExportFile.part s = "~" at h
      unfold ExportFile.part at h
      split_ifs at h
      · rw [h]
      · have len := congrArg String.toList h
        simp at len
    | _ => exact absurd h (dot _ _)
  | num p n =>
    cases p with
    | anonymous =>
      change n.repr = "~" at h
      have hc : '~' ∈ Nat.toDigits 10 n := by
        rw [← Nat.toList_repr, h]
        decide
      exact absurd (Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc) (by decide)
    | _ => exact absurd h (dot _ _)

/-- A definition in the declarations has its name in the name table. -/
private theorem def_name {T : Tables} {ds : List DeclRec} {rs : List Rec} {c : FConst} {v : Expr}
    (hs : T.DeclsSay ds rs) (hr : Rec.decl (.defn c v) ∈ rs) : ∃ i, T.NameSays i c.name := by
  induction hs with
  | nil => cases hr
  | one hd _ ih =>
    rcases List.mem_cons.mp hr with rfl | hr
    · cases hd with
      | defn hc _ => exact ⟨_, hc.1⟩
      | opaq hc _ => exact ⟨_, hc.1⟩
    · exact ih hr
  | quot _ _ _ _ _ ih | quot' _ _ _ _ _ ih =>
    exact ih (by simpa using hr)

private theorem tilde_lines (rs : List Record) (h : Record.name (.str 0 "~") ∈ rs) (k : Next) :
    '~' ∈ (lines k rs).toList := by
  induction rs generalizing k with
  | nil => cases h
  | cons r rs ih =>
    rw [lines, String.toList_append, List.mem_append]
    rcases List.mem_cons.mp h with rfl | h
    · left
      have hq : '~' ∈ (quote "~").toList := by
        rw [OneReading.toList_quote]
        decide
      simp only [Record.line, NameRec.line, String.toList_append, List.mem_append]
      exact .inl (.inr hq)
    · exact .inr (ih h _)

private theorem tilde_text {g : File} {i : Nat} (h : g.tables.NameSays i "~") :
    '~' ∈ g.text.toList := by
  obtain ⟨n, hn, ht⟩ := h
  rw [tilde_name ht] at hn
  cases hn with
  | str h hp =>
    cases hp
    have hm := Array.mem_of_getElem? h
    simp only [File.tables, List.mem_toArray, List.mem_filterMap] at hm
    obtain ⟨r, hr, he⟩ := hm
    have hr' : Record.name (.str 0 "~") ∈ g.records := by
      cases r <;> simp at he
      subst_vars
      exact hr
    rw [File.text, String.toList_append, List.mem_append]
    exact .inr (tilde_lines _ hr' _)

private theorem names_member {r : Rec} (h : Declared namesRecs r) : r ∈ namesRecs := by
  cases r with
  | ax c =>
    rcases h with h | ⟨v, h⟩
    · exact h
    · simp [namesRecs] at h
  | _ => exact h

private theorem add_not_own (ht : NoTilde) : ¬ LeansOwn namesRecs "Nat.add" := by
  rintro ⟨library, hl, g, own, part, hb, hs, sub, hadd, closed, declared⟩
  obtain ⟨r, hr, hn⟩ := List.mem_flatMap.mp hadd
  have htilde : "~" ∈ part.flatMap Rec.declares := by
    apply closed r hr
    have hm := names_member (declared r hr)
    simp only [namesRecs, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · simp [Rec.declares] at hn
    · simp [Rec.mentions, constantsIn, tilde]
  obtain ⟨t, ht', hn'⟩ := List.mem_flatMap.mp htilde
  have hm := names_member (declared t ht')
  simp only [namesRecs, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · obtain ⟨i, hi⟩ := def_name hs.decls (sub _ ht')
    have he : g.text = library := String.toByteArray_inj.mp hb
    exact ht library hl (he ▸ tilde_text hi)
  · simp [Rec.declares] at hn'

/-- **Without the clause about Lean's own constants, what a yes says is false**: for numbers, and for the names alone. -/
theorem leftOutNames : LeftOutNamesStatement :=
  ⟨⟨by decide, numbers_read, numbers_accepted, no_literals, same_value⟩,
    fun ht => ⟨by decide, names_read, names_accepted, names_rest, add_not_own ht⟩⟩

end BoundedFragmentLinkTests.LeftOut
