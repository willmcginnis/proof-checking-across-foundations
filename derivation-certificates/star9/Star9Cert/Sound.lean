import Star9Cert.Cert
import DerivCert.Sound

/-!
# Star9Cert.Sound (star9-certificates)

The soundness theorem of `check9`: every entry of a ✱9 library that `check9`
accepts, over a propositional library that `DerivCert.check` accepts, is valid: for every
well-formed substitution `σ`, its goal under `σ` is derivable in `Deriv9` in the context of its
real variables under `σ`. `Entry9.closed` takes `σ := Subst.id`.

The statements a reader checks are `Entry9.Valid`, `check9_sound`, `check9_sound_get` and
`Entry9.closed`; the rest of the file is their proof.

Proof plan: induction over the library's order with the invariant "every entry before this one is
valid"; inside an entry, induction over the lines with the invariant `LineOK`: "for every
well-formed σ, `Deriv9 (ctx.map σ.vars) (line.subst σ)`". Quantifying over σ handles the
eigenvariable at `gen`: line `i`'s invariant is used at σ updated at `z` to a name `z'` that does
not occur in `φ.subst σ` (`Fm.fvSum`). Lemmas: substitution under a well-formed σ commutes with
`ren`, `openAt` (so `inst`), `neg`, `orElR`, `orR` (so `or`, `imp`), preserves `lcAt`, composes
(`Subst.comp`), and ignores a variable that does not occur; weakening of contexts; small list
lemmas proved here (no core lemma proved by `simp`).
-/

namespace Star9Cert

open DerivCert (ff_ne_tt and_left and_right natBeq_sound natBeq_refl lookup optBind boolOf lastD
  listGetD not_mem_nil lookup_mem mem_append_single mem_map_of_mem lastD_mem getElem_mem'
  optBind_some boolOf_true cond_some)

/-! ## Small facts about `Bool` -/

theorem or_true_cases : ∀ {a b : Bool}, (a || b) = true → a = true ∨ b = true
  | true, _, _ => Or.inl rfl
  | false, _, h => Or.inr h

theorem or_false_left : ∀ {a b : Bool}, (a || b) = false → a = false
  | true, _, h => absurd h.symm ff_ne_tt
  | false, _, _ => rfl

theorem or_false_right : ∀ {a b : Bool}, (a || b) = false → b = false
  | true, _, h => absurd h.symm ff_ne_tt
  | false, _, h => h

theorem not_true_eq : ∀ {b : Bool}, (!b) = true → b = false
  | true, h => absurd h ff_ne_tt
  | false, _ => rfl

theorem false_of_ne_true : ∀ {b : Bool}, (b = true → False) → b = false
  | true, h => absurd rfl h
  | false, _ => rfl

/-! ## Lists -/

theorem mem_map_inv {β γ : Type} (g : β → γ) (x : γ) :
    ∀ (l : List β), x ∈ l.map g → ∃ n, n ∈ l ∧ x = g n
  | [], h => absurd h (not_mem_nil x)
  | a :: l, h => by
    change List.Mem x (g a :: l.map g) at h
    cases h with
    | head => exact ⟨a, List.Mem.head l, rfl⟩
    | tail _ h' =>
      obtain ⟨n, hn, e⟩ := mem_map_inv g x l h'
      exact ⟨n, List.Mem.tail a hn, e⟩

theorem map_map' {β γ δ : Type} (f : β → γ) (g : γ → δ) :
    ∀ (l : List β), (l.map f).map g = l.map (fun n => g (f n))
  | [] => rfl
  | a :: l => congrArg (List.cons (g (f a))) (map_map' f g l)

theorem map_id' {β : Type} : ∀ (l : List β), l.map (fun n => n) = l
  | [] => rfl
  | a :: l => congrArg (List.cons a) (map_id' l)

theorem mem_map_append_left {β γ : Type} (g : β → γ) (x : γ) (l2 : List β) :
    ∀ (l1 : List β), x ∈ l1.map g → x ∈ (l1 ++ l2).map g
  | [], h => absurd h (not_mem_nil x)
  | a :: l1, h => by
    change List.Mem x (g a :: l1.map g) at h
    change List.Mem x (g a :: (l1 ++ l2).map g)
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_map_append_left g x l2 l1 h')

theorem mem_map_append_right {β γ : Type} (g : β → γ) (x : γ) (l2 : List β) :
    ∀ (l1 : List β), x ∈ l2.map g → x ∈ (l1 ++ l2).map g
  | [], h => h
  | a :: l1, h => by
    change List.Mem x (g a :: (l1 ++ l2).map g)
    exact List.Mem.tail _ (mem_map_append_right g x l2 l1 h)

theorem mem_cons_cases {β : Type} {x n : β} {l : List β} (h : x ∈ n :: l) : x = n ∨ x ∈ l := by
  change List.Mem x (n :: l) at h
  cases h with
  | head => exact Or.inl rfl
  | tail _ h' => exact Or.inr h'

theorem mem_removeNat {z x : Nat} (hx : Nat.beq x z = false) : ∀ {l : List Nat}, x ∈ l → x ∈ removeNat z l
  | [], h => absurd h (not_mem_nil x)
  | n :: l, h => by
    show x ∈ cond (Nat.beq n z) (removeNat z l) (n :: removeNat z l)
    cases mem_cons_cases h with
    | inl e =>
      have e' : Nat.beq n z = false := e ▸ hx
      have c : cond (Nat.beq n z) (removeNat z l) (n :: removeNat z l) = n :: removeNat z l :=
        congrArg (fun b => cond b (removeNat z l) (n :: removeNat z l)) e'
      rw [c, e]
      exact List.Mem.head _
    | inr h' =>
      have ih := mem_removeNat hx h'
      cases Nat.beq n z with
      | true => exact ih
      | false => exact List.Mem.tail _ ih

theorem allMemB_sound {vars : List Nat} : ∀ {l : List Nat}, allMemB vars l = true → ∀ n, n ∈ l → n ∈ vars
  | [], _, n, hn => absurd hn (not_mem_nil n)
  | x :: l, h, n, hn => by
    have h' : (memB x vars && allMemB vars l) = true := h
    change List.Mem n (x :: l) at hn
    cases hn with
    | head => exact memB_sound (and_left h')
    | tail _ hn' => exact allMemB_sound (and_right h') n hn'

/-! ## Weakening -/

/-- A derivation in context `Γ` is one in any context containing `Γ`. -/
theorem Deriv9.weaken {Γ : List Nat} {φ : Fm} (h : Deriv9 Γ φ) :
    ∀ {Δ : List Nat}, (∀ x, x ∈ Γ → x ∈ Δ) → Deriv9 Δ φ := by
  induction h with
  | mp _ _ ih1 ih2 => exact fun hs => Deriv9.mp (ih1 hs) (ih2 hs)
  | taut p => exact fun _ => Deriv9.taut p
  | add p q => exact fun _ => Deriv9.add p q
  | perm p q => exact fun _ => Deriv9.perm p q
  | assoc p q r => exact fun _ => Deriv9.assoc p q r
  | sum p q r => exact fun _ => Deriv9.sum p q r
  | ex1 φ x hl hx => exact fun hs => Deriv9.ex1 φ x hl (hs x hx)
  | ex2 φ x y hl hx hy => exact fun hs => Deriv9.ex2 φ x y hl (hs x hx) (hs y hy)
  | @gen Γ φ z hl hz _ ih =>
    intro Δ hs
    refine Deriv9.gen φ z hl hz (ih (fun x hx => ?_))
    change List.Mem x (z :: Γ) at hx
    cases hx with
    | head => exact List.Mem.head _
    | tail _ hx' => exact List.Mem.tail _ (hs x hx')

/-! ## Local closure -/

theorem Tm.lcAt_of_lc0 (k : Nat) : ∀ (t : Tm), t.lcAt 0 = true → t.lcAt k = true
  | .fv _, _ => rfl
  | .bv _, h => absurd (h : false = true) ff_ne_tt

theorem Mx.lcAt_of_lc0 (k : Nat) : ∀ (m : Mx), m.lcAt 0 = true → m.lcAt k = true
  | .lt _, _ => rfl
  | .ap _ t, h => Tm.lcAt_of_lc0 k t h
  | .neg a, h => Mx.lcAt_of_lc0 k a h
  | .or a b, h =>
    have h' : (a.lcAt 0 && b.lcAt 0) = true := h
    have e1 := Mx.lcAt_of_lc0 k a (and_left h')
    have e2 := Mx.lcAt_of_lc0 k b (and_right h')
    show (a.lcAt k && b.lcAt k) = true by rw [e1, e2]; rfl

/-- A `Tm` that is closed below 1 is a real variable or index 0. -/
theorem Tm.lc1_cases : ∀ (t : Tm), t.lcAt 1 = true → (∃ n, t = .fv n) ∨ t = .bv 0
  | .fv n, _ => Or.inl ⟨n, rfl⟩
  | .bv 0, _ => Or.inr rfl
  | .bv (_ + 1), h => absurd (h : false = true) ff_ne_tt

/-- Opening a body at `u` keeps `lcAt k` when `u` has it. -/
theorem Mx.lcAt_open (k : Nat) (u : Tm) (hu : u.lcAt k = true) : ∀ (m : Mx), m.lcAt 1 = true → (m.openAt 0 u).lcAt k = true
  | .lt _, _ => rfl
  | .ap _ t, h => by
    cases Tm.lc1_cases t h with
    | inl hn => obtain ⟨n, e⟩ := hn; subst e; rfl
    | inr e => subst e; exact hu
  | .neg a, h => Mx.lcAt_open k u hu a h
  | .or a b, h =>
    have h' : (a.lcAt 1 && b.lcAt 1) = true := h
    have e1 := Mx.lcAt_open k u hu a (and_left h')
    have e2 := Mx.lcAt_open k u hu b (and_right h')
    show ((a.openAt 0 u).lcAt k && (b.openAt 0 u).lcAt k) = true by rw [e1, e2]; rfl

theorem Tm.lcAt_subst (σ : Subst) (k : Nat) : ∀ (t : Tm), (t.subst σ).lcAt k = t.lcAt k
  | .fv _ => rfl
  | .bv _ => rfl

/-- A well-formed substitution keeps `lcAt k`. -/
theorem Mx.lcAt_subst {σ : Subst} (hσ : σ.WF) (k : Nat) : ∀ (m : Mx), m.lcAt k = true → (m.subst σ).lcAt k = true
  | .lt j, _ => Mx.lcAt_of_lc0 k (σ.props j) (hσ j).1
  | .ap j t, h => Mx.lcAt_open k (t.subst σ) ((Tm.lcAt_subst σ k t).trans h) (σ.funs j) (hσ j).2
  | .neg a, h => Mx.lcAt_subst hσ k a h
  | .or a b, h =>
    have h' : (a.lcAt k && b.lcAt k) = true := h
    have e1 := Mx.lcAt_subst hσ k a (and_left h')
    have e2 := Mx.lcAt_subst hσ k b (and_right h')
    show ((a.subst σ).lcAt k && (b.subst σ).lcAt k) = true by rw [e1, e2]; rfl

theorem Fm.lcAt_subst {σ : Subst} (hσ : σ.WF) : ∀ (φ : Fm) (k : Nat), φ.lcAt k = true → (φ.subst σ).lcAt k = true
  | .el m, k, h => Mx.lcAt_subst hσ k m h
  | .all φ, k, h => Fm.lcAt_subst hσ φ (k + 1) h
  | .ex φ, k, h => Fm.lcAt_subst hσ φ (k + 1) h

/-! ## Renaming and opening of closed matrices and bodies -/

theorem Mx.ren_lc0 (f : Nat → Nat) : ∀ (m : Mx), m.lcAt 0 = true → m.ren f = m
  | .lt _, _ => rfl
  | .ap k (.fv _), _ => rfl
  | .ap _ (.bv _), h => absurd (h : false = true) ff_ne_tt
  | .neg a, h => congrArg Mx.neg (Mx.ren_lc0 f a h)
  | .or a b, h =>
    have h' : (a.lcAt 0 && b.lcAt 0) = true := h
    have e1 := Mx.ren_lc0 f a (and_left h')
    have e2 := Mx.ren_lc0 f b (and_right h')
    show Mx.or (a.ren f) (b.ren f) = Mx.or a b by rw [e1, e2]

theorem Mx.open_lc0 (d : Nat) (u : Tm) : ∀ (m : Mx), m.lcAt 0 = true → m.openAt d u = m
  | .lt _, _ => rfl
  | .ap k (.fv _), _ => rfl
  | .ap _ (.bv _), h => absurd (h : false = true) ff_ne_tt
  | .neg a, h => congrArg Mx.neg (Mx.open_lc0 d u a h)
  | .or a b, h =>
    have h' : (a.lcAt 0 && b.lcAt 0) = true := h
    have e1 := Mx.open_lc0 d u a (and_left h')
    have e2 := Mx.open_lc0 d u b (and_right h')
    show Mx.or (a.openAt d u) (b.openAt d u) = Mx.or a b by rw [e1, e2]

/-- Renaming after opening a body is opening at the renamed variable. -/
theorem Mx.ren_open (f : Nat → Nat) (u : Tm) : ∀ (m : Mx), m.lcAt 1 = true → (m.openAt 0 u).ren f = m.openAt 0 (u.ren f)
  | .lt _, _ => rfl
  | .ap k t, h => by
    cases Tm.lc1_cases t h with
    | inl hn => obtain ⟨n, e⟩ := hn; subst e; rfl
    | inr e => subst e; rfl
  | .neg a, h => congrArg Mx.neg (Mx.ren_open f u a h)
  | .or a b, h =>
    have h' : (a.lcAt 1 && b.lcAt 1) = true := h
    have e1 := Mx.ren_open f u a (and_left h')
    have e2 := Mx.ren_open f u b (and_right h')
    show Mx.or ((a.openAt 0 u).ren f) ((b.openAt 0 u).ren f) = Mx.or (a.openAt 0 (u.ren f)) (b.openAt 0 (u.ren f)) by
      rw [e1, e2]

/-- Opening again after opening a body is opening at the opened variable. -/
theorem Mx.open_open (d : Nat) (v w : Tm) : ∀ (m : Mx), m.lcAt 1 = true → (m.openAt 0 v).openAt d w = m.openAt 0 (Tm.openAt d w v)
  | .lt _, _ => rfl
  | .ap k t, h => by
    cases Tm.lc1_cases t h with
    | inl hn => obtain ⟨n, e⟩ := hn; subst e; rfl
    | inr e => subst e; rfl
  | .neg a, h => congrArg Mx.neg (Mx.open_open d v w a h)
  | .or a b, h =>
    have h' : (a.lcAt 1 && b.lcAt 1) = true := h
    have e1 := Mx.open_open d v w a (and_left h')
    have e2 := Mx.open_open d v w b (and_right h')
    show Mx.or ((a.openAt 0 v).openAt d w) ((b.openAt 0 v).openAt d w)
        = Mx.or (a.openAt 0 (Tm.openAt d w v)) (b.openAt 0 (Tm.openAt d w v)) by rw [e1, e2]

/-! ## Substitution commutes with renaming, opening and the defined signs -/

theorem Tm.subst_ren (σ : Subst) (f : Nat → Nat) : ∀ (t : Tm), (t.ren f).subst σ = (t.subst σ).ren f
  | .fv _ => rfl
  | .bv _ => rfl

theorem Mx.subst_ren {σ : Subst} (hσ : σ.WF) (f : Nat → Nat) : ∀ (m : Mx), (m.ren f).subst σ = (m.subst σ).ren f
  | .lt k => (Mx.ren_lc0 f (σ.props k) (hσ k).1).symm
  | .ap k t =>
    show (σ.funs k).openAt 0 ((t.ren f).subst σ) = ((σ.funs k).openAt 0 (t.subst σ)).ren f by
      rw [Tm.subst_ren σ f t, Mx.ren_open f (t.subst σ) (σ.funs k) (hσ k).2]
  | .neg a => congrArg Mx.neg (Mx.subst_ren hσ f a)
  | .or a b =>
    have e1 := Mx.subst_ren hσ f a
    have e2 := Mx.subst_ren hσ f b
    show Mx.or ((a.ren f).subst σ) ((b.ren f).subst σ) = Mx.or ((a.subst σ).ren f) ((b.subst σ).ren f) by
      rw [e1, e2]

theorem Tm.openAt_bv (d : Nat) (u : Tm) (i : Nat) : Tm.openAt d u (.bv i) = cond (Nat.beq i d) u (.bv i) := by
  show (match Nat.beq i d with
    | true => u
    | false => Tm.bv i) = cond (Nat.beq i d) u (.bv i)
  cases Nat.beq i d with
  | true => rfl
  | false => rfl

theorem Tm.subst_open (σ : Subst) (d : Nat) (u : Tm) : ∀ (t : Tm), (Tm.openAt d u t).subst σ = Tm.openAt d (u.subst σ) (t.subst σ)
  | .fv _ => rfl
  | .bv i => by
    rw [Tm.openAt_bv d u i]
    show (cond (Nat.beq i d) u (.bv i)).subst σ = Tm.openAt d (u.subst σ) (.bv i)
    rw [Tm.openAt_bv d (u.subst σ) i]
    cases Nat.beq i d with
    | true => rfl
    | false => rfl

theorem Mx.subst_open {σ : Subst} (hσ : σ.WF) (d : Nat) (u : Tm) :
    ∀ (m : Mx), (m.openAt d u).subst σ = (m.subst σ).openAt d (u.subst σ)
  | .lt k => (Mx.open_lc0 d (u.subst σ) (σ.props k) (hσ k).1).symm
  | .ap k t =>
    show (σ.funs k).openAt 0 ((Tm.openAt d u t).subst σ) = ((σ.funs k).openAt 0 (t.subst σ)).openAt d (u.subst σ) by
      rw [Tm.subst_open σ d u t, Mx.open_open d (t.subst σ) (u.subst σ) (σ.funs k) (hσ k).2]
  | .neg a => congrArg Mx.neg (Mx.subst_open hσ d u a)
  | .or a b =>
    have e1 := Mx.subst_open hσ d u a
    have e2 := Mx.subst_open hσ d u b
    show Mx.or ((a.openAt d u).subst σ) ((b.openAt d u).subst σ)
        = Mx.or ((a.subst σ).openAt d (u.subst σ)) ((b.subst σ).openAt d (u.subst σ)) by rw [e1, e2]

theorem Fm.subst_open {σ : Subst} (hσ : σ.WF) (u : Tm) :
    ∀ (φ : Fm) (d : Nat), (φ.openAt d u).subst σ = (φ.subst σ).openAt d (u.subst σ)
  | .el m, d => congrArg Fm.el (Mx.subst_open hσ d u m)
  | .all φ, d => congrArg Fm.all (Fm.subst_open hσ u φ (d + 1))
  | .ex φ, d => congrArg Fm.ex (Fm.subst_open hσ u φ (d + 1))

/-- Substitution commutes with instantiating a body at a real variable. -/
theorem Fm.subst_inst {σ : Subst} (hσ : σ.WF) (φ : Fm) (x : Nat) :
    (φ.inst x).subst σ = (φ.subst σ).inst (σ.vars x) :=
  Fm.subst_open hσ (.fv x) φ 0

theorem Fm.subst_neg (σ : Subst) : ∀ (φ : Fm), φ.neg.subst σ = (φ.subst σ).neg
  | .el _ => rfl
  | .all φ => congrArg Fm.ex (Fm.subst_neg σ φ)
  | .ex φ => congrArg Fm.all (Fm.subst_neg σ φ)

theorem subst_orElR {σ : Subst} (hσ : σ.WF) :
    ∀ (q : Fm) (a : Mx) (s : Nat → Nat), (orElR a s q).subst σ = orElR (a.subst σ) s (q.subst σ)
  | .el b, a, s =>
    show Fm.el (Mx.or (a.subst σ) ((b.ren s).subst σ)) = Fm.el (Mx.or (a.subst σ) ((b.subst σ).ren s)) by
      rw [Mx.subst_ren hσ s b]
  | .all ψ, a, s =>
    show Fm.all ((orElR (a.ren Nat.succ) (up s) ψ).subst σ) = Fm.all (orElR ((a.subst σ).ren Nat.succ) (up s) (ψ.subst σ)) by
      rw [subst_orElR hσ ψ (a.ren Nat.succ) (up s), Mx.subst_ren hσ Nat.succ a]
  | .ex ψ, a, s =>
    show Fm.ex ((orElR (a.ren Nat.succ) (up s) ψ).subst σ) = Fm.ex (orElR ((a.subst σ).ren Nat.succ) (up s) (ψ.subst σ)) by
      rw [subst_orElR hσ ψ (a.ren Nat.succ) (up s), Mx.subst_ren hσ Nat.succ a]

theorem subst_orR {σ : Subst} (hσ : σ.WF) :
    ∀ (p q : Fm) (s1 s2 : Nat → Nat), (orR s1 s2 p q).subst σ = orR s1 s2 (p.subst σ) (q.subst σ)
  | .el a, q, s1, s2 =>
    show (orElR (a.ren s1) s2 q).subst σ = orElR ((a.subst σ).ren s1) s2 (q.subst σ) by
      rw [subst_orElR hσ q (a.ren s1) s2, Mx.subst_ren hσ s1 a]
  | .all φ, .el b, s1, s2 => congrArg Fm.all (subst_orR hσ φ (.el b) (up s1) (fun i => s2 i + 1))
  | .all φ, .all ψ, s1, s2 => congrArg Fm.all (subst_orR hσ φ (.all ψ) (up s1) (fun i => s2 i + 1))
  | .all φ, .ex ψ, s1, s2 =>
    congrArg (fun x => Fm.all (Fm.ex x)) (subst_orR hσ φ ψ (fun i => up s1 i + 1) (up (fun i => s2 i + 1)))
  | .ex ψ, .el b, s1, s2 => congrArg Fm.ex (subst_orR hσ ψ (.el b) (up s1) (fun i => s2 i + 1))
  | .ex ψ, .ex χ, s1, s2 => congrArg Fm.ex (subst_orR hσ ψ (.ex χ) (up s1) (fun i => s2 i + 1))
  | .ex ψ, .all φ, s1, s2 =>
    congrArg (fun x => Fm.all (Fm.ex x)) (subst_orR hσ ψ φ (up (fun i => s1 i + 1)) (fun i => up s2 i + 1))

theorem Fm.subst_or {σ : Subst} (hσ : σ.WF) (p q : Fm) : (p.or q).subst σ = (p.subst σ).or (q.subst σ) :=
  subst_orR hσ p q (fun i => i) (fun i => i)

theorem Fm.subst_imp {σ : Subst} (hσ : σ.WF) (p q : Fm) : (p.imp q).subst σ = (p.subst σ).imp (q.subst σ) :=
  (subst_orR hσ p.neg q (fun i => i) (fun i => i)).trans
    (congrArg (fun x => orR (fun i => i) (fun i => i) x (q.subst σ)) (Fm.subst_neg σ p))

/-! ## Composition of substitutions -/

/-- `τ` then `σ`. -/
def Subst.comp (τ σ : Subst) : Subst :=
  ⟨fun k => (τ.props k).subst σ, fun k => (τ.funs k).subst σ, fun n => σ.vars (τ.vars n)⟩

theorem Subst.comp_WF {τ σ : Subst} (hτ : τ.WF) (hσ : σ.WF) : (τ.comp σ).WF := fun k =>
  ⟨Mx.lcAt_subst hσ 0 (τ.props k) (hτ k).1, Mx.lcAt_subst hσ 1 (τ.funs k) (hτ k).2⟩

theorem Tm.subst_comp (τ σ : Subst) : ∀ (t : Tm), (t.subst τ).subst σ = t.subst (τ.comp σ)
  | .fv _ => rfl
  | .bv _ => rfl

theorem Mx.subst_comp (τ : Subst) {σ : Subst} (hσ : σ.WF) : ∀ (m : Mx), (m.subst τ).subst σ = m.subst (τ.comp σ)
  | .lt _ => rfl
  | .ap k t =>
    show ((τ.funs k).openAt 0 (t.subst τ)).subst σ = ((τ.funs k).subst σ).openAt 0 (t.subst (τ.comp σ)) by
      rw [Mx.subst_open hσ 0 (t.subst τ) (τ.funs k), Tm.subst_comp τ σ t]
  | .neg a => congrArg Mx.neg (Mx.subst_comp τ hσ a)
  | .or a b =>
    have e1 := Mx.subst_comp τ hσ a
    have e2 := Mx.subst_comp τ hσ b
    show Mx.or ((a.subst τ).subst σ) ((b.subst τ).subst σ) = Mx.or (a.subst (τ.comp σ)) (b.subst (τ.comp σ)) by
      rw [e1, e2]

theorem Fm.subst_comp (τ : Subst) {σ : Subst} (hσ : σ.WF) : ∀ (φ : Fm), (φ.subst τ).subst σ = φ.subst (τ.comp σ)
  | .el m => congrArg Fm.el (Mx.subst_comp τ hσ m)
  | .all φ => congrArg Fm.all (Fm.subst_comp τ hσ φ)
  | .ex φ => congrArg Fm.ex (Fm.subst_comp τ hσ φ)

/-! ## The identity substitution -/

theorem Subst.id_WF : Subst.id.WF := fun _ => ⟨rfl, rfl⟩

theorem Tm.subst_id : ∀ (t : Tm), t.subst Subst.id = t
  | .fv _ => rfl
  | .bv _ => rfl

theorem Mx.subst_id : ∀ (m : Mx), m.subst Subst.id = m
  | .lt _ => rfl
  | .ap k t => congrArg (Mx.ap k) (Tm.subst_id t)
  | .neg a => congrArg Mx.neg (Mx.subst_id a)
  | .or a b =>
    have e1 := Mx.subst_id a
    have e2 := Mx.subst_id b
    show Mx.or (a.subst Subst.id) (b.subst Subst.id) = Mx.or a b by rw [e1, e2]

theorem Fm.subst_id : ∀ (φ : Fm), φ.subst Subst.id = φ
  | .el m => congrArg Fm.el (Mx.subst_id m)
  | .all φ => congrArg Fm.all (Fm.subst_id φ)
  | .ex φ => congrArg Fm.ex (Fm.subst_id φ)

/-! ## A variable that does not occur, and a fresh one -/

/-- `σ` with real variable `z` sent to `z'`. -/
def Subst.updVar (σ : Subst) (z z' : Nat) : Subst :=
  ⟨σ.props, σ.funs, fun m => cond (Nat.beq m z) z' (σ.vars m)⟩

theorem Subst.updVar_WF {σ : Subst} (hσ : σ.WF) (z z' : Nat) : (σ.updVar z z').WF := hσ

theorem Tm.subst_updVar (σ : Subst) (z z' : Nat) : ∀ (t : Tm), t.hasFv z = false → t.subst (σ.updVar z z') = t.subst σ
  | .fv n, h => congrArg (fun b => Tm.fv (cond b z' (σ.vars n))) (h : Nat.beq n z = false)
  | .bv _, _ => rfl

theorem Mx.subst_updVar (σ : Subst) (z z' : Nat) : ∀ (m : Mx), m.hasFv z = false → m.subst (σ.updVar z z') = m.subst σ
  | .lt _, _ => rfl
  | .ap k t, h => congrArg ((σ.funs k).openAt 0) (Tm.subst_updVar σ z z' t h)
  | .neg a, h => congrArg Mx.neg (Mx.subst_updVar σ z z' a h)
  | .or a b, h =>
    have h' : (a.hasFv z || b.hasFv z) = false := h
    have e1 := Mx.subst_updVar σ z z' a (or_false_left h')
    have e2 := Mx.subst_updVar σ z z' b (or_false_right h')
    show Mx.or (a.subst (σ.updVar z z')) (b.subst (σ.updVar z z')) = Mx.or (a.subst σ) (b.subst σ) by rw [e1, e2]

theorem Fm.subst_updVar (σ : Subst) (z z' : Nat) : ∀ (φ : Fm), φ.hasFv z = false → φ.subst (σ.updVar z z') = φ.subst σ
  | .el m, h => congrArg Fm.el (Mx.subst_updVar σ z z' m h)
  | .all φ, h => congrArg Fm.all (Fm.subst_updVar σ z z' φ h)
  | .ex φ, h => congrArg Fm.ex (Fm.subst_updVar σ z z' φ h)

/-- One more than every real variable occurring, summed: larger than each. -/
def Tm.fvSum : Tm → Nat
  | .fv n => n + 1
  | .bv _ => 0
def Mx.fvSum : Mx → Nat
  | .lt _ => 0
  | .ap _ t => t.fvSum
  | .neg a => a.fvSum
  | .or a b => a.fvSum + b.fvSum
def Fm.fvSum : Fm → Nat
  | .el m => m.fvSum
  | .all φ => φ.fvSum
  | .ex φ => φ.fvSum

theorem Tm.lt_fvSum (z : Nat) : ∀ (t : Tm), t.hasFv z = true → z < t.fvSum
  | .fv n, h => by
    have e : n = z := natBeq_sound n z h
    subst e
    exact Nat.lt_succ_self n
  | .bv _, h => absurd h ff_ne_tt

theorem Mx.lt_fvSum (z : Nat) : ∀ (m : Mx), m.hasFv z = true → z < m.fvSum
  | .lt _, h => absurd h ff_ne_tt
  | .ap _ t, h => Tm.lt_fvSum z t h
  | .neg a, h => Mx.lt_fvSum z a h
  | .or a b, h =>
    match or_true_cases h with
    | Or.inl ha => Nat.lt_of_lt_of_le (Mx.lt_fvSum z a ha) (Nat.le_add_right a.fvSum b.fvSum)
    | Or.inr hb => Nat.lt_of_lt_of_le (Mx.lt_fvSum z b hb) (Nat.le_add_left b.fvSum a.fvSum)

theorem Fm.lt_fvSum (z : Nat) : ∀ (φ : Fm), φ.hasFv z = true → z < φ.fvSum
  | .el m, h => Mx.lt_fvSum z m h
  | .all φ, h => Fm.lt_fvSum z φ h
  | .ex φ, h => Fm.lt_fvSum z φ h

/-- `φ.fvSum` does not occur in `φ`. -/
theorem Fm.hasFv_fvSum (φ : Fm) : φ.hasFv φ.fvSum = false :=
  false_of_ne_true (fun h => Nat.lt_irrefl φ.fvSum (Fm.lt_fvSum φ.fvSum φ h))

/-! ## Validity, lines -/

/-- An entry is valid: under every well-formed substitution its goal is derivable in the context
of its real variables. -/
def Entry9.Valid (e : Entry9) : Prop :=
  ∀ σ : Subst, σ.WF → Deriv9 (e.vars.map σ.vars) (e.goal.subst σ)

/-- What a computed line (formula, context) means. -/
def LineOK (l : Fm × List Nat) : Prop :=
  ∀ σ : Subst, σ.WF → Deriv9 (l.2.map σ.vars) (l.1.subst σ)

theorem allLc_get (k : Nat) (d : Mx) (hd : d.lcAt k = true) :
    ∀ (l : List Mx) (i : Nat), allLc k l = true → (listGetD l i d).lcAt k = true
  | [], _, _ => hd
  | m :: _, 0, h => and_left (h : (m.lcAt k && allLc k _) = true)
  | m :: l, i + 1, h => allLc_get k d hd l i (and_right (h : (m.lcAt k && allLc k l) = true))

/-- A substitution that passes `substOk` is well formed. -/
theorem substOk_WF {σ : SubstD} (h : substOk σ = true) : σ.toSubst.WF := fun k =>
  have h' : (allLc 0 σ.props && allLc 1 σ.funs) = true := h
  ⟨allLc_get 0 (.lt k) rfl σ.props k (and_left h'), allLc_get 1 (.ap k (.bv 0)) rfl σ.funs k (and_right h')⟩

theorem some_pair_inj {a b : Fm × List Nat} (h : some a = some b) : a = b := Option.some.inj h

theorem propHypsOk_nil : ∀ {e : DerivCert.Entry}, propHypsOk e = true → e.hyps = []
  | ⟨_, [], _, _⟩, _ => rfl
  | ⟨_, _ :: _, _, _⟩, h => absurd (h : false = true) ff_ne_tt

theorem stepLine9_sound (libP : List DerivCert.Entry) (hP : DerivCert.check libP = true)
    (prev : List Entry9) (hprev : ∀ e ∈ prev, e.Valid)
    (lines : List (Fm × List Nat)) (hl : ∀ f ∈ lines, LineOK f) :
    ∀ (s : Step9) (f : Fm × List Nat), stepLine9 libP prev lines s = some f → LineOK f
  | .taut p, f, e => by
    have e' := some_pair_inj (e : some (Fm.el (Mx.imp (.or p p) p), ([] : List Nat)) = some f)
    subst e'
    intro σ _
    exact Deriv9.taut (p.subst σ)
  | .add p q, f, e => by
    have e' := some_pair_inj (e : some (Fm.el (Mx.imp q (.or p q)), ([] : List Nat)) = some f)
    subst e'
    intro σ _
    exact Deriv9.add (p.subst σ) (q.subst σ)
  | .perm p q, f, e => by
    have e' := some_pair_inj (e : some (Fm.el (Mx.imp (.or p q) (.or q p)), ([] : List Nat)) = some f)
    subst e'
    intro σ _
    exact Deriv9.perm (p.subst σ) (q.subst σ)
  | .assoc p q r, f, e => by
    have e' := some_pair_inj
      (e : some (Fm.el (Mx.imp (.or p (.or q r)) (.or q (.or p r))), ([] : List Nat)) = some f)
    subst e'
    intro σ _
    exact Deriv9.assoc (p.subst σ) (q.subst σ) (r.subst σ)
  | .sum p q r, f, e => by
    have e' := some_pair_inj
      (e : some (Fm.el (Mx.imp (Mx.imp q r) (Mx.imp (.or p q) (.or p r))), ([] : List Nat)) = some f)
    subst e'
    intro σ _
    exact Deriv9.sum (p.subst σ) (q.subst σ) (r.subst σ)
  | .ex1 φ x, f, e => by
    have hc := cond_some (bodyOk φ) ((φ.inst x).imp (.ex φ), [x]) f e
    have hb : φ.lcAt 1 = true := hc.1
    have hf := hc.2
    subst hf
    intro σ hσ
    have eq : ((φ.inst x).imp (.ex φ)).subst σ = ((φ.subst σ).inst (σ.vars x)).imp (.ex (φ.subst σ)) :=
      (Fm.subst_imp hσ (φ.inst x) (.ex φ)).trans
        (congrArg (fun y => Fm.imp y (Fm.ex (φ.subst σ))) (Fm.subst_inst hσ φ x))
    exact Eq.mpr (congrArg (Deriv9 [σ.vars x]) eq)
      (Deriv9.ex1 (φ.subst σ) (σ.vars x) (Fm.lcAt_subst hσ φ 1 hb) (List.Mem.head _))
  | .ex2 φ x y, f, e => by
    have hc := cond_some (bodyOk φ) (((φ.inst x).or (φ.inst y)).imp (.ex φ), [x, y]) f e
    have hb : φ.lcAt 1 = true := hc.1
    have hf := hc.2
    subst hf
    intro σ hσ
    have eq : (((φ.inst x).or (φ.inst y)).imp (.ex φ)).subst σ
        = (((φ.subst σ).inst (σ.vars x)).or ((φ.subst σ).inst (σ.vars y))).imp (.ex (φ.subst σ)) :=
      (Fm.subst_imp hσ ((φ.inst x).or (φ.inst y)) (.ex φ)).trans
        (congrArg (fun w => Fm.imp w (Fm.ex (φ.subst σ)))
          ((Fm.subst_or hσ (φ.inst x) (φ.inst y)).trans
            ((congrArg (fun w => Fm.or w ((φ.inst y).subst σ)) (Fm.subst_inst hσ φ x)).trans
              (congrArg (fun w => Fm.or ((φ.subst σ).inst (σ.vars x)) w) (Fm.subst_inst hσ φ y)))))
    exact Eq.mpr (congrArg (Deriv9 [σ.vars x, σ.vars y]) eq)
      (Deriv9.ex2 (φ.subst σ) (σ.vars x) (σ.vars y) (Fm.lcAt_subst hσ φ 1 hb) (List.Mem.head _)
        (List.Mem.tail _ (List.Mem.head _)))
  | .mp i j q, f, e => by
    have e1 : optBind (lookup lines i) (fun a => optBind (lookup lines j) (fun b =>
        cond (mpLineOk a.1 b.1 q) (some (q, a.2 ++ b.2)) none)) = some f := e
    obtain ⟨a, ha, e2⟩ := optBind_some _ _ _ e1
    have e2' : optBind (lookup lines j) (fun b => cond (mpLineOk a.1 b.1 q) (some (q, a.2 ++ b.2)) none) = some f := e2
    obtain ⟨b, hb, e3⟩ := optBind_some _ _ _ e2'
    have hc := cond_some (mpLineOk a.1 b.1 q) (q, a.2 ++ b.2) f e3
    have hmaj : b.1 = a.1.imp q := Fm.beq_sound hc.1
    have hA : LineOK a := hl a (lookup_mem lines i a ha)
    have hB : LineOK b := hl b (lookup_mem lines j b hb)
    have hf := hc.2
    subst hf
    intro σ hσ
    have d1 : Deriv9 ((a.2 ++ b.2).map σ.vars) (a.1.subst σ) :=
      Deriv9.weaken (hA σ hσ) (fun x hx => mem_map_append_left σ.vars x b.2 a.2 hx)
    have d2' : Deriv9 (b.2.map σ.vars) ((a.1.subst σ).imp (q.subst σ)) :=
      Eq.mp (congrArg (Deriv9 (b.2.map σ.vars)) ((congrArg (Fm.subst σ) hmaj).trans (Fm.subst_imp hσ a.1 q)))
        (hB σ hσ)
    have d2 : Deriv9 ((a.2 ++ b.2).map σ.vars) ((a.1.subst σ).imp (q.subst σ)) :=
      Deriv9.weaken d2' (fun x hx => mem_map_append_right σ.vars x b.2 a.2 hx)
    exact Deriv9.mp d1 d2
  | .gen i φ z, f, e => by
    have e1 : optBind (lookup lines i) (fun a =>
        cond (bodyOk φ && eigenOk φ z && genLineOk a.1 φ z) (some (.all φ, removeNat z a.2)) none) = some f := e
    obtain ⟨a, ha, e2⟩ := optBind_some _ _ _ e1
    have hc := cond_some (bodyOk φ && eigenOk φ z && genLineOk a.1 φ z) (.all φ, removeNat z a.2) f e2
    have h12 : (bodyOk φ && eigenOk φ z) = true := and_left hc.1
    have hbody : φ.lcAt 1 = true := and_left h12
    have heig : φ.hasFv z = false := not_true_eq (and_right h12 : (!(φ.hasFv z)) = true)
    have hline : a.1 = φ.inst z := Fm.beq_sound (and_right hc.1 : Fm.beq a.1 (φ.inst z) = true)
    have hA : LineOK a := hl a (lookup_mem lines i a ha)
    have hf := hc.2
    subst hf
    intro σ hσ
    -- a name z' that does not occur in φ.subst σ, and σ updated at z to it
    have hfresh : (φ.subst σ).hasFv (φ.subst σ).fvSum = false := Fm.hasFv_fvSum (φ.subst σ)
    have hσ' : (σ.updVar z (φ.subst σ).fvSum).WF := Subst.updVar_WF hσ z _
    have d0 := hA (σ.updVar z (φ.subst σ).fvSum) hσ'
    have eqv : (σ.updVar z (φ.subst σ).fvSum).vars z = (φ.subst σ).fvSum :=
      congrArg (fun b => cond b (φ.subst σ).fvSum (σ.vars z)) (natBeq_refl z)
    have eqf : a.1.subst (σ.updVar z (φ.subst σ).fvSum) = (φ.subst σ).inst (φ.subst σ).fvSum := by
      rw [hline, Fm.subst_inst hσ' φ z, eqv, Fm.subst_updVar σ z _ φ heig]
    have d1 : Deriv9 (a.2.map (σ.updVar z (φ.subst σ).fvSum).vars) ((φ.subst σ).inst (φ.subst σ).fvSum) :=
      Eq.mp (congrArg (Deriv9 _) eqf) d0
    have d2 : Deriv9 ((φ.subst σ).fvSum :: (removeNat z a.2).map σ.vars) ((φ.subst σ).inst (φ.subst σ).fvSum) := by
      refine Deriv9.weaken d1 (fun x hx => ?_)
      obtain ⟨n, hn, ex⟩ := mem_map_inv _ x a.2 hx
      subst ex
      show cond (Nat.beq n z) (φ.subst σ).fvSum (σ.vars n) ∈ (φ.subst σ).fvSum :: (removeNat z a.2).map σ.vars
      cases hnz : Nat.beq n z with
      | true => exact List.Mem.head _
      | false => exact List.Mem.tail _ (mem_map_of_mem σ.vars n _ (mem_removeNat hnz hn))
    exact Deriv9.gen (φ.subst σ) (φ.subst σ).fvSum (Fm.lcAt_subst hσ φ 1 hbody) hfresh d2
  | .lem k σd, f, e => by
    have e1 : optBind (lookup prev k) (fun e =>
        cond (substOk σd) (some (e.goal.subst σd.toSubst, e.vars.map σd.toSubst.vars)) none) = some f := e
    obtain ⟨e', hk, e2⟩ := optBind_some _ _ _ e1
    have hc := cond_some (substOk σd) (e'.goal.subst σd.toSubst, e'.vars.map σd.toSubst.vars) f e2
    have hτ : σd.toSubst.WF := substOk_WF hc.1
    have hv : e'.Valid := hprev e' (lookup_mem prev k e' hk)
    have hf := hc.2
    subst hf
    intro σ hσ
    have d := hv (σd.toSubst.comp σ) (Subst.comp_WF hτ hσ)
    have eq1 : (e'.goal.subst σd.toSubst).subst σ = e'.goal.subst (σd.toSubst.comp σ) :=
      Fm.subst_comp σd.toSubst hσ e'.goal
    have eq2 : (e'.vars.map σd.toSubst.vars).map σ.vars = e'.vars.map (σd.toSubst.comp σ).vars :=
      map_map' σd.toSubst.vars σ.vars e'.vars
    show Deriv9 ((e'.vars.map σd.toSubst.vars).map σ.vars) ((e'.goal.subst σd.toSubst).subst σ)
    rw [eq1, eq2]
    exact d
  | .prop k σl, f, e => by
    have e1 : optBind (lookup libP k) (fun e =>
        cond (propHypsOk e) (some (Fm.el (propInst σl e.goal), ([] : List Nat))) none) = some f := e
    obtain ⟨e', hk, e2⟩ := optBind_some _ _ _ e1
    have hc := cond_some (propHypsOk e') (Fm.el (propInst σl e'.goal), ([] : List Nat)) f e2
    have hv : e'.Valid Mx := DerivCert.check_sound hP e' (lookup_mem libP k e' hk)
    have hnil : e'.hyps = [] := propHypsOk_nil hc.1
    have hf := hc.2
    subst hf
    intro ρ _
    have d := hv (fun i => .var ((listGetD σl i (.lt i)).subst ρ))
      (fun h hh => absurd (hnil ▸ hh) (not_mem_nil h))
    have d' : Deriv9 [] (.el (toMx (e'.goal.subst (fun i => .var ((listGetD σl i (.lt i)).subst ρ))))) :=
      deriv_lift d
    have eq : toMx (e'.goal.subst (fun i => .var ((listGetD σl i (.lt i)).subst ρ)))
        = (propInst σl e'.goal).subst ρ :=
      (toMx_subst_var (fun i => (listGetD σl i (.lt i)).subst ρ) e'.goal).trans
        (propInstF_subst ρ (fun i => listGetD σl i (.lt i)) e'.goal).symm
    exact Eq.mp (congrArg (fun m => Deriv9 [] (.el m)) eq) d'

theorem runLines9_sound (libP : List DerivCert.Entry) (hP : DerivCert.check libP = true)
    (prev : List Entry9) (hprev : ∀ e ∈ prev, e.Valid) :
    ∀ (steps : List Step9) (lines out : List (Fm × List Nat)), (∀ f ∈ lines, LineOK f) →
      runLines9 libP prev lines steps = some out → ∀ f ∈ out, LineOK f
  | [], lines, out, hl, e => by
    have e' : lines = out := Option.some.inj (e : some lines = some out)
    subst e'
    exact hl
  | s :: rest, lines, out, hl, e => by
    have e1 : optBind (stepLine9 libP prev lines s) (fun f => runLines9 libP prev (lines ++ [f]) rest) = some out := e
    obtain ⟨f, hf, e2⟩ := optBind_some _ _ _ e1
    have hfok : LineOK f := stepLine9_sound libP hP prev hprev lines hl s f hf
    have hl' : ∀ g ∈ lines ++ [f], LineOK g := fun g hg => by
      cases mem_append_single g f lines hg with
      | inl h1 => exact hl g h1
      | inr h2 => subst h2; exact hfok
    exact runLines9_sound libP hP prev hprev rest (lines ++ [f]) out hl' e2

theorem lastCheck9_true (goal : Fm) (vars : List Nat) :
    ∀ (l : List (Fm × List Nat)), lastCheck9 goal vars l = true →
      ∃ f, f ∈ l ∧ f.1 = goal ∧ ∀ n, n ∈ f.2 → n ∈ vars
  | [], h => absurd h ff_ne_tt
  | a :: l, h =>
    have h' : (lastGoalOk goal (lastD a l).1 && lastCtxOk vars (lastD a l).2) = true := h
    ⟨lastD a l, lastD_mem a l, Fm.beq_sound (and_left h'), allMemB_sound (and_right h')⟩

theorem checkEntry9_sound (libP : List DerivCert.Entry) (hP : DerivCert.check libP = true)
    (prev : List Entry9) (hprev : ∀ e ∈ prev, e.Valid) (e : Entry9)
    (h : checkEntry9 libP prev e = true) : e.Valid := by
  have h1 : boolOf (runLines9 libP prev [] e.steps) (lastCheck9 e.goal e.vars) = true := h
  obtain ⟨out, hrun, hlast⟩ := boolOf_true _ _ h1
  have hall := runLines9_sound libP hP prev hprev e.steps [] out (fun f hf => absurd hf (not_mem_nil f)) hrun
  obtain ⟨f, hf, hgoal, hctx⟩ := lastCheck9_true e.goal e.vars out hlast
  intro σ hσ
  have d : Deriv9 (f.2.map σ.vars) (f.1.subst σ) := hall f hf σ hσ
  have d' : Deriv9 (e.vars.map σ.vars) (f.1.subst σ) := Deriv9.weaken d (fun x hx => by
    obtain ⟨n, hn, ex⟩ := mem_map_inv σ.vars x f.2 hx
    subst ex
    exact mem_map_of_mem σ.vars n e.vars (hctx n hn))
  exact Eq.mp (congrArg (fun g => Deriv9 (e.vars.map σ.vars) (g.subst σ)) hgoal) d'

theorem checkFrom9_sound (libP : List DerivCert.Entry) (hP : DerivCert.check libP = true) :
    ∀ (lib prev : List Entry9), (∀ e ∈ prev, e.Valid) → checkFrom9 libP prev lib = true → ∀ e ∈ lib, e.Valid
  | [], _, _, _, e, he => absurd he (not_mem_nil e)
  | x :: rest, prev, hprev, h, e, he => by
    have h' : (checkEntry9 libP prev x && checkFrom9 libP (prev ++ [x]) rest) = true := h
    have hx : x.Valid := checkEntry9_sound libP hP prev hprev x (and_left h')
    have hprev' : ∀ e ∈ prev ++ [x], e.Valid := fun e' he' => by
      cases mem_append_single e' x prev he' with
      | inl h1 => exact hprev e' h1
      | inr h2 => subst h2; exact hx
    change List.Mem e (x :: rest) at he
    cases he with
    | head => exact hx
    | tail _ he' => exact checkFrom9_sound libP hP rest (prev ++ [x]) hprev' (and_right h') e he'

/-! ## The soundness theorems -/

theorem check9_sound {libP : List DerivCert.Entry} {lib9 : List Entry9}
    (hP : DerivCert.check libP = true) (h : check9 libP lib9 = true) : ∀ e ∈ lib9, e.Valid :=
  checkFrom9_sound libP hP lib9 [] (fun e he => absurd he (not_mem_nil e)) h

theorem check9_sound_get {libP : List DerivCert.Entry} {lib9 : List Entry9}
    (hP : DerivCert.check libP = true) (h : check9 libP lib9 = true) (i : Nat) (hi : i < lib9.length) :
    (lib9[i]).Valid :=
  check9_sound hP h (lib9[i]) (getElem_mem' lib9 i hi)

/-- A valid entry's goal is derivable as it stands, in the context of its real variables. -/
theorem Entry9.closed {e : Entry9} (h : e.Valid) : Deriv9 e.vars e.goal := by
  have d := h Subst.id Subst.id_WF
  have e1 : e.vars.map Subst.id.vars = e.vars := map_id' e.vars
  have e2 : e.goal.subst Subst.id = e.goal := Fm.subst_id e.goal
  rw [e1, e2] at d
  exact d

end Star9Cert
