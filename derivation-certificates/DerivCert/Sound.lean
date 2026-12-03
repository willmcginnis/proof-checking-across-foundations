import DerivCert.Cert
import DerivCert.Deriv

/-!
# DerivCert.Sound (derivation-certificates)

The soundness theorem of `check`: every entry of a library that `check` accepts
is valid, that is, for every substitution of formulas over any atom type `α` for its letters, its
goal is derivable in `Deriv` whenever its premises are.

The statements a reader checks are `Entry.Valid`, `check_sound` and `check_sound_get`; the rest
of the file is their proof. `AllDeriv` and `allDeriv_mem` are a helper for closed theorems (the
premises of a rule given as a conjunction).

Proof plan: induction over the library's order with the invariant "every entry before this one is
valid"; inside an entry, induction over the lines with the invariant "every computed line `f`
satisfies `LineOK`": for every substitution `τ` under which the entry's premises are derivable,
`f.subst τ` is derivable. A `lem` line uses the invariant on the earlier entry and
`Formula.subst_subst`.
-/

namespace DerivCert

def Entry.Valid (α : Type) (e : Entry) : Prop :=
  ∀ σ : Nat → Formula α, (∀ h ∈ e.hyps, Deriv (h.subst σ)) → Deriv (e.goal.subst σ)

/-- What a computed line of an entry with premises `hyps` means. -/
def LineOK (α : Type) (hyps : List (Formula Nat)) (f : Formula Nat) : Prop :=
  ∀ τ : Nat → Formula α, (∀ h ∈ hyps, Deriv (h.subst τ)) → Deriv (f.subst τ)

/-! ## Lists -/

theorem not_mem_nil {β : Type} (x : β) : ¬ x ∈ ([] : List β) := fun h => by
  change List.Mem x [] at h
  cases h

theorem lookup_mem {β : Type} : ∀ (l : List β) (i : Nat) (x : β), lookup l i = some x → x ∈ l
  | [], _, x, h => absurd (h : none = some x) (none_ne_some x)
  | a :: _, 0, x, h => by
    have e : a = x := Option.some.inj (h : some a = some x)
    subst e
    exact List.Mem.head _
  | _ :: l, n + 1, x, h => List.Mem.tail _ (lookup_mem l n x h)

theorem mem_append_single {β : Type} (x f : β) : ∀ (l : List β), x ∈ l ++ [f] → x ∈ l ∨ x = f
  | [], h => by
    change List.Mem x [f] at h
    cases h with
    | head => exact Or.inr rfl
    | tail _ h' => exact absurd h' (not_mem_nil x)
  | a :: l, h => by
    change List.Mem x (a :: (l ++ [f])) at h
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h' =>
      cases mem_append_single x f l h' with
      | inl h1 => exact Or.inl (List.Mem.tail _ h1)
      | inr h2 => exact Or.inr h2

theorem mem_map_of_mem {β γ : Type} (g : β → γ) (x : β) : ∀ (l : List β), x ∈ l → g x ∈ l.map g
  | [], h => absurd h (not_mem_nil x)
  | a :: l, h => by
    change List.Mem x (a :: l) at h
    change List.Mem (g x) (g a :: l.map g)
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_map_of_mem g x l h')

theorem lastD_mem {β : Type} : ∀ (a : β) (l : List β), lastD a l ∈ a :: l
  | _, [] => List.Mem.head []
  | _, b :: l => List.Mem.tail _ (lastD_mem b l)

theorem getElem_mem' {β : Type} : ∀ (l : List β) (i : Nat) (h : i < l.length), l[i] ∈ l
  | [], i, h => absurd h (Nat.not_lt_zero i)
  | _ :: l, 0, _ => List.Mem.head l
  | a :: l, i + 1, h =>
    List.Mem.tail a (getElem_mem' l i (Nat.lt_of_succ_lt_succ (n := i) (m := l.length) h))

/-! ## One-time `Option` matches -/

theorem optBind_some {β γ : Type} :
    ∀ (o : Option β) (g : β → Option γ) (c : γ), optBind o g = some c → ∃ b, o = some b ∧ g b = some c
  | none, _, c, h => absurd (h : none = some c) (none_ne_some c)
  | some b, _, _, h => ⟨b, rfl, h⟩

theorem boolOf_true {β : Type} :
    ∀ (o : Option β) (g : β → Bool), boolOf o g = true → ∃ b, o = some b ∧ g b = true
  | none, _, h => absurd (h : false = true) ff_ne_tt
  | some b, _, h => ⟨b, rfl, h⟩

theorem cond_some {β : Type} : ∀ (c : Bool) (x y : β), cond c (some x) none = some y → c = true ∧ x = y
  | true, x, y, h => ⟨rfl, Option.some.inj (h : some x = some y)⟩
  | false, _, y, h => absurd (h : none = some y) (none_ne_some y)

theorem premStep_true :
    ∀ (o : Option (Formula Nat)) (h : Formula Nat) (rest : Bool),
      premStep o h rest = true → ∃ f, o = some f ∧ f = h ∧ rest = true
  | none, _, _, e => absurd (e : false = true) ff_ne_tt
  | some f, h, rest, e =>
    have e' : (Formula.beq f h && rest) = true := e
    ⟨f, rfl, Formula.beq_sound (and_left e'), and_right e'⟩

theorem mpNeg_sound : ∀ (a x b f : Formula Nat), mpNeg a x b = some f → Formula.or x b = Formula.imp a f
  | _, .var _, _, f, e => absurd (e : none = some f) (none_ne_some f)
  | a, .neg a', b, f, e => by
    have e' : cond (Formula.beq a a') (some b) none = some f := e
    have hc := cond_some (Formula.beq a a') b f e'
    have ha : a = a' := Formula.beq_sound hc.1
    have hb : b = f := hc.2
    subst ha; subst hb; rfl
  | _, .or _ _, _, f, e => absurd (e : none = some f) (none_ne_some f)

theorem mpResult_sound : ∀ (a g f : Formula Nat), mpResult a g = some f → g = Formula.imp a f
  | _, .var _, f, e => absurd (e : none = some f) (none_ne_some f)
  | _, .neg _, f, e => absurd (e : none = some f) (none_ne_some f)
  | a, .or x b, f, e => mpNeg_sound a x b f e

theorem matchPrems_mem (lines : List (Formula Nat)) :
    ∀ (prems : List Nat) (hs : List (Formula Nat)), matchPrems lines prems hs = true → ∀ h ∈ hs, h ∈ lines
  | [], [], _, h, hm => absurd hm (not_mem_nil h)
  | [], _ :: _, e, _, _ => absurd (e : false = true) ff_ne_tt
  | _ :: _, [], e, _, _ => absurd (e : false = true) ff_ne_tt
  | i :: is, h0 :: hs, e, h, hm => by
    have e' : premStep (lookup lines i) h0 (matchPrems lines is hs) = true := e
    obtain ⟨f, hf, hfeq, hrest⟩ := premStep_true (lookup lines i) h0 (matchPrems lines is hs) e'
    subst hfeq
    change List.Mem h (f :: hs) at hm
    cases hm with
    | head => exact lookup_mem lines i _ hf
    | tail _ hm' => exact matchPrems_mem lines is hs hrest h hm'

/-! ## Lines are sound -/

theorem stepLine_sound {α : Type} (prev : List Entry) (hyps : List (Formula Nat))
    (hprev : ∀ e ∈ prev, e.Valid α) (lines : List (Formula Nat)) (hl : ∀ f ∈ lines, LineOK α hyps f) :
    ∀ (s : Step) (f : Formula Nat), stepLine prev hyps lines s = some f → LineOK α hyps f
  | .taut p, f, e => by
    have e' : Formula.imp (.or p p) p = f := Option.some.inj (e : some (Formula.imp (.or p p) p) = some f)
    subst e'
    intro τ _
    exact Deriv.taut (p.subst τ)
  | .add p q, f, e => by
    have e' : Formula.imp q (.or p q) = f := Option.some.inj (e : some (Formula.imp q (.or p q)) = some f)
    subst e'
    intro τ _
    exact Deriv.add (p.subst τ) (q.subst τ)
  | .perm p q, f, e => by
    have e' : Formula.imp (.or p q) (.or q p) = f :=
      Option.some.inj (e : some (Formula.imp (.or p q) (.or q p)) = some f)
    subst e'
    intro τ _
    exact Deriv.perm (p.subst τ) (q.subst τ)
  | .assoc p q r, f, e => by
    have e' : Formula.imp (.or p (.or q r)) (.or q (.or p r)) = f :=
      Option.some.inj (e : some (Formula.imp (.or p (.or q r)) (.or q (.or p r))) = some f)
    subst e'
    intro τ _
    exact Deriv.assoc (p.subst τ) (q.subst τ) (r.subst τ)
  | .sum p q r, f, e => by
    have e' : Formula.imp (Formula.imp q r) (Formula.imp (.or p q) (.or p r)) = f :=
      Option.some.inj (e : some (Formula.imp (Formula.imp q r) (Formula.imp (.or p q) (.or p r))) = some f)
    subst e'
    intro τ _
    exact Deriv.sum (p.subst τ) (q.subst τ) (r.subst τ)
  | .mp i j, f, e => by
    have e1 : optBind (lookup lines i) (fun a => optBind (lookup lines j) (fun g => mpResult a g)) = some f := e
    obtain ⟨a, ha, e2⟩ := optBind_some _ _ _ e1
    have e3 : optBind (lookup lines j) (fun g => mpResult a g) = some f := e2
    obtain ⟨g, hg, e4⟩ := optBind_some _ _ _ e3
    have himp : g = Formula.imp a f := mpResult_sound a g f e4
    have hA : LineOK α hyps a := hl a (lookup_mem lines i a ha)
    have hG : LineOK α hyps g := hl g (lookup_mem lines j g hg)
    subst himp
    intro τ hτ
    have d1 : Deriv (a.subst τ) := hA τ hτ
    have d2 : Deriv (Formula.imp (a.subst τ) (f.subst τ)) := hG τ hτ
    exact Deriv.mp d1 d2
  | .hyp k, f, e => by
    intro τ hτ
    exact hτ f (lookup_mem hyps k f e)
  | .lem k σ prems, f, e => by
    have e1 : optBind (lookup prev k) (fun e =>
        cond (matchPrems lines prems (e.hyps.map (Formula.subst (instOf σ))))
          (some (e.goal.subst (instOf σ))) none) = some f := e
    obtain ⟨e', hk, e2⟩ := optBind_some _ _ _ e1
    have e3 : cond (matchPrems lines prems (e'.hyps.map (Formula.subst (instOf σ))))
        (some (e'.goal.subst (instOf σ))) none = some f := e2
    have hc := cond_some _ _ _ e3
    have hm := hc.1
    have hfeq : e'.goal.subst (instOf σ) = f := hc.2
    subst hfeq
    have hv : e'.Valid α := hprev e' (lookup_mem prev k e' hk)
    intro τ hτ
    have hprem : ∀ h ∈ e'.hyps, Deriv (h.subst (fun i => (instOf σ i).subst τ)) := fun h hh => by
      have hin : h.subst (instOf σ) ∈ lines :=
        matchPrems_mem lines prems _ hm _ (mem_map_of_mem (Formula.subst (instOf σ)) h e'.hyps hh)
      have d : Deriv ((h.subst (instOf σ)).subst τ) := hl _ hin τ hτ
      exact Eq.mp (congrArg Deriv (Formula.subst_subst τ (instOf σ) h)) d
    have d : Deriv (e'.goal.subst (fun i => (instOf σ i).subst τ)) := hv _ hprem
    exact Eq.mpr (congrArg Deriv (Formula.subst_subst τ (instOf σ) e'.goal)) d

theorem runLines_sound {α : Type} (prev : List Entry) (hyps : List (Formula Nat))
    (hprev : ∀ e ∈ prev, e.Valid α) :
    ∀ (steps : List Step) (lines out : List (Formula Nat)), (∀ f ∈ lines, LineOK α hyps f) →
      runLines prev hyps lines steps = some out → ∀ f ∈ out, LineOK α hyps f
  | [], lines, out, hl, e => by
    have e' : lines = out := Option.some.inj (e : some lines = some out)
    subst e'
    exact hl
  | s :: rest, lines, out, hl, e => by
    have e1 : optBind (stepLine prev hyps lines s) (fun f => runLines prev hyps (lines ++ [f]) rest) = some out := e
    obtain ⟨f, hf, e2⟩ := optBind_some _ _ _ e1
    have hfok : LineOK α hyps f := stepLine_sound prev hyps hprev lines hl s f hf
    have hl' : ∀ g ∈ lines ++ [f], LineOK α hyps g := fun g hg => by
      cases mem_append_single g f lines hg with
      | inl h1 => exact hl g h1
      | inr h2 => subst h2; exact hfok
    exact runLines_sound prev hyps hprev rest (lines ++ [f]) out hl' e2

theorem lastCheck_true (goal : Formula Nat) :
    ∀ (l : List (Formula Nat)), lastCheck goal l = true → ∃ f, f ∈ l ∧ f = goal
  | [], h => absurd (h : false = true) ff_ne_tt
  | a :: l, h => ⟨lastD a l, lastD_mem a l, Formula.beq_sound h⟩

theorem checkEntry_sound {α : Type} (prev : List Entry) (hprev : ∀ e ∈ prev, e.Valid α) (e : Entry)
    (h : checkEntry prev e = true) : e.Valid α := by
  have h1 : boolOf (runLines prev e.hyps [] e.steps) (lastCheck e.goal) = true := h
  obtain ⟨out, hrun, hlast⟩ := boolOf_true _ _ h1
  have hall := runLines_sound prev e.hyps hprev e.steps [] out (fun f hf => absurd hf (not_mem_nil f)) hrun
  obtain ⟨f, hf, hfeq⟩ := lastCheck_true e.goal out hlast
  have hok : LineOK α e.hyps f := hall f hf
  intro σ hσ
  exact Eq.mp (congrArg (fun g => Deriv (g.subst σ)) hfeq) (hok σ hσ)

theorem checkFrom_sound {α : Type} :
    ∀ (lib prev : List Entry), (∀ e ∈ prev, e.Valid α) → checkFrom prev lib = true → ∀ e ∈ lib, e.Valid α
  | [], _, _, _, e, he => absurd he (not_mem_nil e)
  | x :: rest, prev, hprev, h, e, he => by
    have h' : (checkEntry prev x && checkFrom (prev ++ [x]) rest) = true := h
    have hx : x.Valid α := checkEntry_sound prev hprev x (and_left h')
    have hprev' : ∀ e ∈ prev ++ [x], e.Valid α := fun e' he' => by
      cases mem_append_single e' x prev he' with
      | inl h1 => exact hprev e' h1
      | inr h2 => subst h2; exact hx
    change List.Mem e (x :: rest) at he
    cases he with
    | head => exact hx
    | tail _ he' => exact checkFrom_sound rest (prev ++ [x]) hprev' (and_right h') e he'

/-! ## The soundness theorem -/

theorem check_sound {α : Type} {lib : List Entry} (h : check lib = true) : ∀ e ∈ lib, e.Valid α :=
  checkFrom_sound lib [] (fun e he => absurd he (not_mem_nil e)) h

theorem check_sound_get {α : Type} {lib : List Entry} (h : check lib = true) (i : Nat) (hi : i < lib.length) :
    (lib[i]).Valid α :=
  check_sound h (lib[i]) (getElem_mem' lib i hi)

/-! ## A helper for closed theorems: a rule's premises as a conjunction -/

def AllDeriv {α : Type} (σ : Nat → Formula α) : List (Formula Nat) → Prop
  | [] => True
  | h :: hs => Deriv (h.subst σ) ∧ AllDeriv σ hs

theorem allDeriv_mem {α : Type} (σ : Nat → Formula α) :
    ∀ (hs : List (Formula Nat)), AllDeriv σ hs → ∀ h ∈ hs, Deriv (h.subst σ)
  | [], _, h, hm => absurd hm (not_mem_nil h)
  | h0 :: hs, ha, h, hm => by
    have ha' : Deriv (h0.subst σ) ∧ AllDeriv σ hs := ha
    change List.Mem h (h0 :: hs) at hm
    cases hm with
    | head => exact ha'.1
    | tail _ hm' => exact allDeriv_mem σ hs ha'.2 h hm'

/-- A substitution from a list of formulas (the closed theorems' binders, in order), `d` past
the end. -/
def sigmaOf {α : Type} (l : List (Formula α)) (d : Formula α) : Nat → Formula α :=
  fun i => listGetD l i d

end DerivCert
