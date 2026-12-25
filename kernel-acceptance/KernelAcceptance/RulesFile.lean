/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance.
-/
import KernelAcceptance.Link
import KernelAcceptance.Rules
import KernelAcceptance.RulesInd
import ProvedCore.AxiomFile

/-!
# A file, record by record

`ProvedCore.FileOk false Env.empty recs` is what `checkFileA` finds of a file it says yes to, besides the levels. Here it is put together from facts about one record
each, so that the facts can be proved in modules of their own. Of a declaration: `DeclOk` (it passes con-leche's check in the environment before it), `DeclFaith` (its records
are what is stored), `DeclAnn` (the annotations), and, after the quotient constants, `DeclAux` (it names none of our two constants). Of an axiom, and of the quotient constants:
`BoundedFragment.Given`.
-/

namespace KernelAcceptance

open Fragment ProvedCore

def DeclAnn (E : Env) (d : Checker.Translate.FDecl) : Prop := AnnOk E d .accepted

theorem DeclAnn.defn (E : Env) (c : Checker.Translate.FConst) (v : Expr) (h : annNameWhy E.find? c.name c.lparams (some v) = none) :
    DeclAnn E (.defn c v) := h
theorem DeclAnn.thm (E : Env) (c : Checker.Translate.FConst) (v : Expr) (h : annNameWhy E.find? c.name c.lparams none = none) :
    DeclAnn E (.thm c v) := h
theorem DeclAnn.ind (E : Env) (ts : List Checker.Translate.FIndType) (cs : List Checker.Translate.FCtor) (rs : List Checker.Translate.FRec) (S : IndSpec)
    (hS : specOfE ts cs rs = .ok S) (h : (annConsumedRec S).all (fun n => annIdentB E.find? n) = true)
    (hn : (blockNames ts cs rs).all (fun n => (annNameWhy E.find? n [] none).isNone) = true) : DeclAnn E (.induct ts cs rs) :=
  ⟨⟨S, hS, fun n hm => List.all_eq_true.1 h n hm⟩, fun n hm => by simpa using List.all_eq_true.1 hn n hm⟩

/-! ## A name that is none of a few, by its key

Comparing strings is dear in Lean's kernel; each name's key (`nkey`) is known already. -/

/-- The keys of Lean's four annotation names. -/
def annKeys (b p : Nat) : List Nat := [nkey b p "outParam", nkey b p "semiOutParam", nkey b p "optParam", nkey b p "autoParam"]

/-- `n` is none of the numbers `ks`. -/
def notIn (n : Nat) (ks : List Nat) : Bool := ks.all fun k => bif Nat.beq n k then false else true

theorem notIn_ne {n k : Nat} {ks : List Nat} (h : notIn n ks = true) (hk : k ∈ ks) : n ≠ k := by
  intro he
  have h1 := List.all_eq_true.1 h k hk
  simp [he] at h1

theorem annNone (b p : Nat) (c : Name) (n : Nat) (ks : List Nat) (h : nkey b p c = n) (hk : annKeys b p = ks) (hn : notIn n ks = true) :
    annArity c = none := by
  subst h; subst hk
  have ne : ∀ x ∈ (["outParam", "semiOutParam", "optParam", "autoParam"] : List Name), c ≠ x := by
    intro x hx he
    subst he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact notIn_ne hn (by simp [annKeys]) rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at ne
  unfold annArity
  split <;> simp_all

theorem annWhy_none {find? : Name → Option ConstInfo} {c : Name} {ps : List Name} {v : Option Expr} (h : annArity c = none) :
    annNameWhy find? c ps v = none := by
  unfold annNameWhy; rw [h]

theorem DeclAnn.defnN (E : Env) (c : Checker.Translate.FConst) (v : Expr) (h : annArity c.name = none) : DeclAnn E (.defn c v) := annWhy_none h
theorem DeclAnn.thmN (E : Env) (c : Checker.Translate.FConst) (v : Expr) (h : annArity c.name = none) : DeclAnn E (.thm c v) := annWhy_none h

/-- None of the names is an annotation's. -/
def NoAnn (ns : List Name) : Prop := ∀ n ∈ ns, annArity n = none
theorem NoAnn.nil : NoAnn [] := fun _ h => by simp at h
theorem NoAnn.cons (n : Name) (ns : List Name) (h : annArity n = none) (hs : NoAnn ns) : NoAnn (n :: ns) := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact h
  · exact hs x hx
/-- A block that consumes no annotation. -/
theorem DeclAnn.indN (E : Env) (ts : List Checker.Translate.FIndType) (cs : List Checker.Translate.FCtor) (rs : List Checker.Translate.FRec) (S : IndSpec)
    (ns : List Name) (hS : specOfE ts cs rs = .ok S) (h : (annConsumedRec S).all (fun n => annIdentB E.find? n) = true)
    (hb : blockNames ts cs rs = ns) (hn : NoAnn ns) : DeclAnn E (.induct ts cs rs) :=
  ⟨⟨S, hS, fun n hm => List.all_eq_true.1 h n hm⟩, fun n hm => annWhy_none (hn n (hb ▸ hm))⟩

/-- The keys of the two constants of ours. -/
def auxKeys (b p : Nat) : List Nat := [nkey b p Fragment.liftAux, nkey b p Fragment.soundAux]

/-! ## The names of ours -/

/-- Is `c` one of the two? -/
def auxName (c : Name) : Bool := BoundedFragment.auxNames.contains c
theorem auxNo (b p : Nat) (c : Name) (n : Nat) (ks : List Nat) (h : nkey b p c = n) (hk : auxKeys b p = ks) (hn : notIn n ks = true) : auxName c = false := by
  subst h; subst hk
  have h1 : c ≠ Fragment.liftAux := fun he => by subst he; exact notIn_ne hn (by simp [auxKeys]) rfl
  have h2 : c ≠ Fragment.soundAux := fun he => by subst he; exact notIn_ne hn (by simp [auxKeys]) rfl
  simp [auxName, BoundedFragment.auxNames, h1, h2]
/-- `e` names neither of the two constants the quotient block has besides Lean's. -/
def Aux (e : Expr) : Prop := BoundedFragment.auxFreeE e = true
theorem Aux.bvar (i : Nat) : Aux (.bvar i) := rfl
theorem Aux.sort (u : Level) : Aux (.sort u) := rfl
theorem Aux.const (c : Name) (ls : List Level) (h : auxName c = false) : Aux (.const c ls) := by
  unfold auxName at h; unfold Aux BoundedFragment.auxFreeE; rw [Expr.consts, List.all_cons, h]; rfl
theorem Aux.app (f a : Expr) (hf : Aux f) (ha : Aux a) : Aux (.app f a) := by
  unfold Aux BoundedFragment.auxFreeE at *; rw [Expr.consts, List.all_append, hf, ha]; rfl
theorem Aux.lam (f a : Expr) (hf : Aux f) (ha : Aux a) : Aux (.lam f a) := by
  unfold Aux BoundedFragment.auxFreeE at *; rw [Expr.consts, List.all_append, hf, ha]; rfl
theorem Aux.pi (f a : Expr) (hf : Aux f) (ha : Aux a) : Aux (.pi f a) := by
  unfold Aux BoundedFragment.auxFreeE at *; rw [Expr.consts, List.all_append, hf, ha]; rfl
theorem Aux.letE (t v b : Expr) (ht : Aux t) (hv : Aux v) (hb : Aux b) : Aux (.letE t v b) := by
  unfold Aux BoundedFragment.auxFreeE at *; simp only [Expr.consts, List.all_append, ht, hv, hb, Bool.and_self]

def DeclAux (d : Checker.Translate.FDecl) : Prop := ∀ x ∈ toDecls d .accepted, BoundedFragment.auxFree x = true

theorem names_one {d : Decl} {c : Name} {ci : ConstInfo} (h : d.stores = [(c, ci)]) (hc : auxName c = false) :
    (d.names.all fun n => !BoundedFragment.auxNames.contains n) = true := by
  refine List.all_eq_true.2 fun n hn => ?_
  obtain ⟨ci', hm⟩ := (d.mem_names_iff n).1 hn
  rw [h] at hm
  simp only [List.mem_singleton, Prod.mk.injEq] at hm
  unfold auxName at hc; rw [hm.1, hc]; rfl

theorem DeclAux.defn (c : Checker.Translate.FConst) (v : Expr) (h : auxName c.name = false) (hT : Aux c.type) (hv : Aux v) :
    DeclAux (.defn c v) := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  simp only [BoundedFragment.auxFree, Bool.and_eq_true]
  exact ⟨names_one rfl h, hT, hv⟩
theorem DeclAux.thm (c : Checker.Translate.FConst) (v : Expr) (h : auxName c.name = false) (hT : Aux c.type) (hv : Aux v) :
    DeclAux (.thm c v) := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  simp only [BoundedFragment.auxFree, Bool.and_eq_true]
  exact ⟨names_one rfl h, hT, hv⟩
theorem DeclAux.eval (d : Checker.Translate.FDecl) (h : (toDecls d .accepted).all BoundedFragment.auxFree = true) : DeclAux d :=
  fun x hx => List.all_eq_true.1 h x hx

/-! ## The file -/

theorem givenOf (q : Bool) (E : Env) (gs : List Decl) (h : BoundedFragment.givenB q E gs = true) : BoundedFragment.Given q E gs := BoundedFragment.givenB_iff.1 h

/-- A declaration before the quotient constants. -/
theorem FileOk.decl (E E' : Env) (d : Checker.Translate.FDecl) (fs : List Rec) (h : DeclOk E d) (hf : DeclFaith d) (ha : DeclAnn E d)
    (hE : applyAll (recDecls (.decl d)) E = E') (hs : FileOk false E' fs) : FileOk false E (.decl d :: fs) := by
  subst hE
  refine .cons ⟨fun o => ?_, ?_, ha, fun h => nomatch h⟩ hs
  · obtain ⟨x, hx, hok⟩ := h o; rw [hx]; exact .cons hok .nil
  · cases d with
    | induct ts cs rs => exact hf ts cs rs rfl
    | _ => trivial
/-- A declaration after them. -/
theorem FileOk.declQ (E E' : Env) (d : Checker.Translate.FDecl) (fs : List Rec) (h : DeclOk E d) (hf : DeclFaith d) (ha : DeclAnn E d) (hx : DeclAux d)
    (hE : applyAll (recDecls (.decl d)) E = E') (hs : FileOk true E' fs) : FileOk true E (.decl d :: fs) := by
  subst hE
  refine .cons ⟨fun o => ?_, ?_, ha, fun _ => hx⟩ hs
  · obtain ⟨x, hx, hok⟩ := h o; rw [hx]; exact .cons hok .nil
  · cases d with
    | induct ts cs rs => exact hf ts cs rs rfl
    | _ => trivial
/-- One of Lean's axioms. -/
theorem FileOk.axm (q : Bool) (E E' : Env) (c : Checker.Translate.FConst) (fs : List Rec) (h : BoundedFragment.Given q E [.defn c.name (axInfo c)])
    (hE : applyAll (recDecls (.ax c)) E = E') (hs : FileOk q E' fs) : FileOk q E (.ax c :: fs) := by
  subst hE; exact .cons h (by simpa [Rec.isQuot] using hs)
/-- Lean's quotient constants. -/
theorem FileOk.quot (q : Bool) (E E' : Env) (cs : List Checker.Translate.FConst) (fs : List Rec) (hc : cs = leansQuot)
    (h : BoundedFragment.Given q E BoundedFragment.quotBlock) (hE : applyAll (recDecls (.quot cs)) E = E') (hs : FileOk true E' fs) :
    FileOk q E (.quot cs :: fs) := by
  subst hE; exact .cons ⟨hc, h⟩ (by simpa [Rec.isQuot] using hs)

end KernelAcceptance
