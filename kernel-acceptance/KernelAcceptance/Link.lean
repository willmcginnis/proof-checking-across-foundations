/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance.
-/
import ProvedCore.Check

/-!
# From one declaration to the list

What the whole subject needs is `Checks Env.empty (decls.flatMap fun d => toDecls d .accepted)` at every
level oracle. It follows, declaration by declaration, from two facts about each: `DeclOk E d` (the
declaration is read as one fragment declaration, which passes its check in the environment `E`) and the
environment it leaves.
-/

namespace KernelAcceptance

open Fragment ProvedCore

/-- The declaration `d`, read as the fragment's, passes its check in `E`, at every level oracle. -/
def DeclOk (E : Env) (d : Checker.Translate.FDecl) : Prop :=
  ∀ o : LevelOracle, ∃ x, toDecls d .accepted = [x] ∧ @Decl.Ok o E x

theorem DeclOk.thm (E : Env) (d : Checker.Translate.FDecl) (c : Name) (ci : ConstInfo) (v : Expr)
    (hd : toDecls d .accepted = [.thm c ci v]) (h : ∀ o : LevelOracle, @ThmOk o E c ci v) : DeclOk E d :=
  fun o => ⟨_, hd, h o⟩
theorem DeclOk.defn (E : Env) (d : Checker.Translate.FDecl) (c : Name) (ci : ConstInfo)
    (hd : toDecls d .accepted = [.defn c ci]) (h : ∀ o : LevelOracle, @DefOk o E c ci) : DeclOk E d :=
  fun o => ⟨_, hd, h o⟩
theorem DeclOk.ind (E : Env) (d : Checker.Translate.FDecl) (S : IndSpec)
    (hd : toDecls d .accepted = [.ind S]) (h : ∀ o : LevelOracle, @IndOk o E S) : DeclOk E d :=
  fun o => ⟨_, hd, h o⟩

/-- The list `ds` passes the fragment's checks from `E`, at every level oracle. -/
def ListOk (E : Env) (ds : List Checker.Translate.FDecl) : Prop :=
  ∀ o : LevelOracle, @Checks o E (ds.flatMap fun d => toDecls d .accepted)

theorem ListOk.nil (E : Env) : ListOk E [] := fun _ => .nil
theorem ListOk.cons (E E' : Env) (d : Checker.Translate.FDecl) (ds : List Checker.Translate.FDecl)
    (h : DeclOk E d) (hE : applyAll (toDecls d .accepted) E = E') (hs : ListOk E' ds) : ListOk E (d :: ds) := by
  intro o
  obtain ⟨x, hx, hok⟩ := h o
  rw [List.flatMap_cons, hx, List.singleton_append]
  rw [hx] at hE
  subst hE
  exact .cons hok (hs o)

end KernelAcceptance
