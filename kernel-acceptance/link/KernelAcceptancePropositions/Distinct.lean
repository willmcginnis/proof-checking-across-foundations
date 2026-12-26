/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link.
-/
import KernelAcceptance.Run

/-!
# No name twice in a long list, for Lean's kernel

Asking each pair of 3,091 names would be over four million comparisons of strings. Here each name gets a number (`KernelAcceptance.key`, of its characters), and the numbers are parted by one binary digit after
another until no part has two. Names with different numbers are different names; nothing is claimed of names with the same number.
-/

set_option autoImplicit false

namespace KernelAcceptancePropositions

/-- The numbers of the list, parted by their digits number `f - 1` down to 0, are each alone in the end. (Not for the compiler, which would make an `unsafe` twin of it.) -/
noncomputable def parted : Nat → List Nat → Bool
  | _, [] => true
  | _, [_] => true
  | 0, _ => false
  | f + 1, l => parted f (l.filter fun n => Nat.testBit n f) && parted f (l.filter fun n => !Nat.testBit n f)

theorem nodup_of_filter {α : Type} (p : α → Bool) : ∀ {l : List α}, (l.filter p).Nodup → (l.filter fun a => !p a).Nodup → l.Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, h, h' => by
    cases hp : p a with
    | true =>
      simp only [List.filter_cons, hp, Bool.not_true, ite_true, Bool.false_eq_true, ite_false, List.nodup_cons, List.mem_filter, and_true] at h h'
      exact List.nodup_cons.2 ⟨h.1, nodup_of_filter p h.2 h'⟩
    | false =>
      simp only [List.filter_cons, hp, Bool.not_false, ite_true, Bool.false_eq_true, ite_false, List.nodup_cons, List.mem_filter, and_true] at h h'
      exact List.nodup_cons.2 ⟨h'.1, nodup_of_filter p h h'.2⟩

theorem nodup_of_parted : ∀ (f : Nat) (l : List Nat), parted f l = true → l.Nodup
  | _, [], _ => List.nodup_nil
  | _, [a], _ => List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩
  | 0, _ :: _ :: _, h => by simp [parted] at h
  | f + 1, a :: b :: l, h => by
    rw [parted, Bool.and_eq_true] at h
    · exact nodup_of_filter _ (nodup_of_parted f _ h.1) (nodup_of_parted f _ h.2)
    all_goals simp

/-- A list of names, given with their characters, whose numbers are parted below `2 ^ f`, has no name twice. -/
theorem names_nodup (f b p : Nat) (names : List String) (chars : List (List Char)) (hc : names = chars.map String.ofList)
    (h : parted f (chars.map (KernelAcceptance.key b p)) = true) : names.Nodup := by
  subst hc
  have h1 := nodup_of_parted f _ h
  refine List.Pairwise.map _ (fun a b hne he => ?_) (List.Pairwise.of_map (KernelAcceptance.key b p) (fun _ _ hne he => hne (congrArg _ he)) h1 : chars.Pairwise (· ≠ ·))
  exact hne (by have := congrArg String.toList he; simpa using this)

open Lean Elab Command KernelAcceptance.Producer in
/-- `#characters_of names into chars`: the definition `chars : List (List Char)`, the characters of the names, written out, and `chars_eq : names = chars.map String.ofList`, which Lean's kernel checks. (Asking the
kernel for the characters of a string is dear; making a string of them is not.) -/
elab "#characters_of " names:ident " into " chars:ident : command => liftCoreM do
  let n ← resolveGlobalConstNoOverload names
  let l ← (listElems (← getConstInfoDefn n).value).mapM fun | .lit (.strVal s) => pure s.toList | e => throwError "not a string: {e}"
  let c := (← getCurrNamespace) ++ chars.getId
  let cT := mkApp (mkConst ``List [0]) (mkConst ``Char); let sT := mkApp (mkConst ``List [0]) (mkConst ``String)
  addDecl (.defnDecl { name := c, levelParams := [], type := mkApp (mkConst ``List [0]) cT, value := toExpr l, hints := .abbrev, safety := .safe })
  let rhs := mkApp4 (mkConst ``List.map [0, 0]) cT (mkConst ``String) (mkConst ``String.ofList) (mkConst c)
  addDecl (.thmDecl { name := c.appendAfter "_eq", levelParams := [], type := mkApp3 (mkConst ``Eq [1]) sT (mkConst n) rhs, value := mkApp2 (mkConst ``Eq.refl [1]) sT (mkConst n) })

end KernelAcceptancePropositions
