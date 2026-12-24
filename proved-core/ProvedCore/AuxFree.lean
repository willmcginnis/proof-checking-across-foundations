/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.11.0 (2026-12-23). New: does a declaration name one of the two constants of ours that the quotient block stores?
-/
import ProvedCore.Env
import BoundedFragment.Axioms.Given

/-!
# `auxFree`, with a memory of the larger stored parts of a term

`BoundedFragment.auxFree` walks terms as trees. The core asks it of every accepted declaration that comes after Lean's quotient constants
(`AxiomFile.lean`), on the declaration's own terms, so the answer must not cost their size as trees. `auxFreeFast` remembers each part of eight nodes or more
(`Tm.worthTable`) that it found to name neither constant, with its proof. It spends no budget: it walks the terms of a declaration whose check, on a budget,
has just ended with a yes. Only its yes is used, and that carries the fact (`auxFreeFast_sound`).
-/

namespace ProvedCore

open Fragment
open BoundedFragment (auxFree auxFreeE auxNames)

/-- The parts found in order, by hash, each with its proof. -/
abbrev CleanParts := Std.HashMap UInt64 (List {t : Tm // auxFreeE t.toExpr = true})

def findClean (e : Tm) : List {t : Tm // auxFreeE t.toExpr = true} → Option (PLift (auxFreeE e.toExpr = true))
  | [] => none
  | x :: xs => match tmDec x.1 e with
    | .isTrue h => some ⟨h ▸ x.2⟩
    | .isFalse _ => findClean e xs

abbrev CleanRes (e : Tm) := Option (PLift (auxFreeE e.toExpr = true)) × CleanParts

/-- `k`'s answer for `e`, unless `e` was found in order before. -/
@[inline] def cleanMemo (e : Tm) (c : CleanParts) (k : CleanParts → CleanRes e) : CleanRes e :=
  if !e.worthTable then k c else
  match findClean e (c.getD e.hcode []) with
  | some h => (some h, c)
  | none => match k c with
    | (some h, c) => (some h, c.insert e.hcode (⟨e, h.down⟩ :: c.getD e.hcode []))
    | (none, c) => (none, c)

theorem clean_two {a b : List Name} (h1 : (a.all fun c => !auxNames.contains c) = true) (h2 : (b.all fun c => !auxNames.contains c) = true) :
    ((a ++ b).all fun c => !auxNames.contains c) = true := by rw [List.all_append, h1, h2]; rfl

/-- Two parts, one after the other. -/
@[inline] def cleanTwo {a b e : Tm} (ka : CleanParts → CleanRes a) (kb : CleanParts → CleanRes b)
    (h : auxFreeE a.toExpr = true → auxFreeE b.toExpr = true → auxFreeE e.toExpr = true) (c : CleanParts) : CleanRes e :=
  match ka c with
  | (none, c) => (none, c)
  | (some h1, c) => match kb c with
    | (none, c) => (none, c)
    | (some h2, c) => (some ⟨h h1.down h2.down⟩, c)

/-- Does the term name neither constant? The first that is one of them ends the walk. -/
def cleanGo : (e : Tm) → CleanParts → CleanRes e
  | .bvar _, c => (some ⟨rfl⟩, c)
  | .sort _, c => (some ⟨rfl⟩, c)
  | .const n _, c => if h : (!auxNames.contains n) = true then (some ⟨by simpa [auxFreeE, Expr.consts] using h⟩, c) else (none, c)
  | .app f a, c => cleanMemo (.app f a) c (cleanTwo (cleanGo f) (cleanGo a) fun h1 h2 => clean_two h1 h2)
  | .lam A b, c => cleanMemo (.lam A b) c (cleanTwo (cleanGo A) (cleanGo b) fun h1 h2 => clean_two h1 h2)
  | .pi A b, c => cleanMemo (.pi A b) c (cleanTwo (cleanGo A) (cleanGo b) fun h1 h2 => clean_two h1 h2)
  | .letE T v b, c => cleanMemo (.letE T v b) c fun c => match cleanGo T c with
    | (none, c) => (none, c)
    | (some h0, c) => cleanTwo (cleanGo v) (cleanGo b) (fun h1 h2 => clean_two (clean_two h0.down h1) h2) c

/-- `auxFreeE`, the larger stored parts remembered. -/
def cleanE (p : SPool) (e : Expr) : Bool :=
  let t := toTm p e
  (cleanGo t.1 {}).1.isSome

theorem cleanE_sound {p : SPool} {e : Expr} (h : cleanE p e = true) : auxFreeE e = true := by
  obtain ⟨⟨h1⟩, -⟩ := Option.isSome_iff_exists.1 h
  rwa [(toTm p e).2] at h1

/-- **`auxFree`, the larger stored parts remembered.** -/
def auxFreeFast (p : SPool) (d : Decl) : Bool :=
  (d.names.all fun n => !auxNames.contains n) && match d with
    | .defn _ ci => cleanE p ci.type && match ci.value? with
      | some v => cleanE p v
      | none => true
    | .thm _ ci v => cleanE p ci.type && cleanE p v
    | .ind S => (Decl.ind S).stores.all fun q => cleanE p q.2.type
    | .hole _ _ T => cleanE p T

/-- Its yes is right. -/
theorem auxFreeFast_sound {p : SPool} {d : Decl} (h : auxFreeFast p d = true) : auxFree d = true := by
  unfold auxFreeFast at h
  unfold auxFree
  rw [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  replace h := h.2
  cases d with
  | defn c ci =>
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨cleanE_sound h.1, ?_⟩
    cases hv : ci.value? with
    | none => rfl
    | some v => rw [hv] at h; exact cleanE_sound h.2
  | thm c ci v => simp only [Bool.and_eq_true] at h ⊢; exact ⟨cleanE_sound h.1, cleanE_sound h.2⟩
  | ind S => exact List.all_eq_true.2 fun q hq => cleanE_sound (List.all_eq_true.1 h q hq)
  | hole c ps T => exact cleanE_sound h

end ProvedCore
