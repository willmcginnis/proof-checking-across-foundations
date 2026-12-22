/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the small checker.
-/
import Checker.Export

/-!
# The front door

The first stage after reading: a file that uses one of the listed
features outside the part of Lean this checker supports is declined
(exit 2) before any checking starts. The list: an axiom, an opaque
declaration, a quotient, an unsafe or partial definition, a mutual or
nested inductive block, anything unsafe in a block, and a String literal.

Not reasons to decline, only notes: a K-like recursor (the block is
installed; from 0.4.0 ι by K is used, `Typing.iotaCtor`), `imax` levels, and
projections (they are rewritten as recursor applications, `Translate.lean`).
From 0.4.0 a Nat literal is not a reason either: the reader reads it as a
term (`NatLit.lean`). From 0.5.0 neither is a reflexive block (the
record's `isReflexive`): the core checks a reflexive field
(`Induct.posHead`, `teleBounds`); a block that is also nested or mutual is
still declined for that.
-/

namespace Checker.Filter

open Checker.Export

def insertSorted (s : String) : List String → List String
  | [] => [s]
  | t :: ts => if s == t then t :: ts else if s < t then s :: t :: ts else t :: insertSorted s ts

def addAll (acc : List String) (xs : List String) : List String :=
  xs.foldl (fun a x => insertSorted x a) acc

def blockReasons (b : IndBlock) : List String :=
  (if b.types.length > 1 then ["mutual"] else []) ++
  (b.types.foldr (fun t acc =>
      (if t.numNested > 0 then ["nested"] else []) ++
      (if t.isUnsafe then ["unsafe"] else []) ++ acc) []) ++
  (if b.isUnsafe == some true then ["unsafe"] else []) ++
  (b.ctors.foldr (fun c acc => (if c.isUnsafe then ["unsafe"] else []) ++ acc) []) ++
  (b.recs.foldr (fun r acc => (if r.isUnsafe then ["unsafe"] else []) ++ acc) [])

def declReasons : DeclEnt → List String
  | .axiomD .. => ["axiom"]
  | .opaqueD .. => ["opaque"]
  | .quotD .. => ["quot"]
  | .defnD _ _ _ safety _ => if safety == "safe" then [] else ["unsafe/partial def"]
  | .thmD .. => []
  | .indD b => blockReasons b

/-- 0.4.0: a Nat literal is no longer a reason (the reader reads it as a
term, `NatLit.lean`). -/
def exprReasons : ExprEnt → List String
  | .strVal _ => ["strLit"]
  | _ => []

/-- Why the file is outside the supported part, sorted, without
repeats; empty means inside. -/
def reasons (f : File) : List String :=
  let fromExprs := f.exprs.foldl (fun acc e => addAll acc (exprReasons e)) []
  f.decls.foldl (fun acc (d, _) => addAll acc (declReasons d)) fromExprs

def notes (f : File) : List String :=
  let k := f.decls.any fun (d, _) => match d with
    | .indD b => b.recs.any (·.k)
    | _ => false
  let im := f.levels.any fun l => match l with
    | .imax .. => true
    | _ => false
  let pr := f.exprs.any fun e => match e with
    | .proj .. => true
    | _ => false
  (if k then ["K-like"] else []) ++ (if im then ["imax"] else []) ++ (if pr then ["proj"] else [])

end Checker.Filter
