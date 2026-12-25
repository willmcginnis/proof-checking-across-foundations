/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.16.0 (2026-12-24). A test of the test for the bound: it has to say no.
-/
import ProvedCore.WidestCover

/-!
`proved-core-widest-cover-tests FILE...`: for each export file

* `widestCover` says yes of the declarations that our reader makes of it;
* each definition `fun … s => s.k` of the file (a structure's projection function) is looked at by itself, by `projTest`: as the reader wrote it, yes for exactly one field; and for this field **no** with one thing changed: a successor on the recursor's first level; the motive's body under a `let`
  (the same type, written otherwise); the parameters' last one put twice, if there are any.

The last line counts the files, the projection functions, the changed ones and what came out otherwise. Exit code 0 when all came out so, and there was at least one projection function and one changed one in the files together.
-/

open ProvedCore Fragment

/-- `fun … s => q s`: the context and `q`. -/
def projFn : LCtx → Tm → Option (LCtx × Tm)
  | Δ, .lam A b => projFn ((A, none) :: Δ) b
  | Δ, .app q (.bvar 0) => some (Δ, q)
  | _, _ => none

/-- `q`, changed in each of the three ways where that can be done. -/
def changed (q : Tm) : List (String × Tm) :=
  match Tm.spine q with
  | (.const r (u :: us), as) =>
    let ps := as.take (as.length - 2)
    match as.drop (as.length - 2) with
    | [.lam A F, m] =>
      [("level", .mkAppN (.const r (.succ u :: us)) as), ("motive", .mkAppN (.const r (u :: us)) (ps ++ [.lam A (.letE (.sort .zero) (.sort .zero) F), m]))]
        ++ (if ps.isEmpty then [] else [("parameters", .mkAppN (.const r (u :: us)) (ps ++ [ps.getLast!, .lam A F, m]))])
    | _ => []
  | _ => []

def main (files : List String) : IO UInt32 := do
  let mut bad := 0
  let mut n := 0
  let mut k := 0
  for f in files do
    match readRecords (← IO.FS.readBinFile f) 20000000 with
    | .error _ => IO.println s!"{f}: not read"; bad := bad + 1
    | .ok r =>
      let some recs := r.recs? | IO.println s!"{f}: no declarations"; bad := bad + 1
      match sparing? r.file recs.1 recs.2 20000000 with
      | .ok _ => pure ()
      | .error (w, why) => IO.println s!"{f}: BAD not shown: {w}: {why}"; bad := bad + 1
      let mut env := PEnv.empty
      for x in recs.1 do
        if let .decl (.defn c v) := x then
          let t := (toTm env.pool v).1
          if let some (Δ, q) := projFn [] t then
            if let (.const rn _, _) := Tm.spine q then
              let I := (rn.dropEnd 4).toString
              if let some ⟨_, ct, _, _, _⟩ := env.structs[I]? then
                if I ++ ".rec" == rn then
                  -- which field? the one the function's name ends with is not known here: try all, one has to be it
                  let ask (i : Nat) (q : Tm) : Bool := match runCM (E := env.env) 2000000 (projTest env Δ I i q (.bvar 0)) env.pool with
                    | .ok (some _) => true
                    | _ => false
                  let yes := (List.range ct.fields.length).filter (ask · q)
                  n := n + 1
                  let [i] := yes | IO.println s!"{f}: BAD {c.name}: yes for the fields {yes}"; bad := bad + 1
                  for (what, q') in changed q do
                    k := k + 1
                    if ask i q' then IO.println s!"{f}: BAD {c.name}: yes with another {what}"; bad := bad + 1
        env := env.store x
  IO.println s!"widest cover: {files.length} files, {n} projection functions, each a yes for one field; {k} changed, each a no; {bad} bad"
  return if bad == 0 && n > 0 && k > 0 then 0 else 1
