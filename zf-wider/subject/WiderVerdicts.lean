/-
SPDX-License-Identifier: MIT OR Apache-2.0
WiderVerdicts.lean 0.1.1: what Lean's own definition (`declShapeB`, zf-wider/ZfWider/Decide.lean) says of an export, record by record, as compiled code. A forecast: the theorem
rests on the same function evaluated by Lean's kernel. The declarations are what proved-core's reader makes of the file.
  wider-verdicts FILE          the records that fail, with all propositions of the file on the list, and every family outside literal Prop whose fields pass the test for proofs; then the counts
  wider-verdicts FILE --lists  and these lists; and shorter ones that a greedy search leaves: the propositions and the families without which the file would fail
-/
import ProvedCore
import ZfWider.Decide

open ProvedCore ZfStages.Wider

abbrev Lst := List (Fragment.Name × Nat)

def props (ds : List Fragment.Decl) : Lst := (ds.flatMap (·.stores)).filterMap fun (c, ci) =>
  if isZeroSort ci.type.piConcl then some (c, ci.type.piCount) else none
def families (ds : List Fragment.Decl) : List Fragment.Name := ds.filterMap fun
  | .ind S => if S.sort = .zero then none else some S.name
  | _ => none

def main (args : List String) : IO UInt32 := do
  let path :: rest := args | IO.eprintln "usage: wider-verdicts FILE [--lists]"; return 2
  match readRecords (← IO.FS.readBinFile path) 100000000000 with
  | .error o => IO.eprintln s!"not read: {o.lines}"; return 2
  | .ok r => match r.recs? with
    | none => IO.eprintln "not rewritten"; return 2
    | some recs =>
      let ds := recs.1.flatMap recDecls
      let empty := (recs.1.filter fun r => (recDecls r).isEmpty).length
      let ps := props ds
      let gs := families ds
      let mut os : Lst := []
      let mut bad := 0
      let mut old := 0
      let mut i := 0
      for d in ds do
        unless ZfStages.declShapeB d do old := old + 1
        unless declShapeB ps os d do
          bad := bad + 1
          IO.println s!"FAILS {i} {(d.stores.map (·.1)).reverse.head?.getD ""}"
        if let some p := growB ps gs os d then os := p :: os
        i := i + 1
      IO.println s!"records {recs.1.length}, without a declaration {empty}, declarations {ds.length}; fail zf-stages' condition {old}; fail the wider one {bad}; propositions listed {ps.length}; families grown {os.length}"
      IO.println s!"the whole list: {declsShapeB ps gs [] ds}"
      if rest == ["--lists"] && bad == 0 then
        IO.println s!"ALL PROPS {repr ps}"
        IO.println s!"ALL FAMILIES GROWN {repr os}"
        let mut qs := ps
        for p in ps do
          let q := qs.filter (· != p)
          if declsShapeB q gs [] ds then qs := q
        let mut hs := gs
        for g in gs do
          let h := hs.filter (· != g)
          if declsShapeB qs h [] ds then hs := h
        IO.println s!"PROPS {repr qs}"
        IO.println s!"FAMILIES {repr hs}"
      return if bad == 0 && empty == 0 then 0 else 1
