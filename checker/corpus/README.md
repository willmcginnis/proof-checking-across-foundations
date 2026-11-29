# The corpus list

[&larr; back to the checker](../README.md)

Version 1.1.0, written 2026-11-29.

`corpus.tsv` lists every fixture of [con-leche](https://github.com/leanprover/con-leche)
(commit `4d39834`) that has one expected verdict: the single-file rows of con-leche's
`tests/e2e-expected.txt` and of its `tests/arena-expected.txt` (the Lean Kernel Arena
tutorial tests that con-leche vendors). For each it gives con-leche's expected verdict, as
those files state it, and what the small checker's front door (`checker parse`) did with it.
It was written on 2026-11-29 by this project's test run in a throwaway Linux container, with
the checker in this directory.

The `set`, `expected` and `file` columns are taken from con-leche's test lists
(Apache-2.0); the file names of the `arena` rows come originally from the
[Lean Kernel Arena](https://github.com/leanprover/lean-kernel-arena)'s tutorial tests,
which con-leche vendors. The other two columns are this checker's output.

## Columns

| Column | Meaning |
|---|---|
| `set` | `e2e` (con-leche's own fixtures) or `arena` (the arena tutorial tests) |
| `expected` | con-leche's expected exit code: 0 accept, 1 reject, 2 decline, 3 malformed, 124 a timeout in their own runs |
| `file` | the fixture, relative to `tests/e2e/` or to the unpacked arena archive |
| `front_door_rc` | the front door's exit code: 0 read and inside the supported part (no proof checked), 2 declined, 3 malformed; `missing` if the file is not in the tree |
| `message` | the first line the front door printed |

A 0 here is not an accept: the front door reads, filters and rewrites projections, and
checks no proof. The rows with a 0 are the files the checker's later stages can be tested on,
with `expected` as the verdict to agree with.

## Counts

| Set | Expected | Front door 0 | Front door 2 | Front door 3 |
|---|---|---|---|---|
| arena | 0 | 76 | 15 | 0 |
| arena | 1 | 31 | 13 | 0 |
| arena | 2 | 0 | 3 | 0 |
| e2e | 0 | 94 | 257 | 0 |
| e2e | 1 | 98 | 120 | 0 |
| e2e | 2 | 6 | 31 | 0 |
| e2e | 3 | 0 | 0 | 9 |
| e2e | 124 | 0 | 2 | 0 |

755 rows; 305 read as inside. Every fixture con-leche calls malformed is malformed here
too, and none it reads is called malformed here. Six fixtures that con-leche expects to
decline are read as inside here; by our reading, con-leche declines them for reasons that
show only later in checking (its level-comparison fuel, its literal handling).

Most declines come from features outside the supported part: Nat literals (the fixtures
declare `Nat` with literals), nested and reflexive blocks, mutual blocks, axioms,
quotients. K-like recursors are not declined: the front door lets their blocks through, and
the core never uses K-like reduction (a comparison that would need it declines, as for any
ι step). 24 files are declined at the projection rewrite; their reasons are in
the `message` column. The front door declines them; `checker check` hands the ones whose
failure Lean's projection rule may reject to the trusted core, which rejects what it finds
invalid itself (`Check.judgeProj`).

## What changed in 1.1.0

The projection rewrite no longer builds a recursor application for a field that may be
data when the structure's recursor eliminates only into `Prop`: that term was ill-typed
even where Lean's projection rule accepts the projection (a structure at `Sort u`), so the
trusted core rejected valid files (`ind_sort_u`, `ind_defhead_sort_u`,
`level_fuel_guard`, all expected 0). The rewrite now stops there. Seven rows went from
front door 0 to 2: `ind_sort_u`, `ind_defhead_sort_u`, `level_fuel_guard`,
`ind_defhead_prop_field_proj_bad`, `proj_guard_data_bad`, `088_projProp2`,
`090_projProp4`. Six rows already at 2 now stop at an earlier projection, with a new
message: `psigma_rec_eta`, `yolo_decline_vs_accept`, `indexed_one_ctor_proj`,
`indexed_one_ctor_proj_oob`, `proj_guard_used_data_bad`, `091_projProp5`.
