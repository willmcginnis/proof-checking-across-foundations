# The corpus lists of the older program

[&larr; back to the older program](../README.md)

Version 1.3.0. Both lists were made again with checker 0.6.0, the version in `checker/`.
Until this version they were those of checker 0.3.2. 72 rows have another outcome now ([below](#what-changed-in-130)).

`corpus.tsv` lists every fixture of [con-leche](https://github.com/leanprover/con-leche)
(commit `4d39834`) that has one expected verdict: the single-file rows of con-leche's
`tests/e2e-expected.txt` and of its `tests/arena-expected.txt` (the Lean Kernel Arena
tutorial tests that con-leche vendors). For each it gives con-leche's expected verdict, as
those files state it, and what the older program's front door (`checker parse`) did with it.
`check-corpus.tsv` gives, for the rows the front door reads and those it declines at the projection rewrite, what `checker check` did
(below). One run of this project, in a throwaway Linux container, wrote both. Its
153 checks passed; the log is not published.

**Three rows show a known fault of ours**, and it wrongly refuses two valid files ([below](#three-rows-a-known-fault-of-ours-refuses)).
**Of the 170 files this checker accepts, official Lean 4.36.0's program `leanchecker` refuses two**, each over the name of a recursor's
level parameter only ([below](#every-file-we-accept-against-official-lean)).

The `set`, `expected` and `file` columns are taken from con-leche's test lists
(Apache-2.0); the file names of the `arena` rows come originally from the
[Lean Kernel Arena](https://github.com/leanprover/lean-kernel-arena)'s tutorial tests,
which con-leche vendors. The other columns combine this checker's output with the test
harness's work: the harness records the two exit statuses (`front_door_rc`, `check_rc`) and the printed `message`, extracts the decline reason (`why`),
and assigns `class` (below).

`fixtures-reader/` holds twelve small streams written by this project to test the reader
and the defects fixed in checkers 0.3.1 and 0.3.2 ([the older program's README](../README.md#reviews-and-defects)).

## Columns of corpus.tsv

| Column | Meaning |
|---|---|
| `set` | `e2e` (con-leche's own fixtures) or `arena` (the arena tutorial tests) |
| `expected` | con-leche's expected exit code: 0 accept, 1 reject, 2 decline, 3 malformed, 124 a timeout in their own runs |
| `file` | the fixture, relative to `tests/e2e/` or to the unpacked arena archive |
| `front_door_rc` | the front door's exit code: 0 read and inside the supported part (no proof checked), 2 declined, 3 malformed; `missing` if the file is not in the tree |
| `message` | the first line the front door printed |

A 0 here is not an accept: the front door reads, filters and rewrites projections, and
checks no proof. The rows with a 0 are the files the older program's core can be tested on, with
`expected` as the verdict to agree with.

## Counts

| Set | Expected | Front door 0 | Front door 2 | Front door 3 |
|---|---|---|---|---|
| arena | 0 | 84 | 7 | 0 |
| arena | 1 | 32 | 12 | 0 |
| arena | 2 | 0 | 3 | 0 |
| e2e | 0 | 118 | 233 | 0 |
| e2e | 1 | 115 | 103 | 0 |
| e2e | 2 | 6 | 31 | 0 |
| e2e | 3 | 0 | 0 | 9 |
| e2e | 124 | 0 | 2 | 0 |

755 rows; 355 read as inside. Every fixture con-leche calls malformed is malformed here
too, and none it reads is called malformed here. Six fixtures that con-leche expects to
decline are read as inside here; by our reading, con-leche declines them for reasons that
show only later in checking (its level-comparison fuel, its literal handling).

Most declines come from features outside the supported part: nested and mutual blocks,
axioms, quotients, opaque declarations and string literals; and number literals in a file whose own `Nat`
operations are not Lean's, or a literal above 256 before `Nat.add` and `Nat.mul` are declared ([the guard on number
literals](../../proved-core/README.md#number-literals)). 44 files are declined at the projection rewrite; their
reasons are in the `message` column. The front door declines them; `checker check` hands
the ones whose failure Lean's projection rule may reject to the trusted core, which
rejects what it finds invalid itself (`Check.judgeProj`).

## How the two reference checkers count a file's declarations

On the first subject con-leche prints "accepted 378 declarations" and nanoda prints
"Checked 399". Both are right; they count different units.

- **con-leche counts the file's declaration records**: one per `def`, `thm`, `axiom`,
  `opaque`, `quot` or `inductive` line, so an inductive block counts once, however many
  constants it declares (the comment above the "accepted" line in `verdictG`,
  `ConLeche/Driver/CheckMain.lean`, says the headline number is the file's
  declaration-record count). On the subject: 195 theorems + 177 definitions + 6 inductive
  records = 378.
- **nanoda counts constants**, where an inductive record contributes its type former, its
  constructors and its recursor (the same unit as official Lean's `constMap.size`, which
  that con-leche comment names as a third unit). On the subject: 195 + 177 + 6 type formers
  + 15 constructors + 6 recursors = 399.
- So the 21 that con-leche does not count are the block members beyond one per block: the
  6 blocks' 27 members count as 6 records. This checker reports nanoda's unit (399), and
  says how many of them are block members.

## What "agree" means in check-corpus.tsv

`check-corpus.tsv` gives, for every row the front door reads as inside and for the rows
declined at the projection rewrite, the exit code of `checker check` and a class:

| Class | Meaning |
|---|---|
| `agree-accept`, `agree-reject` | both verdicts exist and are the same: we accept (0) and con-leche's expected verdict is 0, or we reject (1) and it is 1 |
| `declined` | we decline (2); counted on its own, never as agreement, with the reason of the first declined declaration or block |
| `official-agrees` | we differ from con-leche's expected verdict and agree with official Lean's, which con-leche's own `tests/e2e-expected.txt` records as different from con-leche's (its pins, its reserved names, its stored-rules check) |
| `official-measured` | the same, but con-leche's notes give no official verdict: it comes from this project's own run of official Lean 4.36.0 (`leanchecker --from-export`) |
| `known-false-reject` | refused by a known fault of ours (below); never counted as agreement |
| `prelude-supplies` | the file uses a constant it does not declare, which con-leche's built-in prelude supplies; on the file alone it names an unknown constant, and we reject it |
| `con-leche-declines` | con-leche declines (2) and we accept or reject; nanoda is the referee |
| `ALARM`, `BUG` | we accept where con-leche rejects (an alarm), or reject where it accepts (a bug), and none of the classes above explains it |
| `projection-eight`, `projection-other` | rows the projection rewrite could not build (judged by the trusted core, or declined) |

The columns: `set`, `expected` and `file` as in `corpus.tsv`; `front_door_rc`; `check_rc`,
the exit code of `checker check`; `class`, from the table above; `why`, for a decline the
reason of the first declined declaration or block (`-` otherwise); `message`, the first
line `checker check` printed.

## The check table

399 rows: the 355 the front door reads as inside, and the 44 it declines at the projection
rewrite. Beside them, the same counts at checker 0.3.2, whose table had 329 rows.

| Class | Rows at 0.6.0 | Rows at 0.3.2 |
|---|---|---|
| `agree-accept` | 155 | 135 |
| `agree-reject` | 102 | 87 |
| `official-agrees` | 17 | 14 |
| `official-measured` | 1 | no such class |
| `known-false-reject` | 3 | no such class |
| `prelude-supplies` | 1 | 1 |
| `con-leche-declines` | 4 | 4 |
| `declined` | 102 | 77 |
| `projection-eight` | 8 | 8 |
| `projection-other` | 6 | 3 |
| `ALARM`, `BUG` | 0 | 0 |

So 257 rows agree with con-leche, in the strict sense above. On 108 rows `checker check` exits 2: the 102 of the class `declined` and the 6 of `projection-other`. None of these is
counted as agreement either way. The 8 `projection-eight` rows are the eight invalid
projections the rewrite cannot build; the trusted core rejects all eight (con-leche
expects 1 for each), and they are counted there, not in the 257. Of the 44 rows declined
at the rewrite, the core judged the projection on 36, rejecting 17 and declining 19. Of the other
8, 6 are the `projection-other` rows and 2 are `known-false-reject`: an earlier definition was refused first.

### Three rows a known fault of ours refuses

`ind_rec_struct_proj` and `direct_fix_struct_proj` are valid, and **this checker wrongly refuses both**; con-leche, nanoda and
official Lean accept them. A third, `direct_fix_struct_proj_iota_bad`, is invalid and is refused, but at the same valid definition and
not at the theorem that is wrong. All three stop at `Chain.h`, a projection out of the recursive structure `Chain`. The
rewrite of projections leaves the induction hypothesis out of the term it builds, so the term is ill-typed. This was
measured: each file, cut after `Chain.h`, is accepted by the other three programs as it is, and refused by all of them
once our rewrite has been applied. We know of no file that this fault makes the older program accept. The fault was there in version 0.3.2 too, hidden: the files
were declined for their number literals.

### The 19 rows where we differ and official Lean, or the file, explains it

Each differs from con-leche's expected verdict. For the first 17 (`official-agrees`),
`tests/e2e-expected.txt` says next to the row that official Lean's verdict differs from
con-leche's too, and ours is official Lean's. For `empty_redefined` (`official-measured`) the note gives no
official verdict; official Lean 4.36.0 and nanoda accept the file in our run. For `budget_block` the note
says nothing about official Lean; the reason in the last row is ours, read from
the file.

| Rows | con-leche | Ours | Why, in con-leche's notes |
|---|---|---|---|
| `corner_andpin_swapped_bad`, `corner_andpin_type_bad`, `corner_andpin_def_bad` | 1 | 0 | con-leche pins `And` to the toolchain's block ("ANDPIN"); "official 0 (no pins)" |
| `and_rec_opaque_noand` | 0 | 1 | the file uses `And` without declaring it; con-leche's built-in prelude supplies it; "official: unknown constant, 1" |
| `corner_rec_body_redex`, `corner_rec_dom_recursor`, `stored_rule_dom_redex` | 0 | 1 | a stored recursor rule that is definitionally but not syntactically the generated one; con-leche allows it, official compares syntactically ("GENREC: official 1") |
| `corner_rec_call_redex`, `corner_rec_wtype_redex`, `corner_rec_redex_nonindex` | 0 | 1 | the same note, on types with a function-valued recursive field. Official Lean's reader refuses these files as written (a name is used before its line); with the name lines moved to the top it answers "Invalid recursor", and it accepts the unedited originals treated the same way |
| `natop_foreign_thm`, `natop_foreign_former`, `natop_dep_thm` | 1 | 0 | a declaration at a name con-leche reserves to a certified `Nat` operation; "official 0 (run)", 1 by the maintainer's ruling |
| `bool_ctor_name_former` | 1 | 0 | a family at a `Bool` constructor's name; "official 0 (run), 1 here, a prelude-only corner" |
| `reduce_name_def`, `reduce_name_thm`, `sorry_name_def` | 1 | 0 | names con-leche reserves (the compiler-trust names, `sorryAx`); "a reject Lean does not make" |
| `empty_redefined` (`official-measured`) | 1 | 0 | a one-constructor type named `Empty`; con-leche reserves the name ("reserved basis name"), Lean does not |
| `budget_block` (`prelude-supplies`) | 0 | 1 | the file uses `Eq` and `Nat` without declaring them; con-leche's prelude supplies them (the same mechanism as `and_rec_opaque_noand`; inferred from that note, not stated beside this row). On the file alone the constant is unknown, so we reject |

### Where con-leche declines

Four rows con-leche declines (expected 2) we accept: `level_fuel_const`,
`level_fuel_sort` (con-leche's level-comparison fuel), `natop_dep_absent`,
`ind_lit_shape_char` (its literal handling). nanoda accepts all four (exit 0) in this run. Official Lean accepts three
and refuses `level_fuel_const`; see the next section.

nanoda is a referee only where it read the file. Of the 25 rows above where our verdict is another than con-leche's expected one, it
judged 18. It agrees with ours on 16 (15 accepted, `and_rec_opaque_noand` rejected for the unknown `And`) and disagrees on
the two valid files we wrongly refuse. It refused the other 7 before judging them, so those have no verdict from it: `corner_rec_body_redex` and the
three `corner_rec_…` rows on types with a function-valued recursive field ("Attempted to insert duplicate Expr"), `corner_rec_dom_recursor` and `stored_rule_dom_redex` ("Name back-reference
mismatch"), and `budget_block` (a usage message).

### Every file we accept, against official Lean

The 170 files that `checker check` accepts were also given to official Lean 4.36.0's program for export files, `leanchecker`. It accepts 168.
The two it refuses differ from Lean's own recursor only in the name of a bound level parameter, which our comparison, like
con-leche's, ignores. Lean's kernel makes the recursor itself and does not read the file's; it is `leanchecker` that compares the two:

- `level_fuel_const` ("Invalid recursor A.rec"): the motive's level parameter is called `v` where Lean calls it `u_1`. With that
  one name changed, official Lean accepts the file.
- `basis_eq_rec_motive_name` ("Invalid recursor Eq.rec"): the same difference. con-leche accepts the file, and its note says that official Lean refuses it.

One accepted file depends on Lean's version: `acc_major_reduce` is accepted by official Lean 4.36.0 and refused by 4.37.0.

## A known parity gap: an unsafe declaration before a malformed line

A file with an unsafe declaration (or anything else the front door declines) followed
later by a malformed line gives exit 3 here and exit 2 in con-leche. Our reader parses the
whole file before the front door looks at it (a malformed file is malformed, whatever it
would have declined); con-leche declines at the first unsupported record and never reads
the malformed one. Both refuse the file, neither claims anything about it; the exit codes
differ. Known and accepted; not changed.

## What changed in 1.3.0

From checker 0.3.2 to 0.6.0, 72 rows have another outcome. 70 of them were stopped by the front door before, and 2 were
declined by the core. Versions 0.4.0 and 0.5.0 of the older program were not published on their own.

| What changed in the older program | Rows | Now |
|---|---|---|
| number literals are read (0.4.0) | 41 | 8 accepted, 6 rejected, 24 declined, 3 refused by the known fault |
| function-valued recursive fields are checked (0.5.0) | 26 | 9 accepted, 12 rejected, 5 declined |
| both of these | 3 | 2 accepted, 1 declined |
| K-like recursors reduce (0.4.0) | 2 | 2 accepted |

The 21 accepted and the 18 rejected are as official Lean 4.36.0 judges them. The 30 declined make no claim.
Another 171 rows of `corpus.tsv` have the same outcome with another first message.

## What changed in 1.2.1

From checker 0.3.2 on, a definition, theorem or block whose translated terms mention the
recursor of an inductive block that was not accepted is declined without a check
(`Check.declinedRecScan`); a projection out of such a block is rewritten with that
recursor. Five rows that already exit 2 (class `declined`) now decline more of their
declarations, each one whose terms mention a declined block's recursor (directly, or
through a projection rewritten with it), and their first decline reason is the new one,
"mentions the recursor of a block that was not accepted": `direct_idx_defhead` (1
declined, was 0), `direct_fix_vec_idx_occ_bad` and `direct_fix_vec_res_occ_bad` (9, was
5), `corner_rec_two_recursors` and `corner_rec_two_callees` (7, was 4). No exit code and
no class changed, so every count on this page stands.

## What changed in 1.2.0

The projection rewrite now applies Lean's projection guard (`infer_proj`): out of a proof,
it does not build a projection past an earlier field that a later field depends on and
that may be data. Two rows went from front door 0 to 2: `proj_guard_past_used_data_bad`
and `092_projProp6` (both expected 1). Before, the rewrite turned each such projection into
a recursor application that is well typed, so the core accepted both files, which Lean's
projection rule rejects. A rewrite must never make an invalid file valid; now the rewrite
stops there and the core's projection rule rejects both (`agree-reject`).
`check-corpus.tsv` is new in this version.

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
