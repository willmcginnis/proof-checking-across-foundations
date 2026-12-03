# Soundness over bounded universe levels (alpha)

[&larr; back to the README](../README.md)

**ALPHA: work in progress, published as it stands.** Version 0.1.0 of a Lean development,
with its link package `link/` 0.1.0. It edits a copy of
[con-leche](https://github.com/leanprover/con-leche)'s proof fragment so that its
universe laws are asked only up to a bound, restates the fragment's soundness and model
theorem over bounded level valuations, and proves, for this project's first subject, a
model in Mathlib's `ZFSet.{3}` with no assumed universe structure, given the subject's
acceptance by the proved core.

**What this is not, and the conditions, which matter as much as the result:**

1. **It is about the proved core, not the checker.** The hypothesis is acceptance by
   `ProvedCore.run`, the re-implementation of the checker's checks in
   [`proved-core/`](../proved-core/README.md). Nothing here is a proof about checker 0.3.2
   in [`checker/`](../checker/README.md). On the first subject and its 22 altered copies
   the two gave identical output and exit codes; on 8 of the 329 corpus rows
   `proved-core/README.md` describes, the proved core rejected an input that checker 0.3.2
   declined. That was measured, not proved.
2. **Its one hypothesis is checked outside Lean.** `firstSubject_model` has exactly one
   hypothesis, acceptance `h`, and it is established by running the compiled proved core
   on the subject's file, outside Lean. That the Lean term `FirstSubject.decls` is the
   reading of that file is also checked outside Lean: by regenerating it from the file and
   comparing the result byte for byte with the committed term (for this published copy,
   once the generated header comment is rewritten as the published file's), and by a round
   trip (below). Nothing in Lean states it.
3. **Level-generic constants are covered only at listed valuations.** The 382 stored
   constants with no level parameter get con-leche's model clause unrestricted. The 17
   with level parameters are modelled only at the 32 valuations listed below. `List`, for
   example, is modelled only at universe 0, lists whose elements live in `Type`; nothing is
   said about lists of types.
4. **It is a model, not a derivation.** It does not say that an accepted statement is
   derivable. It says nothing about con-leche's unbounded chain of universes and nothing
   about plain ZF. "No assumed universe structure" means that no instance or set-theoretic
   hypothesis is assumed: it rests on Lean, with Mathlib's `ZFSet` at universe level 3
   (`ZFSet.{3} : Type 4`), and the three standard axioms `propext`, `Classical.choice`
   and `Quot.sound`.
5. **It rests on our edited copy of con-leche's fragment,** made from the unchanged copy
   this repository holds (`proved-core/vendor/con-leche-fragment-4d39834/`, at con-leche's
   commit `4d39834`). con-leche's authors do not maintain that copy or this edited one,
   and have not endorsed this use. The unchanged copy itself is not modified.

## What is proved

Everything below is checked by Lean, with no `sorry`. For every name in
`BoundedFragmentTests/axioms-required-names.txt` and
`link/BoundedFragmentLinkTests/axioms-required-names.txt`, `#print axioms` printed nothing
outside `propext`, `Classical.choice` and `Quot.sound` in the run under *What was measured*.

**The first subject** (`link/BoundedFragmentLink/EndToEnd.lean`):

```lean
theorem firstSubject_model (budget : Nat)
    (h : ∀ it ∈ (ProvedCore.run FirstSubject.decls budget).items, it.outcome = .accepted) :
    (∃ M : Fragment.Name → List Nat → ZFSet.{3},
        @BoundedFragment.IsModel ZFSet.{3} (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3}).toSetLib
          (fun c vs => (c, vs) ∈ FirstSubject.A) M
          (Fragment.constantsOf (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted))) ∧
      ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ FirstSubject.decls →
        ∃ S, ProvedCore.specOfE types ctors recs = .ok S ∧
          ProvedCore.BlockMatches types ctors recs S
```

In words: given acceptance `h`, there is an interpretation `M` of every stored constant
of the subject in `ZFSet.{3}` that satisfies con-leche's model clause (`ModelOf`: the
constant's value lies in its type's interpretation, a definition's value is its body's, a
recursor satisfies its rules) at every valuation `FirstSubject.A` admits for it; and every
inductive block is stored as its records describe (the second conjunct of proved-core's
`run_model`, unchanged). The structure on `ZFSet.{3}` is
[`bounded-chain/`](../bounded-chain/README.md)'s instance `IndLibB 3 ZFSet.{3}`, which
has no hypothesis, passed through `IndLib.ofIndLibB` (`link/BoundedFragmentLink/Bridge.lean`:
`bound := 3`, every other field the given instance's). The level census at bound 3, which
`firstSubject_model` uses (`firstSubject_census`), and the coverage check
(`firstSubject_covers`, used by `firstSubject_every_constant_admitted`) are proved by
kernel evaluation (`decide +kernel`, not `native_decide`).

Beside it: `firstSubject_every_constant_admitted` (every stored constant has an admitted
valuation of its parameter count, so no clause is empty for want of one), and
`firstSubject_closed_iff` and `firstSubject_model_closed` (for each stored constant with no
level parameter, the clause is `ModelOfAll`, con-leche's `ModelOf` asked at every list of
level values).

**The admitted valuations of the 17 level-generic constants** (`FirstSubject/A.lean`, 414
pairs over 399 names; 382 names at `[]`, and these 32 pairs):

- `List.rec`: `[0, 0]`, `[1, 0]`, `[2, 0]`
- `List`, `List.nil`, `List.cons`, `Nat.rec`, `PM.F.rec`: `[0]` each
- `PUnit.rec`: `[0, 0]`
- `PUnit`, `PUnit.unit`, `PM.ctx.match_1`: `[0]`, `[1]` each
- `PProd.rec`: `[0, 0, 0]`, `[0, 0, 1]`, `[1, 1, 1]`
- `PProd`, `PProd.mk`: `[0, 0]`, `[0, 1]`, `[1, 1]` each
- `List.below`, `List.brecOn.go`, `List.brecOn`, `List.casesOn`: `[0, 0]`, `[1, 0]` each

At any other valuation the theorem says nothing about these constants. The list is the
level census's closure: every stored constant at its all-zero valuation, closed under the
valuations the subject's own syntax reaches from those, and admitting each constructor of
an inductive family wherever its family is admitted.

**The general forms** (same file), over any `[BoundedChain.IndLibB N V]`:
`run_model_bounded_of` takes the level invariant `DeclsBelow adm N` as a hypothesis;
`run_model_bounded` takes instead a level census `levelCensus N A … = true`;
`run_model_bounded_covered` also takes coverage `censusCovers A … = true` and concludes
that every stored constant is admitted somewhere. **`run_model_bounded` and
`run_model_bounded_of` can be vacuous on their own:** with nothing admitted
(`levelCensus N [] ds = true` for any scoped `ds` without a hole) the model clause holds of
every `M`. Coverage is what rules that out; for the first subject it is proved.

**The core** (`BoundedFragment/`, no Mathlib):

```lean
theorem model_exists {ds : List Decl} (h : Checks Env.empty ds)
    (adm : Name → List Nat → Prop) (hlev : DeclsBelow adm (SetLib.bound (V := V)) ds)
    (hplain : ∀ S, Decl.ind S ∈ ds → S.nest = none) :
    ∃ M : Name → List Nat → V, IsModel V adm M (constantsOf ds)
```

with `variable (V : Type u) [IndLib V] [LevelOracle]` (`BoundedFragment/Main.lean`).
Against con-leche's `model_exists` it adds the admissibility predicate `adm`, the level
invariant `hlev` and `hplain` (no nested blocks), and asks `IsModel` only where `adm`
admits. The invariant (`BoundedFragment/Below.lean`, `DeclsBelow`): every stored syntax,
at every admitted valuation, keeps its sorts strictly below the bound and its constants at
admitted valuations; each constructor is admitted wherever its family is; and no
declaration is a hole. (In the soundness proof an inferred type may end in a sort at the
bound itself: `BelowTy`.) The judgments it
speaks of (`Checks`, `Decl`, `constantsOf`, `Red`, `DefEq`, `Infer` and the others) are
con-leche's, imported from the unchanged copy and never copied. Underneath it are typing
soundness over bounded valuations (`BoundedFragment/Sound.lean`: each soundness theorem
takes the environment's invariant and requires `Below` for each context entry;
`infer_sound` requires `Below` for its subject, `red_sound` `BelowTy` for its source, and
`defeq_sound` `BelowTy` on both sides; for equality at a given type, `defeqIn_sound`
requires `Below` on both terms and `BelowTy` on that type) and the installations of
definitions,
theorems and plain inductive blocks. The level census (`BoundedFragment/Census.lean`) is a
`Bool` function with `levelCensus_sound` and `censusCovers_sound`.

## The edited copy

The classes `BoundedFragment.SetLib`, `UnivLib` and `IndLib` are con-leche's with a field
`bound` added first and the same twelve universe laws bounded as in `bounded-chain/`.
Every copied statement that quantifies over a constant's level valuations asks its clause
only where `adm` admits. Mutual and nested blocks, holes, con-leche's modular development
and three consistency corollaries are not in the copy.

A check run in Lean (`BoundedFragmentTests/PatchGate.lean`, a program, not a theorem)
compares the declarations of the 32 copied con-leche modules with their copies. It skips
some internal and generated declarations, erases configured arguments at the uses of the
restated constants, and pins each allowed restatement by a hash of its type and, where
there is one, its definition body or constructor types. In the run
under *What was measured* it printed
`PATCH-SUMMARY identical=568 bounded=266 differs-allowed=4 dropped=355 new=54 class-free-copied=1 failed=0`.
Among the declarations it compared: 568 IDENTICAL under its comparison rules (the copied
names mapped); 266 BOUNDED, equal after its allowed binder and argument erasures (premises
of the allowed shapes: `adm`, a level at most the bound, `Below` and its relatives, plain
blocks, a length beside a deleted `adm`), each deleted premise printed; 4 separately
allowed restatements, each listed in `BoundedFragmentTests/differs-allowed.txt` with its
hash (`SetLib` with its `bound` field, `PropType`, `ProofsPt`, `PropType.congr`). The gate
also recorded 355 source declarations without a target counterpart (346 that do not
depend on the classes and are used from the unchanged copy, and 9 listed in
`BoundedFragmentTests/dropped-allowed.txt`) and reported 54 new target declarations. The class-free-copy
count of 1 is a warning, not a failure: `Census.lean`'s own `lookup_zip_map` shares its name
with a con-leche theorem that does not depend on the classes and has a different statement.
(The run's `PATCH-DETAIL` line separately records 4 informational warnings about binders
and arguments.) The check has planted
controls that it must report. Code reviews made for this project (not published) read the
statements against con-leche's; they are not proofs.

## What was measured

The figures were entered by hand, with the name of each check beside it, from the log of
a run by this project, in a throwaway Linux container, of an earlier copy with the same
code (before some comments were corrected), and checked against the final run of the copy
published here, `published-copy-bounded-fragment-build-4.log`, which gave the same
figures; the logs and the script that ran them are not published. All 269 checks of the
final run passed (a FAIL line inside the log comes from a self-test or a control in which a
planted defect must fail).

- **Same code as the work copy** (printed before the build): the published `.lean` files
  equal the project's work copy with comments removed and have the same number of lines,
  92 files compared (for the files that are not Lean, lines starting with `#` removed; for
  the four allow lists, the first two fields of each line compared).
  The published `../bounded-chain/` (39 files, the same way) and the part of
  `../proved-core/` the link package uses (121 files: comments and blank lines removed,
  lines compared in order; the vendored fragment byte for byte) were compared and laid over
  the work copy too, so the run built the published text throughout.
- **The vendored fragment** (`vendored-fragment`): the unchanged copy of con-leche's
  fragment checked against its `SHA256SUMS` and a pinned digest of that file before
  anything reads it.
- **Sources** (`source-scan`, `license-headers`, `import-boundaries`, `link-source-scan`):
  49 `.lean` files in the core package and 29 in `link/` with no `sorry`, no axiom
  declaration and none of the other forbidden words outside comments (a text test, with its
  limits); of the 34 modules under `BoundedFragment/`, 32 are copies of con-leche modules,
  each naming its source file, and 2 are new; the core imports nothing outside Lean and
  con-leche's fragment.
- **Builds** (`build:BoundedFragment`, `build:BoundedFragmentTests`, `link:lib-build`,
  `link-mathlib-from-source`): no error, no warning in this package's sources, no `sorry`;
  Mathlib was built from source, with no cache downloaded.
- **The comparison of the copied modules' declarations** (`patch-gate-real`, `patch-gate-control-set`,
  `allow-control-set`): the summary above, with no failure; each of its 36 planted controls
  reported as it must be.
- **The first subject** (`link:gen-identical-to-committed`, `link:agen-identical-to-committed`,
  `link:roundtrip`): the generator, run on the subject's export file in the container,
  wrote `FirstSubject/Decls.lean` byte for byte as committed, once its header comment was
  rewritten by the same rules as the published files; the generator of
  `FirstSubject/A.lean` did the same; and the elaborated term's printed text equals the
  reader's own serialization of the file. The export file is not in this repository: it
  is the first subject's export (sha256 `6fd53cec…d7f8`, named in `Decls.lean`'s header). The end theorems' module, census and coverage
  evaluated by the kernel, built with no `sorry` (`link:end-build`).
- **Statement scans** (`end-theorem-scan`, `link:scan`): in the printed statements of
  `model_exists` and the end theorems, every constant named like one of con-leche's
  judgments is con-leche's own; a planted fake judgment is reported.
- **Negative controls**: `infer_sound` at a sort with only `k ≤ bound` fails to elaborate
  while its twin with `k < bound` compiles (`control:InferSoundAtBound`); the closed-constant
  lemma with the constant's pair removed fails (`control:ModelOfClosedPairRemoved`); the
  bridge with `bound := N + 1` fails with exactly two errors, at the two laws it should
  (`link-mustfail:BridgeWrongBound`); the census at bound 2, and with the pair
  `("Nat", [])` removed, evaluates to `false` (`link:test:EndToEndControls`,
  `control:census-pins`).
- **The bridge** (`link:test:BridgeShape`, `link-bridge-shape-lines`): all 54 fields of the
  bridge's classes agree with bounded-chain's, and a control with swapped fields is reported.
- **Axioms** (`axioms`, `link-axioms`): Lean printed the axioms of 18 required names in the
  core and 12 in the link package, exactly the required lists, none beyond `propext`,
  `Classical.choice` and `Quot.sound`.

## The files

| Files | What they hold |
|---|---|
| `BoundedFragment/` | the edited copy (32 modules copied from con-leche's `whitepaper/Fragment/`, each saying what changed), `Below.lean` (the level invariant) and `Census.lean` (the level census) |
| `BoundedFragmentTests/` | the comparison of the copied modules' declarations and its controls and fixtures, the census tests, the lists of allowed differences and drops, and the list of names whose axioms are printed |
| `MustFail/` | negative controls that must fail, each with a twin that must compile |
| `link/BoundedFragmentLink/` | `Bridge.lean` (bounded-chain's classes to ours), `EndToEnd.lean` (the end theorems), `FirstSubject/` (the first subject as a Lean term, generated, and its admitted valuations, generated) |
| `link/BoundedFragmentLinkTests/`, `link/MustFail/` | the bridge's shape test, the census controls, the statement scan, the first subject's measurements, and a bridge with the wrong bound that must fail |
| `link/FirstSubjectGen.lean`, `link/Scripts/` | the generator of `FirstSubject/Decls.lean`, the generator of `FirstSubject/A.lean`, and the round trip |

## Building

Both packages use the toolchain named in [`lean-toolchain`](lean-toolchain) (Lean 4.36.0;
install with [elan](https://github.com/leanprover/elan)) and the copy of con-leche's
fragment in `../proved-core/vendor/con-leche-fragment-4d39834/`, by path. The core needs
nothing else. In this directory:

```sh
lake build                                     # the edited copy, the invariant, the census, model_exists
lake build BoundedFragmentTests                # the tests that compile
lake env lean MustFail/InferSoundAtBound.lean  # must fail
lake env lean MustFail/InferSoundAtBoundTwin.lean  # must compile
```

The link package also needs Mathlib at commit `fc4f59e` (tag `v4.36.0`, fetched by Lake),
and `../bounded-chain/` and `../proved-core/` by path. In `link/`:

```sh
lake build                                     # the bridge, the first subject, the end theorems
lake build BoundedFragmentLinkTests.BridgeShape BoundedFragmentLinkTests.BridgeZF BoundedFragmentLinkTests.EndToEndControls
lake env lean MustFail/BridgeWrongBound.lean   # must fail
```

Mathlib is built from source on first use unless a cache is fetched. The comparison of
the copied modules' declarations, the controls, the regeneration and round trip of the first subject and
the axiom prints are run by this project's build script, which is not published.

The comments of the published files were rewritten from the project's work copy, and so
were the reason fields of the four `*-allowed.txt` lists (the check prints a reason and
never compares it); the code is the same (*What was measured*). The two generators'
header strings are code and were left as written: run here, they write a header comment
that names this project's unpublished design record and a date, so their output differs
from the committed `FirstSubject/Decls.lean` and `A.lean` in that comment only.

## Licence

The 32 modules under `BoundedFragment/` that are copied from con-leche's
`whitepaper/Fragment/` are under con-leche's licence, Apache-2.0 only, not under the MIT
option: each says so in its licence tag, names the con-leche file it copies, and says what
was changed. So are `BoundedFragmentTests/GateFixture/Src.lean` and `Tgt.lean`, whose
class fields are adapted from con-leche's. con-leche's `LICENSE` is beside them, as
[`LICENSE-con-leche`](LICENSE-con-leche). Everything else here, `BoundedFragment/Below.lean`
and `Census.lean` and the link package included, is MIT OR Apache-2.0, at your option, as
is all material written for this project (the repository README's *Licence* section).
This project is not affiliated with or endorsed by con-leche's authors.
