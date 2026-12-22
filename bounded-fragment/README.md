# Soundness over bounded universe levels (alpha)

[&larr; back to the README](../README.md)

**ALPHA: work in progress, published as it stands.** Version 0.1.0 of a Lean development,
with its link package `link/` 0.4.4. It edits a copy of
[con-leche](https://github.com/leanprover/con-leche)'s proof fragment so that its
universe laws are asked only up to a bound, and restates the fragment's soundness and model
theorem over bounded level values. For three files it then proves, **given that the proved
core accepts the file**:

- a model of the file in Mathlib's `ZFSet.{3}`, with no assumed universe structure;
- that after the file no closed term within a stated bound proves `False`.

[`kernel-acceptance/`](../kernel-acceptance/README.md) proves each of these theorems about the first
three files below again, without the condition that the proved core accepts the file, and the same kinds of theorem
about a file with all 28 propositions of ✱9 (✱9·31 only under the definitions as printed), which the proved core does not accept. The theorems in this
directory keep the condition.

| File | What it holds | Declarations |
|---|---|---|
| the first subject (`FirstSubject`) | 195 of the 218 theorems of ✱1 to ✱5 on this project's list, those whose slice does not reach the hypothesis rule, with everything they use, `String` swapped for `Nat` | 399 |
| the first subject with `String` kept (`StringKept`) | the same slice without the swap | 726 |
| the ✱9 file (`Star9`) | ✱9 without ✱9·31: 27 of its 28 propositions, with ✱9·31 absent in every form; each stated for every reading of the text, with everything they use, `String` swapped for `Nat` | 361 |

One more, `QF` (21 declarations), is a test: four inductive types and no theorem, there because one of them, the
formalization's `PM.QF`, has a function-valued recursive field. It has the model theorem only.

**What this is not, and the conditions, which matter as much as the result:**

1. **It is about the proved core, not the checker.** The hypothesis is acceptance by
   `ProvedCore.run`, the re-implementation of the checker's checks in
   [`proved-core/`](../proved-core/README.md), at version 0.7.0. Nothing here is a proof
   about checker 0.6.0 in [`checker/`](../checker/README.md); the agreement
   of the two was measured, not proved: of 1,012 files they gave the same output on 1,004; on
   the other 8 the checker declined and the proved core rejected.
2. **The hypothesis of the theorems here is met outside Lean,** by running the compiled proved core on the file.
   Version 0.7.0 accepts all four files that have a model theorem here (*What was measured*). The ✱9
   file was run at a work budget of 200,000,000 steps a declaration, which is not a measured
   minimum; the others at the default of 20,000,000. Acceptance by another version does not meet the hypothesis.
3. **Constants with level parameters are covered only at listed level values.** At any other
   values nothing is said. `List` in the first subject, for example, is modelled only at universe 0.

   | File | Constants without level parameters, covered outright | Constants with level parameters | Listed entries for these |
   |---|---|---|---|
   | first subject | 382 | 17 | 32 |
   | `String` kept | 561 | 165 | 244 |
   | ✱9 file | 258 | 103 | 197 |
   | `QF` | 14 | 7 | 7 |

4. **It is a model, not a derivation.** It does not say that an accepted statement is
   derivable. It says nothing about con-leche's unbounded chain of universes and nothing
   about plain ZF. "No assumed universe structure" means that no instance or set-theoretic
   hypothesis is assumed: it rests on Lean, with Mathlib's `ZFSet` at universe level 3
   (`ZFSet.{3} : Type 4`), and the three standard axioms `propext`, `Classical.choice`
   and `Quot.sound`.
5. **✱9·31 is missing from the ✱9 file.** It says `((∃x)φx ∨ (∃x)φx) ⊃ (∃x)φx`, the existential case of ✱1·2,
   and it is not in that file in any form. Its proof uses a truth-table evaluation that
   version 0.6.0 of the proved core did not finish within 2,000,000,000 or 20,000,000,000
   steps, and the theorem needs every declaration accepted. Whether a larger budget would be enough is not known.
   Since link 0.4.4 this directory also holds the full ✱9 file (`Star9Full`: all 28 propositions, 657 declarations, `String` swapped for
   `Nat`) as a Lean term, with its list of level values, the checks of that list, and a theorem that ✱9·31 is
   stored in it, under the definitions as printed. No theorem here takes that file's acceptance as its hypothesis,
   since the proved core declines it. Its theorems, without that hypothesis, are in
   [`kernel-acceptance/`](../kernel-acceptance/README.md#the-full-9-file-and-why-it-could-be-done).
6. **It rests on our edited copy of con-leche's fragment,** made from the unchanged copy
   this repository holds (`proved-core/vendor/con-leche-fragment-4d39834/`, at con-leche's
   commit `4d39834`). con-leche's authors do not maintain that copy or this edited one,
   and have not endorsed this use. The unchanged copy itself is not modified.

**What else stays outside Lean, for each file:**

- *The Lean term is the reading of the file.* The declarations are a generated Lean term
  (`Decls.lean`). It is regenerated from the file and compared byte for byte with the
  committed term, with a round trip and the file's sha256 in the term's header (for the
  published copy, once the generated header comment is rewritten). Nothing in Lean states it.
- *Projections.* The fragment has none, so the reader rewrites each `s.i` as an application
  of the structure's recursor: 2 in the first subject, 46 with `String` kept, 73 in the ✱9
  file, none in `QF`. The core checks the result; that it means the projection is not proved.
- *Number literals.* The `String`-kept file has 7 above 256, and the ✱9 file has only 0, 1 and 2; the other two
  have none. Their reading assumes that the file's `Nat` operations mean what their names
  say. The guard on that compares a file with recorded texts that were made from these exports
  (for ✱9, from the slice of all 28 propositions that the file is cut from), so here it rests on where the exports came from
  ([proved-core/README.md](../proved-core/README.md#number-literals)).
- *The swap of `String` for `Nat`* in the first subject and the ✱9 file is made by a program with an exact
  inverse. That what ✱9 says does not depend on the type of its atoms is argued, not proved.

## What is proved

Everything below is checked by Lean, with no `sorry`. For every name in
`BoundedFragmentTests/axioms-required-names.txt` and
`link/BoundedFragmentLinkTests/axioms-required-names.txt`, `#print axioms` printed nothing
outside `propext`, `Classical.choice` and `Quot.sound` in the run under *What was measured*.

**A model of the first subject** (`link/BoundedFragmentLink/EndToEnd.lean`):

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
inductive block is stored as its records describe, in the sense of `BlockMatches` (the
second conjunct of proved-core's `run_model`). The structure on `ZFSet.{3}` is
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

**What `BlockMatches` means has changed** since version 0.1.0 of the link package was
published: it now compares a file's recursor with the generated one after Lean's binder
annotations are removed from the generated one
([proved-core/README.md](../proved-core/README.md#what-changed-since-version-041)). What is
stored, and what the model is a model of, is the generated block.

- In the first subject nothing is removed from any block (`firstSubject_blocks_exact`,
  proved), so there the second half of the theorem says exactly what it said. Its hypothesis
  is now acceptance by proved-core 0.7.0.
- With `String` kept, `outParam` is removed twice in each of six blocks: `HPow`, `HAdd`, `HMod`, `HSub`, `HMul`
  and `HDiv` (`stringKept_blocks_annotations`). That it is stored there as the identity is
  a separate theorem, `stringKept_annotations_identity`. That the file's own recursor type is definitionally equal to
  the stored one is not proved.
- In the ✱9 file nothing is removed (`star9_blocks_annotations`).

**The other files** (`StringKeptEnd.lean`, `Star9End.lean`, `QFEnd.lean`):
`stringKept_model`, `star9_model` and `qf_model` are the statement above with
`StringKept`, `Star9` or `QF` in place of `FirstSubject`. Each has the same companions about
coverage; `StringKept` and `Star9` also have the ones about constants with no level
parameter. The name `star9_model` is short for ✱9 without ✱9·31.

**No proof of `False`, within a bound** (`NoProofOfFalse.lean`, `StringKeptNoProofOfFalse.lean`,
`Star9NoProofOfFalse.lean`):

```lean
theorem stringKept_no_proof_of_false [Fragment.LevelOracle] (budget : Nat)
    (h : ∀ it ∈ (ProvedCore.run StringKept.decls budget).items, it.outcome = .accepted)
    (φ : Fragment.Name → Nat) (t T : Fragment.Expr)
    (hb : BoundedFragment.Below (fun c vs => (c, vs) ∈ StringKept.A) 3 φ t)
    (ht : Fragment.Infer (Fragment.applyAll
      (StringKept.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] t T)
    (hd : Fragment.DefEq (Fragment.applyAll
      (StringKept.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] T
      (.pi (.sort .zero) (.bvar 0))) :
    False
```

A `LevelOracle` is any correct way to decide when two universe levels are equal or ordered.
`firstSubject_no_proof_of_false` and `star9_no_proof_of_false` say the same of the other two files.
In words: suppose the proved core accepts the file (`h`). Then, after its declarations, no
closed term `t` within the bound (`hb`) is inferred a type (`ht`) that the fragment's definitional
equality relates (`hd`) to `∀ p : Prop, p`, a proposition with no proof in any consistent
setting. The bound: the sorts in `t` are below 3 (`Prop`, `Type`, `Type 1`), and its
constants occur only at the listed level values.

Beside each: the same with `∀ p : Prop, p` itself as the type (`…_not_infer_forallProp`), and
that no further theorem with that statement and a proof within the bound passes the
fragment's theorem check (`…_no_theorem_of_false`). The `String`-kept file and the ✱9 file
declare a `False` of their own, which the statement above does not name; for them
`stringKept_no_proof_of_False_constant` and `star9_no_proof_of_False_constant` say it of that
constant, for the same terms.

What these do not say:

- nothing about a term outside the bound;
- nothing about the proved core, or the checker, accepting a further declaration: they are
  about the fragment's judgments `Infer` and `DefEq`;
- not that Lean, or con-leche's fragment in general, is consistent. They rest on Lean's
  logic with the three axioms above.

The general form, for any run the proved core accepts, is `run_no_proof_of_false_bounded`. It
needs a level census that passes at a bound `N` with `0 < N`, an instance of the bounded
classes at `N`, a level oracle, and a term within the bound; the form for a constant `False` also needs that the file
stores `False` and `False.rec` at their usual types and that both are on the list, at no level values and at
level value 0.

**The admitted valuations of the first subject's 17 level-generic constants** (`FirstSubject/A.lean`, 414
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

**The general forms** (`link/BoundedFragmentLink/EndToEnd.lean`). Each takes as a hypothesis,
like the theorems above, that the proved core accepts every declaration, and holds over any
`[BoundedChain.IndLibB N V]`:
`run_model_bounded_of` takes the level invariant `DeclsBelow adm N` as a hypothesis;
`run_model_bounded` takes instead a level census `levelCensus N A … = true`;
`run_model_bounded_covered` also takes coverage `censusCovers A … = true` and concludes
that every stored constant is admitted somewhere. **`run_model_bounded` and
`run_model_bounded_of` can be vacuous on their own:** with nothing admitted
(`levelCensus N [] ds = true` for any scoped `ds` without a hole) the model clause holds of
every `M`. Coverage is what rules that out; it is proved for each of the four files that have a model theorem here, and for the full ✱9 file.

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
there is one, its definition body or constructor types.
It also compares every place where the copy departs from the original, 555 in all, with a
committed list (`BoundedFragmentTests/patched-places-pinned.txt`), whose entries were read one by
one before they were pinned; a new, changed or missing place fails until someone reads it.
The version published before had no such list and allowed any premise of the shapes below; a review
found that a wrong one of an allowed shape would have passed. In the run described below it printed
`PATCH-SUMMARY identical=568 bounded=266 differs-allowed=4 dropped=355 new=54 class-free-copied=1 failed=0`,
the same line as for the version published before.
Among the declarations it compared in that run: 568 IDENTICAL under its comparison rules (the copied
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

The figures are entered by hand from the logs of this project's runs, in throwaway Linux
containers; the logs and the script that ran them are not published. The name of each check is
beside its figure. The build run (2026-12-22, link 0.4.3 with proved-core 0.7.0) made 431 checks, its
own self-tests and planted controls among them, and all passed. Link 0.4.4 only adds the full ✱9 file; the run on it was made
on the published copy, the same day, with the generators' header comments
rewritten as the published ones: 431 checks, all passed. That run builds the full ✱9 file's modules. The rest of what is said of that file was checked in
[`kernel-acceptance/`](../kernel-acceptance/README.md#what-was-measured)'s runs.

- **Same code as the work copy**: 133 published files equal the project's own copy with comments
  removed.
- **The vendored fragment** (`vendored-fragment`): the unchanged copy of con-leche's
  fragment is checked against its `SHA256SUMS`, and that file against a pinned digest, before
  anything reads it.
- **Sources** (`source-scan`, `license-headers`, `import-boundaries`, `link-source-scan`):
  50 `.lean` files scanned in the core package and 67 in `link/`, with no `sorry`, no axiom
  declaration and none of the other forbidden words outside comments (a text test, with its
  limits). Of the 34 modules under `BoundedFragment/`, 32 are copies of con-leche modules,
  each naming its source file, and 2 are new; the core imports nothing outside Lean and
  con-leche's fragment.
- **Builds** (`build:BoundedFragment`, `build:BoundedFragmentTests`, `link:lib-build`,
  `link-mathlib-from-source`): no error, and no warning in the sources of either package; the 312
  Mathlib modules needed were built from source.
- **The comparison of the copied modules' declarations** (`patch-gate-real`,
  `patch-gate-control-set`, `allow-control-set`): the summary line above, with all 555
  places equal to the committed list. All 39 planted defects of the test fixture were reported, the 3
  planted in the lists of allowed differences and drops, and the 3 planted in the real copy.
- **Acceptance and the tie to the files**, for each of the four files that have a model theorem here: the proved core accepts
  the file (the first subject in the [proved core's own run](../proved-core/README.md#what-was-measured), the
  other three in this one); the generators, run on the file in the container, write `Decls.lean` and `A.lean`
  byte for byte as committed; the elaborated term's printed text equals the reader's own
  serialization of the file; and the file's sha256 is the one in the header of `Decls.lean`.
  The files are not in this repository.
- **Statement scans** (`end-theorem-scan`, `link:scan`): in the printed statements of
  `model_exists` and the end theorems, every constant named like one of con-leche's
  judgments is con-leche's own; a planted fake judgment is reported.
- **Negative controls**, each of which came out as stated: `infer_sound` at a sort
  with only `k ≤ bound` must fail to elaborate while its twin with `k < bound` compiles; the
  bridge with `bound := N + 1` must fail at the two laws it should; the census of each
  subject at bound 2, and with a needed pair removed, must evaluate to `false` (`QF`'s census
  passes at 2 and must fail at 1). For the no-proof-of-`False` statements:
  the hypotheses on the term can be met (the identity on propositions, of type
  `∀ p : Prop, p → p`, meets them), and in an environment that stores an assumed proof of
  `∀ p : Prop, p` the statement is proved false.
- **The bridge** (`link:test:BridgeShape`): all 54 fields of the
  bridge's classes agree with bounded-chain's, and a control with swapped fields is reported.
- **Axioms** (`axioms`, `link-axioms`): 18 required names printed in the core and 59 in the
  link package; none goes beyond `propext`, `Classical.choice` and `Quot.sound`.

## The files

| Files | What they hold |
|---|---|
| `BoundedFragment/` | the edited copy (32 modules copied from con-leche's `whitepaper/Fragment/`, each saying what changed), `Below.lean` (the level invariant) and `Census.lean` (the level census) |
| `BoundedFragmentTests/` | the comparison of the copied modules' declarations and its controls and fixtures, the census tests, the lists of allowed differences and drops, and the list of names whose axioms are printed |
| `MustFail/` | negative controls that must fail, each with a twin that must compile |
| `link/BoundedFragmentLink/` | `Bridge.lean` (bounded-chain's classes to ours), `EndToEnd.lean` (the general forms and the first subject's end theorems), `StringKeptEnd.lean`, `Star9End.lean`, `QFEnd.lean` (the other files' models), `NoProofOfFalse*.lean`, `StringKeptNoProofOfFalse.lean`, `Star9NoProofOfFalse.lean` (no proof of `False`), `*Census.lean` (their level census and coverage; the first subject's is in `EndToEnd.lean`), `FirstSubjectExact.lean` and `BlockAnns.lean` (which annotations each block's comparison removes), and `FirstSubject/`, `StringKept/`, `Star9/`, `QF/`, `Star9Full/` (each file as a Lean term and its listed level values, generated). `Star9FullCensus.lean` also says which statement is stored as ✱9·31 |
| `link/BoundedFragmentLinkTests/`, `link/MustFail/` | the bridge's shape test, the census controls of every file, the statement scan, the controls of the no-proof-of-`False` statements, measurements, and files that must fail to compile |
| `link/FirstSubjectGen.lean`, `link/SubjectGen.lean`, `link/Scripts/` | the generators of the `Decls.lean` files (the first subject's, and the general one for the others), the generator of `FirstSubject/A.lean`, and the round trip; the generator of the other `A.lean` files is `BoundedFragmentLink/SubjectAGen.lean` |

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
lake build                                     # the bridge, the files, the end theorems
lake build BoundedFragmentLinkTests.BridgeShape BoundedFragmentLinkTests.BridgeZF BoundedFragmentLinkTests.EndToEndControls
lake env lean MustFail/BridgeWrongBound.lean   # must fail
```

Typed as above, `lake build` fetches Mathlib's prebuilt cache (about 9,100 files) and builds no
Mathlib module itself; in our run of 2026-12-22 it reused the files already downloaded for
`proved-core/bridge-mathlib/`. With `MATHLIB_NO_CACHE_ON_UPDATE=1` set, the Mathlib
modules needed are built from source, as in the runs under *What was measured*. The
commands above were run as typed on a fresh copy of the published files on 2026-12-22; each came out
as its comment says.

The comparison of the copied modules' declarations, the controls, the regeneration and round trip of the files and
the axiom prints are run by this project's build script, which is not published.

The comments of the published files were rewritten from the project's work copy, and so
were the reason fields of the four `*-allowed.txt` lists (the check prints a reason and
never compares it); the code is the same (*What was measured*). The generators'
header strings are code and were left as written: run here, they write a header comment
with version numbers and dates, and in `Decls.lean` the input's name as the caller gives it, so their output differs
from the committed `Decls.lean` and `A.lean` files in that comment only. (In link 0.4.2 that
comment also named an unpublished design record.)

## Licence

The 32 modules under `BoundedFragment/` that are copied from con-leche's
`whitepaper/Fragment/` are under con-leche's licence, Apache-2.0 only, not under the MIT
option: each says so in its licence tag, names the con-leche file it copies, and says what
was changed. So are `BoundedFragmentTests/GateFixture/Src.lean` and `Tgt.lean`, whose
class fields are adapted from con-leche's; `BoundedFragment/Census.lean`, two lemmas of which restate con-leche's; and `NoProofOfFalse.lean` and `NoProofOfFalseRun.lean` in
`link/BoundedFragmentLink/`, in which one step of a proof is con-leche's, modified. con-leche's `LICENSE` is beside them, as
[`LICENSE-con-leche`](LICENSE-con-leche). Everything else here, `BoundedFragment/Below.lean`
and the rest of the link package included, is MIT OR Apache-2.0, at your option, as
is all material written for this project (the repository README's *Licence* section), except
that the generated `Decls.lean` files in `link/BoundedFragmentLink/` also hold definitions of
Lean's own library, written out as data; those are under Lean's licence, Apache-2.0, and the
MIT option does not cover them. This project is not affiliated with or endorsed by con-leche's authors.
