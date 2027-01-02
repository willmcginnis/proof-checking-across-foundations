# Bounded universe classes (alpha)

[&larr; back to the README](../README.md)

**ALPHA: work in progress, published as it stands.** Version 0.1.1 of a small Lean
development. It states bounded versions of the three set-theory classes of
[con-leche](https://github.com/leanprover/con-leche)'s proof fragment, in which every law
about the universe `univ n` is asked only up to a bound `N`, and it builds them in Mathlib's
`ZFSet` for the bounds 3 and 4 with no hypothesis.

**What this is not, which matters as much as the result:**

1. **This directory holds no soundness theorem and no model theorem.** The model
   statement of [`proved-core/`](../proved-core/README.md) still assumes an instance of
   con-leche's unbounded `IndLib` (or of a hypothesis that gives one), and nothing here
   changes that. A theorem over these classes about every file with neither an axiom nor a quotient constant that `proved-core verify` says yes to by con-leche's rules, at the bound 3 or 4, is in
   [`bounded-fragment/`](../bounded-fragment/README.md#every-file). Older model theorems over them, for three named files
   (195 of the
   218 theorems of ✱1 to ✱5 on this project's list, with `String` swapped for `Nat` and with `String` kept, and 27 of ✱9's 28
   propositions, ✱9·31 absent in every form, with the swap) at bound 3,
   given that the proved core's checking function accepts the file's declarations (established by running
   the compiled program, outside Lean) and with constants that have level parameters covered only at listed level values, are in [`bounded-fragment/`](../bounded-fragment/README.md);
   [`kernel-acceptance/`](../kernel-acceptance/README.md) proves them without assuming
   that acceptance, and theorems of the same kinds for a fourth file, all 28 propositions of ✱9 (✱9·31 only under the definitions as printed); the limit on level values stays in these, and by themselves they do not exclude a false equation such as `0 = 1`
   ([why](../docs/progress.md#what-the-older-theorems-leave-open)).
2. **It is not a result about this project's proof checker**, about Lean in general, or
   about plain ZF. The instances are built in Mathlib's `ZFSet`, inside Lean's own type
   theory, one Lean universe per stage of the chain.
3. **Whether the bounded classes are strictly weaker than con-leche's is not proved here.**
   That every instance of con-leche's classes gives one of the bounded classes is proved
   (below). The other direction rests on a written argument, not machine-checked, with two
   named premises ([proved-core/README.md](../proved-core/README.md#why-the-assumption-is-not-removed)),
   which says Lean cannot build an instance of con-leche's unbounded chain.
4. **It is about con-leche's classes as stated in the unchanged copy this repository
   holds** (`proved-core/vendor/con-leche-fragment-4d39834/`, at con-leche's commit
   `4d39834`). con-leche's authors do not maintain that copy and have not endorsed this use.

## What is proved

Everything below is checked by Lean. For every name in
`BoundedChainTests/axioms-required-names.txt`, `#print axioms` printed nothing outside
`propext`, `Classical.choice` and `Quot.sound` in the run under *What was measured*.

**The classes** (`BoundedChain/Classes.lean`). `SetLibB N V`, `UnivLibB N V` and
`IndLibB N V` copy the fields of con-leche's `SetLib`, `UnivLib` and `IndLib` in the same
order, with the same names and types, except that a law that names `univ` at a variable
index takes a bound premise. Twelve laws are bounded in this way; every other field is
unchanged, and the field `univ : Nat → V` itself is unchanged (above `N` the classes say
nothing). For example:

```lean
univ_mem_succ : ∀ n : Nat, n < N → Mem (univ n) (univ (n + 1))
univ_mono : ∀ {m n : Nat} {x : V}, m ≤ n → n ≤ N → Mem x (univ m) → Mem x (univ n)
```

where the fragment has `∀ n : Nat, Mem (univ n) (univ (n + 1))` and
`m ≤ n → Mem x (univ m) → Mem x (univ n)`. A check run by Lean in the build
(`BoundedChainTests/ShapeGate.lean`, a program, not a theorem) compares each field with
the fragment's after deleting the bound premises, and checks each bound premise's relation,
index, position and binder kind; its controls are planted wrong classes that it must
report.

**The link to con-leche's classes** (`BoundedChain/Link.lean`, the only module under
`BoundedChain/` that imports the fragment; the class-shape check in `BoundedChainTests/`
imports it too): three definitions,

```lean
def setLibBOfSetLib (N : Nat) (V : Type u) [L : Fragment.SetLib V] : SetLibB N V
def univLibBOfUnivLib (N : Nat) (V : Type u) [L : Fragment.UnivLib V] : UnivLibB N V
def indLibBOfIndLib (N : Nat) (V : Type u) [L : Fragment.IndLib V] : IndLibB N V
```

each field the fragment's own, each bounded law the fragment's law with the bound premise
ignored, and lemmas proved by `rfl` that membership, the chain and the operations are the
fragment's. So any instance of the fragment's classes gives one of the bounded classes, at
every `N`, on the same data.

**Facts from the bounded classes** (`BoundedChain/Facts.lean`), for indices up to the bound:
`univ_not_mem_self`, `univ_mem_univ`, `univ_ne_of_lt` and `univ_injOn`; closure lemmas
(the empty set is in every universe up to the bound; the positive ones up to the bound are
closed under singletons and binary unions); and weakening, from the classes at `M` to the
classes at any `N ≤ M` on the same data (`SetLibB.ofLe`, `UnivLibB.ofLe`, `IndLibB.ofLe`).
`BoundedChain/IndB.lean` builds `IndLibB N V` from any `UnivLibB N V`.

**The instances in Mathlib's `ZFSet`** (`BoundedChain/ZF/`). `zfUnivLibB N c hc` proves
every field of `UnivLibB N ZFSet.{w}` from a chain `c` up to `N` (`IsChain N c`: `c 0` the
set of truth values, each `c n` for `1 ≤ n ≤ N` transitive, closed under pairing, union,
power set and the image of a member under any function of the model that maps its elements
into `c n`, and containing ω; each
`c n` a member of `c (n + 1)` below the bound). Chains are built by copying a lower Lean
universe into the next one, one stage per universe. With them:

```lean
noncomputable instance instUnivLibB3 : UnivLibB 3 ZFSet.{u+3}
noncomputable instance instUnivLibB4 : UnivLibB 4 ZFSet.{u+4}
noncomputable instance instIndLibB3 : IndLibB 3 ZFSet.{u+3}
noncomputable instance instIndLibB4 : IndLibB 4 ZFSet.{u+4}
```

with no hypothesis. At `u = 0` the carriers are `ZFSet.{3} : Type 4` and
`ZFSet.{4} : Type 5`. Bounds 3 and 4 are the ones built. In this construction the bound
`N` uses `ZFSet.{u+N}`, and universe levels are not terms, so "for every `N`" is not one
Lean statement here.

## What was measured

The figures are from one run of the copy published here, by this project, in a throwaway
Linux container; the script that ran it is not published. They are entered by hand from
that run's log, with the name of each check beside it. All 50 checks of the run passed (a
FAIL line inside the log comes from a self-test in which a planted defect must fail).

- **Same code as the work copy** (printed before the build): the published `.lean` files
  equal the project's work copy with comments removed, and have the same number of lines,
  39 files compared (for the files that are not Lean, lines starting with `#` removed).
- **The vendored fragment** (`vendored-fragment`): checked against its `SHA256SUMS` and a
  pinned digest of that file before anything reads it.
- **Sources** (`source-scan`, `import-boundaries`): 36 `.lean` files with no `sorry`,
  no axiom declaration and none of the other forbidden words outside comments (a text
  test, with its limits); of the 10 modules under `BoundedChain/`, only `Link.lean` imports
  the fragment.
- **The class shapes** (`shape-gate`, `shape-gate-control`, `shape-gate-control-binder`):
  54 fields compared with the fragment's, 42 unchanged and 12 bounded, none failed
  (`SHAPE-SUMMARY fields=54 unchanged=42 bounded=12 failed=0`); the planted wrong classes
  were reported as they should be.
- **Negative controls** (`controls`, `control:*`, `control-falsity:*`): for seven of the
  laws, a wrong candidate that differs from the right one in one line; Lean proves the law
  false for it, and a file that tries to prove the law for it fails with the expected
  error, while its twin with the right candidate compiles.
- **The audit of the instances** (`audit`): for each of `instIndLibB3` and `instIndLibB4` at
  `u = 0`, all 54 fields were found and the axioms each reaches printed, 108 lines, none
  outside Lean's standard three; the bounds read 3 and 4, and the carriers `ZFSet.{3} : Type 4`
  and `ZFSet.{4} : Type 5`.
- **Axioms** (`axioms`): Lean printed the axioms of 57 names, exactly the required list; 21
  depend on no axiom, and none on any axiom beyond `propext`, `Classical.choice` and
  `Quot.sound`.

Code reviews made for this project (not published) read the classes field by field
against the fragment; they are not proofs, and what is proved is what Lean checked, stated
above.

## The files

| Files | What they hold |
|---|---|
| `BoundedChain/Classes.lean` | the three bounded classes |
| `BoundedChain/Link.lean` | the bounded classes from con-leche's classes |
| `BoundedChain/Facts.lean`, `IndB.lean` | facts read off the chain, weakening, and `IndLibB` from `UnivLibB` |
| `BoundedChain/ZF/` | stages, chains, function graphs and the instances in Mathlib's `ZFSet` |
| `BoundedChainTests/` | the class-shape check and its controls, the audit of the instances, the negative controls, and the list of names whose axioms are printed |
| `MustFail/` | the negative controls' files that must fail, each with a twin that must compile |

The class-shape check's messages for a failed field name `DESIGN.md § 1`, this project's
design record, which is not published; the list they refer to is `designBounded` in
`BoundedChainTests/ShapeGate.lean`. The namespace `Route3` in `BoundedChain/ZF/` is a name
kept from an earlier layout of the work.

## Building

The package uses the toolchain named in [`lean-toolchain`](lean-toolchain) (Lean 4.36.0;
install with [elan](https://github.com/leanprover/elan)), Mathlib at commit `fc4f59e`
(tag `v4.36.0`, fetched by Lake), and the copy of con-leche's fragment in
`../proved-core/vendor/con-leche-fragment-4d39834/`, by path. In this directory:

```sh
lake build                                          # the classes, the link, the facts, the instances
lake build BoundedChainTests                        # the tests that compile
lake env lean BoundedChainTests/ClassShape.lean     # the class-shape check; an error unless every field passes
lake env lean BoundedChainTests/Audit.lean          # the audit of the fields of instIndLibB3 and instIndLibB4
lake env lean MustFail/UnivTrans.lean               # must fail
lake env lean MustFail/UnivTransTwin.lean           # must compile
```

Typed as above, `lake build` fetches Mathlib's prebuilt cache (about 9,100 files) and builds no
Mathlib module itself; in our run it reused the files already downloaded for
`proved-core/bridge-mathlib/`. With `MATHLIB_NO_CACHE_ON_UPDATE=1` set, the Mathlib
modules needed are built from source.

## Licence

MIT OR Apache-2.0, at your option, as is all material written for this project (the
repository README's *Licence* section), with three exceptions, each under Apache-2.0 only,
not under the MIT option, as its licence tag says: `BoundedChain/Classes.lean`, which copies
the field names, statements and docstrings of con-leche's fragment;
`BoundedChainTests/ClassShapeControl.lean`, which holds altered copies of that class; and
`BoundedChain/Facts.lean`, several of whose lemmas are bounded copies of con-leche's own
derived lemmas (con-leche's `LICENSE` is beside the unchanged copy in
`../proved-core/vendor/con-leche-fragment-4d39834/`). The package depends
on [Mathlib](https://github.com/leanprover-community/mathlib4) (Apache-2.0), fetched by
Lake. `BoundedChain/IndB.lean` is adapted from `proved-core/`'s own construction. This
project is not affiliated with or endorsed by con-leche's authors or the Lean FRO.
