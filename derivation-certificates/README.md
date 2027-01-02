# Derivation certificates (alpha)

[&larr; back to the README](../README.md)

**ALPHA: work in progress, published as it stands.** Version 0.1.2 of a small Lean
development. For each of the 195 theorems of this project's first subject (the slice of
✱1 to ✱5 of the Principia formalization described in the
[older program's README](../checker/README.md#what-was-measured)), it proves in Lean, with no
axiom, that the theorem's statement holds in a hand-written copy of the subject's
propositional derivation system, and that this copy is equivalent to the subject's own.
The 195 re-derivations cite no theorem of the subject: 193 of them come from derivation
certificates checked by a small boolean checker that is proved sound, and 2 by induction
from results so obtained. The certificates themselves were extracted, by a program that is
not trusted, from the subject's exported proof terms.

**What this is not, which matters as much as the result:**

1. **It is not a result about this project's proof checker.** Nothing here shows that the
   proved core, [`proved-core/`](../proved-core/README.md), or the older program in
   [`checker/`](../checker/README.md), is sound. It gives the 195 conclusions by
   another road, which needs no model of Lean's type theory and uses neither `checker/` nor
   `proved-core/`: Lean's kernel checks the certificate checker's soundness proof and its
   acceptance of this library, and what is trusted is Lean's kernel, on these files.
2. **It is about the derivation system as the subject defines it**, an inductive predicate
   `PM.Thm` with modus ponens and the five axiom schemes ✱1·2 to ✱1·6. Whether that
   definition is faithful to the printed book is the formalization's question, not this
   package's.
3. **Three things are taken by inspection, not proved here:**
   - that commit `6b95af9` of the Principia formalization is the subject, and that the
     195 names in [`fidelity/roots-star1-5-no-hy-195.txt`](fidelity/roots-star1-5-no-hy-195.txt)
     are the theorems this project selected from its ✱1 to ✱5 as the first subject (those
     whose dependency slice does not reach the hypothesis rule);
   - the link between the subject's source and the export file the certificates were made
     from (the export, with `String` replaced by `Nat`, is what the proved core
     reads; the certificates were made from it by a program that is not trusted and not
     published). This link is not needed for the result as stated: every result is
     re-stated against the subject's source (see *The link to the subject*);
   - the statements of the translation between the two formula types (`tr`, `back`) and
     of `thm_iff_deriv`, which a reader should read: they are short.

## What is proved

Everything below is checked by Lean. For every name listed in the three axiom files
(`DerivCertTests/Axioms.lean`, `DerivCertTests/AxiomsLibrary.lean`,
`fidelity/FidelityTests/Axioms.lean`), `#print axioms` printed no axiom at all in the run
under *What was measured*.

**The system.** `DerivCert/Formula.lean` and `DerivCert/Deriv.lean`, written by hand and
using nothing outside Lean's core:

With comments left out:

```lean
inductive Formula (α : Type) where
  | var : α → Formula α
  | neg : Formula α → Formula α
  | or  : Formula α → Formula α → Formula α

inductive Deriv {α : Type} : Formula α → Prop where
  | mp    {p q : Formula α} : Deriv p → Deriv (Formula.imp p q) → Deriv q
  | taut  (p : Formula α)     : Deriv (Formula.imp (.or p p) p)
  | add   (p q : Formula α)   : Deriv (Formula.imp q (.or p q))
  | perm  (p q : Formula α)   : Deriv (Formula.imp (.or p q) (.or q p))
  | assoc (p q r : Formula α) : Deriv (Formula.imp (.or p (.or q r)) (.or q (.or p r)))
  | sum   (p q r : Formula α) : Deriv (Formula.imp (Formula.imp q r) (Formula.imp (.or p q) (.or p r)))
```

with `Formula.imp p q := .or (.neg p) q`, and `Formula.and`, `Formula.iff` and the context
form `ctxF` defined as the subject defines its own.

**Certificates and their checker** (`DerivCert/Cert.lean`). A certificate for one theorem
is a list of steps: an instance of one of the five axiom schemes, modus ponens on two
earlier lines, one of the theorem's premises, or an earlier theorem of the library cited as
a lemma with the formulas substituted for its letters. `check : List Entry → Bool` checks a
whole ordered library. A step can cite only earlier lines and only earlier entries.

**Soundness of the certificate checker** (`DerivCert/Sound.lean`):

```lean
def Entry.Valid (α : Type) (e : Entry) : Prop :=
  ∀ σ : Nat → Formula α, (∀ h ∈ e.hyps, Deriv (h.subst σ)) → Deriv (e.goal.subst σ)

theorem check_sound {α : Type} {lib : List Entry} (h : check lib = true) :
    ∀ e ∈ lib, e.Valid α
```

In words: whatever formulas are put for an accepted entry's letters, if its premises are
then derivable, so is its conclusion. It is not said that the conclusion is derivable from the
premises. The theorem assumes nothing beyond the definitions. The converse is false and not claimed: an entry
can be valid and still be rejected (one with a premise equal to its goal and no steps).

**The library** (`DerivCert/Library.lean`, generated): 193 certificates, 1,675 lines in
all, the longest 103 lines. `DerivCert/LibraryCheck.lean` has

```lean
theorem lib_check : check lib = true := by decide +kernel
```

which Lean's kernel establishes by evaluating `check`; no compiled code is trusted for it
(`native_decide` is not used). The same file proves, also by kernel evaluation, that the
library has 193 entries, 171 with no premise and 22 with premises, and that the names of
those 22 are exactly the 22 names of a list written by hand from the subject, each once.

**The closed theorems** (`DerivCert/Closed.lean`, generated): one per certificate, each
with its statement written out in full, for every atom type and every formula put for the
theorem's letters. For the 171 theorems with no premise the statement is that a formula is
derivable, for example

```lean
theorem PM.t2_06 {α : Type} (p q r : Formula α) :
    Deriv (Formula.imp (Formula.imp p q) (Formula.imp (Formula.imp q r) (Formula.imp p r)))
```

For the 22 derived rules it is that the conclusion is derivable when the premises are, for
example `PM.syl`: from `Deriv (Formula.imp a b)` and `Deriv (Formula.imp b c)`,
`Deriv (Formula.imp a c)`. The generator is not trusted: Lean checks each statement
against the checked library.

**The two theorems about contexts** (`DerivCert/Context.lean`): the subject's `Pf.dist`
and `Pf.self_ctx` speak of every list of hypotheses and are proved in the subject by
induction on the list, so they have no certificate. They are proved here directly over
`Deriv`, by the same induction (`deriv_dist`, `deriv_self_ctx`), from closed theorems of
the library. No certificate cites them.

**A sanity check of the system** (`DerivCert/Semantics.lean`): every derivable formula is
true under every assignment of truth values (`deriv_sound_eval`), so a bare letter is not
derivable (`not_deriv_var`).

## The link to the subject

[`fidelity/`](fidelity/) is a second Lake package. It imports the subject itself (the
[Principia formalization](https://github.com/willmcginnis/principia-mathematica-lean) at
commit `6b95af939c05816f51389f9bc3f41a275af0804f`, fetched when built) and proves, in
`Fidelity/Translate.lean`:

```lean
theorem back_tr : ∀ (φ : PM.F), back (tr φ) = φ
theorem tr_back : ∀ (ψ : Formula String), tr (back ψ) = ψ
theorem thm_iff_deriv {φ : PM.F} : PM.Thm φ ↔ Deriv (tr φ)
```

so the hand-written system derives exactly the translations of what the subject's `PM.Thm`
derives. Then `Fidelity/Rederive.lean` (generated) states each of the 195 results once
more, with the subject theorem's own declared type as its statement:

```lean
theorem Fidelity.PM.t2_06 : type_of% @_root_.PM.t2_06 := by
  intro x0 x1 x2
  exact Fidelity.ofDeriv
    (DerivCert.Closed.PM.t2_06 (Fidelity.tr x0) (Fidelity.tr x1) (Fidelity.tr x2))
    rfl
```

The `rfl` makes Lean check that the closed theorem's written-out formula is the
translation of the subject's. `type_of% @PM.X` would also be satisfied by the subject's own
proof of `PM.X`, so `Fidelity/NoSubjectProof.lean` runs a gate over the 195 re-derivations:
each has exactly the subject theorem's type; each reaches, through its proof, its own closed
theorem (or `deriv_dist` / `deriv_self_ctx`); and none reaches a theorem of the subject, or
any constant of the subject whose type is a proposition, other than the constructors and
recursor of `PM.Thm`. That gate is a program run by Lean, not a theorem; it comes with
controls (deliberately bad re-derivations that it must report).

## What was measured

The figures are from one run of the copy published here, by this project, in a throwaway
Linux container; the script that ran it is not published. They are entered by hand from
that run's log, with the name of each check beside it. All 90 checks of the run
passed: 56 of the core and its library, the last of them the fidelity package's script as
a whole, and that script's own 34.

- **Same code as the work copy** (printed before the build): the published `.lean` files
  equal the project's work copy with comments removed, 89 files compared (for the files that are not Lean, lines starting with `#` removed).
- **The core** (`build`, `build-no-warnings`, `source-scan`, `unit-tests`): `lake build`
  under Lean 4.36.0 with no warning; 80 `.lean` files, the fidelity package's 19 among them, with no `sorry`, no axiom
  declaration, and none of `native_decide`, `implemented_by`, `extern`, `unsafe`,
  `partial`, `opaque` or `admit` outside comments (a text test, with its limits; the axiom
  print is what shows the axioms a theorem uses).
- **Axioms** (`axioms`, `axiom-free`, `axioms-library`, `axiom-free-library`, and the
  fidelity package's `axioms`, `axiom-free`): Lean printed the axioms of 50, 215 and 206
  names, each list checked against a separately kept list of required names; none depends
  on any axiom.
- **The library check** (`lib-check-time`, `schema-rule-gate`): `check lib = true` by
  `decide +kernel` took 5.53 s of kernel type checking under Lean 4.36.0; the five facts about the
  library's size and its 22 rule names hold.
- **The generated files** (`exporter-output-*`, `gen`): the two generators, run again in
  the container, wrote the generated files published here byte for byte (after the same
  rewriting of comment text that made the published copy). The exporter needs the
  subject's export file, which is
  [in this repository](../finite-tower-acceptance/files/NOTICE.txt) since release 0.27.0.
- **Must-fail files** (`must-fail-*`, `must-fail-pairs`): each of the 21 files in
  `DerivCertTests/MustFail/` and the 5 in `fidelity/FidelityTests/MustFail/` that is meant
  to fail does fail, with one error, inside its marked span, with the expected text; each
  one's twin compiles. Among them: a corrupted step, a
  wrong goal, a forward reference, a line citing itself, a premise out of range, a lemma
  that is later, the same or missing, a wrong substitution, a wrong premise, an empty
  certificate, a certificate and a closed theorem claiming a bare letter, and one corrupted
  line in the real library. Most of the core fixtures also carry a theorem that a
  deliberately wrong checker with one named check relaxed accepts the same input
  (`DerivCertTests/Mocks.lean`, `ForwardMock.lean`), which shows which check rejects it;
  the others, among them the fixtures about closed theorems, rule names and the corrupted
  line in the real library, carry none.
- **The fidelity package** (`pin`, `toolchain`, `build-*`, `rederive-count`,
  `no-subject-proof`, `closed-link`, `no-subject-control`): built under Lean 4.34.1, the
  subject's toolchain, with the subject checked out at the pinned commit; 195 theorems in
  `Fidelity/Rederive.lean`; the gate found 195 of 195 with the subject's types, 193 reaching
  their own theorem of `DerivCert/Closed.lean` and the other 2 their context theorem, and
  none reaching a forbidden constant; its controls
  were reported as they should be.

Two code reviews made for this project (not published) found no case where the certificate checker
accepts an entry that is not valid (`Entry.Valid`, above); they are not proofs, and what is proved is what Lean checked, stated
above.

## The files

| Files | What they hold |
|---|---|
| `DerivCert/Formula.lean`, `Deriv.lean` | the formula type, substitution, a `Bool` equality with its correctness lemma, and the derivation system |
| `DerivCert/Cert.lean`, `Sound.lean` | the certificate format, `check`, and `check_sound` |
| `DerivCert/Library.lean`, `library-manifest.tsv`, `Closed.lean` | generated: the 193 certificates, a table of them, and the 193 closed theorems |
| `DerivCert/LibraryCheck.lean` | `lib_check` and the facts about the library's size and rule names |
| `DerivCert/Context.lean`, `Semantics.lean` | the two theorems about contexts; two-valued soundness of `Deriv` |
| `DerivCertTests/` | a small hand-written library, the controls, the deliberately wrong checkers, the scale control, the axiom prints with their lists of required names, and `MustFail/` |
| `fidelity/Fidelity/Translate.lean` | `tr`, `back`, `thm_iff_deriv`, `tr_ctx` |
| `fidelity/Fidelity/Rederive.lean` | generated: the 195 results at the subject's own types |
| `fidelity/Fidelity/NoSubjectWalk.lean`, `NoSubjectGate.lean`, `NoSubjectProof.lean` | the gate that the re-derivations do not use the subject's proofs |
| `fidelity/FidelityTests/` | the gate's controls, the axiom print, and `MustFail/` |
| `star9/` | separate packages, not part of the result above: the certificates for ✱9 ([star9/README.md](star9/README.md)) |

## Building

The core uses the toolchain named in [`lean-toolchain`](lean-toolchain) (Lean 4.36.0;
install with [elan](https://github.com/leanprover/elan)) and has no dependencies. In this
directory:

```sh
lake build                                      # the system, the certificate checker, the library, lib_check, the closed theorems
lake build DerivCertTests                       # the tests and controls, by kernel evaluation
lake env lean DerivCertTests/Axioms.lean        # prints the axioms of 50 names
lake env lean DerivCertTests/AxiomsLibrary.lean # prints the axioms of 215 names
lake env lean DerivCertTests/MustFail/WrongGoal.lean     # must fail
lake env lean DerivCertTests/MustFail/WrongGoalTwin.lean # must compile
```

The fidelity package uses the subject's toolchain (Lean 4.34.1, named in
[`fidelity/lean-toolchain`](fidelity/lean-toolchain)) and builds the core again under it,
by path. The two toolchains would share the core's build directory, so build it in a copy
of this repository in which the core has not been built. In that copy, in `fidelity/`, first
copy `lean-toolchain` over `../lean-toolchain`, as this project's build script does
(otherwise `lake update` may move the fidelity package to Lean 4.36.0); then, in the same
directory:

```sh
lake update                                     # fetches the Principia formalization at the pinned commit
lake build                                      # the translation and the 195 re-derivations
lake env lean Fidelity/NoSubjectProof.lean      # the gate; an error unless every check holds
lake env lean FidelityTests/NoSubjectControl.lean
lake env lean FidelityTests/Axioms.lean         # prints the axioms of 206 names
```

## Licence

MIT OR Apache-2.0, at your option, as is all material written for this project (the
repository README's *Licence* section). The fidelity package imports the
[Principia formalization](https://github.com/willmcginnis/principia-mathematica-lean),
fetched by Lake when that package is built; nothing of it is copied here except the list of
195 theorem names and quotations in comments (the definition of `PM.Thm` in
`DerivCert/Deriv.lean`; `dist` and `self_ctx` in `DerivCert/Context.lean`; five statements
and seven proofs in `DerivCertTests/Lib.lean`).
