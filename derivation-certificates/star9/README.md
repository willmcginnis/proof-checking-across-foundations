# Derivation certificates for ✱9 (alpha)

[&larr; back to the certificates for ✱1 to ✱5](../README.md)

**ALPHA: work in progress, published as it stands.** Version 0.3.0 of a small Lean
development, with its fidelity package at version 0.1.3. For each of the 28 numbered
propositions of ✱9 in the
[Principia formalization](https://github.com/willmcginnis/principia-mathematica-lean)
(release 2.0.0, commit `757ca2d`), it proves in Lean, with no axiom, a theorem whose
statement is that proposition's own declared type in the formalization, under reading A:
the definitions ✱9·01 to ✱9·08 as printed and no exchange rule (`Reading.printed` in the
formalization). Each comes from a derivation certificate in a small first-order system
that takes the primitive propositions ✱9 uses (✱1·2 to ✱1·6, ✱9·1, ✱9·11, ✱9·12, ✱9·13) as
rules, checked by a boolean checker proved sound in Lean, and carried back to the
formalization's own system `Thm9` by a theorem proved here.

**What this is not, which matters as much as the result:**

1. **The link runs one way only.** A derivation in the copy here gives the formalization's
   theorem wherever each of its real variables has a value. No equivalence is claimed: over a type with no member, the formalization's
   ✱9·13 proves every universally quantified statement over that type, and the copy here
   does not (see *Why there is no converse*).
2. **It is about the formalization's system under one reading.** Nothing is claimed about
   other readings, about ✱10, or about whether the formalization is faithful to the printed
   book. The certificates are derivations in the copy's rules; they are not the book's
   printed proofs and are not claimed to follow them.
3. **It is not a result about this project's proof checker.** Nothing here shows that
   [`checker/`](../../checker/README.md) or [`proved-core/`](../../proved-core/README.md)
   is sound, and it uses neither. What is trusted is Lean's kernel, on these files.
4. **Three things are taken by inspection, not proved here:** that commit `757ca2d` of the
   formalization is the subject meant; that `Reading.printed` is reading A (the gate below
   checks that each statement is the declared type at `Reading.printed`; a reader checks
   that this is the reading meant); and Lean's kernel.

## What is proved

Lean checks the definitions, derivations and theorem statements below, except three
things that are not machine-checked: an argument on paper about an empty type, the argument
in *Why there is no converse*, and a reviewers' comparison of one tautology. For every name listed in the three axiom files
(`Star9CertTests/axioms-required-names.txt`,
`Star9CertTests/axioms-library-required-names.txt`,
`fidelity/Star9FidelityTests/axioms-required-names.txt`), `#print axioms` printed no axiom
at all in the run under *What was measured*.

**The formulas** (`Star9Cert/Syntax.lean`). The formalization's quantifiers take Lean
functions, which a boolean checker cannot compare, so the copy has first-order formulas of
its own: real (free) variables are named by numbers, apparent (bound) variables are de
Bruijn indices, and every variable is at the one type of the statement. Negation and
disjunction are computed by functions that mirror the printed definitions ✱9·01 to ✱9·08.
That they agree with the formalization's own is proved in the fidelity package, not
assumed.

**The derivation system** (`Star9Cert/Deriv9.lean`), with comments left out but for the
rule each constructor copies:

```lean
inductive Deriv9 : List Nat → Fm → Prop where
  | mp    {Γ : List Nat} {p q : Fm} : Deriv9 Γ p → Deriv9 Γ (p.imp q) → Deriv9 Γ q                -- ✱9·12
  | taut  {Γ : List Nat} (p : Mx)     : Deriv9 Γ (.el (Mx.imp (.or p p) p))                        -- ✱1·2
  | add   {Γ : List Nat} (p q : Mx)   : Deriv9 Γ (.el (Mx.imp q (.or p q)))                        -- ✱1·3
  | perm  {Γ : List Nat} (p q : Mx)   : Deriv9 Γ (.el (Mx.imp (.or p q) (.or q p)))                -- ✱1·4
  | assoc {Γ : List Nat} (p q r : Mx) : Deriv9 Γ (.el (Mx.imp (.or p (.or q r)) (.or q (.or p r)))) -- ✱1·5
  | sum   {Γ : List Nat} (p q r : Mx) : Deriv9 Γ (.el (Mx.imp (Mx.imp q r) (Mx.imp (.or p q) (.or p r))))  -- ✱1·6
  | ex1   {Γ : List Nat} (φ : Fm) (x : Nat) :
      φ.lcAt 1 = true → x ∈ Γ → Deriv9 Γ ((φ.inst x).imp (.ex φ))                                   -- ✱9·1
  | ex2   {Γ : List Nat} (φ : Fm) (x y : Nat) :
      φ.lcAt 1 = true → x ∈ Γ → y ∈ Γ → Deriv9 Γ (((φ.inst x).or (φ.inst y)).imp (.ex φ))         -- ✱9·11
  | gen   {Γ : List Nat} (φ : Fm) (z : Nat) :
      φ.lcAt 1 = true → φ.hasFv z = false → Deriv9 (z :: Γ) (φ.inst z) → Deriv9 Γ (.all φ)       -- ✱9·13
```

`Γ` lists the real variables a derivation needs a value for: ✱9·1 and ✱9·11 instantiate
only at its members, and ✱9·13 is the only rule that adds one. Without it the system
would prove `(∃x) . φx ∨ ∼φx` outright. An argument on paper, not machine-checked, shows
that the formalization does not prove it at `V := fun _ => Empty` (every type empty) with
comprehension and reducibility off, so without the context the link below, which is
claimed for every `V`, would be false.

**Certificates and their checker** (`Star9Cert/Cert.lean`, `Star9Cert/Sound.lean`). A
certificate is a goal, its real variables and a list of steps (an axiom instance, ✱9·1,
✱9·11, modus ponens on earlier lines, ✱9·13 with its eigenvariable, an earlier ✱9 entry
under a substitution, or an entry of a propositional library). `check9` checks a whole
ordered library, each entry with exactly the entries before it.

```lean
def Entry9.Valid (e : Entry9) : Prop :=
  ∀ σ : Subst, σ.WF → Deriv9 (e.vars.map σ.vars) (e.goal.subst σ)

theorem check9_sound {libP : List DerivCert.Entry} {lib9 : List Entry9}
    (hP : DerivCert.check libP = true) (h : check9 libP lib9 = true) : ∀ e ∈ lib9, e.Valid

theorem Entry9.closed {e : Entry9} (h : e.Valid) : Deriv9 e.vars e.goal
```

The propositional library `libP` is the ✱1 to ✱5 library of [the parent
package](../README.md) followed by 11 entries for one tautology (below); its entries are
checked by that package's unchanged checker `DerivCert.check`, and the premise `hP` is
needed for the theorem.

**The library** (`Star9Cert/Library.lean`, generated: 28 certificates, 120 lines in all,
the longest 11 lines; `Star9Cert/TautCheck.lean`, `Star9Cert/LibraryCheck.lean`):

```lean
theorem libP_check : DerivCert.check libP = true := by decide +kernel
theorem lib9_length : lib9.length = 28 := by decide +kernel
theorem lib9_check : check9 libP lib9 = true := by decide +kernel
```

which Lean's kernel establishes by evaluating the checkers; `native_decide` is not used.

**The closed theorems** (`Star9Cert/Closed.lean`, generated): one per certificate, with
its goal written out, for example

```lean
theorem Closed.PM.F9.f9_2 : Deriv9 [0] (.ex (.el (.or (.neg (.ap 0 (.bv 0))) (.ap 0 (.fv 0))))) :=
  Entry9.closed (check9_sound_get libP_check lib9_check 0 (by decide))
```

26 of the 28 need no real variable; ✱9·2 and ✱9·33 need one.

**✱9·31 and its tautology** (`Star9Cert/Taut.lean`, generated). The formalization proves
✱9·31 under reading A by a route that uses one propositional tautology over four letters,
which it obtains from its completeness theorem for ✱1 (`complete`). This project's
attempt to replay that proof as derivation steps stopped in `complete`'s list-membership
lemmas, so a program not trusted here wrote a derivation of the tautology: 11 entries, 87
lines, at the end of `libP`, checked by `DerivCert.check` inside `libP_check`. ✱9·31's
certificate cites it once. That its last entry's goal is the formalization's tautology
(under the letter correspondence its file states) was compared by reviewers, not by Lean;
the result does not rest on it: the restatement of ✱9·31 is accepted at the
formalization's declared type whatever the cited tautology is.

**Scope** (`Star9CertTests/Scope.lean`). `check9` does not test that a certificate's goal
uses only its declared real variables. Soundness does not need it (the conclusion holds
for every value of such a variable), but where a variable has no value the formula it
denotes may not be the one meant. For the 28 the test is made separately:

```lean
theorem lib9_scoped : libScoped libP lib9 = true := by decide +kernel
```

## The link to the formalization

[`fidelity/`](fidelity/) is a second Lake package. It imports the formalization at commit
`757ca2def9eb03ea2870531363f83ca0a1e826c0` (fetched when built) and interprets each formula
as a proposition of the formalization (`Star9Fidelity/Den.lean`). It proves, in
`Star9Fidelity/Link.lean`:

```lean
theorem link {V : Ty → Type} (S : Sys V) {τ : Ty} (ρ : Rho V τ) {Γ : List Nat} {φ : Star9Cert.Fm}
    (h : Star9Cert.Deriv9 Γ φ) (hΓ : allSome ρ Γ = true) : Thm9 S Reading.printed (den ρ noEnv φ)
```

that is: if `φ` has a derivation in context `Γ`, then for every `V`, every system `S`,
every type `τ` and every assignment that gives each variable of `Γ` a value, the
proposition `φ` denotes is a theorem of `Thm9` under `Reading.printed`. That includes a
`V` where the type has no member. Each rule of `Deriv9` becomes the same rule of `Thm9`;
where the computed negation and disjunction meet the formalization's, the proof uses
✱9·13, ✱9·1, ✱9·12 and ✱2·08 (the last from the parent package's own closed theorem,
lifted), and no theorem of the formalization.

`Star9Fidelity/Rederive.lean` (generated) states each of the 28 with the formalization's
declared type at `Reading.printed`, for example

```lean
theorem Star9Fidelity.PM.F9.f9_2 {V : Ty → Type} {S : Sys V} {τ : Ty} :
    type_of% (@_root_.PM.F9.f9_2 V S Reading.printed τ) :=
  fun φ y =>
    Star9Fidelity.link S (Star9Fidelity.Rho.ofLists [] [φ] [y])
      Star9Cert.Closed.PM.F9.f9_2 rfl
```

(✱9·31 is stated as `PM.F9.f9_31_printed`, which has no reading argument.) The kernel
accepts each value at the declared type, so it found the denoted formula equal to the
formalization's by reduction.

A `type_of%` statement would also be satisfied by the formalization's own proof, so
`Star9Fidelity/Gate.lean` runs checks over the 28 restatements, as a program run by
Lean, not a theorem: each statement is the declared type with the reading instantiated to
`Reading.printed`; no restatement reaches, through its proof, a theorem of the
formalization or a constant of it whose type is a proposition, other than `Thm9`'s
constructors and lemmas Lean generates for the formalization's inductive types (it prints
those reached: in the run below, only `PM.F9.PF.noConfusion`, which this project's build
script checks is the whole list); each value has the shape of `link`
applied to its own closed theorem; and there are 28 restatements, 28 closed theorems and
28 entries. It comes with controls that it must report.

**Why there is no converse.** Where the type has no member, the formalization's ✱9·13
(whose premise is a statement for every member) proves `(x) . φx` for every `φ`, and
`Deriv9` does not. So a theorem of the formalization at such a `V` need not have a
derivation here. And where a system turns comprehension or reducibility on, `Thm9` has
rules with no counterpart in `Deriv9`; `link` holds for every system, since it uses only
rules both have.

## What was measured

The figures are from one run of the copy published here, by this project, in a throwaway
Linux container; the scripts that ran it are not published. They are entered by hand from
that run's log, with the name of each check beside it. All 106 checks of the run passed:
64 of the core and its library, the last of them the fidelity package's script as a
whole, and that script's own 42.

- **Same code as the work copy** (printed before the build): the published `.lean` files
  equal the project's work copy with comments removed and have the same number of lines,
  95 files compared here and the parent package's 89 (for the files that are not Lean,
  lines starting with `#` removed).
- **The core** (`build`, `build-no-warnings`, `source-scan`, `unit-tests`): `lake build`
  under Lean 4.36.0 with no warning (Lake's notice of a missing manifest aside); 57 `.lean` files outside `fidelity/` with no `sorry`,
  no axiom declaration, and none of `native_decide`, `implemented_by`, `extern`, `unsafe`,
  `partial`, `opaque`, `admit` or the words that skip the kernel outside comments (a text
  test, with its limits; the axiom print is what shows the axioms a theorem uses).
- **Axioms** (`axioms`, `axioms-free`, `axioms-library`, `axioms-library-free`, and the
  fidelity package's `axioms`, `axiom-free`): Lean printed the axioms of 123, 31 and 54
  names, each list checked against a separately kept list of required names; none depends
  on any axiom.
- **The library** (`lib9-check-time`, `library9-manifest-names`): `check9 libP lib9 = true`
  by `decide +kernel` took 448 ms of kernel type checking (290 ms in an earlier run of the
  same code); the manifest names the 28.
- **The generated files** (`regenerated-*`, `exporter-output-*`): the tautology's generator
  and the exporter, run again in the container, wrote the generated files published here
  byte for byte (after the same rewriting of comment text that made the published copy).
  The exporter reads the formalization at the pinned commit.
- **Must-fail files** (`must-fail-*`, `must-fail-pairs`, `must-fail-mocks`): each of the 19
  files in `Star9CertTests/MustFail/` and the 7 in `fidelity/Star9FidelityTests/MustFail/`
  fails with one error, inside its marked span, with the expected text, and each one's twin
  compiles. Each core fixture states, in a theorem, which deliberately wrong checker, or for
  the two scope fixtures which relaxed scope test, accepts it, so the check that rejects it
  is named.
- **The fidelity package** (`pin`, `toolchain`, `build-*`, `rederive-count`, `gate-*`):
  built under Lean 4.34.1 with the formalization at the pinned commit; 28 restatements;
  the gate found 28 of 28 statements the declared types at `Reading.printed`, no forbidden
  constant reached, 28 values of the link's shape, and 28 restatements, closed theorems
  and entries; its controls were reported as they should be.

Code reviews made for this project (not published) read the rules against the
formalization's, the restatements and the tautology; they are not proofs, and what is
proved is what Lean checked, stated above.

## The files

| Files | What they hold |
|---|---|
| `Star9Cert/Syntax.lean`, `Deriv9.lean` | the formulas, substitution and the derivation system |
| `Star9Cert/Cert.lean`, `Sound.lean`, `PropLift.lean` | the certificate format, `check9`, `check9_sound`, and the lift from the parent package's system |
| `Star9Cert/Taut.lean`, `taut-manifest.tsv`, `TautCheck.lean` | generated: the tautology for ✱9·31, a table of it; `libP_check` |
| `Star9Cert/Library.lean`, `library9-manifest.tsv`, `LibraryCheck.lean`, `Closed.lean` | generated: the 28 certificates, a table of them, `lib9_check`, and the 28 closed theorems |
| `Star9CertTests/` | a small hand-written library, the controls, the deliberately wrong checkers, the scope test, the axiom prints with their lists of required names, and `MustFail/` |
| `fidelity/Star9Fidelity/Den.lean`, `Link.lean` | the interpretation and `link` |
| `fidelity/Star9Fidelity/Rederive.lean` | generated: the 28 at the formalization's own types |
| `fidelity/Star9Fidelity/Gate.lean`, `GateRun.lean` | the checks on the restatements |
| `fidelity/Star9FidelityTests/` | the checks' controls, the axiom print, and `MustFail/` |

## Building

The core uses the toolchain named in [`lean-toolchain`](lean-toolchain) (Lean 4.36.0) and
the parent package `derivation-certificates`, by path; nothing else. In this directory:

```sh
lake build                                          # the system, the certificate checker, the libraries, the closed theorems
lake build Star9CertTests                           # the tests and controls, by kernel evaluation
lake env lean Star9CertTests/Axioms.lean            # the axiom print
lake env lean Star9CertTests/MustFail/Eigen.lean     # must fail
lake env lean Star9CertTests/MustFail/EigenTwin.lean # must compile
```

The fidelity package uses the formalization's toolchain (Lean 4.34.1, named in
[`fidelity/lean-toolchain`](fidelity/lean-toolchain)) and builds the core and the parent
package again under it, by path. The two toolchains would share build directories, so build
it in a fresh copy of this repository in which neither has been built. In that copy, in
`derivation-certificates/star9/fidelity/`, first copy `lean-toolchain` over
`../lean-toolchain` and `../../lean-toolchain`, as this project's build script does
(otherwise `lake update` may move the fidelity package to 4.36.0); then, in the same
directory:

```sh
lake update                                         # fetches the Principia formalization at the pinned commit
lake build                                          # den, link and the 28 restatements
lake env lean Star9Fidelity/GateRun.lean            # the checks; an error unless every one holds
lake env lean Star9FidelityTests/Axioms.lean        # the axiom print
```

## Licence

MIT OR Apache-2.0, at your option, as is all material written for this project (the
repository README's *Licence* section). The fidelity package imports the
[Principia formalization](https://github.com/willmcginnis/principia-mathematica-lean),
fetched by Lake when that package is built; nothing of it is copied here except names and
statements quoted in comments and in the lists the checks use.
