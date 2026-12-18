# idoneal-completeness

Lean 4 source for a one-way theorem about Euler's list of 65 idoneal numbers: every natural number
that satisfies `IsIdoneal` (defined below) is in the list. The converse is not proved here.

* **Dependency.** The statement has no hypothesis, but the proof is not self-contained. It applies
  the theorem `LFunction_eq_zero_re_of_isPrimitive`, the Generalized Riemann Hypothesis (GRH) for
  Dirichlet L-functions, from the external pinned
  [riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis/tree/a958c7e2a0d77c4e61c2c0c28ce2629e7e5f4c1e)
  repository. This repository contains no new proof of GRH. The step is in
  [`IdonealCompleteness/Completeness.lean`](IdonealCompleteness/Completeness.lean); the pins are under
  [Inputs](#inputs).
* **Build versus independent check.** This is a release of the source, not a verification claim. A
  private staged `lake build` returned exit status zero for every batch. No independent replay of
  the full proof has completed: a Comparator run timed out without a verdict. See [Status of checks](#status-of-checks).

```lean
namespace Idoneal

def IsIdoneal (n : ℕ) : Prop :=
  0 < n ∧ ¬ ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ n = a * b + b * c + a * c

def knownIdonealNumbers : Finset ℕ := {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 18, 21, 22, 24, 25, 28,
  30, 33, 37, 40, 42, 45, 48, 57, 58, 60, 70, 72, 78, 85, 88, 93, 102, 105, 112, 120, 130, 133, 165, 168,
  177, 190, 210, 232, 240, 253, 273, 280, 312, 330, 345, 357, 385, 408, 462, 520, 760, 840, 1320, 1365, 1848}

theorem idoneal_numbers_completeness :
    ∀ n : ℕ, IsIdoneal n → n ∈ knownIdonealNumbers
```

The repository also contains `Idoneal.idoneal_numbers_completeness_of_grh`, the same theorem with
GRH as an explicit hypothesis.

## What is and is not claimed

* **Claimed:** the Lean files in this repository state and prove the theorem above, relative to
  the pinned dependencies. Whether they do is for Lean to say; see "Status of checks".
* **Not claimed:** novelty or priority. The statement is a known consequence of GRH, based
  on Weinberger (1973) and Kani (2011, Corollary 23), as cited in the formal-conjectures entry,
  which already states this theorem. This repository is a formal proof of a known statement by a
  route that does not formalize those arguments.
* **Not formalized:** that `IsIdoneal` agrees with Euler's original definition (every integer with
  exactly one representation `x² + n y²`, `gcd(x, n y) = 1`, is a prime power or twice a prime
  power). `IsIdoneal` is the elementary characterization used by the formal-conjectures entry,
  and is the definition here. Also not formalized: that the 65 listed numbers are idoneal
  (the converse inclusion), and anything about class groups.
* **Not proved here:** GRH. If the external development were wrong or its statement were not what
  its name says, the unconditional theorem here would not be established.
  `idoneal_numbers_completeness_of_grh` takes GRH as a hypothesis instead of applying the external
  theorem, so its proof does not rest on that theorem. Its module tree still imports the
  dependency's `Main` module through `IdonealCompleteness/AnalyticGRH.lean`, so building the
  project, the conditional theorem included, still requires the dependency.

### Earlier Lean formalizations

Earlier Lean formalizations include [LW56e2/Idoneal-Completeness](https://github.com/LW56e2/Idoneal-Completeness/tree/1d34517dcd0bf8c63b3def11d71023dd7de84953), which uses a zero-free half-plane, and [Steven Enamakel’s weinberger-grh](https://github.com/senamakel/weinberger-grh/tree/5d3c42b16ab217a82fcfe74e75cd7ddc65ce7c66), which uses GRH and a split-prime argument. Both also cover the converse. This project focuses on containment. It uses `decide +kernel` to check a sieve through 144,000,000 and a pinned GRH theorem for larger inputs. We make no claim of priority for the method.

## Proof architecture

The proof splits at `n = 144,000,000` (`idonealAnalyticCutoff`, which is `⌊√n⌋ ≥ 12000`). This is
the analytic cutoff: it is where the explicit constants proved in the analytic part first make the
argument work. The finite part had to be pushed up to this point.

1. **`n ≤ 144,000,000` (finite, no GRH).** A pair `(a, b)` with `0 < a < b` shows `n` is not
   idoneal when `n ≡ ab (mod a+b)` and `ab + (b+1)(a+b) ≤ n` (then `n = ab + (a+b)c` with `c > b`).
   `FiniteRange.lean` handles `n ≤ 4,000,000` and `GapData.lean`, `GapChunk0..14.lean`, `FiniteGap.lean`
   extend to `144,000,000`, by three stages of residue classes (moduli 2520, 360360, then explicit pairs)
   and a table of explicit witnesses for the survivors. All big checks are closed by
   `decide +kernel` (plain kernel reduction); there is no `native_decide`. The tables are produced
   by `scripts/gen_finite.py` and `scripts/gen_gap.py`; the generators are an aid to audit, and
   soundness rests only on the kernel checking the committed tables.
2. **Inert-prime bridge (`FiniteRange.lean`, `idoneal_not_dvd_add_sq`).** If `n` is idoneal, `p` is an
   odd prime, `p² ≤ n` and `p ∤ n`, then `p ∤ n + x²` for every `x`. This is elementary natural number
   algebra: otherwise a representation `n = ab + bc + ac` with `0 < a < b < c` is built from `p` and `x`.
3. **`n > 144,000,000` (analytic, uses GRH).** For an idoneal `n` every odd prime `p ≤ √n` with `p ∤ n`
   is therefore inert in `ℚ(√-n)`. Let `χ` be the associated odd primitive quadratic Dirichlet
   character (conductor at most `4n`, `AnalyticChar.lean`); then `χ(p) = -1` at all those primes.
   The Cesàro-type operator of `AnalyticOperator.lean` applied to the explicit formula from TauCeti
   gives, on one side, a sum over `m ≤ N = ⌊√n⌋` of `χ(m)Λ(m)(1 - m/N)`, bounded using Mathlib's
   Chebyshev estimates (`AnalyticPrimes.lean`) by about `-(log 2 / 2) N + O(√N log N)`. On the other
   side GRH and a Hadamard identity (`AnalyticZeros.lean`, `AnalyticZeroSum.lean`) bound it by
   `(√N + 4)(4/3)(½ log q + 8) + 16`. These are incompatible once `N ≥ 12000`
   (`AnalyticGRH.lean`).
4. **Assembly (`Completeness.lean`).** `idoneal_numbers_completeness_of_grh` combines 1, 2 and 3;
   `idoneal_numbers_completeness` applies it to `LFunction_eq_zero_re_of_isPrimitive`.

## Inputs

The Lean version is specified in `lean-toolchain`. The Lake packages are pinned by full commit SHA
in `lakefile.toml` and `lake-manifest.json`. None is vendored.

| Input | Pin | Used for |
|---|---|---|
| Lean | `leanprover/lean4:v4.37.0-rc1` (`lean-toolchain`) | |
| [Mathlib](https://github.com/leanprover-community/mathlib4) | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` | everything; the Challenge imports only `Mathlib.Data.Finset.Basic` |
| [TauCeti](https://github.com/TauCetiProject/TauCeti) | `1fb0789b2d6f20cffded6f99a9f4739c45dbb791` | Dirichlet character, explicit formula and Hadamard-product results of the analytic part (Solution only) |
| [riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis) (package `GRH`) | `a958c7e2a0d77c4e61c2c0c28ce2629e7e5f4c1e` | `LFunction_eq_zero_re_of_isPrimitive` from its `Main` module (Solution only) |

Mathlib and TauCeti are the revisions in the GRH pin's own manifest, so the three agree. The
formal statement is taken from
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures) at commit
`6bc2f7490a49cc0258406ffb675483f4318a04b5`, file
`FormalConjectures/Wikipedia/IdonealCompleteness.lean` (Apache-2.0).

## Layout

| Path | Content |
|---|---|
| `IdonealChallenge.lean` | The Challenge: the two definitions and the theorem with `sorry`. Imports only Mathlib. |
| `IdonealSolution.lean` | The Solution: imports `IdonealCompleteness.Completeness`. |
| `comparator.json` | Comparator configuration: one theorem, the three standard axioms. |
| `IdonealCompleteness/` | The 27 proof modules (`Defs`, `FiniteRange`, `GapData`, `GapChunk0..14`, `FiniteGap`, `Analytic*`, `Completeness`, `PrintAxioms`). |
| `scripts/` | Generators of `FiniteRange.lean` and the gap files. |
| `formalization.yaml` | Structured provenance, sources, classification and limitations. |

The module names `IdonealChallenge`, `IdonealSolution` and `IdonealCompleteness.*` are chosen so as
not to clash with the top-level names used by the GRH dependency (`Lib`, `New`, `Main`,
`Statements`, `Challenge`).

## Building

The pinned Lean toolchain and the pinned dependencies (see "Inputs") must already be available. The
private build on the frozen base (see "Status of checks") used the target groups listed below, in
this order. Each line shows one group as a plain `lake build` command; the lines are not a
transcript of the invocations that were run.

```bash
lake build IdonealChallenge
lake build IdonealCompleteness.GapChunk0
lake build IdonealCompleteness.GapChunk1 IdonealCompleteness.GapChunk2 IdonealCompleteness.GapChunk3
lake build IdonealCompleteness.GapChunk4 IdonealCompleteness.GapChunk5 IdonealCompleteness.GapChunk6
lake build IdonealCompleteness.GapChunk7 IdonealCompleteness.GapChunk8 IdonealCompleteness.GapChunk9
lake build IdonealCompleteness.GapChunk10 IdonealCompleteness.GapChunk11 IdonealCompleteness.GapChunk12
lake build IdonealCompleteness.GapChunk13 IdonealCompleteness.GapChunk14
lake build IdonealSolution
lake build IdonealChallenge IdonealSolution
```

The 15 gap modules are built in batches of at most three because they are large: each is a long
`decide +kernel` run, and the development log recorded roughly 4 to 5 GB of memory and 5 to 8
minutes per module. Those figures come from that log, not from this sequence. The last group
repeats both targets. Building `Main` of the GRH dependency is also required and is far larger than
this repository.

These were staged builds with the dependencies already in place. They are not a timing from a clean
checkout and not an independent replay, and running them does not verify a Palomar entry.

`IdonealCompleteness/PrintAxioms.lean` prints the axioms of the main theorems. It is not one of the
targets named above.

## Status of checks

The frozen base for the build and Comparator results below is commit
`ea3e4a4949595595897cf1a884b54053fd1db4d6`. The revision that carries this text changes only
`README.md`, `formalization.yaml` and `NOTICE` relative to that base. The results are for the base, not for
that revision.

Private results on the frozen base:

* **Build.** `lake build` returned exit status zero for all nine target groups listed under "Building". This
  is a build, not an independent check. `IdonealChallenge` contains an intentional `sorry`: it is the
  statement stub that Comparator compares against, not an omission in the Solution.
* **Comparator: no verdict.** The last private Comparator run, on Linux, timed out at 8,247 seconds.
  The sampled peak memory of the monitored process group was 85.98 GiB and the solution export was
  4,873,740,417 bytes. The second kernel did not run. These numbers describe that one run and are
  not hardware sizing.
* **Not done.** No Palomar workflow has run and nothing is registered. No independent replay of
  the full proof has completed, and no peer review is claimed.

Earlier offline checks, on the source snapshot as it was packaged (no rerun is reported here):

* Run: Palomar's offline submission-contract checks (module header and line limits, `formalization.yaml`,
  `comparator.json`, licence text, manifest pins, no compiled artifacts), a textual comparison of the
  Challenge definitions and statement with the upstream formal-conjectures file at the pinned commit, a
  scan of the proof modules for `sorry`, `admit`, `native_decide`, `unsafe` and `axiom`, and
  regeneration of the finite-range tables with `scripts/`, compared byte for byte with the committed files.
* **Axioms.** An earlier development build of the same proofs (inside a checkout of the GRH
  repository, before the module renaming described below) reported axioms `propext`,
  `Classical.choice` and `Quot.sound` only for `idoneal_numbers_completeness`,
  `idoneal_numbers_completeness_of_grh` and `idoneal_mem_known_of_le_144M`. That report is not
  reproduced here.
* `lake-manifest.json` was assembled by hand from the manifest of the GRH pin, not produced by `lake update`.

## Relation to the development sources

The 27 proof modules come from a development repository (commit `b5276f6` of that history, which
is not published). They are unchanged except:

* module paths: `Lib.Idoneal.*` became `IdonealCompleteness.*` in imports and in references inside
  comments, so that the modules do not share the `Lib` root with the GRH dependency;
* comments only: an internal working label in the module documentation of four files was replaced by "analytic part";
  two stale remarks "`N ≥ 10^5`" in `AnalyticGRH.lean` now read "`N ≥ 12000`", the bound the proof uses;
* `Defs.lean`: a leading comment with the upstream copyright notice for the reused definitions;
* `PrintAxioms.lean`: a `module` header, which the registry requires of every Lean file.

`Defs.lean` also keeps an unused historical constant `idonealCutoff = 1,000,000` and the lemma
`idoneal_mem_known_of_le_cutoff`; they are not used by the final argument.

## Provenance and authorship

The repository is maintained by a human (listed in `formalization.yaml`), who chose the target and the
dependencies and is responsible for it. The Lean proofs, the generator scripts and this text were
produced largely by AI coding agents (Anthropic Claude models in Claude Code) working from written
briefs. The recorded development sessions include Claude Opus 5.5 and Claude Sonnet 5.5, and the
current documentation revision uses Claude Fable 5.2; this is not an exhaustive account of the
models used. AI development and documentation work is not peer review, and no peer review is
claimed. The human maintainer has not independently reviewed the proofs line by line. Authors and
maintainers in the metadata are people; the AI tools are credited in `automation` in
`formalization.yaml`.

## Licence

Apache License, Version 2.0 (`LICENSE`). Third-party notices, including the Apache-2.0 notice of the
reused formal-conjectures statement, are in `NOTICE`.
