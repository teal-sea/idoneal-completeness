# idoneal-completeness

A Lean 4 formalization that Euler's list of 65 idoneal numbers is complete.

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

The statement has no hypothesis. The proof is not self-contained: it uses the Generalized
Riemann Hypothesis (GRH) for Dirichlet L-functions from a separate, pinned formalization (see
"Inputs"). The repository also contains `Idoneal.idoneal_numbers_completeness_of_grh`, the same
theorem with GRH as an explicit hypothesis.

## What is and is not claimed

* **Claimed:** the Lean files in this repository state and prove the theorem above, relative to
  the pinned dependencies. Whether they do is for Lean to say; see "Status of checks".
* **Not claimed:** novelty or priority. The result is known: Weinberger (1973) proved the
  completeness of the list under GRH, and the formal-conjectures project already states this
  theorem. This repository is a formal proof of a known statement by a route that does not
  formalize Weinberger's argument. No literature search for the route has been made, so whether
  the route is new is unknown.
* **Not formalized:** that `IsIdoneal` agrees with Euler's original definition (every integer with
  exactly one representation `x² + n y²`, `gcd(x, n y) = 1`, is a prime power or twice a prime
  power). `IsIdoneal` is the elementary characterization used by the formal-conjectures entry,
  and is the definition here. Also not formalized: that the 65 listed numbers are idoneal
  (the converse inclusion), and anything about class groups.
* **Not proved here:** GRH. It is imported as a theorem from an external formalization. If that
  development were wrong or its statement were not what its name says, the unconditional theorem
  here would not be established. `idoneal_numbers_completeness_of_grh` does not depend on it.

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

All pinned in `lakefile.toml` and `lake-manifest.json` by full commit SHA; none is vendored.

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

```
lake exe cache get   # optional, fetches prebuilt Mathlib
lake build IdonealChallenge
lake build IdonealCompleteness IdonealSolution
```

The 15 gap modules are large: each is a long `decide +kernel` run, and the development log
recorded roughly 4 to 5 GB of memory and 5 to 8 minutes per module, so build them with limited
parallelism (for example `lake build -j 3 IdonealCompleteness.GapChunk0 ...`). Building `Main` of the GRH
dependency is also required and is far larger than this repository.
`IdonealCompleteness/PrintAxioms.lean` prints the axioms of the main theorems.

## Status of checks

When this snapshot was prepared:

* Run: Palomar's offline submission-contract checks (module header and line limits, `formalization.yaml`,
  `comparator.json`, licence text, manifest pins, no compiled artifacts), a textual comparison of the
  Challenge definitions and statement with the upstream formal-conjectures file at the pinned commit, a
  scan of the proof modules for `sorry`, `admit`, `native_decide`, `unsafe` and `axiom`, and
  regeneration of the finite-range tables with `scripts/`, compared byte for byte with the committed files.
* **Not run by the preparer:** `lake build`, `#print axioms`, Comparator, or any second kernel. An
  earlier development build of the same proofs (inside a checkout of the GRH repository, before
  the module renaming described below) reported axioms `propext`, `Classical.choice` and `Quot.sound` only
  for `idoneal_numbers_completeness`, `idoneal_numbers_completeness_of_grh` and
  `idoneal_mem_known_of_le_144M`. That report is not reproduced here.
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
produced largely by AI coding agents (Anthropic Claude models, versions not recorded) working from
written briefs. The human maintainer has not independently reviewed the proofs line by line. No
reviewer has checked the mathematical content. Authors and maintainers in the metadata are people;
the AI tools are credited in `automation` in `formalization.yaml`.

## Licence

Apache License, Version 2.0 (`LICENSE`). Third-party notices, including the Apache-2.0 notice of the
reused formal-conjectures statement, are in `NOTICE`.
