/-
The definitions `IsIdoneal` and `knownIdonealNumbers` and the statement of
`idoneal_numbers_completeness` are taken from
`FormalConjectures/Wikipedia/IdonealCompleteness.lean` in google-deepmind/formal-conjectures
(commit 6bc2f7490a49cc0258406ffb675483f4318a04b5), with the `FormalConjecturesUtil`
attributes, the helper lemma and the test lemma removed, and with new docstrings.

Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Data.Finset.Basic

/-!
# Completeness of Euler's list of idoneal numbers (Comparator challenge)

This file imports only `Mathlib.Data.Finset.Basic`. It is the statement to audit; the proof
is in `IdonealSolution`.

A positive integer `n` is *idoneal* (one of Euler's *numeri idonei*) if every integer that
has exactly one representation (up to order and signs) as `x² + n y²` with `gcd(x, n y) = 1`
is a prime power or twice a prime power. Euler found 65 such numbers, listed in
`knownIdonealNumbers`. The classical conjecture is that this list is complete.

The theorem below says exactly this, for the elementary characterisation of idoneal numbers
given by `IsIdoneal`:

* `IsIdoneal n` means `0 < n` and `n` is not of the form `a * b + b * c + a * c` with natural
  numbers `0 < a < b < c`.
* `knownIdonealNumbers` is the explicit set of 65 numbers.
* `idoneal_numbers_completeness` says that every `n` with `IsIdoneal n` lies in that set.

Limitations of the statement, stated plainly:

* The statement has no hypothesis. In particular it does not assume the Generalized Riemann
  Hypothesis (GRH). The Solution obtains it from the formalised GRH for Dirichlet
  `L`-functions in the pinned dependency `leanprover-community/riemann-hypothesis`; the
  Challenge does not mention it.
* That `IsIdoneal` agrees with the definition through `x² + n y²` above is a classical fact
  that is used as the definition here and is not formalised in this repository.
* The converse direction (every number in `knownIdonealNumbers` satisfies `IsIdoneal`) is not
  part of the compared statement and is not proved here.
-/

@[expose] public section

namespace Idoneal

/--
A positive integer `n` is idoneal if and only if it cannot be written as
`a * b + b * c + a * c` for natural numbers `a`, `b`, `c` with `0 < a < b < c`.
Here `n = 0` is not idoneal, and all arithmetic is in `ℕ`.
-/
def IsIdoneal (n : ℕ) : Prop :=
  0 < n ∧
    ¬ ∃ a b c : ℕ,
      0 < a ∧ a < b ∧ b < c ∧ n = a * b + b * c + a * c

/--
Euler's list of the 65 known idoneal numbers, as an explicit finite set of natural numbers.
-/
def knownIdonealNumbers : Finset ℕ :=
  {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 18, 21, 22, 24, 25, 28,
   30, 33, 37, 40, 42, 45, 48, 57, 58, 60, 70, 72, 78, 85, 88, 93, 102, 105,
   112, 120, 130, 133, 165, 168, 177, 190, 210, 232, 240, 253, 273, 280, 312,
   330, 345, 357, 385, 408, 462, 520, 760, 840, 1320, 1365, 1848}

/--
Completeness of Euler's list: every idoneal number belongs to `knownIdonealNumbers`.

This is an unconditional statement. Its known proofs depend on the Generalized Riemann
Hypothesis for Dirichlet `L`-functions (Weinberger 1973 for the conditional argument); the
Solution takes GRH from a separate formalisation, see the repository README.
-/
theorem idoneal_numbers_completeness :
    ∀ n : ℕ, IsIdoneal n → n ∈ knownIdonealNumbers := by
  sorry

end Idoneal
