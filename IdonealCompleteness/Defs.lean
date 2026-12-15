/-
The definitions `IsIdoneal` and `knownIdonealNumbers` in this file are taken from
`FormalConjectures/Wikipedia/IdonealCompleteness.lean` in google-deepmind/formal-conjectures
(commit 6bc2f7490a49cc0258406ffb675483f4318a04b5), with the `FormalConjecturesUtil`
attributes and docstring prose removed.
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0; see the LICENSE and NOTICE files at the
root of this repository.
-/
module

public import Mathlib.Data.Finset.Basic

@[expose] public section

namespace Idoneal

/--
Equivalent definition from `FormalConjectures/Wikipedia/IdonealCompleteness.lean` (character-for-character):
A positive integer `n` is idoneal if and only if it cannot be written as
`a * b + b * c + a * c` for distinct positive integers `a < b < c`.
-/
def IsIdoneal (n : ℕ) : Prop :=
  0 < n ∧
    ¬ ∃ a b c : ℕ,
      0 < a ∧ a < b ∧ b < c ∧ n = a * b + b * c + a * c

/--
The 65 known idoneal numbers (character-for-character match with `FormalConjectures`).
-/
def knownIdonealNumbers : Finset ℕ :=
  {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 18, 21, 22, 24, 25, 28,
   30, 33, 37, 40, 42, 45, 48, 57, 58, 60, 70, 72, 78, 85, 88, 93, 102, 105,
   112, 120, 130, 133, 165, 168, 177, 190, 210, 232, 240, 253, 273, 280, 312,
   330, 345, 357, 385, 408, 462, 520, 760, 840, 1320, 1365, 1848}

/-- Explicit GRH crossover cutoff `N_0 = 1,000,000` (`X = 1000`, margin `+72.38`). -/
def idonealCutoff : ℕ := 1000000

end Idoneal
