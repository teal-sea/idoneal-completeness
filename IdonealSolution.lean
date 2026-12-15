module

public import IdonealCompleteness.Completeness

/-!
# Solution for `IdonealChallenge`

This module adds no declarations. It re-exports `IdonealCompleteness.Completeness`, which
supplies `Idoneal.IsIdoneal` and `Idoneal.knownIdonealNumbers` (from `IdonealCompleteness.Defs`,
identical to the Challenge) and the theorem `Idoneal.idoneal_numbers_completeness`.

That theorem is `Idoneal.idoneal_numbers_completeness_of_grh` applied to
`LFunction_eq_zero_re_of_isPrimitive` from `Main` of `leanprover-community/riemann-hypothesis`.
-/
