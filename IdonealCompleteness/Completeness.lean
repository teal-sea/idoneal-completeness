module

public import IdonealCompleteness.Defs
public import IdonealCompleteness.FiniteRange
public import IdonealCompleteness.FiniteGap
public import IdonealCompleteness.AnalyticGRH

/-!
# Completeness of the 65 idoneal numbers

* `n ≤ 144,000,000`: kernel-checked finite sieve (`IdonealCompleteness.FiniteRange` up to `4,000,000`,
  `IdonealCompleteness.FiniteGap` up to `144,000,000`).
* `n > 144,000,000 = idonealAnalyticCutoff`: an idoneal `n` makes every odd prime `p ≤ √n`,
  `p ∤ n` inert in `ℚ(√-n)` (`idoneal_not_dvd_add_sq`), which contradicts strip GRH for the
  quadratic character of `ℚ(√-n)` (`not_inert_up_to_sqrt_of_gt_cutoff`).

`idoneal_numbers_completeness_of_grh` takes strip GRH as a hypothesis;
`idoneal_numbers_completeness` discharges it with `LFunction_eq_zero_re_of_isPrimitive` from
`Main`.
-/

@[expose] public section

namespace Idoneal

/-- Idoneal completeness, conditional on strip GRH for primitive Dirichlet characters. -/
theorem idoneal_numbers_completeness_of_grh
    (hGRH : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2) :
    ∀ n : ℕ, IsIdoneal n → n ∈ knownIdonealNumbers := by
  intro n hn
  by_cases hle : n ≤ 144000000
  · exact idoneal_mem_known_of_le_144M hle hn
  · exfalso
    have hcut : idonealAnalyticCutoff < n := by
      unfold idonealAnalyticCutoff
      omega
    exact not_inert_up_to_sqrt_of_gt_cutoff hGRH hcut
      (fun p hp hodd hsq hndvd ↦ idoneal_not_dvd_add_sq hn hodd hp.one_lt hsq hndvd)

theorem idoneal_numbers_completeness :
    ∀ n : ℕ, IsIdoneal n → n ∈ knownIdonealNumbers :=
  idoneal_numbers_completeness_of_grh LFunction_eq_zero_re_of_isPrimitive

end Idoneal
