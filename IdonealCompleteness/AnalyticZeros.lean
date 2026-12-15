module

public import IdonealCompleteness.AnalyticOperator
public import IdonealCompleteness.AnalyticZeroSum
public import TauCeti.NumberTheory.DirichletCharacter.Primitive.Riesz.ExplicitFormula
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Hadamard
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Origin
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Zeros
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Basic
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.Completed.LogDeriv
public import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv.Riesz
public import TauCeti.Analysis.Complex.Hadamard.Riesz

/-!
# Zero side of the analytic part

Under strip GRH for primitive characters, for an odd primitive nonprincipal `χ` of conductor `q`,
`‖M X (rieszZeroSide χ)‖ ≤ (√X + 4) · (4/3) (½ log q + 8) + 16`.

Route: `rieszZeroSide = rieszZeroSeries F + rieszGammaCorrection 1 2 + (c + m (1 + log u))` with
`m = 0` (odd χ). `M` kills the constant `c`. On each zero `ρ = 1/2 + iγ`, `‖M X (u^ρ/(ρ(1-ρ)))‖ ≤
(√X + 4)/‖ρ(ρ+1)‖ ≤ (√X + 4) (4/3) Re 1/(3/2 - ρ)`, and the Hadamard identity at `s = 3/2`
(`DirichletCharacter.re_logDeriv_LFunction_add_eq_tsum`) sums these to
`Re L'/L(3/2) + ½ log q + Re γ'/γ(3/2) ≤ ½ log q + 8`. The gamma correction is bounded by `2`
on `u ≥ 1`, and `norm_M_le` gives `8 · 2`.
-/

@[expose] public section

namespace Idoneal.Analytic

open Complex TauCeti Set in
/-- The zero series term: on `[1, X]`, a GRH zero term is dominated by
`3 √X · m_ρ / ‖ρ (ρ + 1)‖`. -/
private theorem norm_rieszZeroTerm_le {f : ℂ → ℂ} {X : ℝ}
    (hre : ∀ ρ ∈ (MeromorphicOn.divisor f univ).support, ρ.re = 1 / 2)
    (ρ : (MeromorphicOn.divisor f univ).support) {u : ℝ} (hu : u ∈ Icc (1 : ℝ) X) :
    ‖((MeromorphicOn.divisor f univ ρ).toNat : ℂ) / (ρ * (1 - ρ)) * (u : ℂ) ^ (ρ : ℂ)‖ ≤
      3 * Real.sqrt X *
        (((MeromorphicOn.divisor f univ ρ).toNat : ℝ) / ‖(ρ : ℂ) * (ρ + 1)‖) := by
  have hu0 : 0 < u := by linarith [hu.1]
  have hr : (ρ : ℂ).re = 1 / 2 := hre ρ ρ.prop
  have hρ0 : (ρ : ℂ) ≠ 0 := fun h ↦ by rw [h] at hr; norm_num at hr
  have hρ1 : (ρ : ℂ) + 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h
    rw [add_re, hr] at this; norm_num at this
  have hconj : (1 : ℂ) - ρ = (starRingEnd ℂ) ρ := by
    apply Complex.ext
    · simp only [sub_re, one_re, conj_re, hr]; norm_num
    · simp
  have hhalf : (1 / 2 : ℝ) ≤ ‖(ρ : ℂ)‖ := by
    have := Complex.abs_re_le_norm (ρ : ℂ)
    rw [hr] at this
    rwa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
  have hkey : ‖(ρ : ℂ) * (ρ + 1)‖ ≤ 3 * ‖(ρ : ℂ) * (1 - ρ)‖ := by
    rw [norm_mul, norm_mul, hconj, Complex.norm_conj]
    have h1 : ‖(ρ : ℂ) + 1‖ ≤ ‖(ρ : ℂ)‖ + 1 := by simpa using norm_add_le (ρ : ℂ) 1
    nlinarith [norm_nonneg (ρ : ℂ)]
  have hpos1 : 0 < ‖(ρ : ℂ) * (1 - ρ)‖ := by
    rw [hconj]; exact norm_pos_iff.mpr (mul_ne_zero hρ0 ((map_ne_zero _).mpr hρ0))
  have hpos2 : 0 < ‖(ρ : ℂ) * (ρ + 1)‖ := norm_pos_iff.mpr (mul_ne_zero hρ0 hρ1)
  have hcpow : ‖(u : ℂ) ^ (ρ : ℂ)‖ ≤ Real.sqrt X := by
    rw [norm_cpow_eq_rpow_re_of_pos hu0, hr, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow hu0.le hu.2 (by norm_num)
  rw [norm_mul, norm_div, Complex.norm_natCast]
  set m : ℝ := ((MeromorphicOn.divisor f univ ρ).toNat : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have h1 : m / ‖(ρ : ℂ) * (1 - ρ)‖ ≤ 3 * (m / ‖(ρ : ℂ) * (ρ + 1)‖) := by
    rw [div_le_iff₀ hpos1]
    calc m = m / ‖(ρ : ℂ) * (ρ + 1)‖ * ‖(ρ : ℂ) * (ρ + 1)‖ := by field_simp
      _ ≤ m / ‖(ρ : ℂ) * (ρ + 1)‖ * (3 * ‖(ρ : ℂ) * (1 - ρ)‖) :=
          mul_le_mul_of_nonneg_left hkey (by positivity)
      _ = _ := by ring
  calc _ ≤ m / ‖(ρ : ℂ) * (1 - ρ)‖ * Real.sqrt X :=
        mul_le_mul_of_nonneg_left hcpow (by positivity)
    _ ≤ 3 * (m / ‖(ρ : ℂ) * (ρ + 1)‖) * Real.sqrt X :=
        mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
    _ = _ := by ring

open Complex TauCeti Set in
/-- `M X` of a GRH zero series is bounded by `(√X + 4)` times the zero sum `∑ m_ρ/‖ρ(ρ+1)‖`. -/
private theorem norm_M_rieszZeroSeries_le {f : ℂ → ℂ} {X : ℝ} (hX : 2 ≤ X) {S : ℝ}
    (hre : ∀ ρ ∈ (MeromorphicOn.divisor f univ).support, ρ.re = 1 / 2)
    (hsum : Summable (fun ρ : (MeromorphicOn.divisor f univ).support ↦
        ((MeromorphicOn.divisor f univ ρ).toNat : ℝ) / ‖(ρ : ℂ) * (ρ + 1)‖))
    (hle : ∑' ρ : (MeromorphicOn.divisor f univ).support,
        ((MeromorphicOn.divisor f univ ρ).toNat : ℝ) / ‖(ρ : ℂ) * (ρ + 1)‖ ≤ S) :
    ‖M X (rieszZeroSeries f)‖ ≤ (Real.sqrt X + 4) * S := by
  let D := (MeromorphicOn.divisor f univ).support
  have hd : IsDiscrete D := by simpa [D] using (MeromorphicOn.divisor f univ).discreteSupport
  have : DiscreteTopology D := isDiscrete_iff_discreteTopology.mp hd
  have : Countable D := countable_of_Lindelof_of_discrete
  have hcont : ∀ ρ : (MeromorphicOn.divisor f univ).support,
      ContinuousOn (fun u : ℝ ↦
        ((MeromorphicOn.divisor f univ ρ).toNat : ℂ) / (ρ * (1 - ρ)) * (u : ℂ) ^ (ρ : ℂ))
        (Icc 1 X) := fun ρ ↦
    continuousOn_const.mul (continuous_ofReal_cpow_const
      (by rw [hre ρ ρ.prop]; norm_num)).continuousOn
  have hT := M_tsum hX (ι := (MeromorphicOn.divisor f univ).support)
    (F := fun ρ (u : ℝ) ↦
      ((MeromorphicOn.divisor f univ ρ).toNat : ℂ) / (ρ * (1 - ρ)) * (u : ℂ) ^ (ρ : ℂ))
    (b := fun ρ ↦ 3 * Real.sqrt X *
      (((MeromorphicOn.divisor f univ ρ).toNat : ℝ) / ‖(ρ : ℂ) * (ρ + 1)‖))
    hcont (hsum.mul_left _) (fun ρ _ hu ↦ norm_rieszZeroTerm_le hre ρ hu)
  rw [funext (rieszZeroSeries_def f), hT]
  refine (tsum_of_norm_bounded (hsum.hasSum.mul_left (Real.sqrt X + 4)) fun ρ ↦ ?_).trans
    (mul_le_mul_of_nonneg_left hle (by positivity))
  have hfun : (fun u : ℝ ↦
      ((MeromorphicOn.divisor f univ ρ).toNat : ℂ) / (ρ * (1 - ρ)) * (u : ℂ) ^ (ρ : ℂ)) =
      fun u : ℝ ↦ ((MeromorphicOn.divisor f univ ρ).toNat : ℂ) *
        ((u : ℂ) ^ (ρ : ℂ) / (ρ * (1 - ρ))) := by
    funext u; ring
  rw [hfun, M_const_mul, norm_mul, Complex.norm_natCast]
  calc _ ≤ ((MeromorphicOn.divisor f univ ρ).toNat : ℝ) *
        ((Real.sqrt X + 4) / ‖(ρ : ℂ) * (ρ + 1)‖) :=
        mul_le_mul_of_nonneg_left (norm_M_cpow_div_le hX (hre ρ ρ.prop)) (Nat.cast_nonneg _)
    _ = _ := by ring

open Complex TauCeti Set in
/-- The gamma correction for odd characters is bounded by `2` on `u ≥ 1`. -/
private theorem norm_rieszGammaCorrection_one_two_le {u : ℝ} (hu1 : 1 ≤ u) :
    ‖rieszGammaCorrection 1 2 u‖ ≤ 2 := by
  have hzeta := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  rw [rieszGammaCorrection_def]
  refine (tsum_of_norm_bounded hzeta fun n ↦ ?_).trans ?_
  · have ht : (0 : ℝ) < 1 + 2 * n := by positivity
    have hpow : ‖((u : ℂ) ^ (-(((1 + 2 * (n : ℝ) : ℝ)) : ℂ)))‖ ≤ 1 := by
      rw [norm_cpow_eq_rpow_re_of_pos (by linarith)]
      exact Real.rpow_le_one_of_one_le_of_nonpos hu1 (by simp; linarith)
    have hden : ‖(((1 + 2 * (n : ℝ) : ℝ)) : ℂ) * ((((1 + 2 * (n : ℝ) : ℝ)) : ℂ) + 1)‖ =
        (1 + 2 * n) * (1 + 2 * n + 1) := by
      rw [norm_mul, show ((((1 + 2 * (n : ℝ) : ℝ)) : ℂ) + 1) =
          (((1 + 2 * (n : ℝ) + 1 : ℝ)) : ℂ) by push_cast; ring,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht.le,
        Real.norm_of_nonneg (by linarith)]
    rw [norm_div, norm_neg, hden, div_le_iff₀ (by positivity)]
    have hge : (1 : ℝ) ≤ 1 / (((n + 1 : ℕ) : ℝ)) ^ 2 * ((1 + 2 * n) * (1 + 2 * n + 1)) := by
      push_cast
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      nlinarith
    exact hpow.trans hge
  · have := Real.pi_lt_d2
    have := Real.pi_pos
    norm_num [Finset.sum_range_one]
    nlinarith

open Complex TauCeti TauCeti.LFunctions Set in
theorem norm_M_rieszZeroSide_le (hGRH : StripGRH) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (hodd : χ (-1) = -1)
    {X : ℝ} (hX : 2 ≤ X) :
    ‖M X (χ.rieszZeroSide hχ)‖ ≤
      (Real.sqrt X + 4) * ((4 / 3) * (Real.log q / 2 + 8)) + 16 := by
  classical
  have ho : χ.Odd := hodd
  have horig : ((meromorphicOrderAt χ.LFunction 0).untop₀ : ℂ) = 0 := by
    rw [χ.untop₀_meromorphicOrderAt_LFunction_zero hχ hne, χ.gammaPoleOffset_of_odd ho]
    norm_num
  have hsplit : ∀ u : ℝ, χ.rieszZeroSide hχ u =
      rieszZeroSeries (dirichletData χ hχ).entireCompletion u +
        (rieszGammaCorrection 1 2 u + logDerivFinitePart χ.LFunction 0) := by
    intro u
    rw [χ.rieszZeroSide_def hχ, χ.gammaPoleOffset_of_odd ho, horig]
    ring
  have hIcc : Icc (1 : ℝ) X ⊆ Ici 1 := fun u hu ↦ hu.1
  have hGc : ContinuousOn (rieszGammaCorrection 1 2) (Icc 1 X) :=
    (continuousOn_rieszGammaCorrection one_pos two_pos).mono hIcc
  have hGc' : ContinuousOn (fun u ↦ rieszGammaCorrection 1 2 u + logDerivFinitePart χ.LFunction 0)
      (Icc 1 X) := hGc.add continuousOn_const
  have hZc : ContinuousOn (rieszZeroSeries (dirichletData χ hχ).entireCompletion) (Icc 1 X) := by
    refine (((χ.continuousOn_rieszZeroSide hχ).mono hIcc).sub hGc').congr fun u _ ↦ ?_
    rw [Pi.sub_apply, hsplit u]
    ring
  have hM : M X (χ.rieszZeroSide hχ) =
      M X (rieszZeroSeries (dirichletData χ hχ).entireCompletion) +
        M X (rieszGammaCorrection 1 2) := by
    rw [show χ.rieszZeroSide hχ = fun u ↦ rieszZeroSeries (dirichletData χ hχ).entireCompletion u +
        (rieszGammaCorrection 1 2 u + logDerivFinitePart χ.LFunction 0) from funext hsplit,
      M_add hX hZc hGc', M_add hX hGc continuousOn_const, M_const hX, add_zero]
  obtain ⟨hsum, hle⟩ := zeroSum_le hGRH χ hχ hne hodd
  have hZ := norm_M_rieszZeroSeries_le hX
    (fun ρ hρ ↦ re_eq_half_of_mem_support hGRH χ hχ hne ρ hρ) hsum hle
  have hG : ‖M X (rieszGammaCorrection 1 2)‖ ≤ 8 * 2 :=
    norm_M_le hX hGc fun u hu ↦ norm_rieszGammaCorrection_one_two_le hu.1
  rw [hM]
  refine (norm_add_le _ _).trans ?_
  linarith

/-- `rieszZeroSide` is continuous on `[1, ∞)` (TauCeti `continuousOn_rieszZeroSide`). -/
theorem continuousOn_rieszZeroSide' {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) : ContinuousOn (χ.rieszZeroSide hχ) (Set.Ici 1) :=
  χ.continuousOn_rieszZeroSide hχ

end Idoneal.Analytic
