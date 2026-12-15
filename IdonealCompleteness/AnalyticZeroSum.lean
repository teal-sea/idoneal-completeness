module

public import TauCeti.NumberTheory.DirichletCharacter.Primitive.Riesz.ExplicitFormula
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Hadamard
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Zeros
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Basic
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.Completed.LogDeriv
public import TauCeti.NumberTheory.LSeries.RiemannZeta.Bounds

/-!
# The GRH zero sum `∑ m_ρ / ‖ρ (ρ + 1)‖`

Under strip GRH every zero `ρ` of the entire completion `F` of an odd primitive nonprincipal
character has `Re ρ = 1/2`, so `1/‖ρ(ρ+1)‖ ≤ (4/3) / (1 + γ²) = (4/3) Re 1/(3/2 - ρ)`. The Hadamard
identity `DirichletCharacter.re_logDeriv_LFunction_add_eq_tsum` at `s = 3/2` gives
`∑ m_ρ Re 1/(3/2 - ρ) = Re L'/L(3/2) + ½ log q + Re γ'/γ(3/2) ≤ ½ log q + 8`.
-/

@[expose] public section

open TauCeti.LFunctions

namespace Idoneal.Analytic

/-- Strip GRH for primitive Dirichlet characters, exactly the hypothesis of the frozen theorem. -/
def StripGRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2

/-- Every zero of the entire completion lies on the critical line. -/
theorem re_eq_half_of_mem_support (hGRH : StripGRH) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    (ρ : ℂ) (hρ : ρ ∈ (MeromorphicOn.divisor (dirichletData χ hχ).entireCompletion Set.univ).support) :
    ρ.re = 1 / 2 := by
  have hne0 : MeromorphicOn.divisor (dirichletData χ hχ).entireCompletion Set.univ ρ ≠ 0 := hρ
  have hz : (dirichletData χ hχ).entireCompletion ρ = 0 :=
    ((dirichletData_hasMeromorphicContinuation χ hχ).analyticAt_entireCompletion ρ
      ).apply_eq_zero_of_divisor_ne_zero hne0
  have hI := re_mem_Ioo_of_dirichletData_entireCompletion_eq_zero χ hχ hz
  have hL : χ.LFunction ρ = 0 := (dirichletData_entireCompletion_eq_zero_iff χ hχ hI.1).mp hz
  exact hGRH q χ hχ ρ hI.1 hI.2 hL

/-- `log y ≤ y / e` for `0 < y`. -/
theorem log_le_div_exp_one {y : ℝ} (hy : 0 < y) : Real.log y ≤ y / Real.exp 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy (Real.exp_pos 1))
  rw [Real.log_div hy.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  linarith

open ArithmeticFunction LSeries in
open scoped LSeries.notation in
/-- Explicit bound `‖L'/L(3/2, χ)‖ ≤ (4/e) (ζ(5/4) - 1) < 16/e < 5.9`. -/
theorem norm_logDeriv_LFunction_three_halves_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    ‖logDeriv χ.LFunction (((3 / 2 : ℝ)) : ℂ)‖ ≤ 5.9 := by
  set s : ℂ := ((3 / 2 : ℝ) : ℂ) with hs_def
  have hsre : s.re = 3 / 2 := by simp [s]
  have hs1 : 1 < s.re := by rw [hsre]; norm_num
  set T : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ (5 / 4 : ℝ) with hT_def
  have hTs : HasSum (fun n : ℕ ↦ 1 / (n : ℝ) ^ (5 / 4 : ℝ)) T :=
    (Real.summable_one_div_nat_rpow.mpr (by norm_num)).hasSum
  have hT5 : T < 5 := by
    have hz := TauCeti.riemannZeta_re_lt_one_add_one_div_sub_one (σ := 5 / 4)
      (by norm_num) (by norm_num)
    have hre : (1 : ℝ) < (((5 / 4 : ℝ)) : ℂ).re := by simp; norm_num
    rw [zeta_eq_tsum_one_div_nat_cpow hre] at hz
    have hc : (∑' n : ℕ, 1 / (n : ℂ) ^ (((5 / 4 : ℝ)) : ℂ)) = ((T : ℝ) : ℂ) := by
      rw [hT_def, Complex.ofReal_tsum]
      congr 1
      funext n
      simp only [one_div]
      rw [Complex.ofReal_inv, Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast]
    rw [hc, Complex.ofReal_re] at hz
    linarith [hz, show (1 : ℝ) + 1 / (5 / 4 - 1) = 5 by norm_num]
  set c : ℝ := 4 / Real.exp 1 with hc_def
  have hc0 : 0 < c := div_pos (by norm_num) (Real.exp_pos 1)
  have hc1 : c < 1.475 := by
    rw [hc_def, div_lt_iff₀ (Real.exp_pos 1)]
    linarith [Real.exp_one_gt_d9]
  have hg : HasSum (fun n : ℕ ↦ c * (1 / (n : ℝ) ^ (5 / 4 : ℝ)) - if n = 1 then c else 0)
      (c * T - c) :=
    (hTs.mul_left c).sub (hasSum_ite_eq 1 c)
  have hbound : ∀ n : ℕ, ‖term (↗χ * ↗Λ) s n‖ ≤
      c * (1 / (n : ℝ) ^ (5 / 4 : ℝ)) - if n = 1 then c else 0 := by
    intro n
    rw [χ.norm_term_twist_vonMangoldt n, hsre]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    rcases eq_or_ne n 1 with rfl | hn1
    · simp
    simp only [hn1, ↓reduceIte, sub_zero]
    have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hΛ : Λ n ≤ c * (n : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 := vonMangoldt_le_log (n := n)
      have h2 := log_le_div_exp_one (Real.rpow_pos_of_pos hnpos (1 / 4 : ℝ))
      rw [Real.log_rpow hnpos] at h2
      have h3 : c * (n : ℝ) ^ (1 / 4 : ℝ) = 4 * ((n : ℝ) ^ (1 / 4 : ℝ) / Real.exp 1) := by
        rw [hc_def]; ring
      linarith
    have hχn : ‖χ n‖ ≤ 1 := χ.norm_le_one n
    have hpow : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (5 / 4 : ℝ) := by
      rw [← Real.rpow_add hnpos]; norm_num
    have ha : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hnpos _
    have hb : 0 < (n : ℝ) ^ (5 / 4 : ℝ) := Real.rpow_pos_of_pos hnpos _
    have hΛ0 : 0 ≤ Λ n := vonMangoldt_nonneg
    rw [hpow, div_le_iff₀ (mul_pos ha hb)]
    have : c * (1 / (n : ℝ) ^ (5 / 4 : ℝ)) * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (5 / 4 : ℝ)) =
        c * (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [mul_comm ((n : ℝ) ^ (1 / 4 : ℝ)), ← mul_assoc, mul_assoc c, one_div_mul_cancel hb.ne',
        mul_one]
    rw [this]
    nlinarith [norm_nonneg (χ n)]
  rw [χ.logDeriv_LFunction_eq_neg_LSeries hs1, norm_neg, LSeries]
  have := tsum_of_norm_bounded hg hbound
  have h4 : c * (T - 1) < c * 4 := mul_lt_mul_of_pos_left (by linarith) hc0
  nlinarith

/-- The GRH zero sum is summable and bounded by `(4/3)(½ log q + 8)`. -/
theorem zeroSum_le (hGRH : StripGRH) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (hodd : χ (-1) = -1) :
    Summable (fun ρ : (MeromorphicOn.divisor (dirichletData χ hχ).entireCompletion Set.univ).support ↦
        ((MeromorphicOn.divisor (dirichletData χ hχ).entireCompletion Set.univ ρ).toNat : ℝ) /
          ‖(ρ : ℂ) * (ρ + 1)‖) ∧
      ∑' ρ : (MeromorphicOn.divisor (dirichletData χ hχ).entireCompletion Set.univ).support,
        ((MeromorphicOn.divisor (dirichletData χ hχ).entireCompletion Set.univ ρ).toNat : ℝ) /
          ‖(ρ : ℂ) * (ρ + 1)‖ ≤ (4 / 3) * (Real.log q / 2 + 8) := by
  set D := MeromorphicOn.divisor (dirichletData χ hχ).entireCompletion Set.univ with hD
  set s : ℂ := ((3 / 2 : ℝ) : ℂ) with hs_def
  have hsre : s.re = 3 / 2 := by simp [s]
  have hs1 : 1 ≤ s.re := by rw [hsre]; norm_num
  have hpt : ∀ ρ : D.support, 1 / ‖(ρ : ℂ) * (ρ + 1)‖ ≤ (4 / 3) * (1 / (s - ρ)).re := by
    intro ρ
    have hre : (ρ : ℂ).re = 1 / 2 := re_eq_half_of_mem_support hGRH χ hχ hne ρ ρ.2
    set z : ℂ := (ρ : ℂ)
    set γ : ℝ := z.im
    have h1 : (1 / (s - z)).re = 1 / (1 + γ ^ 2) := by
      rw [one_div, Complex.inv_re, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, hsre, hre]
      simp [s, γ]
      ring
    have hsq : ‖z * (z + 1)‖ ^ 2 = (1 / 4 + γ ^ 2) * (9 / 4 + γ ^ 2) := by
      rw [norm_mul, mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
        Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, hre]
      ring
    have hpos : 0 < (3 / 4 : ℝ) * (1 + γ ^ 2) := by positivity
    have h2 : (3 / 4 : ℝ) * (1 + γ ^ 2) ≤ ‖z * (z + 1)‖ := by
      have hn := norm_nonneg (z * (z + 1))
      nlinarith [sq_nonneg γ, sq_nonneg (‖z * (z + 1)‖ - (3 / 4 : ℝ) * (1 + γ ^ 2)),
        sq_nonneg (‖z * (z + 1)‖ + (3 / 4 : ℝ) * (1 + γ ^ 2))]
    calc 1 / ‖z * (z + 1)‖ ≤ 1 / ((3 / 4 : ℝ) * (1 + γ ^ 2)) :=
          one_div_le_one_div_of_le hpos h2
      _ = (4 / 3) * (1 / (s - z)).re := by
          rw [h1]; field_simp
  have hle : ∀ ρ : D.support, ((D ρ).toNat : ℝ) / ‖(ρ : ℂ) * (ρ + 1)‖ ≤
      (4 / 3) * (((D ρ).toNat : ℝ) * (1 / (s - ρ)).re) := by
    intro ρ
    have hm : (0 : ℝ) ≤ ((D ρ).toNat : ℝ) := Nat.cast_nonneg _
    rw [div_eq_mul_one_div]
    nlinarith [hpt ρ]
  have hnn : ∀ ρ : D.support, 0 ≤ ((D ρ).toNat : ℝ) / ‖(ρ : ℂ) * (ρ + 1)‖ := fun ρ ↦ by
    positivity
  have hsum0 := summable_divisor_dirichletData_entireCompletion_mul_re_one_div_sub χ hχ s
  have hsum1 := hsum0.mul_left (4 / 3)
  have hS : Summable (fun ρ : D.support ↦ ((D ρ).toNat : ℝ) / ‖(ρ : ℂ) * (ρ + 1)‖) :=
    Summable.of_nonneg_of_le hnn hle hsum1
  refine ⟨hS, ?_⟩
  have hL0 : χ.LFunction s ≠ 0 := χ.LFunction_ne_zero_of_one_le_re (.inl hne) hs1
  have hid := DirichletCharacter.tsum_divisor_mul_re_one_div_sub_eq_re_logDeriv_LFunction_add
    χ hχ hne (s := s) (by linarith) hL0
  have hL : (logDeriv χ.LFunction s).re ≤ 5.9 :=
    (Complex.re_le_norm _).trans (norm_logDeriv_LFunction_three_halves_le χ)
  have hγ : (logDeriv χ.gammaFactor s).re ≤ TauCeti.gammaLogDerivBound :=
    (Complex.re_le_norm _).trans
      (χ.norm_logDeriv_gammaFactor_ofReal_le (σ := 3 / 2) ⟨by norm_num, by norm_num⟩)
  have hπ : Real.log Real.pi < 1.16 := by
    refine (log_le_div_exp_one Real.pi_pos).trans_lt ?_
    rw [div_lt_iff₀ (Real.exp_pos 1)]
    nlinarith [Real.exp_one_gt_d9, Real.pi_lt_d2]
  have hC : TauCeti.gammaLogDerivBound ≤ 1.58 := by
    rw [TauCeti.gammaLogDerivBound_eq]; linarith
  calc ∑' ρ : D.support, ((D ρ).toNat : ℝ) / ‖(ρ : ℂ) * (ρ + 1)‖
      ≤ ∑' ρ : D.support, (4 / 3) * (((D ρ).toNat : ℝ) * (1 / (s - ρ)).re) :=
        hS.tsum_le_tsum hle hsum1
    _ = (4 / 3) * ∑' ρ : D.support, ((D ρ).toNat : ℝ) * (1 / (s - ρ)).re := tsum_mul_left
    _ ≤ (4 / 3) * (Real.log q / 2 + 8) := by
        rw [hid]; linarith

end Idoneal.Analytic
