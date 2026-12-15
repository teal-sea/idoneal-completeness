module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.Basic

/-!
# The Cesàro operator `M_X` used in the analytic part

`T X f = f X - (2 / X) ∫_1^X f`, and
`M X f = T X f - 2 (1 - 1/X) T 2 f + (1 - 2/X) f 1`.

`M X` kills constants and `u ↦ u` identically, turns TauCeti's first Riesz sum
`∑_{m ≤ u} a m (u/m - 1)` into the Cesàro sum `∑_{m ≤ X} a m (1 - m/X)`, and turns the zero
term `u ^ ρ / (ρ (1 - ρ))` into `-(X^ρ - 2(1 - 1/X) 2^ρ + (1 - 2/X)) / (ρ (ρ + 1))`.
-/

@[expose] public section

open MeasureTheory Set

namespace Idoneal.Analytic

/-- `T X f = f X - (2 / X) ∫_1^X f`. -/
noncomputable def T (X : ℝ) (f : ℝ → ℂ) : ℂ :=
  f X - ((2 / X : ℝ) : ℂ) * ∫ u in (1 : ℝ)..X, f u

/-- `M X f = T X f - 2 (1 - 1/X) T 2 f + (1 - 2/X) f 1`. -/
noncomputable def M (X : ℝ) (f : ℝ → ℂ) : ℂ :=
  T X f - ((2 * (1 - 1 / X) : ℝ) : ℂ) * T 2 f + ((1 - 2 / X : ℝ) : ℂ) * f 1

private lemma ii {X Y : ℝ} {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 1 X)) (h1 : 1 ≤ Y)
    (hY : Y ≤ X) : IntervalIntegrable f volume 1 Y := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le h1]
  exact hf.mono (Icc_subset_Icc le_rfl hY)

theorem M_congr {X : ℝ} (hX : 2 ≤ X) {f g : ℝ → ℂ} (h : ∀ u ∈ Icc (1 : ℝ) X, f u = g u) :
    M X f = M X g := by
  have h1 : f 1 = g 1 := h 1 ⟨le_rfl, by linarith⟩
  have h2 : f 2 = g 2 := h 2 ⟨by norm_num, hX⟩
  have hXX : f X = g X := h X ⟨by linarith, le_rfl⟩
  have i1 : ∫ u in (1:ℝ)..X, f u = ∫ u in (1:ℝ)..X, g u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by linarith)] at hu
    exact h u hu
  have i2 : ∫ u in (1:ℝ)..2, f u = ∫ u in (1:ℝ)..2, g u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by norm_num)] at hu
    exact h u ⟨hu.1, hu.2.trans hX⟩
  unfold M T
  rw [h1, h2, hXX, i1, i2]

theorem M_add {X : ℝ} (hX : 2 ≤ X) {f g : ℝ → ℂ} (hf : ContinuousOn f (Icc 1 X))
    (hg : ContinuousOn g (Icc 1 X)) : M X (fun u ↦ f u + g u) = M X f + M X g := by
  have hX1 : (1:ℝ) ≤ X := by linarith
  unfold M T
  rw [intervalIntegral.integral_add (ii hf hX1 le_rfl) (ii hg hX1 le_rfl),
    intervalIntegral.integral_add (ii hf (by norm_num) hX) (ii hg (by norm_num) hX)]
  ring

theorem M_const_mul (X : ℝ) (c : ℂ) (f : ℝ → ℂ) : M X (fun u ↦ c * f u) = c * M X f := by
  unfold M T
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

theorem M_const {X : ℝ} (hX : 2 ≤ X) (c : ℂ) : M X (fun _ ↦ c) = 0 := by
  have hX0 : (X : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; linarith
  unfold M T
  simp only [intervalIntegral.integral_const, Complex.real_smul]
  push_cast
  field_simp
  ring

private lemma integral_ofReal_id (a b : ℝ) :
    ∫ u in a..b, (u : ℂ) = (((b ^ 2 - a ^ 2) / 2 : ℝ) : ℂ) := by
  rw [intervalIntegral.integral_ofReal, integral_id]

theorem M_id_mul {X : ℝ} (hX : 2 ≤ X) (c : ℂ) : M X (fun u ↦ (u : ℂ) * c) = 0 := by
  have hX0 : (X : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; linarith
  unfold M T
  simp only [intervalIntegral.integral_mul_const, integral_ofReal_id]
  push_cast
  field_simp
  ring

private lemma M_cpow {X : ℝ} (hX : 2 ≤ X) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    M X (fun u ↦ (u : ℂ) ^ ρ) =
      (ρ - 1) / (ρ + 1) * ((X : ℂ) ^ ρ - ((2 * (1 - 1 / X) : ℝ) : ℂ) * (2 : ℂ) ^ ρ +
        ((1 - 2 / X : ℝ) : ℂ)) := by
  have hX0 : (X : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; linarith
  have hρ1 : ρ + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hre : -1 < ρ.re := by rw [hρ]; norm_num
  unfold M T
  rw [integral_cpow (Or.inl hre), integral_cpow (Or.inl hre)]
  push_cast
  rw [Complex.cpow_add _ _ hX0, Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0)]
  simp only [Complex.one_cpow, Complex.cpow_one]
  field_simp
  ring

/-- Exact value on a zero term. -/
theorem M_cpow_div {X : ℝ} (hX : 2 ≤ X) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    M X (fun u ↦ (u : ℂ) ^ ρ / (ρ * (1 - ρ))) =
      -(((X : ℂ) ^ ρ - ((2 * (1 - 1 / X) : ℝ) : ℂ) * (2 : ℂ) ^ ρ + ((1 - 2 / X : ℝ) : ℂ)) /
        (ρ * (ρ + 1))) := by
  have hρ0 : ρ ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hρ1 : ρ + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hρ2 : 1 - ρ ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have e : (fun u : ℝ ↦ (u : ℂ) ^ ρ / (ρ * (1 - ρ))) =
      fun u : ℝ ↦ (ρ * (1 - ρ))⁻¹ * (u : ℂ) ^ ρ := by
    funext u; rw [div_eq_inv_mul]
  rw [e, M_const_mul, M_cpow hX hρ]
  have hρ3 : ρ - 1 = -(1 - ρ) := by ring
  rw [hρ3]
  field_simp

private lemma norm_coef1 {X : ℝ} (hX : 2 ≤ X) : ‖(((2 * (1 - 1 / X) : ℝ)) : ℂ)‖ ≤ 2 := by
  have hX0 : (0:ℝ) < X := by linarith
  have a : 0 < 1 / X := by positivity
  have b : 1 / X ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hX
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

private lemma norm_coef2 {X : ℝ} (hX : 2 ≤ X) : ‖((1 - 2 / X : ℝ) : ℂ)‖ ≤ 1 := by
  have hX0 : (0:ℝ) < X := by linarith
  have a : 0 < 1 / X := by positivity
  have b : 1 / X ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hX
  have e : 2 / X = 2 * (1 / X) := by ring
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le, e]
  constructor <;> linarith

theorem norm_M_cpow_div_le {X : ℝ} (hX : 2 ≤ X) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    ‖M X (fun u ↦ (u : ℂ) ^ ρ / (ρ * (1 - ρ)))‖ ≤ (Real.sqrt X + 4) / ‖ρ * (ρ + 1)‖ := by
  rw [M_cpow_div hX hρ, norm_neg, norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  have hX0 : (0:ℝ) < X := by linarith
  have e1 : ‖(X : ℂ) ^ ρ‖ = Real.sqrt X := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hX0, hρ, Real.sqrt_eq_rpow]
  have e2 : ‖(2 : ℂ) ^ ρ‖ = Real.sqrt 2 := by
    have := Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ) < 2) ρ
    push_cast at this
    rw [this, hρ, Real.sqrt_eq_rpow]
  have s2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have s0 := Real.sqrt_nonneg 2
  have n1 := norm_coef1 hX
  have n2 := norm_coef2 hX
  have m1 := mul_le_mul_of_nonneg_right n1 s0
  calc _ ≤ ‖(X : ℂ) ^ ρ‖ + ‖((2 * (1 - 1 / X) : ℝ) : ℂ)‖ * ‖(2 : ℂ) ^ ρ‖ +
        ‖((1 - 2 / X : ℝ) : ℂ)‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [← norm_mul]
        gcongr
        exact norm_sub_le _ _
    _ ≤ _ := by rw [e1, e2]; linarith

private lemma norm_T_le {Y : ℝ} (hY : 1 ≤ Y) {f : ℝ → ℂ} {B : ℝ}
    (hB : ∀ u ∈ Icc (1 : ℝ) Y, ‖f u‖ ≤ B) : ‖T Y f‖ ≤ B + 2 / Y * (B * (Y - 1)) := by
  have hY0 : (0:ℝ) < Y := by linarith
  have iY : ‖∫ u in (1:ℝ)..Y, f u‖ ≤ B * |Y - 1| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    rw [uIoc_of_le hY] at hu
    exact hB u ⟨hu.1.le, hu.2⟩
  rw [abs_of_nonneg (by linarith)] at iY
  unfold T
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) < 2 / Y)]
  have := mul_le_mul_of_nonneg_left iY (by positivity : (0:ℝ) ≤ 2 / Y)
  linarith [hB Y ⟨hY, le_rfl⟩]

/-- A uniform bound on `[1, X]` bounds `M X`. -/
theorem norm_M_le {X : ℝ} (hX : 2 ≤ X) {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 1 X)) {B : ℝ}
    (hB : ∀ u ∈ Icc (1 : ℝ) X, ‖f u‖ ≤ B) : ‖M X f‖ ≤ 8 * B := by
  have hX1 : (1:ℝ) ≤ X := by linarith
  have hX0 : (0:ℝ) < X := by linarith
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 1 ⟨le_rfl, hX1⟩)
  have TX := norm_T_le hX1 hB
  have TX' : 2 / X * (B * (X - 1)) ≤ 2 * B := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hX0]; nlinarith
  have T2 := norm_T_le (Y := 2) (by norm_num) (fun u hu ↦ hB u ⟨hu.1, hu.2.trans hX⟩)
  norm_num at T2
  have f1 := hB 1 ⟨le_rfl, hX1⟩
  have m1 := mul_le_mul (norm_coef1 hX) T2 (norm_nonneg _) (by norm_num)
  have m2 := mul_le_mul (norm_coef2 hX) f1 (norm_nonneg _) (by norm_num)
  unfold M
  have s1 := norm_add_le (T X f - ((2 * (1 - 1 / X) : ℝ) : ℂ) * T 2 f) (((1 - 2 / X : ℝ) : ℂ) * f 1)
  have s2 := norm_sub_le (T X f) (((2 * (1 - 1 / X) : ℝ) : ℂ) * T 2 f)
  rw [norm_mul] at s1 s2
  linarith

/-- `M X` commutes with a dominated `tsum` of continuous functions. -/
theorem M_tsum {X : ℝ} (hX : 2 ≤ X) {ι : Type*} [Countable ι] {F : ι → ℝ → ℂ}
    (hF : ∀ i, ContinuousOn (F i) (Icc 1 X)) {b : ι → ℝ} (hb : Summable b)
    (hFb : ∀ i, ∀ u ∈ Icc (1 : ℝ) X, ‖F i u‖ ≤ b i) :
    M X (fun u ↦ ∑' i, F i u) = ∑' i, M X (F i) := by
  have hX1 : (1:ℝ) ≤ X := by linarith
  have hpt : ∀ u ∈ Icc (1 : ℝ) X, HasSum (fun i ↦ F i u) (∑' i, F i u) := fun u hu ↦
    (hb.of_norm_bounded (fun i ↦ hFb i u hu)).hasSum
  have hint : ∀ Y, 1 ≤ Y → Y ≤ X →
      HasSum (fun i ↦ ∫ u in (1:ℝ)..Y, F i u) (∫ u in (1:ℝ)..Y, ∑' i, F i u) := by
    intro Y h1 hY
    have hsub : uIoc (1:ℝ) Y ⊆ Icc 1 X := by
      rw [uIoc_of_le h1]; exact fun u hu ↦ ⟨hu.1.le, hu.2.trans hY⟩
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun i _ ↦ b i)
    · intro i
      exact ((hF i).mono hsub).aestronglyMeasurable measurableSet_uIoc
    · intro i
      exact ae_of_all _ (fun u hu ↦ hFb i u (hsub hu))
    · exact ae_of_all _ (fun _ _ ↦ hb)
    · exact intervalIntegrable_const
    · exact ae_of_all _ (fun u hu ↦ hpt u (hsub hu))
  have hT : ∀ Y, 1 ≤ Y → Y ≤ X →
      HasSum (fun i ↦ T Y (F i)) (T Y (fun u ↦ ∑' i, F i u)) := by
    intro Y h1 hY
    unfold T
    exact (hpt Y ⟨h1, hY⟩).sub ((hint Y h1 hY).mul_left _)
  have h := ((hT X hX1 le_rfl).sub ((hT 2 (by norm_num) hX).mul_left
    (((2 * (1 - 1 / X) : ℝ) : ℂ)))).add ((hpt 1 ⟨le_rfl, hX1⟩).mul_left ((1 - 2 / X : ℝ) : ℂ))
  unfold M
  exact h.tsum_eq.symm

private lemma M_finset_sum {X : ℝ} (hX : 2 ≤ X) {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℂ}
    (hF : ∀ i ∈ s, ContinuousOn (F i) (Icc 1 X)) :
    M X (fun u ↦ ∑ i ∈ s, F i u) = ∑ i ∈ s, M X (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact M_const hX 0
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    rw [M_add hX (hF j (Finset.mem_insert_self _ _))
      (continuousOn_finsetSum _ (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))]

private lemma rs_eq (a : ℕ → ℂ) {N : ℕ} {u : ℝ} (hu : u ∈ Icc (1 : ℝ) N) :
    TauCeti.rieszSum a u = ∑ m ∈ Finset.Icc 1 N, a m * ((max (u / m - 1) 0 : ℝ) : ℂ) := by
  have hu0 : (0:ℝ) ≤ u := by linarith [hu.1]
  have hfl : ⌊u⌋₊ ≤ N := Nat.floor_le_of_le hu.2
  have hsub : Finset.Icc 1 ⌊u⌋₊ ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc le_rfl hfl
  rw [TauCeti.rieszSum_def]
  calc _ = ∑ m ∈ Finset.Icc 1 ⌊u⌋₊, a m * ((max (u / m - 1) 0 : ℝ) : ℂ) := by
        apply Finset.sum_congr rfl
        intro m hm
        rw [Finset.mem_Icc] at hm
        have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm.1
        have hmu : (m:ℝ) ≤ u := (Nat.le_floor_iff hu0).1 hm.2
        rw [max_eq_left]
        · push_cast; ring
        · rw [sub_nonneg, le_div_iff₀ (by linarith)]; linarith
    _ = _ := by
        apply Finset.sum_subset hsub
        intro m hm hm'
        rw [Finset.mem_Icc] at hm hm'
        have : ⌊u⌋₊ < m := by omega
        have hmu : u < m := (Nat.floor_lt hu0).1 this
        have hm0 : (0:ℝ) < m := by linarith [hu.1]
        rw [max_eq_right]
        · simp
        · rw [sub_nonpos, div_le_one hm0]; linarith

private lemma int_g0 {m Y : ℝ} (hY : 1 ≤ Y) (hYm : Y ≤ m) :
    ∫ u in (1:ℝ)..Y, max (u / m - 1) 0 = 0 := by
  have hm0 : 0 < m := by linarith
  rw [intervalIntegral.integral_congr (g := fun _ ↦ (0:ℝ)) ?_]
  · simp
  intro u hu
  rw [uIcc_of_le hY] at hu
  apply max_eq_right
  rw [sub_nonpos, div_le_one hm0]; exact hu.2.trans hYm

private lemma int_g {m N : ℝ} (hm : 1 ≤ m) (hmN : m ≤ N) :
    ∫ u in (1:ℝ)..N, max (u / m - 1) 0 = (N - m) ^ 2 / (2 * m) := by
  have hm0 : 0 < m := by linarith
  have hc : Continuous (fun u : ℝ ↦ max (u / m - 1) 0) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := m) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), int_g0 hm le_rfl]
  have e2 : ∫ u in m..N, max (u / m - 1) 0 = ∫ u in m..N, (u / m - 1) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hmN] at hu
    apply max_eq_left
    rw [sub_nonneg, le_div_iff₀ hm0]; linarith [hu.1]
  rw [e2, intervalIntegral.integral_sub ((by fun_prop : Continuous fun u : ℝ ↦ u / m).intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_div, integral_id,
    intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  ring

private lemma M_g {N m : ℕ} (hm : 2 ≤ m) (hmN : m ≤ N) :
    M N (fun u ↦ ((max (u / m - 1) 0 : ℝ) : ℂ)) = 1 - (m : ℂ) / N := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hmN' : (m:ℝ) ≤ N := by exact_mod_cast hmN
  have hm0 : (0:ℝ) < m := by linarith
  have hN0 : (0:ℝ) < N := by linarith
  have a1 : max ((N:ℝ) / m - 1) 0 = N / m - 1 := by
    apply max_eq_left; rw [sub_nonneg, le_div_iff₀ hm0]; linarith
  have a2 : max ((2:ℝ) / m - 1) 0 = 0 := by
    apply max_eq_right; rw [sub_nonpos, div_le_one hm0]; linarith
  have a3 : max ((1:ℝ) / m - 1) 0 = 0 := by
    apply max_eq_right; rw [sub_nonpos, div_le_one hm0]; linarith
  simp only [M, T, intervalIntegral.integral_ofReal]
  rw [int_g (by linarith) hmN', int_g0 (by norm_num) hm', a1, a2, a3]
  have hm0' : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  have hN0' : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
  push_cast
  field_simp
  ring

/-- `M N` turns the first Riesz sum into the Cesàro sum. -/
theorem M_rieszSum {N : ℕ} (hN : 2 ≤ N) (a : ℕ → ℂ) (ha : a 1 = 0) :
    M N (TauCeti.rieszSum a) = ∑ m ∈ Finset.Icc 1 N, a m * (1 - (m : ℂ) / N) := by
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  rw [M_congr hN' (g := fun u ↦ ∑ m ∈ Finset.Icc 1 N, a m * ((max (u / m - 1) 0 : ℝ) : ℂ))
    (fun u hu ↦ rs_eq a hu)]
  rw [M_finset_sum hN' _ (fun m _ ↦ Continuous.continuousOn (by fun_prop))]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.mem_Icc] at hm
  rw [M_const_mul]
  rcases Nat.lt_or_ge m 2 with h | h
  · have : m = 1 := by omega
    subst this
    rw [ha, zero_mul, zero_mul]
  · rw [M_g h hm.2]

end Idoneal.Analytic
