module

public import Mathlib.NumberTheory.Chebyshev

/-!
# Prime side of the analytic part: a lower bound for the Cesàro sum of `-χ Λ`

If `c p = -1` at every odd prime `p ≤ N` not dividing `n`, and `|c m| ≤ 1`, then
`-∑_{m ≤ N} c m Λ(m) (1 - m/N)` is at least about `(log 2 / 2) N`. Only Mathlib's
`Chebyshev.psi_ge` and `Chebyshev.psi_sub_theta_le` are used; no prime tables.
-/

@[expose] public section

open ArithmeticFunction

namespace Idoneal.Analytic

/-- `∑_{m ≤ N} Λ m (N - m) = ∑_{k < N} ∑_{m ≤ k} Λ m`. -/
lemma sum_vonMangoldt_mul_sub (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, Λ m * ((N : ℝ) - m) =
      ∑ k ∈ Finset.range N, ∑ m ∈ Finset.Icc 1 k, Λ m := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih, Finset.sum_Icc_succ_top (by omega)]
    push_cast
    simp only [sub_self, mul_zero, add_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring

lemma sum_Icc_vonMangoldt_eq_psi (k : ℕ) :
    ∑ m ∈ Finset.Icc 1 k, Λ m = Chebyshev.psi k := by
  rw [Chebyshev.psi, Nat.floor_natCast]
  have : Finset.Icc 1 k = Finset.Ioc 0 k := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [this]

lemma sum_range_cast (N : ℕ) : ∑ k ∈ Finset.range N, (k : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Main term: `∑_{m ≤ N} Λ m (1 - m/N) ≥ log 2 (N-1)/2 - log N`. -/
lemma main_term_lower {N : ℕ} (hN : 1 ≤ N) :
    Real.log 2 * ((N : ℝ) - 1) / 2 - Real.log N ≤
      ∑ m ∈ Finset.Icc 1 N, Λ m * (1 - (m : ℝ) / N) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : ∑ m ∈ Finset.Icc 1 N, Λ m * (1 - (m : ℝ) / N) =
      (∑ m ∈ Finset.Icc 1 N, Λ m * ((N : ℝ) - m)) / N := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => ?_
    field_simp
  have h2 : ∑ k ∈ Finset.range N, ((k : ℝ) * Real.log 2 - Real.log N) ≤
      ∑ k ∈ Finset.range N, ∑ m ∈ Finset.Icc 1 k, Λ m := by
    refine Finset.sum_le_sum fun k hk => ?_
    rw [sum_Icc_vonMangoldt_eq_psi]
    have hk' : (k : ℝ) + 1 ≤ N := by
      have := Finset.mem_range.mp hk
      exact_mod_cast this
    have := Chebyshev.psi_ge k
    have : Real.log ((k : ℝ) + 1) ≤ Real.log N :=
      Real.log_le_log (by positivity) hk'
    linarith
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_range_cast, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at h2
  rw [h1, sum_vonMangoldt_mul_sub, le_div_iff₀ hNpos]
  nlinarith

/-- Chebyshev bound at a root: `ψ(N^{1/k}) ≤ log 4 · N^{1/k} + 2 N^{1/4} (log N)/k` for `k ≥ 2`. -/
lemma psi_rpow_inv_le {N : ℕ} (hN : 1 ≤ N) (k : ℝ) (hk : 2 ≤ k) :
    Chebyshev.psi ((N : ℝ) ^ ((1 : ℝ) / k)) ≤
      Real.log 4 * (N : ℝ) ^ ((1 : ℝ) / k) + 2 * (N : ℝ) ^ ((1 : ℝ) / 4) * (Real.log N / k) := by
  have hx : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx0 : (0 : ℝ) ≤ N := by linarith
  have hkpos : (0 : ℝ) < k := by linarith
  have hy : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / k) := Real.one_le_rpow hx (by positivity)
  have h1 := Chebyshev.psi_le hy
  have hsq : Real.sqrt ((N : ℝ) ^ ((1 : ℝ) / k)) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0]
    apply Real.rpow_le_rpow_of_exponent_le hx
    rw [div_mul_eq_mul_div, one_mul, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hlog : Real.log ((N : ℝ) ^ ((1 : ℝ) / k)) = Real.log N / k := by
    rw [Real.log_rpow (by linarith)]; ring
  have hlogN : 0 ≤ Real.log N / k := div_nonneg (Real.log_nonneg hx) hkpos.le
  rw [hlog] at h1
  have : 2 * Real.sqrt ((N : ℝ) ^ ((1 : ℝ) / k)) * (Real.log N / k) ≤
      2 * (N : ℝ) ^ ((1 : ℝ) / 4) * (Real.log N / k) := by gcongr
  linarith

theorem prime_side_lower {n N : ℕ} (hN : 2 ≤ N) (hn : 0 < n) (c : ℕ → ℝ)
    (hc : ∀ m, |c m| ≤ 1)
    (hgood : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ N → ¬ p ∣ n → c p = -1) :
    Real.log 2 * ((N : ℝ) - 1) / 2 - Real.log N
        - 2 * (Real.log 4 * ((N : ℝ) ^ ((1 : ℝ) / 2) + (N : ℝ) ^ ((1 : ℝ) / 3)
          + (N : ℝ) ^ ((1 : ℝ) / 5)) + 3 * (N : ℝ) ^ ((1 : ℝ) / 4) * Real.log N)
        - 2 * Real.log 2 - 2 * Real.log n ≤
      -∑ m ∈ Finset.Icc 1 N, c m * Λ m * (1 - (m : ℝ) / N) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  -- pointwise bound
  have hpt : ∀ m ∈ Finset.Icc 1 N,
      Λ m * (1 - (m : ℝ) / N) - 2 * ((if m.Prime then 0 else Λ m) +
        (if m = 2 then Λ m else 0) + (if m ∣ n then Λ m else 0)) ≤
      -(c m * Λ m * (1 - (m : ℝ) / N)) := by
    intro m hm
    obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
    have hL : 0 ≤ Λ m := vonMangoldt_nonneg
    have hw0 : 0 ≤ 1 - (m : ℝ) / N := by
      rw [sub_nonneg, div_le_one hNpos]; exact_mod_cast hmN
    have hw1 : 1 - (m : ℝ) / N ≤ 1 := by
      have : 0 ≤ (m : ℝ) / N := by positivity
      linarith
    have hcm := abs_le.mp (hc m)
    have hbase : -(Λ m * (1 - (m : ℝ) / N)) ≤ -(c m * Λ m * (1 - (m : ℝ) / N)) := by
      have : c m * (Λ m * (1 - (m : ℝ) / N)) ≤ 1 * (Λ m * (1 - (m : ℝ) / N)) :=
        mul_le_mul_of_nonneg_right hcm.2 (mul_nonneg hL hw0)
      nlinarith
    have hLw : Λ m * (1 - (m : ℝ) / N) ≤ Λ m := by nlinarith
    have hD : 0 ≤ (if m ∣ n then Λ m else 0) := by split_ifs <;> simp [hL]
    have hE : 0 ≤ (if m = 2 then Λ m else 0) := by split_ifs <;> simp [hL]
    by_cases hp : m.Prime
    · by_cases h2 : m = 2
      · subst h2
        simp only [hp, ↓reduceIte] at hD hE ⊢
        nlinarith
      · by_cases hd : m ∣ n
        · simp only [hp, hd, h2, ↓reduceIte] at hD hE ⊢
          nlinarith
        · rw [hgood m hp h2 hmN hd]
          simp only [hp, hd, h2, ↓reduceIte]
          linarith
    · simp only [hp, ↓reduceIte] at ⊢
      nlinarith
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_neg_distrib] at hsum
  -- bad sums
  have hA : ∑ m ∈ Finset.Icc 1 N, (if m.Prime then 0 else Λ m) =
      Chebyshev.psi N - Chebyshev.theta N := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_filter]
    have : Finset.Icc 1 N = Finset.Ioc 0 N := by ext m; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [this]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> rfl
  have hA' : Chebyshev.psi N - Chebyshev.theta N ≤
      Real.log 4 * ((N : ℝ) ^ ((1 : ℝ) / 2) + (N : ℝ) ^ ((1 : ℝ) / 3)
        + (N : ℝ) ^ ((1 : ℝ) / 5)) + 3 * (N : ℝ) ^ ((1 : ℝ) / 4) * Real.log N := by
    have h0 := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi (N : ℝ)
    simp only [inv_eq_one_div] at h0
    have h2 := psi_rpow_inv_le (N := N) (by omega) 2 (by norm_num)
    have h3 := psi_rpow_inv_le (N := N) (by omega) 3 (by norm_num)
    have h5 := psi_rpow_inv_le (N := N) (by omega) 5 (by norm_num)
    have hP : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * Real.log N :=
      mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
    nlinarith
  have hB : ∑ m ∈ Finset.Icc 1 N, (if m = 2 then Λ m else 0) ≤ Real.log 2 := by
    rw [Finset.sum_ite_eq']
    split_ifs
    · rw [vonMangoldt_apply_prime Nat.prime_two]; norm_num
    · exact Real.log_nonneg (by norm_num)
  have hC : ∑ m ∈ Finset.Icc 1 N, (if m ∣ n then Λ m else 0) ≤ Real.log n := by
    rw [← Finset.sum_filter, ← vonMangoldt_sum]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => vonMangoldt_nonneg
    intro m hm
    simp only [Finset.mem_filter] at hm
    exact Nat.mem_divisors.mpr ⟨hm.2, by omega⟩
  have hmain := main_term_lower (N := N) (by omega)
  linarith
