module

public import IdonealCompleteness.Defs
public import IdonealCompleteness.AnalyticOperator
public import IdonealCompleteness.AnalyticPrimes
public import IdonealCompleteness.AnalyticChar
public import IdonealCompleteness.AnalyticZeroSum
public import IdonealCompleteness.AnalyticZeros
public import Main
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Analytic part: explicit GRH contradiction for `n > 144,000,000`

Under strip GRH for primitive Dirichlet characters, if `n > 144,000,000` then some odd prime
`p ≤ √n` with `p ∤ n` has `-n` a square mod `p`.

Proof. Let `N = ⌊√n⌋ ≥ 12000`. If every odd prime `p ≤ N` with `p ∤ n` were inert, the odd
primitive quadratic character `χ` of `ℚ(√-n)` (conductor `q ≤ 4n`) has `χ p = -1` at all of
them. Apply the operator `M N` of `IdonealCompleteness.AnalyticOperator` to TauCeti's explicit formula
`rieszRemainder = rieszZeroSide`: the left side becomes the Cesàro sum
`∑_{m ≤ N} χ(m) Λ(m) (1 - m/N)` (the term `y · L'/L(1, χ)` is killed exactly), which is at most
`-(log 2 / 2) N + O(√N log N)` by Mathlib's Chebyshev bounds; the right side is at most
`(√N + 4)(4/3)(½ log q + 8) + 16` by GRH and the Hadamard identity. These are incompatible for
`N ≥ 12000`.

The cutoff is `idonealAnalyticCutoff = 144,000,000`, not `idonealCutoff = 10^6`: with the
explicit constants proved here the two sides cross just below `N = 12000`.
-/

@[expose] public section

open ArithmeticFunction

namespace Idoneal

/-- The cutoff proved by the analytic part: `144,000,000` (so `⌊√n⌋ ≥ 12000`). -/
def idonealAnalyticCutoff : ℕ := 144000000

namespace Analytic

/-- The polynomial core of the final comparison. -/
theorem poly_core (t Lt a lq ln p3 p4 p5 : ℝ) (ht : 109.5 ≤ t) (hLt0 : 0 ≤ Lt)
    (hLt : Lt ≤ 7 * a + t / 128 - 1) (ha1 : 0.6931471803 < a) (ha2 : a < 0.6931471808)
    (hlq : lq ≤ 2 * a + ln) (hln : ln ≤ 4 * Lt + 0.0002)
    (hp3 : p3 ≤ 0.21 * t) (hp4 : p4 ≤ 0.0956 * t) (hp5 : p5 ≤ 0.06 * t)
    (hp30 : 0 ≤ p3) (hp40 : 0 ≤ p4) (hp50 : 0 ≤ p5) :
    (t + 4) * ((4 / 3) * (lq / 2 + 8)) + 16 <
      a * (t * t - 1) / 2 - 2 * Lt - 2 * (2 * a * (t + p3 + p5) + 3 * p4 * (2 * Lt))
        - 2 * a - 2 * ln := by
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have ht4 : (0 : ℝ) ≤ t + 4 := by linarith
  have htt : (0 : ℝ) ≤ t * t - 1 := by nlinarith
  have ha0 : (0 : ℝ) ≤ a := by linarith
  have h1 : t * Lt ≤ t * (7 * a + t / 128 - 1) := mul_le_mul_of_nonneg_left hLt ht0
  have h2 : p4 * Lt ≤ (0.0956 * t) * Lt := mul_le_mul_of_nonneg_right hp4 hLt0
  have h3 : a * (t + p3 + p5) ≤ 0.6931471808 * (1.27 * t) :=
    mul_le_mul ha2.le (by linarith) (by linarith) (by norm_num)
  have h4 : (t + 4) * lq ≤ (t + 4) * (2 * a + 4 * Lt + 0.0002) :=
    mul_le_mul_of_nonneg_left (by linarith) ht4
  have h5 : (t + 4) * Lt ≤ (t + 4) * (7 * a + t / 128 - 1) := mul_le_mul_of_nonneg_left hLt ht4
  have h6 : a * (t + 4) ≤ 0.6931471808 * (t + 4) := mul_le_mul_of_nonneg_right ha2.le ht4
  have h7 : 0.6931471803 * (t * t - 1) ≤ a * (t * t - 1) := mul_le_mul_of_nonneg_right ha1.le htt
  have h8 : a * t ≤ 0.6931471808 * t := mul_le_mul_of_nonneg_right ha2.le ht0
  nlinarith

/-- `N ^ (1/k) ≤ y` from `N ≤ y ^ k`. -/
theorem rpow_inv_le_of_pow {N y : ℝ} (hN : 0 ≤ N) (hy : 0 ≤ y) (k : ℕ) (hk : k ≠ 0)
    (h : N ≤ y ^ k) : N ^ ((1 : ℝ) / k) ≤ y := by
  have h0 : 0 ≤ N ^ ((1 : ℝ) / k) := Real.rpow_nonneg hN _
  have hpow : (N ^ ((1 : ℝ) / k)) ^ k = N := by
    rw [one_div]
    exact Real.rpow_inv_natCast_pow hN hk
  by_contra hlt
  push Not at hlt
  have := pow_lt_pow_left₀ hlt hy hk
  linarith

/-- The final numeric comparison at `N ≥ 12000`. -/
theorem final_ineq {N n q : ℕ} (hN : 12000 ≤ N) (hn : n < (N + 1) * (N + 1))
    (hq : q ≤ 4 * n) (hq0 : 0 < q) :
    (Real.sqrt N + 4) * ((4 / 3) * (Real.log q / 2 + 8)) + 16 <
      Real.log 2 * ((N : ℝ) - 1) / 2 - Real.log N
        - 2 * (Real.log 4 * ((N : ℝ) ^ ((1 : ℝ) / 2) + (N : ℝ) ^ ((1 : ℝ) / 3)
          + (N : ℝ) ^ ((1 : ℝ) / 5)) + 3 * (N : ℝ) ^ ((1 : ℝ) / 4) * Real.log N)
        - 2 * Real.log 2 - 2 * Real.log n := by
  have hn0 : 0 < n := by omega
  have hNr : (12000 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  set t := Real.sqrt (N : ℝ) with ht
  have htt : t * t = N := Real.mul_self_sqrt hN0.le
  have ht109 : 109.5 ≤ t := by
    rw [ht, Real.le_sqrt (by norm_num) hN0.le]
    linarith
  have ht0 : 0 < t := by linarith
  have hhalf : (N : ℝ) ^ ((1 : ℝ) / 2) = t := by
    rw [ht, Real.sqrt_eq_rpow, one_div]
  have hp3 : (N : ℝ) ^ ((1 : ℝ) / 3) ≤ 0.21 * t := by
    refine rpow_inv_le_of_pow hN0.le (by positivity) 3 (by norm_num) ?_
    rw [← htt]
    nlinarith [mul_pos ht0 ht0]
  have hp5 : (N : ℝ) ^ ((1 : ℝ) / 5) ≤ 0.06 * t := by
    refine rpow_inv_le_of_pow hN0.le (by positivity) 5 (by norm_num) ?_
    rw [← htt]
    have h3 : (109.5 : ℝ) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) ht109 3
    nlinarith [mul_pos ht0 ht0]
  have hp4 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ 0.0956 * t := by
    refine rpow_inv_le_of_pow hN0.le (by positivity) 4 (by norm_num) ?_
    rw [← htt]
    nlinarith [mul_pos ht0 ht0]
  have hlogt : Real.log t ≤ 7 * Real.log 2 + t / 128 - 1 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < t / 128 by positivity)
    rw [Real.log_div ht0.ne' (by norm_num)] at h1
    have h128 : Real.log (128 : ℝ) = 7 * Real.log 2 := by
      rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]
      norm_num
    linarith
  have hlogt0 : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hlogN : Real.log N = 2 * Real.log t := by
    rw [← htt, Real.log_mul ht0.ne' ht0.ne']
    ring
  have hlogN1 : Real.log ((N : ℝ) + 1) ≤ Real.log N + 0.0001 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < ((N : ℝ) + 1) / N by positivity)
    rw [Real.log_div (by positivity) hN0.ne'] at h1
    have h2 : ((N : ℝ) + 1) / N - 1 = 1 / N := by
      field_simp
      ring
    have h3 : 1 / (N : ℝ) ≤ 0.0001 := by
      rw [div_le_iff₀ hN0]
      linarith
    linarith
  have hlogn : Real.log n ≤ 2 * Real.log ((N : ℝ) + 1) := by
    have h1 : (n : ℝ) < ((N : ℝ) + 1) * ((N : ℝ) + 1) := by exact_mod_cast hn
    have h2 := Real.log_le_log (by exact_mod_cast hn0) h1.le
    rw [Real.log_mul (by positivity) (by positivity)] at h2
    linarith
  have hlogq : Real.log q ≤ 2 * Real.log 2 + Real.log n := by
    have h1 : (q : ℝ) ≤ 4 * n := by exact_mod_cast hq
    have h2 := Real.log_le_log (by exact_mod_cast hq0) h1
    rw [Real.log_mul (by norm_num) (by exact_mod_cast hn0.ne'),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h2
    push_cast at h2
    linarith
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have key := poly_core t (Real.log t) (Real.log 2) (Real.log q) (Real.log n)
    ((N : ℝ) ^ ((1 : ℝ) / 3)) ((N : ℝ) ^ ((1 : ℝ) / 4)) ((N : ℝ) ^ ((1 : ℝ) / 5))
    ht109 hlogt0 hlogt Real.log_two_gt_d9 Real.log_two_lt_d9 hlogq (by linarith)
    hp3 hp4 hp5 (Real.rpow_nonneg hN0.le _) (Real.rpow_nonneg hN0.le _)
    (Real.rpow_nonneg hN0.le _)
  rw [hhalf, hlogN, hlog4, ← htt]
  rw [← htt] at key
  linarith

/-- Some odd prime `p ≤ N`, `p ∤ n` exists once `N ≥ 12000` and `N² ≤ n < (N+1)²`. -/
theorem exists_good_prime {N n : ℕ} (hN : 12000 ≤ N) (hNn : N * N ≤ n)
    (hn : n < (N + 1) * (N + 1)) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≤ N ∧ ¬ p ∣ n := by
  by_contra hne
  push Not at hne
  have hn0 : 0 < n := by nlinarith
  have hlow := prime_side_lower (n := n) (N := N) (by omega) hn0 (fun _ ↦ 1) (by simp)
    (fun p hp hp2 hpN hpn ↦ absurd (hne p hp hp2 hpN) hpn)
  have hsum : 0 ≤ ∑ m ∈ Finset.Icc 1 N, (fun _ ↦ (1 : ℝ)) m * Λ m * (1 - (m : ℝ) / N) := by
    refine Finset.sum_nonneg fun m hm ↦ ?_
    have hmN : (m : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hm).2
    have hN0 : (0 : ℝ) < N := by
      have : (12000 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have : 0 ≤ 1 - (m : ℝ) / N := by
      rw [sub_nonneg, div_le_one hN0]
      exact hmN
    simpa using mul_nonneg vonMangoldt_nonneg this
  have hfin := final_ineq (q := 1) hN hn (by omega) one_pos
  have hpos : 0 ≤ (Real.sqrt N + 4) * ((4 / 3) * (Real.log (1 : ℕ) / 2 + 8)) + 16 := by
    simp only [Nat.cast_one, Real.log_one]
    positivity
  linarith

end Analytic

open Analytic in
/-- **Analytic part, conditional form.** Under strip GRH for primitive Dirichlet characters, for
`n > 144,000,000` not every odd prime `p` with `p² ≤ n`, `p ∤ n` can be inert in `ℚ(√-n)`. -/
theorem not_inert_up_to_sqrt_of_gt_cutoff
    (hGRH : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2)
    {n : ℕ} (hn : idonealAnalyticCutoff < n)
    (hinert : ∀ p : ℕ, p.Prime → p % 2 = 1 → p * p ≤ n → ¬ p ∣ n →
      ∀ x : ℕ, ¬ (p ∣ n + x * x)) :
    False := by
  have hGRH' : StripGRH := hGRH
  set N := Nat.sqrt n with hNdef
  have hNn : N * N ≤ n := Nat.sqrt_le n
  have hnN : n < (N + 1) * (N + 1) := Nat.lt_succ_sqrt n
  have hN : 12000 ≤ N := by
    rw [hNdef, Nat.le_sqrt']
    unfold idonealAnalyticCutoff at hn
    omega
  have hN2 : 2 ≤ N := by omega
  have hn0 : 0 < n := by omega
  have hodd : ∀ p : ℕ, p.Prime → p ≠ 2 → p % 2 = 1 := fun p hp hp2 ↦
    Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  -- An odd prime `p₀ ≤ N`, `p₀ ∤ n`, inert by hypothesis.
  obtain ⟨p₀, hp₀, hp₀2, hp₀N, hp₀n⟩ := exists_good_prime hN hNn hnN
  have hp₀i := hinert p₀ hp₀ (hodd p₀ hp₀ hp₀2) ((Nat.mul_self_le_mul_self hp₀N).trans hNn) hp₀n
  obtain ⟨q, hq, χ, hχ, hne, hχodd, hq4, hreal, hval⟩ :=
    exists_odd_primitive_char hn0 p₀ hp₀ hp₀2 hp₀n hp₀i
  have hq0 : 0 < q := Nat.pos_of_ne_zero hq.out
  -- The bundled primitive character.
  let ψ : TauCeti.PrimitiveDirichletCharacter := ⟨⟨q, hq0⟩, χ, hχ⟩
  have hψ : ψ ≠ 1 := fun h ↦ hne ((TauCeti.PrimitiveDirichletCharacter.character_eq_one_iff ψ).mpr h)
  -- The explicit formula on `[1, N]`.
  let a : ℕ → ℂ := fun m ↦ χ m * (Λ m : ℂ)
  let c₁ : ℂ := logDeriv χ.LFunction 1
  have hid : ∀ y ∈ Set.Icc (1 : ℝ) N,
      TauCeti.rieszSum a y + (y : ℂ) * c₁ = χ.rieszZeroSide hχ y := by
    intro y hy
    have h := ψ.rieszRemainder_eq_rieszZeroSide hψ hy.1
    rw [TauCeti.PrimitiveDirichletCharacter.rieszRemainder_of_ne_one hψ] at h
    exact h
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hcontZ : ContinuousOn (χ.rieszZeroSide hχ) (Set.Icc 1 N) :=
    (continuousOn_rieszZeroSide' χ hχ).mono Set.Icc_subset_Ici_self
  have hcontS : ContinuousOn (TauCeti.rieszSum a) (Set.Icc 1 N) := by
    have h1 : ContinuousOn (fun y : ℝ ↦ χ.rieszZeroSide hχ y - (y : ℂ) * c₁) (Set.Icc 1 N) :=
      hcontZ.sub ((Complex.continuous_ofReal.mul continuous_const).continuousOn)
    refine h1.congr fun y hy ↦ ?_
    show TauCeti.rieszSum a y = χ.rieszZeroSide hχ y - (y : ℂ) * c₁
    rw [← hid y hy]
    ring
  have hM : M N (χ.rieszZeroSide hχ) = ∑ m ∈ Finset.Icc 1 N, a m * (1 - (m : ℂ) / N) := by
    rw [← M_congr hNr hid, M_add (g := fun u : ℝ ↦ (u : ℂ) * c₁) hNr hcontS
      ((Complex.continuous_ofReal.mul continuous_const).continuousOn), M_id_mul hNr,
      add_zero]
    exact_mod_cast M_rieszSum hN2 a (by simp [a])
  -- The Cesàro sum is real.
  set c : ℕ → ℝ := fun m ↦ (χ m).re with hc
  have hS : (∑ m ∈ Finset.Icc 1 N, a m * (1 - (m : ℂ) / N)) =
      ((∑ m ∈ Finset.Icc 1 N, c m * Λ m * (1 - (m : ℝ) / N) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [a, c]
    rw [← (hreal m).1]
  -- Prime side lower bound.
  have hlow := prime_side_lower hN2 hn0 c (fun m ↦ (hreal m).2) (fun p hp hp2 hpN hpn ↦ by
    have hpi := hinert p hp (hodd p hp hp2) ((Nat.mul_self_le_mul_self hpN).trans hNn) hpn
    simp [c, hval p hp hp2 hpn hpi])
  -- Zero side upper bound.
  have hup := norm_M_rieszZeroSide_le hGRH' χ hχ hne hχodd hNr
  rw [hM, hS, Complex.norm_real, Real.norm_eq_abs] at hup
  have hfin := final_ineq hN hnN hq4 hq0
  have habs := neg_le_abs (∑ m ∈ Finset.Icc 1 N, c m * Λ m * (1 - (m : ℝ) / N))
  linarith

/-- **Analytic part, unconditional form**, discharging strip GRH with
`LFunction_eq_zero_re_of_isPrimitive` from `Main`. -/
theorem not_inert_up_to_sqrt_of_gt_analyticCutoff {n : ℕ} (hn : idonealAnalyticCutoff < n)
    (hinert : ∀ p : ℕ, p.Prime → p % 2 = 1 → p * p ≤ n → ¬ p ∣ n →
      ∀ x : ℕ, ¬ (p ∣ n + x * x)) :
    False :=
  not_inert_up_to_sqrt_of_gt_cutoff LFunction_eq_zero_re_of_isPrimitive hn hinert

end Idoneal
