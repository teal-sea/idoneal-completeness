module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import TauCeti.NumberTheory.DirichletCharacter.Quadratic.PrimitiveDiscriminant
public import TauCeti.NumberTheory.DirichletCharacter.Quadratic.FundamentalDiscriminant
public import TauCeti.NumberTheory.FundamentalDiscriminant
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization

/-!
# The odd primitive quadratic character attached to `-n`

From one odd prime `p₀ ∤ n` at which `-n` is not a square, build a primitive, nonprincipal, odd,
real-valued Dirichlet character `χ` of conductor `q ≤ 4 n` with `χ p = -1` at every odd prime
`p ∤ n` at which `-n` is not a square mod `p`.
-/

@[expose] public section

namespace Idoneal.Analytic

theorem exists_odd_primitive_char {n : ℕ} (hn : 0 < n) (p₀ : ℕ) (hp₀ : p₀.Prime) (hp₀2 : p₀ ≠ 2)
    (hp₀n : ¬ p₀ ∣ n) (hp₀i : ∀ x : ℕ, ¬ p₀ ∣ n + x * x) :
    ∃ (q : ℕ) (_ : NeZero q) (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive ∧ χ ≠ 1 ∧ χ (-1) = -1 ∧ q ≤ 4 * n ∧
      (∀ m : ℕ, χ m = ((χ m).re : ℂ) ∧ |(χ m).re| ≤ 1) ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ n → (∀ x : ℕ, ¬ p ∣ n + x * x) → χ p = -1 := by
  classical
  have hnZ : (0 : ℤ) < n := by exact_mod_cast hn
  -- `-4 n = f² D₀` with `D₀` a fundamental discriminant.
  obtain ⟨f, D₀, hfund, hDeq⟩ :=
    Int.exists_isFundamentalDiscr_eq_sq_mul (D := -4 * (n : ℤ)) (by omega) (by omega)
  have hf : (f : ℤ) ≠ 0 := by
    rintro h
    rw [h] at hDeq
    simp at hDeq
    omega
  have hf2 : (1 : ℤ) ≤ (f : ℤ) ^ 2 := by
    have : (0 : ℤ) < f := lt_of_le_of_ne (Int.natCast_nonneg f) (Ne.symm hf)
    nlinarith
  have hD₀neg : D₀ < 0 := by
    by_contra h
    replace h := not_lt.mp h
    have : 0 ≤ (f : ℤ) ^ 2 * D₀ := by positivity
    omega
  have hle : D₀.natAbs ≤ 4 * n := by
    have : -D₀ ≤ 4 * n := by nlinarith
    omega
  have := hfund.neZero_natAbs
  have hprim := TauCeti.Multiquadratic.isPrimitive_fundamentalDiscriminantCharCast
    (R := ℂ) hfund
  refine ⟨D₀.natAbs, inferInstance,
    TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ D₀ hfund, hprim, ?_, ?_, hle, ?_, ?_⟩
  · intro h
    have hc := (DirichletCharacter.isPrimitive_def _).mp hprim
    rw [h, DirichletCharacter.conductor_one] at hc
    have := hfund.natAbs_eq_one_iff.mp hc.symm
    omega
  · rw [TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply,
      TauCeti.Multiquadratic.fundamentalDiscriminantChar_neg_one,
      Int.sign_eq_neg_one_of_neg hD₀neg]
    simp
  · intro m
    rw [TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
    rcases TauCeti.Multiquadratic.fundamentalDiscriminantChar_isQuadratic hfund (m : ZMod _)
      with h | h | h <;> simp [h]
  · intro p hp hp2 hpn hpi
    have := Fact.mk hp
    rw [TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_natCast_eq_neg_one_iff hfund hp2]
    rintro ⟨y, hy⟩
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h
      have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at h'
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h')
    have hi : (2 : ZMod p) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
    have hD := congrArg (Int.cast : ℤ → ZMod p) hDeq
    push_cast at hD
    set z : ZMod p := (f : ZMod p) * y * 2⁻¹ with hz
    apply hpi z.val
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val]
    linear_combination (-(2⁻¹ : ZMod p) ^ 2) * hD + (-(f : ZMod p) ^ 2 * (2⁻¹ : ZMod p) ^ 2) * hy +
      (-(n : ZMod p) * (1 + 2 * (2⁻¹ : ZMod p))) * hi

end Idoneal.Analytic
