import OMAStatements.S_oeis_a025166

-- Problem: A025166: Expansion of e.g.f. -exp(-x/(1-2*x))/(1-2*x).
-- Upstream: formal-conjectures statements/oeis-a025166.lean:0 (declaration OMA.S_oeis_a025166.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! The derivative of exp(R) is exp(R) R', by the chain rule for substitution of power series.
Differentiating the two defining relations and eliminating exp(R) gives the first order linear
differential equation (1-2x)^2 F' + (4x-1) F = 0, whose coefficient of x^(n-1), written through
a(n) = n! [x^n] F, is the recurrence. -/

open PowerSeries in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a025166.main := by
  intro S G hS hG n hn
  have L (A : ℚ⟦X⟧) : derivative ℚ (A * (1 - 2 * X)) = derivative ℚ A * (1 - 2 * X) + A * (-2) := by
    simp [Derivation.leibniz, show derivative ℚ (2 : ℚ⟦X⟧) = 0 from Derivation.map_natCast _ 2]
    ring
  have hE : derivative ℚ ((exp ℚ).subst S) = (exp ℚ).subst S * derivative ℚ S := by
    rw [derivative_subst (.of_constantCoeff_zero' (by simpa using congrArg constantCoeff hS)),
      derivative_exp]
  have hdS : derivative ℚ S * (1 - 2 * X) + S * (-2) = -1 := by rw [← L, hS]; simp
  have hdG : derivative ℚ G * (1 - 2 * X) + G * (-2) = -derivative ℚ ((exp ℚ).subst S) := by
    rw [← L, hG]; simp
  have h : (1 - 2 * X) * (derivative ℚ G * C 1 + derivative ℚ G * X * C (-4) +
      derivative ℚ G * X * X * C 4 + G * C (-1) + G * X * C 4) = 0 := by
    simp only [map_ofNat, map_neg, map_one]
    linear_combination (1 - 4 * X + 4 * X ^ 2) * hdG + (-1 + 4 * X - 4 * X ^ 2) * hE +
      (2 * X - 1) * (exp ℚ).subst S * hdS - 2 * (exp ℚ).subst S * hS + hG
  have r := congrArg (coeff (n - 1)) ((mul_eq_zero.mp h).resolve_left
    fun h => by simpa using congrArg constantCoeff h)
  obtain ⟨_ | m, rfl⟩ : ∃ m, n = m + 1 + 1 := ⟨n - 2, by omega⟩ <;>
    simp only [map_add, coeff_mul_C, coeff_succ_mul_X, coeff_zero_mul_X, coeff_derivative,
      map_zero, Nat.add_sub_cancel, OMA.S_oeis_a025166.a, Nat.factorial_succ] at r ⊢ <;>
    push_cast [Nat.factorial_succ] at r ⊢
  · linear_combination r
  · linear_combination ((m : ℚ) + 2) * ((m : ℚ) + 1) * m.factorial * r
