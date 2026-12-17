import OMAStatements.S_mo_481471

open OMA.S_mo_481471
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_481471.main := by
  intro Ω m P _ B F hB
  refine ⟨fun a => by simpa [stop] using isStoppingTime_const F (1 : ℝ≥0),
    fun a => by simpa [integrand] using adapted_const F a, fun a ω => by simp [stop],
    fun ω => by simpa [stop] using continuous_const, fun ω => by simpa [integrand] using continuous_fst,
    fun a => ⟨|a|, fun t ω => by simp [integrand]⟩, ?_⟩
  have h1 : ∀ᵐ ω ∂P, B 1 ω ≠ 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    exact ((hB.toIsPreBrownianReal.hasLaw_eval 1).ae_iff
      (by measurability : Measurable (fun x : ℝ => x ≠ 0))).2 (by simp [ae_iff])
  have : ∀ᵐ ω ∂P, ⨆ a : ℝ, ENNReal.ofReal |terminal B a ω| = ⊤ := by
    filter_upwards [hB.toIsPreBrownianReal.eval_zero_ae_eq_zero, h1] with ω e0 e1
    refine iSup_eq_top.2 fun b hb => ⟨(b.toReal + 1) / B 1 ω, ?_⟩
    simp only [terminal, integrand, stop, e0, sub_zero, div_mul_cancel₀ _ e1]
    exact (ENNReal.lt_ofReal_iff_toReal_lt hb.ne).2 (by rw [abs_of_nonneg (by positivity)]; linarith)
  simp [lintegral_congr_ae this]
