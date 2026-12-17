import OMAStatements.S_mo_184345

open OMA.S_mo_184345

theorem OMA.solution : type_of% @OMA.S_mo_184345.main := by
  refine ⟨fun 𝕜 V₁ V₂ H₁ H₂ _ _ _ _ _ _ _ _ _ j₁ j₂ e p d hD hU =>
    ⟨fun ⟨hL, hP⟩ => ⟨fun x y => ?_, fun φ => ContinuousLinearMap.ext (hP φ)⟩, fun ⟨hI, hT⟩ => ?_⟩, ?_⟩
  · refine hD.induction_on (p := fun z => inner 𝕜 (p x) (p z) = inner 𝕜 x z) y
      (isClosed_eq (continuous_const.inner p.continuous) (continuous_const.inner continuous_id))
      fun v => ?_
    rw [hU v]
    exact (hP _ _).symm.trans (congrArg (· v) (hL x))
  · have hP : preservesPairing e d := fun φ v => congrArg (· v) (hT φ)
    refine ⟨fun x => ContinuousLinearMap.ext fun v => ?_, hP⟩
    rw [hP]
    exact (congrArg (inner 𝕜 (p x)) (hU v).symm).trans (hI x (j₁ v))
  · let u := Units.mk0 (2 : ℝ) two_ne_zero
    refine ⟨.smulLeft u, .smulLeft u, .smulLeft u⁻¹, fun _ => rfl,
      fun x => ContinuousLinearMap.ext fun v => ?_, fun h => ?_⟩
    · change (2 : ℝ)⁻¹ * inner ℝ (2 * x) v = inner ℝ x v
      simp
      ring
    · have := h (.id ℝ ℝ) 1
      change (2 : ℝ)⁻¹ * 1 = 2 * 1 at this
      norm_num at this
