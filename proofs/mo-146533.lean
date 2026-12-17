import OMAStatements.S_mo_146533

open OMA.S_mo_146533

theorem OMA.solution : type_of% @OMA.S_mo_146533.main := by
  refine ⟨by unfold act shear; fun_prop, fun p => by simp [act, shear],
    fun g h p => by simp [act, shear, add_assoc]; ring, fun g => by simp [act, shear], rfl,
    fun g hg p hp => by simp_all [S, act], by rintro g ⟨_, ⟨x, hx, rfl⟩, hy⟩; simp_all [S, act],
    ⟨.refl _, fun t p => by simp [act, shear], contDiff_id, contDiff_id⟩, fun b => ?_, ?_⟩
  · have hA := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (0 : N))
    show fderiv ℝ (fun x : N => (x.1, x.2 + b * x.1 ^ 2)) 0 = _
    simpa [ContinuousLinearMap.fst_prod_snd] using (hA.prodMk
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.add ((hA.pow 2).const_mul b))).fderiv
  · rintro ⟨W, hW, h0, hc⟩
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds h0)
    obtain ⟨t, v, hv, e⟩ := hc (0, ε / 2, 0) (hb (by simp [abs_of_pos hε, hε, half_lt_self hε]))
    have h1 := congrArg (·.2.2) (hv 1)
    have h2 := congrArg (·.2.1) e
    simp [act, shear] at h1
    simp [act, shear, h1] at h2 <;> linarith
