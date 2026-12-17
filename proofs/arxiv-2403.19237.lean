import OMAStatements.S_arxiv_2403_19237

-- Counterexample to the optimality claim: P is uniform on {0, 3} and Q is the point mass at 1.
-- The rule that predicts the second class exactly when the target equals 1 is always right,
-- while the nearest-neighbour rule errs when x and the target are 0 and 3 in some order.

open MeasureTheory OMA.S_arxiv_2403_19237

noncomputable def P : Measure ℝ :=
  (1 / 2 : ENNReal) • Measure.dirac 0 + (1 / 2 : ENNReal) • Measure.dirac 3

theorem expP (f : ℝ → ℝ) : expected P f = (max (f 0) 0 + max (f 3) 0) / 2 := by
  unfold expected P
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac, smul_eq_mul, smul_eq_mul]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
  simp
  ring

theorem expQ (f : ℝ → ℝ) : expected (Measure.dirac 1) f = max (f 1) 0 := by
  rw [expected, lintegral_dirac, ENNReal.toReal_ofReal']

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2403_19237.main) := fun h => by
  have := (h P (Measure.dirac 1) ⟨by simp [P, ENNReal.inv_two_add_inv_two]⟩ inferInstance
    fun e => by simpa [P] using congrArg (· {1}) e).2 (fun t => if t.2.1 = 1 then 0 else 1)
    (Measurable.ite (measurable_snd.fst (measurableSet_singleton 1)) measurable_const
      measurable_const) fun t => by split_ifs <;> norm_num
  simp only [accuracy, expP, expQ, nearest] at this
  norm_num [abs_of_pos, abs_of_neg] at this
