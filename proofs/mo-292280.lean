import OMAStatements.S_mo_292280

/-!
The spectrum of the self-adjoint `M` is real, so `z` (with `z.im > 0`) lies in the resolvent set
and `-(resolvent M z)` inverts `M - z • 1`. With `w := P u`, commutation gives
`(M - z • 1) w = P f`, so `⟪g, u⟫ = ⟪P f, P u⟫ = ⟪M w, w⟫ - conj z * ‖w‖ ^ 2`, whose imaginary
part is `z.im * ‖w‖ ^ 2` since `⟪M w, w⟫` is real; and `w ≠ 0` because `P f ≠ 0`.
-/

open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_292280.main := by
  intro H _ _ _ M P hM hPM f g hg hPf z hzim u
  have hz : z ∉ spectrum ℂ M := fun h => hzim.ne' (hM.im_eq_zero_of_mem_spectrum h)
  let A := (M - z • (1 : H →L[ℂ] H))
  have key : A * -resolvent M z = 1 := by
    unfold A
    rw [mul_neg, ← neg_mul, neg_sub, ← Algebra.algebraMap_eq_smul_one]
    exact Ring.mul_inverse_cancel _ (spectrum.notMem_iff.mp hz)
  have h1 : A u = f := congrArg (fun T : H →L[ℂ] H => T f) key
  have hc : A * P = P * A := by
    unfold A
    rw [sub_mul, mul_sub, hPM.eq, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  have hw : A (P u) = P f := by
    rw [← h1]
    exact congrArg (fun T : H →L[ℂ] H => T u) hc
  have him : (⟪g, u⟫_ℂ).im = z.im * ‖P u‖ ^ 2 := by
    have e : ⟪M (P u), P u⟫_ℂ = ⟪P u, M (P u)⟫_ℂ := hM.isSymmetric _ _
    have r : (⟪P u, M (P u)⟫_ℂ).im = 0 := hM.isSymmetric.im_inner_self_apply _
    unfold A at hw
    rw [hg, ContinuousLinearMap.adjoint_inner_left, ← hw, sub_apply, smul_apply, one_apply_eq_self,
      inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K,
      e, Complex.sub_im, r]
    change 0 - ((starRingEnd ℂ) z * (‖P u‖ : ℂ) ^ 2).im = _
    rw [← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    simp
  have hw0 : P u ≠ 0 := fun h => hPf (by rw [← hw, h, map_zero])
  refine ⟨h1, him, ?_⟩
  rw [him]
  exact mul_pos hzim (pow_pos (norm_pos_iff.mpr hw0) 2)
