import OMAStatements.S_mo_322986

open Set Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_322986.main := by
  intro d n X Y
  have hV i : X i ∈ convexHull ℝ (range X) := subset_convexHull ℝ _ ⟨i, rfl⟩
  have hU i : X i ∈ convexHull ℝ (range X) + Ici 0 := ⟨X i, hV i, 0, self_mem_Ici, add_zero _⟩
  have : OMA.S_mo_322986.upperOrthant X = convexHull ℝ (range X) + Ici 0 := by
    ext z
    exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, z - x, sub_nonneg.2 h, by abel⟩,
      fun ⟨x, hx, w, hw, e⟩ => ⟨x, hx, e ▸ le_add_of_nonneg_right hw⟩⟩
  rw [this]
  constructor
  · intro hY
    rcases isEmpty_or_nonempty (Fin n) with h | ⟨⟨i₀⟩⟩
    · exact ⟨0, fun _ => le_rfl, isEmptyElim⟩
    obtain ⟨f, c, hYc, hf⟩ := geometric_hahn_banach_point_closed
      ((convex_convexHull ℝ _).add (convex_Ici _))
      (isClosed_Ici.add_left_of_isCompact ((finite_range X).isCompact_convexHull ℝ)) hY
    have hC z : f z = ∑ j, (f fun k => if j = k then 1 else 0) * z j := by
      simpa [mul_comm] using f.toLinearMap.pi_apply_eq_sum_univ z
    refine ⟨fun j => f fun k => if j = k then 1 else 0, fun j => ?_, fun i => by rw [← hC, ← hC]; exact hYc.trans (hf _ (hU i))⟩
    by_contra! h
    set e : Fin d → ℝ := fun k => if j = k then 1 else 0
    have := hf _ (hU i₀)
    have : 0 ≤ (f (X i₀) - c) / -f e := div_nonneg (by linarith) (by linarith)
    have := hf _ ⟨_, hV i₀, _ • e, mem_Ici.2 (smul_nonneg this fun k => by simp [e]; split_ifs <;> simp), rfl⟩
    simp at this
    rw [div_neg, neg_mul, div_mul_cancel₀ _ h.ne] at this
    linarith
  · rintro ⟨v, hv, hS⟩ ⟨x, hx, w, hw, rfl⟩
    let L : (Fin d → ℝ) →ₗ[ℝ] ℝ := ∑ j, v j • LinearMap.proj j
    have hL z : L z = ∑ j, v j * z j := by simp [L]
    have : L (x + w) < L x := convexHull_min (by rintro _ ⟨i, rfl⟩; simpa [hL] using hS i)
      (convex_halfSpace_gt L.isLinear _) hx
    have : 0 ≤ L w := by rw [hL]; exact Finset.sum_nonneg fun j _ => mul_nonneg (hv j) (hw j)
    simp only [map_add] at *
    linarith
