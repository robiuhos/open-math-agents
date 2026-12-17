import OMAStatements.S_mo_297860

open Filter OMA.S_mo_297860
open scoped ENNReal Topology

namespace Weighted
open ContinuousLinearMap

abbrev V := lp (fun _ : ℕ => ℝ) ∞
abbrev EndV := V →L[ℝ] V

noncomputable def w (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem pos (n : ℕ) : 0 < w n := by
  unfold w
  positivity

theorem bound (n : ℕ) : ‖w n‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (pos n).le]
  unfold w
  exact (div_le_one (by positivity)).2 (by simp)

noncomputable def ws : V :=
  ⟨w, memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩
    exact bound n⟩⟩

noncomputable def diag : EndV := ContinuousLinearMap.mul ℝ V ws

theorem diag_apply (v : V) (n : ℕ) : (diag v) n = w n * v n := rfl

theorem diag_le : ‖diag‖ ≤ 1 := by
  refine (opNorm_mul_apply_le ℝ V ws).trans (lp.norm_le_of_forall_le' 1 (fun n => bound n))

noncomputable def e (n : ℕ) : V := lp.single ∞ n 1

theorem norm_e (n : ℕ) : ‖e n‖ = 1 := by
  simp [e, lp.norm_single (by simp : (0 : ℝ≥0∞) < ∞)]

theorem norm_diag_e (n : ℕ) : ‖diag (e n)‖ ≤ w n := by
  apply lp.norm_le_of_forall_le' (w n)
  intro j
  rw [diag_apply]
  by_cases hj : j = n
  · subst j
    simp [e, Real.norm_of_nonneg (pos n).le]
  · have hzero : e n j = 0 := lp.single_apply_ne ∞ n 1 hj
    rw [hzero, mul_zero, norm_zero]
    exact (pos n).le

-- Use the operator norm and addition, with the product a ⋆ b = a ∘ diag ∘ b.
def W := EndV

def asMap (a : W) : EndV := a

noncomputable abbrev ringW : NonUnitalRing W :=
  { (inferInstance : NonUnitalRing EndV) with
    mul := fun a b => (asMap a).comp (diag.comp (asMap b))
    mul_assoc := fun _ _ _ => rfl
    zero_mul := fun a => zero_comp (diag.comp (asMap a))
    mul_zero := by
      intro a
      change (asMap a).comp (diag.comp (0 : EndV)) = 0
      simp
    left_distrib := by
      intro a b c
      change (asMap a).comp (diag.comp (asMap b + asMap c)) =
        (asMap a).comp (diag.comp (asMap b)) + (asMap a).comp (diag.comp (asMap c))
      rw [comp_add, comp_add]
    right_distrib := fun a b c =>
      add_comp (asMap a) (asMap b) (diag.comp (asMap c)) }

noncomputable instance : NonUnitalNormedRing W where
  toNonUnitalRing := ringW
  toMetricSpace := (inferInstance : MetricSpace EndV)
  toNorm := (inferInstance : Norm EndV)
  norm_mul_le := fun a b => by
    change ‖(asMap a).comp (diag.comp (asMap b))‖ ≤ ‖asMap a‖ * ‖asMap b‖
    calc
      _ ≤ ‖asMap a‖ * ‖diag.comp (asMap b)‖ := opNorm_comp_le _ _
      _ ≤ ‖asMap a‖ * (‖diag‖ * ‖asMap b‖) :=
        mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ _ := by
        simpa using mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right diag_le (norm_nonneg (asMap b))) (norm_nonneg (asMap a))
  dist_eq := fun x y => dist_eq_norm_neg_add (asMap x) (asMap y)

instance : Nontrivial V :=
  ⟨⟨e 0, 0, by
    intro he
    have hn := norm_e 0
    rw [he, norm_zero] at hn
    norm_num at hn⟩⟩

noncomputable instance : NormedSpace ℝ W :=
  inferInstanceAs (NormedSpace ℝ EndV)

instance : CompleteSpace W :=
  inferInstanceAs (CompleteSpace EndV)

instance : IsScalarTower ℝ W W :=
  ⟨fun _ _ _ => rfl⟩

instance : SMulCommClass ℝ W W :=
  ⟨fun c a b => by
    change c • (asMap a).comp (diag.comp (asMap b)) = (asMap a).comp (diag.comp (c • (asMap b)))
    rw [comp_smul, comp_smul]⟩

noncomputable def action : W →ₙₐ[ℝ] EndV where
  toFun a := (asMap a).comp diag
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def coord (n : ℕ) : V →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v => v n
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun v => by
      change ‖v n‖ ≤ 1 * ‖v‖
      simpa only [one_mul] using lp.norm_apply_le_norm ENNReal.top_ne_zero v n)

theorem irr : IrreducibleAction (fun a x => action a x) := by
  intro x hx y
  have hj : ∃ j, x j ≠ 0 := by
    by_contra! hz
    apply hx
    apply Subtype.ext
    funext j
    exact hz j
  obtain ⟨j, hj⟩ := hj
  have hd : (diag x) j ≠ 0 := by
    rw [diag_apply]
    exact mul_ne_zero (pos j).ne' hj
  refine ⟨(coord j).smulRight (((diag x) j)⁻¹ • y), ?_⟩
  change (diag x) j • (((diag x) j)⁻¹ • y) = y
  rw [smul_smul, mul_inv_cancel₀ hd, one_smul]

theorem escape {ι : Type*} {U : Ultrafilter ι}
    (hU : CountablyIncomplete U) :
    ∃ ind : ι → ℕ, ∀ N : ℕ, ∀ᶠ i in (U : Filter ι), N ≤ ind i := by
  classical
  obtain ⟨s, hs, hwhole⟩ := hU
  let ind (i : ι) := if h : ∃ n, i ∉ s n then Nat.find h else 0
  refine ⟨ind, fun N => ?_⟩
  have hmissing : ∀ᶠ i in (U : Filter ι), ∃ n, i ∉ s n := by
    have hc : ∀ᶠ i in (U : Filter ι), i ∈ (⋂ n, s n)ᶜ :=
      U.compl_mem_iff_notMem.mpr hwhole
    simpa only [Set.mem_compl_iff, Set.mem_iInter, not_forall] using hc
  have hprefix : ∀ᶠ i in (U : Filter ι), ∀ n ∈ Finset.range N, i ∈ s n :=
    (eventually_all_finset _).2 (fun n _ => hs n)
  filter_upwards [hmissing, hprefix] with i hi hp
  dsimp [ind]
  rw [dif_pos hi]
  by_contra! hn
  exact Nat.find_spec hi (hp _ (Finset.mem_range.mpr hn))

end Weighted
open Weighted ContinuousLinearMap

/-- The diagonal weights preserve algebraic irreducibility at each nonzero vector.
Unit vectors on coordinates escaping to infinity lose this property in the ultrapower. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297860.main) := by
  intro h
  obtain ⟨ι, U, hU, hirr⟩ := h ℝ W V action
    ⟨1, fun a x => by
      rw [one_mul]
      change _ ≤ ‖asMap a‖ * ‖x‖
      apply (le_opNorm (action a) x).trans
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg x)
      exact ((asMap a).opNorm_comp_le diag).trans (by
        simpa using mul_le_mul_of_nonneg_left diag_le (norm_nonneg (asMap a)))⟩ irr
  obtain ⟨ind, hind⟩ := escape hU
  let x : ι → V := fun i => e (ind i)
  have hx : NormBounded x := ⟨1, fun i => le_of_eq (norm_e (ind i))⟩
  have hxn : ¬ Tendsto (fun i => ‖x i‖) (U : Filter ι) (𝓝 0) := by
    simp only [x, norm_e, tendsto_const_nhds_iff, one_ne_zero, not_false_eq_true]
  obtain ⟨a, ⟨C, hC⟩, ha⟩ := hirr x hx hxn x hx
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * C)
  have hsmall : ∀ᶠ i in (U : Filter ι), ‖action (a i) (x i) - x i‖ < (1/2 : ℝ) :=
    ha.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨i, hni, hsi⟩ := ((hind N).and hsmall).exists
  have hbound : ‖action (a i) (x i)‖ < (1/2 : ℝ) := by
    change ‖(asMap (a i)) (diag (e (ind i)))‖ < _
    calc
      _ ≤ ‖(asMap (a i))‖ * ‖diag (e (ind i))‖ := le_opNorm _ _
      _ ≤ C * w (ind i) :=
        mul_le_mul (hC i) (norm_diag_e (ind i)) (norm_nonneg _) ((norm_nonneg _).trans (hC i))
      _ < _ := by
        unfold w
        rw [mul_one_div]
        apply (div_lt_iff₀ (by positivity)).2
        exact (show C < (1 / 2 : ℝ) * ((ind i : ℝ) + 1) by
          have hcast : (N : ℝ) ≤ (ind i : ℝ) := by exact_mod_cast hni
          linarith)
  have ht := norm_sub_le (action (a i) (x i)) (action (a i) (x i) - x i)
  rw [sub_sub_cancel] at ht
  change ‖e (ind i)‖ ≤ _ at ht
  rw [norm_e] at ht
  linarith
