import OMAStatements.S_mo_96275
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_96275.main := by
  intro E _ _ _ F _ _ A B i hsym hinj hcomm r hr hminB
  have c (y : F) : A (i y) = i (B y) := LinearMap.congr_fun hcomm y
  refine ⟨fun ⟨_, h⟩ s x _ hx hAx => h s ⟨x, hx, hAx⟩, fun horth => ⟨?_, ?_⟩⟩
  · obtain ⟨y, hy, hBy⟩ := hr
    exact ⟨i y, fun h => hy (hinj (by simpa using h)), by rw [c, hBy, map_smul]⟩
  rintro s ⟨x, hx0, hAx⟩
  set K := LinearMap.range i
  have hz := K.sub_starProjection_mem_orthogonal x
  obtain ⟨y, hy⟩ := K.starProjection_apply_mem x
  rw [← hy] at hz
  have hAz : A (x - i y) ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal] at hz ⊢
    rintro _ ⟨w, rfl⟩
    rw [← hsym, c]
    exact hz _ ⟨_, rfl⟩
  have h0 := Submodule.disjoint_def.1 K.orthogonal_disjoint (A (i y) - s • i y)
    ⟨B y - s • y, by rw [map_sub, map_smul, c]⟩
    (by convert Kᗮ.sub_mem (Kᗮ.smul_mem s hz) hAz using 1; rw [map_sub, hAx, smul_sub]; abel)
  by_cases hy0 : y = 0
  · subst hy0
    exact horth s x (by simpa using hz) hx0 hAx
  · exact hminB s ⟨y, hy0, hinj (by rw [← c, map_smul]; exact sub_eq_zero.1 h0)⟩
