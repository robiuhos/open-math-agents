import OMAStatements.S_mo_188323

/-!
Proof for mo-188323. For a discrete index space Y, C_0(Y) is the algebra of complex functions on Y
vanishing at infinity; each of its elements has countable support, so C_0(Y) is a Z* algebra when
Y is uncountable. Take A = C_0(Y) with Y of the size of the power set of the naturals, and
B = C_0(Y') with Y' of the size of the power set of N + A x A.

Given an extension C and c in C, the image q(c) has countable support S. For y outside S lift the
indicator e_y to u_y in C; then c u_y and u_y c lie in the image of A, giving a pair in A x A. By
Cantor's theorem the map sending y in S to a natural number code and y outside S to its pair is
not injective, so two different y, y' outside S have the same pair. Then d = u_y - u_y' is not
zero and c d = d c = 0.
-/

open OMA.S_mo_188323 Filter Topology
open scoped ZeroAtInfty

universe v

namespace M188323

variable {Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y]

theorem supp (f : C₀(Y, ℂ)) : (f ⁻¹' {0})ᶜ.Countable := by
  have h := zero_at_infty f
  rw [cocompact_eq_cofinite] at h
  simpa [ker_nhds] using h.countable_compl_preimage_ker

/-- The indicator of the point `j` of a discrete space, as an element of `C₀`. -/
noncomputable def e (j : Y) : C₀(Y, ℂ) :=
  ⟨⟨Set.indicator {j} 1, continuous_of_discreteTopology⟩, by
    rw [cocompact_eq_cofinite]
    exact tendsto_nhds_of_eventually_eq (eventually_cofinite.2 ((Set.finite_singleton j).subset
      fun y hy => by_contra fun h => hy (Set.indicator_of_notMem h _)))⟩

open Classical in
theorem ev (j y : Y) : e j y = if y = j then 1 else 0 := by
  by_cases h : y = j <;> simp [e, h]

theorem ann (f : C₀(Y, ℂ)) (j : Y) (hj : f j = 0) : f * e j = 0 ∧ e j * f = 0 := by
  constructor <;> ext y <;> by_cases h : y = j <;> simp_all [ev]

theorem ne (j : Y) : e j ≠ 0 := fun h => by simpa [ev] using DFunLike.congr_fun h j

theorem zstar (hY : ¬ Countable Y) : IsZStar C₀(Y, ℂ) := fun f => by
  obtain ⟨j, hj⟩ : ∃ j, f j = 0 := by
    by_contra! h
    exact hY (Set.countable_univ_iff.1 ((supp f).mono fun y _ => h y))
  exact ⟨e j, ne j, ann f j hj⟩

theorem ext {A : Type} [NonUnitalCStarAlgebra A] {C : Type v}
    [NonUnitalCStarAlgebra C] (i : A →⋆ₙₐ[ℂ] C)
    (q : C →⋆ₙₐ[ℂ] C₀((Σ _ : Set (ℕ ⊕ (A × A)), Unit), ℂ)) (hq : Function.Surjective q)
    (hex : ∀ c : C, q c = 0 ↔ ∃ a : A, i a = c) : IsZStar C := by
  intro c
  obtain ⟨enc, henc⟩ := Set.countable_iff_exists_injOn.mp (supp (q c))
  choose u hu using fun y => hq (e y)
  have hl (y) (hy : q c y = 0) : ∃ a : A, i a = c * u y :=
    (hex _).mp (by rw [map_mul, hu]; exact (ann (q c) y hy).1)
  have hr (y) (hy : q c y = 0) : ∃ a : A, i a = u y * c :=
    (hex _).mp (by rw [map_mul, hu]; exact (ann (q c) y hy).2)
  classical
  have hninj := Function.cantor_injective (fun s : Set (ℕ ⊕ (A × A)) =>
    if h : q c ⟨s, ()⟩ = 0 then
      (Sum.inr ((hl ⟨s, ()⟩ h).choose, (hr ⟨s, ()⟩ h).choose) : ℕ ⊕ (A × A))
    else Sum.inl (enc ⟨s, ()⟩))
  rw [Function.Injective] at hninj
  push Not at hninj
  obtain ⟨s, s', hss, hne⟩ := hninj
  have hyy : (⟨s, ()⟩ : Σ _ : Set (ℕ ⊕ (A × A)), Unit) ≠ ⟨s', ()⟩ :=
    fun h => hne (congrArg Sigma.fst h)
  by_cases h1 : q c ⟨s, ()⟩ = 0 <;> by_cases h2 : q c ⟨s', ()⟩ = 0 <;> simp [h1, h2] at hss
  · refine ⟨u ⟨s, ()⟩ - u ⟨s', ()⟩, fun h0 => ?_, ?_, ?_⟩
    · have h3 := DFunLike.congr_fun (congrArg q h0) ⟨s, ()⟩
      simp [hu, ev, hyy] at h3
    · rw [mul_sub, ← (hl _ h1).choose_spec, ← (hl _ h2).choose_spec, hss.1, sub_self]
    · rw [sub_mul, ← (hr _ h1).choose_spec, ← (hr _ h2).choose_spec, hss.2, sub_self]
  · exact absurd (henc h1 h2 hss) hyy

theorem unc (X : Type) (g : ℕ → X) (hg : Function.Injective g) :
    ¬ Countable (Σ _ : Set X, Unit) := fun _ => by
  obtain ⟨f, hf⟩ := exists_injective_nat (Σ _ : Set X, Unit)
  exact Function.cantor_injective (fun s : Set X => g (f ⟨s, ()⟩))
    fun s s' hss => congrArg Sigma.fst (hf (hg hss))

end M188323

open M188323 in
theorem OMA.solution : type_of% @OMA.S_mo_188323.main :=
  ⟨C₀((Σ _ : Set ℕ, Unit), ℂ),
    C₀((Σ _ : Set (ℕ ⊕ (C₀((Σ _ : Set ℕ, Unit), ℂ) × C₀((Σ _ : Set ℕ, Unit), ℂ))), Unit), ℂ),
    inferInstance, inferInstance, zstar (unc ℕ id Function.injective_id),
    zstar (unc _ Sum.inl Sum.inl_injective), fun _ _ i q _ hq hex => ext i q hq hex⟩
