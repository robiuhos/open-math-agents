import OMAStatements.S_mo_435527

open Finset

namespace OMA.S_mo_435527

noncomputable def avF {α : Type*} (f : α → ℝ) (s : Finset α) : ℝ :=
  (∑ x ∈ s, f x) / s.card

/-- Deleting a least-weight element does not decrease the avF. -/
theorem pick {α : Type*} (f : α → ℝ) (s : Finset α)
    (m : ℕ) (hm : 0 < m) (hms : m ≤ s.card) :
    ∃ t ⊆ s, t.card = m ∧ avF f s ≤ avF f t := by
  classical
  by_cases heq : s.card = m
  · exact ⟨s, Subset.rfl, heq, le_rfl⟩
  have hs : s.Nonempty := card_pos.mp (hm.trans_le hms)
  obtain ⟨a, ha, hmin⟩ := s.exists_min_image f hs
  have hcard := s.card_erase_of_mem ha
  have hmErase : m ≤ (s.erase a).card := by omega
  have hs' : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have ht' : 0 < ((s.erase a).card : ℝ) := by exact_mod_cast hm.trans_le hmErase
  have hcardReal : ((s.erase a).card : ℝ) + 1 = s.card := by
    exact_mod_cast (show (s.erase a).card + 1 = s.card by omega)
  have hsum := sum_erase_add s f ha
  have hle : ((s.erase a).card : ℝ) * f a ≤ ∑ x ∈ s.erase a, f x := by
    simpa using
      (sum_le_sum (s := s.erase a) fun x hx => hmin x (mem_of_mem_erase hx))
  have havF : avF f s ≤ avF f (s.erase a) := by
    apply (div_le_div_iff₀ hs' ht').2
    rw [← hsum, ← hcardReal]
    nlinarith only [hle]
  obtain ⟨t, ht, htcard, htavF⟩ := pick f (s.erase a) m hm hmErase
  exact ⟨t, ht.trans (erase_subset a s), htcard, havF.trans htavF⟩
termination_by s.card
decreasing_by omega

theorem density_rows {n : ℕ} (edge : Fin n → Fin n → Bool)
    (X Y : Finset (Fin n)) :
    density edge X Y =
      avF (fun x => avF (fun y => if edge x y then 1 else 0) Y) X := by
  unfold density avF
  rw [sum_product, ← sum_div, div_div, mul_comm (Y.card : ℝ)]

theorem density_columns {n : ℕ} (edge : Fin n → Fin n → Bool)
    (X Y : Finset (Fin n)) :
    density edge X Y =
      avF (fun y => avF (fun x => if edge x y then 1 else 0) X) Y := by
  unfold density avF
  rw [sum_product, sum_comm, ← sum_div, div_div]

/-- For weights in the unit interval, the avF changes by at most
the fraction of elements removed. -/
theorem bound {α : Type*} (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) {t s : Finset α} (hts : t ⊆ s)
    (ht : 0 < t.card) :
    |avF f t - avF f s| ≤ ((s.card : ℝ) - t.card) / s.card := by
  classical
  have ht' : 0 < (t.card : ℝ) := by exact_mod_cast ht
  have hs' : 0 < (s.card : ℝ) := by exact_mod_cast ht.trans_le (card_le_card hts)
  have hgap : ((s \ t).card : ℝ) = (s.card : ℝ) - t.card := by
    rw [card_sdiff_of_subset hts, Nat.cast_sub (card_le_card hts)]
  have hsumNonneg (u : Finset α) : 0 ≤ ∑ x ∈ u, f x :=
    sum_nonneg fun x _ => (hf x).1
  have hsumLe (u : Finset α) : ∑ x ∈ u, f x ≤ (u.card : ℝ) := by
    simpa using (sum_le_sum (s := u) fun x _ => (hf x).2)
  have hat0 : 0 ≤ avF f t := div_nonneg (hsumNonneg t) ht'.le
  have hat1 : avF f t ≤ 1 := (div_le_iff₀ ht').2 (by simpa using hsumLe t)
  have hscale : avF f t * (t.card : ℝ) = ∑ x ∈ t, f x :=
    div_mul_cancel₀ _ ht'.ne'
  apply (le_div_iff₀ hs').2
  rw [← abs_of_pos hs', ← abs_mul, abs_of_pos hs', sub_mul,
    show avF f s * (s.card : ℝ) = ∑ x ∈ s, f x from div_mul_cancel₀ _ hs'.ne',
    ← sum_sdiff hts, abs_le]
  have hl := mul_nonneg hat0 (Nat.cast_nonneg ((s \ t).card))
  have hu := mul_le_mul_of_nonneg_right hat1 (Nat.cast_nonneg ((s \ t).card))
  have hb := hsumLe (s \ t)
  rw [hgap] at hl hu hb
  constructor <;> linarith only [hl, hu, hscale, hsumNonneg (s \ t), hb]

end OMA.S_mo_435527

open OMA.S_mo_435527

theorem OMA.solution : type_of% @OMA.S_mo_435527.main := by
  intro n hn edge ε hε hε₁
  let q := ⌈ε * n⌉₊
  let k := ⌊ε ^ 2 * n / 8⌋₊
  let m := sideSize ε n
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hr' : 0 < ε * (n : ℝ) := mul_pos hε hn'
  have hq : ε * n ≤ (q : ℝ) := Nat.le_ceil _
  have hqn : q ≤ n := Nat.ceil_le.mpr (by nlinarith only [mul_nonneg (sub_nonneg.mpr hε₁) hn'.le])
  have hqm : q ≤ m := le_min hqn (Nat.le_add_right q k)
  have hmn : m ≤ n := min_le_left _ _
  have hmqk : m ≤ q + k := min_le_right _ _
  have hrm : ε * n ≤ (m : ℝ) := hq.trans (by exact_mod_cast hqm)
  have hm' : 0 < (m : ℝ) := hr'.trans_le hrm
  have hm : 0 < m := by exact_mod_cast hm'
  have hmUniv : m ≤ (univ : Finset (Fin n)).card := by simpa using hmn
  obtain ⟨X, _, hX, hXavF⟩ :=
    pick
      (fun x : Fin n => avF (fun y : Fin n => if edge x y then 1 else 0) univ)
      univ m hm hmUniv
  obtain ⟨Y, _, hY, hYavF⟩ :=
    pick
      (fun y : Fin n => avF (fun x : Fin n => if edge x y then 1 else 0) X)
      univ m hm hmUniv
  rw [← density_rows, ← density_rows] at hXavF
  rw [← density_columns, ← density_columns] at hYavF
  have hroom (hεhalf : ε ≤ 1 / 2) (hlarge : 8 ≤ ε ^ 2 * n) : q < m := by
    have hk : 1 ≤ k := Nat.le_floor (by norm_num; linarith)
    have hqN : q ≤ n - 1 := Nat.ceil_le.mpr (by
      rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
      have hnReal : (2 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith only [mul_nonneg (sub_nonneg.mpr hεhalf) hn'.le, hnReal])
    exact lt_min (by omega) (by omega)
  refine ⟨X, Y, hX, hY, by simpa only [hX] using hrm, hXavF.trans hYavF, ?_, ?_⟩
  · intro hεhalf hlarge
    exact ⟨hX.symm ▸ hroom hεhalf hlarge, hY.symm ▸ hroom hεhalf hlarge⟩
  intro A hAX B hBY hA hB
  have hApos : 0 < A.card := by exact_mod_cast hr'.trans_le hA
  have hBpos : 0 < B.card := by exact_mod_cast hr'.trans_le hB
  have gap (a : ℕ) (ha : ε * n ≤ (a : ℝ)) : (m : ℝ) - a ≤ ε * m / 8 := by
    have hqa : q ≤ a := Nat.ceil_le.mpr ha
    have hma : m ≤ a + k := hmqk.trans (Nat.add_le_add_right hqa _)
    have hmaReal : (m : ℝ) ≤ (a : ℝ) + k := by exact_mod_cast hma
    have hk : (k : ℝ) ≤ ε ^ 2 * n / 8 := Nat.floor_le (by positivity)
    nlinarith only [hmaReal, hk, mul_nonneg hε.le (sub_nonneg.mpr hrm)]
  have hsub : A ×ˢ B ⊆ X ×ˢ Y := product_subset_product hAX hBY
  have hAB : 0 < (A ×ˢ B).card := by
    rw [card_product]
    exact Nat.mul_pos hApos hBpos
  have havF := bound
    (fun p : Fin n × Fin n => if edge p.1 p.2 then 1 else 0)
    (fun p => by split <;> norm_num) hsub hAB
  simp only [avF, card_product, Nat.cast_mul, hX, hY] at havF
  unfold density
  rw [hX, hY]
  apply havF.trans_lt
  apply (div_lt_iff₀ (mul_pos hm' hm')).2
  have ha : (A.card : ℝ) ≤ m := by
    exact_mod_cast (card_le_card hAX).trans_eq hX
  have ha0 : (0 : ℝ) < A.card := by positivity
  nlinarith only [mul_le_mul_of_nonneg_right (gap _ hA) hm'.le,
    mul_le_mul_of_nonneg_left (gap _ hB) ha0.le,
    mul_le_mul_of_nonneg_right ha (mul_pos hε hm').le,
    mul_pos (mul_pos hε hm') hm']
