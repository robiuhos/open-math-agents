import OMAStatements.S_arxiv_1805_03186

open OMA.S_arxiv_1805_03186

lemma C {n : ℕ} {g : Cell n → ℕ} (G : ℕ → Fin n) (u x : ℕ)
    (hx : ∀ p ∈ primes g, (p : ℤ) ^ exponent g p ∣ x + (G p).val) :
    (∀ i, block g G i ∣ u + i.val) ↔ Nat.ModEq (period g) u x := by
  have hP : ∀ p ∈ primes g, p.Prime := by simp +contextual [primes]
  have H (s) (hs : s ⊆ primes g) (z : ℤ) (h : ∀ p ∈ s, (p : ℤ) ^ exponent g p ∣ z) :
      ((∏ p ∈ s, p ^ exponent g p : ℕ) : ℤ) ∣ z := by
    push_cast
    exact Finset.prod_dvd_of_coprime (fun p hp q hq h =>
      (Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes (hP p (hs hp)) (hP q (hs hq))).2 h)).pow) h
  rw [Nat.modEq_iff_dvd]
  constructor
  · refine fun hb => H _ subset_rfl _ fun p hp => ?_
    have := Int.natCast_dvd_natCast.2
      ((show p ^ exponent g p ∣ block g G (G p) from
        Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨hp, rfl⟩)).trans (hb (G p)))
    push_cast at this
    simpa using dvd_sub (hx p hp) this
  · intro h i
    have : (block g G i : ℤ) ∣ x + i := H ((primes g).filter (G · = i)) (Finset.filter_subset _ _) (x + i) fun p hp =>
      (Finset.mem_filter.1 hp).2 ▸ hx p (Finset.mem_filter.1 hp).1
    have h2 := (Int.natCast_dvd_natCast.2
      (show block g G i ∣ period g from
      Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))).trans h
    rw [← Int.natCast_dvd_natCast, show ((u + i : ℕ) : ℤ) = x + i - (x - u) by push_cast; ring]
    exact dvd_sub this h2

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_03186.main := by
  intro n hn x y _ _ _ g
  refine ⟨?_, fun place hv u v => and_congr (C _ u x fun p hp => ?_) (C _ v y fun p hp => ?_)⟩
  · choose place h using fun p => Finset.exists_mem_eq_sup Finset.univ
      ⟨(⟨0, hn⟩, ⟨0, hn⟩), Finset.mem_univ _⟩ fun c => (g c).factorization p
    exact ⟨place, fun p _ => (h p).2.symm⟩
  · rw [← hv p hp]
    exact_mod_cast (Nat.ordProj_dvd _ _).trans (Nat.gcd_dvd_left _ _)
  · rw [← hv p hp]
    exact_mod_cast (Nat.ordProj_dvd _ _).trans (Nat.gcd_dvd_right _ _)
