import OMAStatements.S_oeis_a383501

/-! Proof. A repdigit `88…8` longer than every used term is a universal candidate: it is
admissible (no 9, and 8 is even so the rule is vacuous), it may follow any term (its first digit
8 is even), and every admissible number may follow it (an odd first digit without a 9 is at most
7 < 8). So the greedy choice always exists, the terms are distinct, every such repdigit occurs,
and right after it every admissible `m` is a candidate; a never-chosen admissible `m` would bound
infinitely many distinct terms. Hence the terms are exactly the admissible numbers. -/

open OMA.S_oeis_a383501

theorem OMA.solution : type_of% @OMA.S_oeis_a383501.main := by
  have hbr : ∀ t, ∃ b, t < b ∧ admissible b ∧
      (∀ m, follows m b) ∧ ∀ m, admissible m → follows b m := fun t => by
    let b := Nat.ofDigits 10 (List.replicate (t + 1) 8)
    have hgr : ∀ k, k ≤ Nat.ofDigits 10 (List.replicate k 8) := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [List.replicate_succ, Nat.ofDigits_cons]; omega
    have hd : Nat.digits 10 b = List.replicate (t + 1) 8 :=
      Nat.digits_ofDigits 10 (by decide) _ (by simp) (by simp)
    refine ⟨b, hgr (t + 1), ⟨by simp [hd], by
      rw [hd, List.reverse_replicate]
      exact List.isChain_replicate_of_rel _ (by simp [digitStep])⟩,
      fun _ => by rw [follows, firstDigit, hd, List.reverse_replicate, List.replicate_succ]; simp [digitStep], fun m hm => ?_⟩
    rw [follows, lastDigit, hd, List.replicate_succ]
    change firstDigit m % 2 = 1 → firstDigit m < 8
    intro hodd
    cases hdig : (Nat.digits 10 m).reverse with
    | nil => simp [firstDigit, hdig] at hodd
    | cons d ds =>
      have hmem : d ∈ Nat.digits 10 m := by
        rw [← List.mem_reverse, hdig]; simp
      have : d ≠ 9 := fun he => hm.1 (he ▸ hmem)
      have : d < 10 := Nat.digits_lt_base (by decide) hmem
      simp [firstDigit, hdig] at hodd ⊢; omega
  have hused : ∀ n, (state n).1 = (Finset.range n).image a := fun n => by
    induction n with
    | zero => simp [state]
    | succ n ih => change insert (a n) (state n).1 = _; simp [Finset.range_add_one, ih]
  have hch : ∀ n,
      admissible (a n) ∧ a n ∉ (state n).1 ∧ follows (state n).2 (a n) := fun n => by
    obtain ⟨b, hb, hadm, hin, _⟩ := hbr ((state n).1.sup id)
    exact Nat.sInf_mem (s := {m | admissible m ∧ m ∉ (state n).1 ∧ follows (state n).2 m})
      ⟨b, hadm, fun H => (not_lt_of_ge (Finset.le_sup (f := id) H)) hb, hin _⟩
  have used {i j : ℕ} (h : i < j) : a i ∈ (state j).1 := by
    rw [hused]
    exact Finset.mem_image_of_mem a (Finset.mem_range.mpr h)
  have hinj : Function.Injective a := fun i j eq => by
    have hne : ∀ {x y}, x < y → a x ≠ a y := fun {x y} h e =>
      (hch y).2.1 (e ▸ used h)
    rcases lt_trichotomy i j with h | h | h
    · exact (hne h eq).elim
    · exact h
    · exact (hne h eq.symm).elim
  have hfree : ∀ {m}, (¬ ∃ n, a n = m) → ∀ n, m ∉ (state n).1 := fun hm n h => by
    rw [hused] at h; obtain ⟨i, _, hi⟩ := Finset.mem_image.1 h; exact hm ⟨i, hi⟩
  refine ⟨hinj, fun m => ⟨fun ⟨n, h⟩ => h ▸ (hch n).1, fun hm => ?_⟩⟩
  by_contra h
  obtain ⟨N, hN⟩ := ((Set.finite_Iic m).preimage hinj.injOn).bddAbove
  obtain ⟨b, hb, hadm, hin, hout⟩ := hbr ((state (N + 1)).1.sup id)
  have hbo : ∃ j, a j = b := by
    by_contra hb'
    exact (Set.infinite_range_of_injective hinj) ((Set.finite_le_nat b).subset
      (Set.range_subset_iff.2 fun n => Nat.sInf_le ⟨hadm, hfree hb' n, hin _⟩))
  obtain ⟨j, hj⟩ := hbo
  have hlg : N < j := by
    by_contra! hjN
    exact (not_lt_of_ge (Finset.le_sup (f := id) (hj ▸ used (Nat.lt_succ_of_le hjN) :
      b ∈ (state (N + 1)).1))) hb
  have hsm : a (j + 1) ≤ m :=
    Nat.sInf_le ⟨hm, hfree h (j + 1), by change follows (a j) m; rw [hj]; exact hout m hm⟩
  have := hN hsm
  omega
