import OMAStatements.S_oeis_a322300

open OMA.S_oeis_a322300 ArithmeticFunction

theorem OMA.solution : type_of% @OMA.S_oeis_a322300.main := by
  intro hD n
  unfold a
  rw [dif_pos]
  · exact ⟨_, rfl⟩
  rcases n with _ | m
  · exact ⟨1, by simp [qualifies, cardFactors_apply_prime Nat.prime_two]⟩
  have e := Nat.gcd_eq_gcd_ab (3 ^ m) (2 ^ (m + 1))
  rw [(Nat.Coprime.pow m (m + 1) (by decide : Nat.Coprime 3 2)).gcd_eq_one] at e
  push_cast at e
  refine (hD 2 (by decide) ![2 ^ (m + 1), 3 ^ m]
    ![-(3 ^ m).gcdA (2 ^ (m + 1)), (3 ^ m).gcdB (2 ^ (m + 1))]
    (fun i => by fin_cases i <;> simp) (fun p hp => ?_) 0).elim fun t ⟨_, h⟩ => ?_
  · have := Fact.mk hp
    by_contra! o
    simp only [Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      pow_succ] at o e
    simp_rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at o
    have d := congrArg (Int.cast : ℤ → ZMod p) e
    have z := o 0
    have q := o 1
    have r := o (-1)
    push_cast at z q r d
    grind
  · have k (x : ℤ) (hx : x.toNat.Prime) : ∃ P : ℕ, P.Prime ∧ (P : ℤ) = x :=
      ⟨_, hx, Int.toNat_of_nonneg (by have := hx.two_le; omega)⟩
    obtain ⟨P, hP, eP⟩ := k _ (h 0)
    obtain ⟨Q, hQ, eQ⟩ := k _ (h 1)
    simp at eP eQ
    have : 2 ^ (m + 1) * Q = 3 ^ m * P + 1 := by
      have : (2 : ℤ) ^ (m + 1) * Q = 3 ^ m * P + 1 := by rw [eP, eQ]; linear_combination -e
      exact_mod_cast this
    refine ⟨3 ^ m * P, mul_pos (by positivity) hP.pos, ?_, ?_⟩
    · rw [cardFactors_mul (by positivity) hP.ne_zero]
      simp [Nat.prime_three, hP]
    · rw [← this, cardFactors_mul (by positivity) hQ.ne_zero]
      simp [Nat.prime_two, hQ]
