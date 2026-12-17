import OMAStatements.S_oeis_a224165
import Mathlib

open OMA.S_oeis_a224165 Function

lemma c4 : g^[4] (1, 1) = (1, 1) := by decide +kernel

lemma key (y : ℤ) : g^[4] (3, y) = g^[4] (1, y) := by
  have O : oddPart 10 = 5 ∧ oddPart (-14) = -7 ∧ oddPart (-20) = -5 ∧ oddPart 16 = 1 ∧
    oddPart 4 = 1 ∧ oddPart (-2) = -1 := by decide +kernel
  show g (g (g (g _))) = g (g (g (g _)))
  simp [g, O]

lemma avoid (k : ℕ) : g^[k] (-61, 5) ≠ (1, 1) := by
  have h : ∀ p ∈ (List.range 15).map (g^[·] (-61, 5)),
      g p ∈ (List.range 15).map (g^[·] (-61, 5)) ∧ p ≠ (1, 1) := by decide +kernel
  have (k : ℕ) : g^[k] (-61, 5) ∈ (List.range 15).map (g^[·] (-61, 5)) := by
    induction k with
    | zero => exact List.mem_map.2 ⟨0, by simp, rfl⟩
    | succ k ih => rw [iterate_succ_apply']; exact (h _ ih).1
  exact (h _ (this k)).2

theorem OMA.solution : type_of% @OMA.S_oeis_a224165.main := by
  refine ⟨?_, ?_⟩
  · let f : ℕ → ℕ := fun t => (2 + 61 * 4 ^ t) / 3
    have hd (t) : 3 * f t = 2 + 61 * 4 ^ t :=
      Nat.mul_div_cancel' (by induction t <;> simp [pow_succ] at * <;> omega)
    refine Set.infinite_of_injective_forall_mem (f := f)
      (fun a b h => Nat.pow_right_injective (by norm_num : 2 ≤ 4) (by
        have := hd a; have := hd b; simp only at *; omega)) fun t => ⟨by have := hd t; omega, ?_⟩
    rintro (_ | k)
    · simp
    have := congrArg (Nat.cast (R := ℤ)) (hd t)
    push_cast at this
    have e : 1 - 3 * (2 * (f t : ℤ) - 1) = -61 * 2 ^ (2 * t + 1) := by
      rw [pow_succ, pow_mul]; linear_combination -2 * this
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hA : oddPart (-61 * 2 ^ (2 * t + 1)) = -61 := by
      rw [oddPart, show padicValInt 2 (-61 * 2 ^ (2 * t + 1)) = 2 * t + 1 by
        simp [padicValInt, Int.natAbs_mul, Int.natAbs_pow, padicValNat.mul,
          padicValNat.eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 61)],
        Int.mul_ediv_cancel _ (by positivity)]
    rw [iterate_succ_apply, show g (3, 2 * (f t : ℤ) - 1) = (-61, 5) by
      simp only [g]; rw [e, hA]; decide +kernel]
    exact avoid k
  · ext n
    simp only [zeroSet, Set.mem_setOf_eq]
    refine and_congr_right fun _ => ⟨fun h k e => h (k + 4) ?_, fun h k e => h (k + 4) ?_⟩
    · rw [iterate_add_apply, key, ← iterate_add_apply, add_comm, iterate_add_apply, e, c4]
    · rw [iterate_add_apply, ← key, ← iterate_add_apply, add_comm, iterate_add_apply, e, c4]
