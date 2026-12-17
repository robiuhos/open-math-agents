import OMAStatements.S_oeis_a338632
import Mathlib

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a338632.main := by
  intro A _ ⟨R, h0, hR⟩ n hn
  obtain ⟨r, hr⟩ : ∃ r : ℕ → (ZMod 4)⟦X⟧, ∀ k, map (Int.castRingHom (ZMod 4)) (R k) = r k :=
    ⟨_, fun _ => rfl⟩
  have e1 := congrArg (map (Int.castRingHom (ZMod 4))) h0
  simp only [map_sub, map_mul, map_one, map_X, hr] at e1
  let g : (ZMod 4)⟦X⟧ := mk 1
  have hg : g = 1 + X * g := by ext (_ | j) <;> simp [g, coeff_succ_X_mul]
  have h4 : (4 : (ZMod 4)⟦X⟧) = 0 := by
    rw [← map_ofNat C 4, show (4 : ZMod 4) = 0 by rfl, map_zero]
  let t (k : ℕ) : (ZMod 4)⟦X⟧ := if k % 2 = 0 then 1 + 2 * X * g else 1
  have D (m k) : X ^ m ∣ r k - t k := by
    induction m generalizing k with
    | zero => simp
    | succ m ih =>
      have e2 := congrArg (map (Int.castRingHom (ZMod 4))) (hR k)
      simp only [map_sub, map_mul, map_one, map_X, map_natCast, hr] at e2
      have T : t k + X * (t k * t 0 - ((2 * k + 3 : ℕ) : (ZMod 4)⟦X⟧) * (t k * t (k + 1))) = 1 := by
        rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
        · simp only [t, show 2 * q % 2 = 0 by omega, show (2 * q + 1) % 2 = 1 by omega,
            Nat.zero_mod, ↓reduceIte]
          push_cast
          linear_combination (2 * X) * hg + (X ^ 3 * g ^ 2 - q * X * (1 + 2 * X * g)) * h4
        · simp only [t, show (2 * q + 1) % 2 = 1 by omega, show (2 * q + 1 + 1) % 2 = 0 by omega,
            Nat.zero_mod, ↓reduceIte]
          push_cast
          linear_combination (-(X * (1 + 2 * X * g) * (1 + q))) * h4
      rw [show r k - t k = -X * ((r k - t k) * r 0 + t k * (r 0 - t 0) -
          ((2 * k + 3 : ℕ) : (ZMod 4)⟦X⟧) * ((r k - t k) * r (k + 1) + t k * (r (k + 1) - t (k + 1))))
          by linear_combination e2 - T - r k * e1, pow_succ', neg_mul]
      exact dvd_neg.2 (mul_dvd_mul_left X (dvd_sub (dvd_add ((ih k).mul_right _) ((ih 0).mul_left _))
        ((dvd_add ((ih k).mul_right _) ((ih (k + 1)).mul_left _)).mul_left _)))
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  have h := congrArg (coeff (j + 2)) e1
  have hd := X_pow_dvd_iff.1 (D (j + 2) 0) (j + 1) (by omega)
  rw [show t 0 = 1 + X * (C 2 * g) by simp only [t, Nat.zero_mod, ↓reduceIte, map_ofNat]; ring] at hd
  simp [coeff_succ_X_mul, sub_eq_zero, g] at h hd
  have := (ZMod.intCast_eq_intCast_iff' (coeff (j + 2) A) 2 4).1 (by simp_all)
  simpa using this
