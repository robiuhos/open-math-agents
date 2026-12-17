import OMAStatements.S_oeis_a341920
import Mathlib

-- Problem: oeis-a341920
-- Upstream: https://oeis.org/A341920
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a341920.main := by
  intro n hn
  have : (5 * n - 3 : ℚ) ≠ 0 := by
    have : (1 : ℚ) ≤ n := by exact_mod_cast hn
    linarith
  rw [OMA.S_oeis_a341920.a, OMA.S_oeis_a341920.a, Nat.cast_choose ℚ (by omega : n ≤ 3 * n),
    Nat.cast_choose ℚ (by omega : n + 1 ≤ 3 * (n + 1)), show 3 * (n + 1) - (n + 1) = 2 * n + 1 + 1 by omega,
    show 3 * n - n = 2 * n by omega, show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring]
  simp only [Nat.factorial_succ]
  push_cast
  field_simp
  ring
