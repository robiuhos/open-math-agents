import OMAStatements.S_mo_137503
import Mathlib

-- Disproof: for N = 2 and the series 7, 1, 3, 3 + sqrt 70 the pairs (11/30, 121/30),
-- (961/40, 31/40) and (1927/72, 41/72) are three distinct positive solutions.
-- Credit: @t1c1
-- Author: Thomas Ciszek

open OMA.S_mo_137503

/-- The witness series 7, 1, 3, 3 + sqrt 70, then 1 from n = 4 on (those terms do not enter). -/
noncomputable def Xw (n : ℕ) : ℝ :=
  if n = 0 then 7 else if n = 1 then 1 else if n = 2 then 3
  else if n = 3 then 3 + √70 else 1

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_137503.main) := fun h => by
  have hS := h 2 (by norm_num) Xw fun n => by unfold Xw; split_ifs <;> positivity
  have := @hS (11 / 30, 121 / 30) ⟨by norm_num, by norm_num, ?_, ?_⟩
    (961 / 40, 31 / 40) ⟨by norm_num, by norm_num, ?_, ?_⟩
  · norm_num at this
  all_goals simp [Eq1, Eq2, Finset.sum_range_succ, Xw]; norm_num
