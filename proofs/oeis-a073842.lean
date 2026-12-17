import OMAStatements.S_oeis_a073842
import Mathlib

/-!
Proof that A073842 is a rearrangement of the positive integers.

Following Franklin T. Adams-Watters, let `f` be the involution with `f (m^(2^k)) = m^(2^(k+1))`
for even `k` and `m^(2^(k-1))` for odd `k`, `m` not a square, defined here by recursion on
`Nat.sqrt`. By strong induction the earlier terms `a(1), ..., a(n-1)` are `f 1, ..., f (n-1)`,
so a value `r` is used iff `f r < n`. Every root `r` of `n` other than `f n` has `f r < n`,
hence is used; so the greedy step returns `f n`, either as the only free root or, when no root
is free, as the power `n^2`. An involution of the positive integers is a bijection.
-/


namespace A73842

open OMA.S_oeis_a073842

/-- Adams-Watters's closed form of A073842: either `n * n` or the square root of `n`. -/
def f (n : ℕ) : ℕ :=
  if h : n ≤ 1 then n
  else if Nat.sqrt n * Nat.sqrt n = n then
    (if f (Nat.sqrt n) = n then Nat.sqrt n else n * n)
  else n * n
termination_by n
decreasing_by exact Nat.sqrt_lt_self (by omega)

lemma f_le_one {n : ℕ} (h : n ≤ 1) : f n = n := by
  rw [f]; simp [h]

lemma f_shape (n : ℕ) (h : 2 ≤ n) :
    f n = n * n ∨ (2 ≤ f n ∧ f n * f n = n ∧ f (f n) = n) := by
  rw [f, dif_neg (by omega)]
  split_ifs with hs ht
  · right
    refine ⟨?_, hs, ht⟩
    by_contra! hsmall
    have he := f_le_one (show Nat.sqrt n ≤ 1 by omega)
    omega
  · exact Or.inl rfl
  · exact Or.inl rfl

lemma f_invol (n : ℕ) : f (f n) = n := by
  by_cases h : n ≤ 1
  · rw [f_le_one h, f_le_one h]
  rcases f_shape n (by omega) with hs | ⟨_, _, hi⟩
  · rw [hs, f, dif_neg (by nlinarith), Nat.sqrt_eq, if_pos rfl, if_pos hs]
  · exact hi

lemma f_pos {n : ℕ} (h : 1 ≤ n) : 1 ≤ f n := by
  by_contra! hn
  have := f_le_one (show f n ≤ 1 by omega)
  rw [f_invol] at this
  omega

/-- A root `r ≠ f n` of `n` was produced earlier: `f r < n`. -/
lemma root_lt {n r j : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) (hrn : r ≠ n) (hj : r ^ j = n)
    (hne : r ≠ f n) : f r < n := by
  have hr2 : 2 ≤ r := by
    by_contra hc
    have : r = 1 := by omega
    subst this; simp at hj; omega
  have hj2 : 2 ≤ j := by
    by_contra hc
    interval_cases j <;> simp at hj <;> omega
  have hrr : r * r ≤ n := by
    rw [← hj, ← sq]
    exact Nat.pow_le_pow_right hr hj2
  have hne' : f r ≠ n := fun h => hne (by rw [← h, f_invol])
  rcases f_shape r hr2 with h | ⟨h1, h2, _⟩
  · omega
  · have : f r < r := by nlinarith
    nlinarith

/-- The general first-hit lemma for `find?` over `List.range`. -/
lemma find_range (p : ℕ → Bool) (m x : ℕ) (hx : x < m) (hp : p x = true)
    (hlt : ∀ y < x, p y = false) : (List.range m).find? p = some x := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.find?_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hx with h | h
    · rw [ih h]; rfl
    · subst h
      have : (List.range x).find? p = none := by
        rw [List.find?_eq_none]
        intro y hy
        simp only [List.mem_range] at hy
        simp [hlt y hy]
      rw [this]; simp [hp]

def pre (n : ℕ) : List ℕ := (List.range n).map (fun i => f (i + 1))

lemma mem_pre {n r : ℕ} (hr : 1 ≤ r) : r ∈ pre n ↔ f r ≤ n := by
  simp only [pre, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [f_invol]; omega
  · intro h
    have := f_pos hr
    refine ⟨f r - 1, by omega, ?_⟩
    rw [show f r - 1 + 1 = f r by omega, f_invol]

lemma next_pre (n : ℕ) (hn : 1 ≤ n) : next n (pre (n - 1)) = f n := by
  unfold next
  by_cases h1 : n = 1
  · subst h1; simp [f_le_one]
  rw [if_neg h1]
  have hn2 : 2 ≤ n := by omega
  rcases f_shape n hn2 with hf | ⟨hf1, hf2, _⟩
  · -- no root is free; the square is
    have hnone : (List.range (n + 1)).find? (fun r =>
        decide (1 ≤ r ∧ r ≠ n ∧ (∃ j < n + 1, r ^ j = n) ∧ r ∉ pre (n - 1))) = none := by
      rw [List.find?_eq_none]
      intro r hrange
      have := List.mem_range.mp hrange
      simp only [decide_eq_true_eq, not_and, not_not]
      rintro hr hrn ⟨j, _, hj⟩
      rw [mem_pre hr]
      have : r ≠ f n := by
        rw [hf]
        intro h
        nlinarith
      have := root_lt hn2 hr hrn hj this
      omega
    rw [hnone]
    have hsome : (List.range (n + 2)).find? (fun k => decide (2 ≤ k ∧ n ^ k ∉ pre (n - 1)))
        = some 2 := by
      apply find_range _ _ _ (by omega)
      · simp only [decide_eq_true_eq]
        refine ⟨le_rfl, ?_⟩
        have hpos : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (by omega)
        rw [mem_pre hpos, show n ^ 2 = n * n by ring, ← hf, f_invol]
        omega
      · intro y hy
        simp only [decide_eq_false_iff_not, not_and]
        intro h; omega
    rw [hsome]
    simp only
    rw [hf]; ring
  · -- the square root `f n` is the only free root
    have hsome : (List.range (n + 1)).find? (fun r =>
        decide (1 ≤ r ∧ r ≠ n ∧ (∃ j < n + 1, r ^ j = n) ∧ r ∉ pre (n - 1))) = some (f n) := by
      have hlt : f n < n := by nlinarith
      apply find_range _ _ _ (by omega)
      · simp only [decide_eq_true_eq]
        refine ⟨by omega, by omega, ⟨2, by omega, by rw [sq]; exact hf2⟩, ?_⟩
        rw [mem_pre (by omega), f_invol]
        omega
      · intro y hy
        simp only [decide_eq_false_iff_not, not_and, not_not]
        rintro hr hrn ⟨j, _, hj⟩
        rw [mem_pre hr]
        have := root_lt hn2 hr hrn hj (by omega)
        omega
    rw [hsome]

lemma terms_eq (n : ℕ) : terms n = pre n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [terms, ih, next_pre' n]
    simp [pre, List.range_succ]
where
  next_pre' (n : ℕ) : next (n + 1) (pre n) = f (n + 1) := next_pre (n + 1) (by omega)

lemma a_eq (n : ℕ) (hn : 1 ≤ n) : a n = f n := by
  rw [a, terms_eq]; exact next_pre n hn

end A73842

open A73842 in
theorem OMA.solution : type_of% @OMA.S_oeis_a073842.main := by
  refine ⟨fun n hn => by rw [a_eq n hn]; exact f_pos hn, fun m hm => ⟨f m, ⟨f_pos hm, ?_⟩, ?_⟩⟩
  · rw [a_eq _ (f_pos hm), f_invol]
  · rintro n ⟨hn, h⟩
    rw [a_eq n hn] at h
    rw [← h, f_invol]
