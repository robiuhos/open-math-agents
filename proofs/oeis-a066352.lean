import OMAStatements.S_oeis_a066352

namespace Pillai

open OMA.S_oeis_a066352
open Function
open Real (log log_nonneg log_pow log_le_log)

def pool (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter (fun p => p = 1 ∨ Nat.Prime p)

lemma mem {p n : ℕ} :
    p ∈ pool n ↔ p ≤ n ∧ (p = 1 ∨ Nat.Prime p) := by
  simp [pool]

lemma step_lt {n : ℕ} (hn : 0 < n) : step n < n := by
  have h₁ : 1 ∈ pool n := mem.mpr ⟨hn, Or.inl rfl⟩
  have hp : 1 ≤ (pool n).sup id := Finset.le_sup (f := id) h₁
  change n - (pool n).sup id < n
  omega

lemma hit : ∀ k n : ℕ, n ≤ k → (step^[k]) n = 0 := by
  intro k
  induction k with
  | zero =>
      intro n hn
      simpa using hn
  | succ k ih =>
      intro n hn
      rw [iterate_succ_apply]
      apply ih
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp [step]
      · have := step_lt hpos
        omega

lemma count_le (n : ℕ) : termCount n ≤ n :=
  Nat.sInf_le (show n ∈ {k : ℕ | (step^[k]) n = 0} from hit n n le_rfl)

lemma count_step (n : ℕ) : termCount n ≤ termCount (step n) + 1 := by
  have hhit : (step^[termCount (step n)]) (step n) = 0 :=
    Nat.sInf_mem (s := {k : ℕ | (step^[k]) (step n) = 0})
      ⟨step n, hit (step n) (step n) le_rfl⟩
  apply Nat.sInf_le
  change (step^[termCount (step n) + 1]) n = 0
  rwa [iterate_succ_apply]

/-- The gap containing the input bounds the remainder after a greedy step. -/
lemma gap (h : Cramer) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, (step n : ℝ) ≤ C * log (n : ℝ) ^ 2 := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, le_max_right _ _, fun n => ?_⟩
  by_cases hn : 2 ≤ n
  · have h₂ : 2 ∈ pool n := mem.mpr ⟨hn, Or.inr Nat.prime_two⟩
    obtain ⟨p, hp, hsup⟩ := Finset.exists_mem_eq_sup _ ⟨2, h₂⟩ id
    change (pool n).sup id = p at hsup
    have le (r : ℕ) (hr : r ∈ pool n) : r ≤ p :=
      hsup ▸ (show r ≤ (pool n).sup id from Finset.le_sup (f := id) hr)
    have hp₂ := le 2 h₂
    obtain ⟨hpn, primeP⟩ := mem.mp hp
    have primeP' : Nat.Prime p := primeP.resolve_left (by omega)
    have hex : ∃ q : ℕ, n < q ∧ Nat.Prime q :=
      Nat.exists_infinite_primes (n + 1)
    let q := Nat.find hex
    obtain ⟨hnq, primeQ⟩ : n < q ∧ Nat.Prime q := Nat.find_spec hex
    have hgap (r : ℕ) (hpr : p < r) (hrq : r < q) (hr : Nat.Prime r) : False := by
      by_cases hrn : r ≤ n
      · exact hpr.not_ge (le r (mem.mpr ⟨hrn, Or.inr hr⟩))
      · exact hrq.not_ge (Nat.find_min' hex ⟨by omega, hr⟩)
    have hl : log (p : ℝ) ≤ log (n : ℝ) :=
      log_le_log (by exact_mod_cast (show 0 < p by omega)) (by exact_mod_cast hpn)
    have hl₀ : 0 ≤ log (p : ℝ) :=
      log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
    have hstep : step n = n - p := congrArg (n - ·) hsup
    calc
      (step n : ℝ) = (n : ℝ) - (p : ℝ) := by rw [hstep, Nat.cast_sub hpn]
      _ ≤ (q : ℝ) - (p : ℝ) := sub_le_sub_right (by exact_mod_cast hnq.le) _
      _ ≤ C * log (p : ℝ) ^ 2 :=
        hC p q primeP' primeQ (hpn.trans_lt hnq) hgap
      _ ≤ max C 0 * log (p : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
      _ ≤ max C 0 * log (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left ((sq_le_sq₀ hl₀ (hl₀.trans hl)).2 hl)
          (le_max_right _ _)
  · have hz : step n = 0 := by
      have : n ≤ 1 := by omega
      interval_cases n <;> decide
    rw [hz, Nat.cast_zero]
    exact mul_nonneg (le_max_right _ _) (sq_nonneg _)

lemma monoT : Monotone tower :=
  monotone_nat_of_le_succ fun k => (Nat.lt_two_pow_self (n := tower k)).le

lemma grow (k : ℕ) : k + 1 ≤ tower k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      exact Nat.succ_le_of_lt (ih.trans_lt Nat.lt_two_pow_self)

lemma spec (n : ℕ) : n ≤ tower (logStar n) :=
  Nat.sInf_mem (s := {k : ℕ | n ≤ tower k}) ⟨n, (Nat.le_succ n).trans (grow n)⟩

/-- Cubing the tower thresholds absorbs the squared logarithm for all sufficiently large heights. -/
lemma cube (h : Cramer) :
    ∃ L : ℕ, ∀ k n : ℕ, L ≤ k → n ≤ tower (k + 1) ^ 3 → step n ≤ tower k ^ 3 := by
  obtain ⟨C, hC₀, hC⟩ := gap h
  obtain ⟨L, hL⟩ := exists_nat_ge (C * (3 * log 2) ^ 2)
  refine ⟨L, fun k n hk hn => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn₀
  · simp [step]
  · have hc : C * (3 * log 2) ^ 2 ≤ (tower k : ℝ) := by
      exact hL.trans (by exact_mod_cast hk.trans ((Nat.le_succ k).trans (grow k)))
    have hl : log (n : ℝ) ≤ 3 * log 2 * (tower k : ℝ) := by
      have hle : (n : ℝ) ≤ ((2 : ℝ) ^ tower k) ^ 3 := by
        exact_mod_cast hn
      calc
        log (n : ℝ) ≤ log (((2 : ℝ) ^ tower k) ^ 3) :=
          log_le_log (by exact_mod_cast hn₀) hle
        _ = 3 * log 2 * (tower k : ℝ) := by
          rw [log_pow, log_pow]
          push_cast
          ring
    have hl₀ : 0 ≤ log (n : ℝ) :=
      log_nonneg (by exact_mod_cast hn₀)
    have hb : (step n : ℝ) ≤ (tower k : ℝ) ^ 3 := by
      calc
        (step n : ℝ) ≤ C * log (n : ℝ) ^ 2 := hC n
        _ ≤ C * (3 * log 2 * (tower k : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left ((sq_le_sq₀ hl₀ (hl₀.trans hl)).2 hl) hC₀
        _ = (C * (3 * log 2) ^ 2) * (tower k : ℝ) ^ 2 := by ring
        _ ≤ (tower k : ℝ) * (tower k : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hc (sq_nonneg _)
        _ = (tower k : ℝ) ^ 3 := by ring
    exact_mod_cast hb

lemma height (h : Cramer) :
    ∃ B : ℕ, ∀ k n : ℕ, n ≤ tower k → termCount n ≤ k + B := by
  obtain ⟨L, hL⟩ := cube h
  refine ⟨tower L ^ 3, fun k n hn => ?_⟩
  have shift : ∀ j m : ℕ, m ≤ tower (L + j) ^ 3 → termCount m ≤ j + tower L ^ 3 := by
    intro j
    induction j with
    | zero =>
        intro m hm
        exact (count_le m).trans (by simpa using hm)
    | succ j ih =>
        intro m hm
        have hstep := hL (L + j) m (Nat.le_add_right L j) hm
        have hc := ih (step m) hstep
        have := count_step m
        omega
  have hs : tower k ≤ tower (L + k) ^ 3 := by
    refine (monoT (Nat.le_add_left k L)).trans ?_
    have ht : 1 ≤ tower (L + k) := (Nat.zero_lt_succ _).trans_le (grow _)
    exact le_self_pow ht (by decide)
  exact shift k n (hn.trans hs)

end Pillai

open OMA.S_oeis_a066352 Pillai in
theorem OMA.solution : type_of% @OMA.S_oeis_a066352.main := by
  intro h
  obtain ⟨B, hB⟩ := height h
  have bound (m : ℕ) (hm : 1 ≤ m) : m + B ≤ (B+1)*m := by
    nlinarith
  constructor
  · apply Asymptotics.IsBigO.of_bound (B + 1 : ℝ)
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
    have ht := spec n
    have hl : 1 ≤ logStar n := by
      by_contra! hl
      have hz : logStar n = 0 := by omega
      rw [hz, tower] at ht
      omega
    have hc := (hB _ _ ht).trans (bound _ hl)
    simpa only [norm_natCast, Nat.cast_add, Nat.cast_one, Nat.cast_mul] using
      (show (termCount n : ℝ) ≤ (((B + 1) * logStar n : ℕ) : ℝ) by exact_mod_cast hc)
  · let K := B + 1
    have hK : 0 < K := Nat.succ_pos B
    refine ⟨K, hK, fun n hn hne => ?_⟩
    have ha : termCount (a n) = n := Nat.sInf_mem hne
    have hq : 1 ≤ n / K := (Nat.le_div_iff_mul_le hK).2 (by simpa using hn)
    by_contra! hsmall
    have hc := hB (n / K - 1) (a n) hsmall
    rw [ha] at hc
    have hlt : n / K - 1 + B < K * (n / K) :=
      lt_of_lt_of_le (by omega : n / K - 1 + B < n / K + B) (bound _ hq)
    exact (not_lt_of_ge (Nat.mul_div_le n K)) (hc.trans_lt hlt)
