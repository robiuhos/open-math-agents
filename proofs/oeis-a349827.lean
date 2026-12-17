/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Marcus Buffett (upstream commit bbfba9c4fa654a8800c10486f7b5ee44ada446cf).
Proof from @pankajarm (PR #187336, commit acbc97eb2317fa17d704fccdb9ed9e8cc4e1d492).
Source: https://github.com/pankajarm/open-math-agents/blob/acbc97eb2317fa17d704fccdb9ed9e8cc4e1d492/proofs/oeis-a349827.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_oeis_a349827
import Mathlib

namespace OMA.W259

open OMA.S_oeis_a349827

def tB (n : ℕ) : Bool :=
  n == 0 || (2 ≤ n && Nat.minFac n == n) || n == 27 || n == 30 || n == 28 || n == 33

def reachB : ℕ → ℕ → Bool
  | n, 0 => tB n
  | n, j + 1 => tB n || reachB (step n) j

lemma tB_sound (n : ℕ) (h : tB n = true) : terminal n := by
  simpa only [tB, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq,
    terminal, Nat.prime_def_minFac, or_assoc] using h

lemma reachB_sound (j : ℕ) : ∀ n, reachB n j = true → ∃ k, terminal (step^[k] n) := by
  induction j with
  | zero => intro n h; exact ⟨0, tB_sound n h⟩
  | succ j ih =>
    intro n h
    simp only [reachB, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨0, tB_sound n h⟩
    · obtain ⟨k, hk⟩ := ih _ h
      exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

lemma small : ∀ n < 240, reachB n 15 = true := by decide +kernel

lemma prod_ge (L : List ℕ) (h : ∀ x ∈ L, 2 ≤ x) : 2 ^ L.length ≤ L.prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.length_cons, List.prod_cons, pow_succ]
    rw [mul_comm (2 ^ L.length)]
    exact Nat.mul_le_mul (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

lemma key (L : List ℕ) : ∀ a : ℕ, (∀ x ∈ a :: L, 2 ≤ x) →
    (a + L.sum) * 2 ^ L.length ≤ a * L.prod + L.length * 2 ^ (L.length + 1) := by
  induction L with
  | nil => intro a _; simp
  | cons b L ih =>
    intro a h
    have ha := h a (by simp)
    have hb := h b (by simp)
    have IH := ih b (fun x hx => h x (by simp at hx ⊢; tauto))
    have hP := prod_ge L (fun x hx => h x (by simp [hx]))
    simp only [List.length_cons, List.sum_cons, List.prod_cons] at IH ⊢
    set X := 2 ^ L.length with hX
    have e1 : 2 ^ (L.length + 1) = 2 * X := pow_succ' _ _
    have e2 : 2 ^ (L.length + 1 + 1) = 4 * X := by rw [pow_succ, pow_succ]; ring
    rw [e1] at IH ⊢
    rw [e2]
    have hbP : 2 * X ≤ b * L.prod := Nat.mul_le_mul hb hP
    nlinarith

lemma pow_big (k : ℕ) (hk : 7 ≤ k) : 2 * (k + 1) ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ' 2 k]
    nlinarith

lemma big3 (n : ℕ) (hn : 240 ≤ n) (hk : 3 ≤ n.primeFactorsList.length) :
    5 * step n ≤ 4 * n := by
  unfold step
  have hprod := Nat.prod_primeFactorsList (by omega : n ≠ 0)
  have h2 : ∀ x ∈ n.primeFactorsList, 2 ≤ x := fun x hx => (Nat.prime_of_mem_primeFactorsList hx).two_le
  have hpow := prod_ge _ h2
  rw [hprod] at hpow
  generalize hL : n.primeFactorsList = L at *
  match L, hL, hk, hprod, h2, hpow with
  | a :: L', hL, hk, hprod, h2, hpow =>
    have K := key L' a h2
    simp only [List.length_cons, List.sum_cons, List.prod_cons] at K hk hprod hpow ⊢
    rw [hprod] at K
    set S := a + L'.sum
    set k := L'.length
    by_cases hk7 : k ≤ 6
    · interval_cases k <;> omega
    · rw [not_le] at hk7
      have hX := pow_big k hk7
      set X := 2 ^ k
      have e1 : 2 ^ (k + 1) = 2 * X := pow_succ' _ _
      rw [e1] at K hpow
      by_contra! hc
      have h1 : 4 * n * X < 5 * ((k + 1) * S) * X := Nat.mul_lt_mul_of_pos_right hc (by positivity)
      have h3 : 5 * (k + 1) * (S * X) ≤ 5 * (k + 1) * (n + k * (2 * X)) := Nat.mul_le_mul_left _ K
      have h4 : 5 * (k + 1) * n + 10 * k * (k + 1) * X ≤ 4 * n * X := by
        have : 5 * (k + 1) + 10 * k * (k + 1) ≤ 2 * X := by nlinarith
        nlinarith
      nlinarith

lemma step_2p (p : ℕ) (hp : p.Prime) : step (2 * p) = 2 * (p + 2) := by
  unfold step
  have h := Nat.perm_primeFactorsList_mul (by decide : 2 ≠ 0) hp.ne_zero
  rw [h.length_eq, h.sum_eq, List.length_append, List.sum_append,
    Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime Nat.prime_two]
  simp; ring

lemma len_ge2 (m : ℕ) (hm : 2 ≤ m) (hnp : ¬ m.Prime) : 2 ≤ m.primeFactorsList.length := by
  have hprod := Nat.prod_primeFactorsList (by omega : m ≠ 0)
  have h2 : ∀ x ∈ m.primeFactorsList, x.Prime := fun x hx => Nat.prime_of_mem_primeFactorsList hx
  generalize hL : m.primeFactorsList = L at *
  match L, hL, hprod, h2 with
  | [], _, hprod, _ => simp at hprod; omega
  | [a], _, hprod, h2 => simp at hprod h2; subst hprod; exact absurd h2 hnp
  | a :: b :: L, _, _, _ => simp

lemma step2_small (m : ℕ) (hm : 120 ≤ m) (hnp : ¬ m.Prime) : 5 * step (2 * m) ≤ 8 * m := by
  have h := big3 (2 * m) (by omega) (by
    rw [(Nat.perm_primeFactorsList_mul (by decide : 2 ≠ 0) (by omega : m ≠ 0)).length_eq,
      List.length_append, Nat.primeFactorsList_prime Nat.prime_two]
    have := len_ge2 m (by omega) hnp
    simp; omega)
  omega

lemma chain (p : ℕ) (hp : p.Prime) (h120 : 120 ≤ p) : ∃ j, step^[j] (2 * p) < 2 * p := by
  have s1 := step_2p p hp
  by_cases hq : (p + 2).Prime
  · have s2 := step_2p (p + 2) hq
    by_cases hr : (p + 4).Prime
    · exfalso
      have nd (x : ℕ) (hx : x.Prime) (h : 3 < x) : ¬ 3 ∣ x :=
        fun d => h.ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hx).mp d)
      have := nd p hp (by omega)
      have := nd (p+2) hq (by omega)
      have := nd (p+4) hr (by omega)
      omega
    · refine ⟨3, ?_⟩
      have := step2_small (p + 4) (by omega) hr
      change step (step (step (2*p))) < _
      rw [s1, s2, show p + 2 + 2 = p + 4 by omega]
      omega
  · refine ⟨2, ?_⟩
    have := step2_small (p + 2) (by omega) hq
    change step (step (2*p)) < _
    rw [s1]
    omega

lemma large (n : ℕ) (hn : 240 ≤ n) (hnp : ¬ n.Prime) : ∃ j, step^[j] n < n := by
  have hprod := Nat.prod_primeFactorsList (by omega : n ≠ 0)
  have h2 : ∀ x ∈ n.primeFactorsList, x.Prime := fun x hx => Nat.prime_of_mem_primeFactorsList hx
  have hlen := len_ge2 n (by omega) hnp
  by_cases h3 : 3 ≤ n.primeFactorsList.length
  · exact ⟨1, by have := big3 n hn h3; simp only [Function.iterate_one]; omega⟩
  · have hst : step n = n.primeFactorsList.length * n.primeFactorsList.sum := rfl
    generalize hL : n.primeFactorsList = L at *
    match L, hL, hprod, h2, hlen, h3 with
    | [a, b], _, hprod, h2, _, _ =>
      simp at hprod h2 hst
      obtain ⟨ha, hb⟩ := h2
      by_cases ha2 : a = 2
      · subst ha2
        rw [← hprod]
        exact chain b hb (by omega)
      · by_cases hb2 : b = 2
        · subst hb2
          rw [← hprod, mul_comm]
          exact chain a ha (by nlinarith)
        · have ha3 : 3 ≤ a := by have := ha.two_le; omega
          have hb3 : 3 ≤ b := by have := hb.two_le; omega
          refine ⟨1, ?_⟩
          simp only [Function.iterate_one]
          rw [hst, ← hprod]
          nlinarith
    | a :: b :: c :: L, _, _, _, _, h3 => simp at h3

end OMA.W259
open OMA.W259 OMA.S_oeis_a349827

theorem OMA.solution : type_of% @OMA.S_oeis_a349827.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hs : n < 240
    · exact reachB_sound 15 n (small n hs)
    · by_cases hp : n.Prime
      · exact ⟨0, Or.inr (Or.inl hp)⟩
      · obtain ⟨j, hj⟩ := large n (by omega) hp
        obtain ⟨k, hk⟩ := ih _ hj
        exact ⟨k + j, by rw [Function.iterate_add_apply]; exact hk⟩
