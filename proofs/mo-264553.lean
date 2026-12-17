import OMAStatements.S_mo_264553
import Mathlib

-- Problem: mo-264553
-- Upstream: https://mathoverflow.net/questions/264553
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace Aux

open OMA.S_mo_264553
open Finset

lemma sum_eq {r : Nat} (f : Fin r → Int) : finSumInt f = ∑ i, f i := by
  induction r with
  | zero => simp [finSumInt]
  | succ r ih =>
    rw [finSumInt, Fin.sum_univ_succ, ih]

lemma sum_five (f : Fin 5 → Int) :
    finSumInt f = f 0 + f 1 + f 2 + f 3 + f 4 := by
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + 0)))) = _
  ring

lemma sym (r : Nat) (D E : Pic r) : inter r D E = inter r E D := by
  simp [inter, mul_comm]

lemma scaleL (r : Nat) (a : Int) (D E : Pic r) :
    inter r (picScale a D) E = a * inter r D E := by
  simp only [inter, picScale, sum_eq, mul_assoc, ← Finset.mul_sum]
  ring

lemma scaleR (r : Nat) (a : Int) (D E : Pic r) :
    inter r D (picScale a E) = a * inter r D E := by
  rw [sym r D, scaleL, sym r E D]

lemma subL (r : Nat) (D E F : Pic r) :
    inter r (picSub D E) F = inter r D F - inter r E F := by
  simp only [inter, picSub, sum_eq, sub_mul, Finset.sum_sub_distrib]
  ring

lemma subR (r : Nat) (D E F : Pic r) :
    inter r F (picSub D E) = inter r F D - inter r F E := by
  rw [sym r F, subL, sym r D F, sym r E F]

lemma sum_even {r : Nat} (f : Fin r → Int) (hf : ∀ i, Even (f i)) :
    Even (finSumInt f) := by
  induction r with
  | zero => exact ⟨0, rfl⟩
  | succ r ih =>
    change Even (f 0 + finSumInt (fun i => f i.succ))
    exact (hf 0).add (ih _ (fun i => hf i.succ))

lemma rr_parity (r : Nat) (D : Pic r) :
    ∃ t : Int, inter r D D + inter r (antiK r) D = 2 * t := by
  have hd : Even (D.1 * D.1 + 3 * D.1) := by
    obtain ⟨t, ht⟩ := Int.even_mul_succ_self D.1
    refine ⟨t + D.1, ?_⟩
    linarith
  have hc : Even (∑ i : Fin r, D.2 i * (D.2 i - 1)) := by
    rw [← sum_eq]
    exact sum_even _ (fun i => Int.even_mul_pred_self (D.2 i))
  have heq : inter r D D + inter r (antiK r) D =
      (D.1 * D.1 + 3 * D.1) - ∑ i : Fin r, D.2 i * (D.2 i - 1) := by
    simp only [inter, antiK, sum_eq, neg_mul, one_mul, Finset.sum_neg_distrib,
      mul_sub, Finset.sum_sub_distrib, mul_one]
    ring
  rw [heq]
  exact even_iff_exists_two_mul.mp (hd.sub hc)

lemma hodge_five (C : Pic 5) (h : inter 5 (antiK 5) C = 0)
    (hne : C ≠ picZero 5) : inter 5 C C ≤ -2 ∧ ∃ t : Int, inter 5 C C = 2 * t := by
  have hs : 3 * C.1 + C.2 0 + C.2 1 + C.2 2 + C.2 3 + C.2 4 = 0 := by
    simp only [inter, antiK, sum_five, neg_mul, one_mul] at h
    linarith
  have hneg : inter 5 C C < 0 := by
    by_contra! hn
    simp only [inter, sum_five] at hn
    have hm := congrArg (fun x : Int => x * C.1) hs
    have hsq : (C.2 0 + C.1)^2 + (C.2 1 + C.1)^2 + (C.2 2 + C.1)^2 +
        (C.2 3 + C.1)^2 + (C.2 4 + C.1)^2 ≤ 0 := by
      nlinarith only [hm, hn]
    have hz : ∀ i : Fin 5, C.2 i + C.1 = 0 := by
      intro i
      by_contra hi
      have hp := sq_pos_of_ne_zero hi
      have all : ∀ j : Fin 5, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by decide
      rcases all i with rfl | rfl | rfl | rfl | rfl <;>
        nlinarith only [hsq, hp, sq_nonneg (C.2 0 + C.1), sq_nonneg (C.2 1 + C.1),
          sq_nonneg (C.2 2 + C.1), sq_nonneg (C.2 3 + C.1), sq_nonneg (C.2 4 + C.1)]
    have hd : C.1 = 0 := by linarith [hz 0, hz 1, hz 2, hz 3, hz 4]
    apply hne
    apply Prod.ext hd
    funext i
    change C.2 i = 0
    have hi := hz i
    omega
  obtain ⟨t, ht⟩ := rr_parity 5 C
  exact ⟨by omega, t, by omega⟩

lemma even_cone (k : Nat) : In4A1Cone (picScale ((2 * k : Nat) : Int) counterDiv) := by
  refine ⟨k, k, k, k, ?_⟩
  apply Prod.ext
  · simp [picAdd, picScale, counterDiv, root4A1]
    ring
  · funext i
    fin_cases i <;> simp [picAdd, picScale, counterDiv, root4A1, vec5] <;> ring

lemma odd_span (k : Nat) : ¬ In4A1Span (picScale ((2 * k + 1 : Nat) : Int) counterDiv) := by
  rintro ⟨a0, a1, a2, a3, h⟩
  have h0 := congrArg (fun D : Pic 5 => D.2 0) h
  have h1 := congrArg (fun D : Pic 5 => D.2 1) h
  simp [picAdd, picScale, counterDiv, root4A1, vec5] at h0 h1
  omega

lemma F1_sat (D : Pic 1) (n : Nat) (hn : 0 < n)
    (h : IsEffF1 (picScale (n : Int) D)) : IsEffF1 D := by
  obtain ⟨a, b, heq⟩ := h
  have h0 := congrArg Prod.fst heq
  have h1 := congrArg (fun C : Pic 1 => C.2 0) heq
  simp [picAdd, picScale] at h0 h1
  have hn' : 0 < (n : Int) := by omega
  have hd : 0 ≤ D.1 := (mul_nonneg_iff_of_pos_left hn').mp (by omega)
  have hc : 0 ≤ D.1 + D.2 0 := (mul_nonneg_iff_of_pos_left hn').mp (by
    rw [mul_add]
    omega)
  refine ⟨(D.1 + D.2 0).toNat, D.1.toNat, ?_⟩
  apply Prod.ext
  · simp [picAdd, picScale, Int.toNat_of_nonneg hd]
  · funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [picAdd, picScale, Int.toNat_of_nonneg hd, Int.toNat_of_nonneg hc]

end Aux

open OMA.S_mo_264553 Aux

theorem OMA.solution : type_of% @OMA.S_mo_264553.main := by
  have pos (d : ℤ) (n : ℕ) (hn : 0 < n) (h : 0 ≤ (n : ℤ) * d) :=
    (mul_nonneg_iff_of_pos_left (show 0 < (n : ℤ) by omega)).mp h
  refine ⟨⟨by decide, by decide, by decide, by decide, even_cone, odd_span, hodge_five⟩,
    ⟨⟨1, 1, by decide, by decide⟩, ?_⟩, fun r D => ⟨rr_parity r D, by intros; omega⟩,
    pos, fun D n hn h => ⟨pos _ n hn h.1, pos _ n hn h.2⟩, F1_sat, ?_⟩
  · rintro ⟨a, b, _, hb⟩
    change (1 : Int) = 2 * (b : Int) at hb
    omega
  intro r P curves hadd hnef hcurves hfixed hbase D n hn hD
  have hn' : 0 < (n : Int) := by omega
  have hInd : ∀ k : Nat, ∀ D : Pic r, (inter r (antiK r) (picScale (n : Int) D)).toNat = k →
      P (picScale (n : Int) D) → P D := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro C hmeasure hC
      by_cases hp : ∀ E ∈ curves, 0 ≤ inter r C E
      · exact hbase C hp ⟨n, hn, hC⟩
      push Not at hp
      obtain ⟨E, hmem, hneg⟩ := hp
      have hE := hcurves E hmem
      have peel : ∀ m : Nat, m ≤ n → P (picSub (picScale (n : Int) C) (picScale (m : Int) E)) := by
        intro m
        induction m with
        | zero =>
          intro _
          simpa [picSub, picScale] using hC
        | succ m hm =>
          intro hmle
          have hmEff := hm (by omega)
          have hi : inter r (picSub (picScale (n : Int) C) (picScale (m : Int) E)) E < 0 := by
            rw [subL, scaleL, scaleL, hE.2.1]
            have hmul := mul_le_mul_of_nonneg_left (show inter r C E ≤ -1 by omega) hn'.le
            omega
          have hm' := hfixed _ _ hmEff hmem hi
          convert hm' using 1
          ext <;> simp [picScale, picSub] <;> ring
      have hnew := peel n le_rfl
      have hnew : P (picScale n (picSub C E)) := by
        simpa [picScale, picSub, mul_sub] using hnew
      have hdiff : inter r (antiK r) (picScale (n : Int) (picSub C E)) =
          inter r (antiK r) (picScale (n : Int) C) - (n : Int) := by
        rw [scaleR, subR, hE.2.2, scaleR]
        ring
      have hdeg := hnef _ hnew
      have hlt : (inter r (antiK r) (picScale (n : Int) (picSub C E))).toNat < k := by
        omega
      have hCE := ih _ hlt _ rfl hnew
      simpa [picAdd, picSub] using hadd _ _ hCE hE.1
  exact hInd _ D rfl hD
