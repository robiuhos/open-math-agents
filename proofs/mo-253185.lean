import OMAStatements.S_mo_253185
import Mathlib

/-!
# A binary digit test for maximum-degree deletion sequences

Source: https://mathoverflow.net/questions/253185
Credit: @sachii-z

Track, for each order and position, the difference between its partial degree
and the input prefix. A strictly positive difference can never become nonpositive.
A difference at most minus the number of possible edges minus one stays at or
below that threshold. These two saturation rules give finitely many states.
-/

namespace DigitsTest

open Finset OMA.S_mo_253185
variable {n : ℕ} {I : Type}

def extend (a : I → ℕ) (b : I → Fin 2) (i : I) : ℕ :=
  2 * a i + (b i).val

def half (a : I → ℕ) (i : I) : ℕ := a i / 2

def low (a : I → ℕ) (i : I) : Fin 2 :=
  ⟨a i % 2, Nat.mod_lt _ (by decide)⟩

lemma joinBits (a : I → ℕ) : extend (half a) (low a) = a := by
  funext i
  simp only [extend, half, low]
  omega

lemma smaller {a : I → ℕ} {k : ℕ} (h : ∀ i, a i < 2 ^ (k+1))
    (i : I) : half a i < 2 ^ k := by
  have hi := h i
  rw [pow_succ] at hi
  unfold half
  omega

lemma encode_lt {k : ℕ} (d : Fin n → ℕ) (h : ∀ i, d i < 2 ^ k) :
    ∃ bs : List (Column n), decode bs = d := by
  induction k generalizing d with
  | zero =>
    refine ⟨[], funext fun i => ?_⟩
    have hi := h i
    change 0 = d i
    omega
  | succ k ih =>
    obtain ⟨bs, hbs⟩ := ih (half d) (smaller h)
    refine ⟨low d :: bs, ?_⟩
    change extend (decode bs) (low d) = d
    rw [hbs, joinBits]

lemma decode_lt (bs : List (Column n)) (i : Fin n) :
    decode bs i < 2 ^ bs.length := by
  induction bs with
  | nil => simp [decode]
  | cons b bs ih =>
    have hb := (b i).isLt
    simp only [List.length_cons, pow_succ, decode]
    omega

def bound (n : ℕ) : ℕ := Fintype.card (Edge n) + 1

abbrev Cell (n : ℕ) := ↥(Icc (-(bound n : ℤ)) 1)
abbrev Table (n : ℕ) := Equiv.Perm (Fin n) → Fin n → Cell n

def clip (n : ℕ) (z : ℤ) : Cell n :=
  ⟨max (-(bound n : ℤ)) (min 1 z), mem_Icc.mpr
    ⟨le_max_left _ _, max_le (by have := Int.natCast_nonneg (bound n); omega) (min_le_left _ _)⟩⟩

lemma clip_update (n : ℕ) (z : ℤ) (u t : ℕ)
    (hu : u ≤ bound n) (ht : t ≤ 1) :
    clip n (2 * (clip n z).val + u - t) = clip n (2 * z + u - t) := by
  apply Subtype.ext
  simp only [clip, max_def, min_def]
  split_ifs <;> omega

lemma clip_eq_zero (n a b : ℕ) :
    (clip n ((a : ℤ) - b)).val = 0 ↔ a = b := by
  have hb : 0 < bound n := Nat.succ_pos _
  simp only [clip, max_def, min_def]
  split_ifs <;> omega

lemma clip_nonpos (n a b : ℕ) :
    (clip n ((a : ℤ) - b)).val ≤ 0 ↔ a ≤ b := by
  have hb : 0 < bound n := Nat.succ_pos _
  simp only [clip, max_def, min_def]
  split_ifs <;> omega

def diffTable (w : Edge n → ℕ) (d : Fin n → ℕ) : Table n :=
  fun p i => clip n ((profile w p i : ℤ) - d i)

def tick (b : Column n) (s : Table n) (m : Edge n → Fin 2) : Table n :=
  fun p i => clip n (2 * (s p i).val + (profile (fun e => (m e).val) p i : ℤ) - (b i).val)

def advance (b : Column n) (states : Finset (Table n)) : Finset (Table n) :=
  states.biUnion fun s => univ.image (tick b s)

def start (n : ℕ) : Finset (Table n) := {fun _ _ => clip n 0}

def good (s : Table n) : Prop :=
  (∃ p, ∀ i, (s p i).val = 0) ∧
    ∀ p i, (∀ j, j < i → (s p j).val = 0) → (s p i).val ≤ 0

instance (s : Table n) : Decidable (good s) := by unfold good; infer_instance

def test (n : ℕ) : DigitTest n where
  State := Finset (Table n)
  finite_state := inferInstance
  start := start n
  step := advance
  accept states := decide (∃ s ∈ states, good s)

lemma profile_ext (w : Edge n → ℕ) (m : Edge n → Fin 2)
    (p : Equiv.Perm (Fin n)) (i : Fin n) :
    profile (extend w m) p i = 2 * profile w p i + profile (fun e => (m e).val) p i := by
  unfold profile
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  split <;> simp_all [extend]

lemma mask_bound (m : Edge n → Fin 2) (p : Equiv.Perm (Fin n)) (i : Fin n) :
    profile (fun e => (m e).val) p i ≤ bound n := by
  unfold profile
  calc
    _ ≤ ∑ _e : Edge n, 1 := by
      apply sum_le_sum
      intro e _
      have he := (m e).isLt
      split
      · exact Nat.le_of_lt_succ he
      · exact Nat.zero_le _
    _ ≤ bound n := by simp [bound]

lemma tick_eq (b : Column n) (w : Edge n → ℕ)
    (d : Fin n → ℕ) (m : Edge n → Fin 2) :
    tick b (diffTable w d) m = diffTable (extend w m) (extend d b) := by
  funext p i
  unfold tick diffTable
  rw [clip_update n _ _ _ (mask_bound m p i) (by have := (b i).isLt; omega)]
  rw [profile_ext]
  congr 1
  simp only [extend, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  omega

/-- Exact invariant, including the converse: every reach table comes from
one common choice of multiplicities for all permutations and positions. -/
lemma reach (bs : List (Column n)) (s : Table n) :
    s ∈ bs.foldr advance (start n) ↔
      ∃ w : Edge n → ℕ, (∀ e, w e < 2 ^ bs.length) ∧ diffTable w (decode bs) = s := by
  induction bs generalizing s with
  | nil =>
    have z : diffTable (fun _ : Edge n => 0) (decode []) = (fun _ _ => clip n 0) := by
      funext p i
      simp [diffTable, decode, profile]
    simp only [List.foldr_nil, start, mem_singleton]
    constructor
    · rintro rfl
      exact ⟨fun _ => 0, by simp, z⟩
    · rintro ⟨w, hw, rfl⟩
      have hz : w = fun _ => 0 := funext fun e => by simpa using hw e
      rw [hz, z]
  | cons b bs ih =>
    constructor
    · intro hs
      obtain ⟨t, ht, m, hm⟩ : ∃ t ∈ bs.foldr advance (start n), ∃ m, tick b t m = s := by
        simpa [advance] using hs
      obtain ⟨w, hw, rfl⟩ := (ih t).mp ht
      refine ⟨extend w m, fun e => ?_, ?_⟩
      · have he := hw e
        have hb := (m e).isLt
        simp only [List.length_cons, pow_succ, extend]
        omega
      · exact (tick_eq b w (decode bs) m).symm.trans hm
    · rintro ⟨w, hw, rfl⟩
      have ht : diffTable (half w) (decode bs) ∈ bs.foldr advance (start n) :=
        (ih _).mpr ⟨half w, smaller (k := bs.length) hw, rfl⟩
      simp only [List.foldr_cons, advance, mem_biUnion, mem_image,
        mem_univ, true_and]
      refine ⟨_, ht, low w, ?_⟩
      rw [tick_eq, joinBits]
      rfl

lemma good_iff (w : Edge n → ℕ) (d : Fin n → ℕ) :
    good (diffTable w d) ↔ (∃ p, profile w p = d) ∧ ∀ q, lexLE (profile w q) d := by
  simp only [good, diffTable, clip_eq_zero, clip_nonpos, funext_iff, lexLE]

lemma weight_le (w : Edge n → ℕ) (p : Equiv.Perm (Fin n)) (e : Edge n) :
    w e ≤ profile w p (min (p e.val.1) (p e.val.2)) := by
  unfold profile
  let i := min (p e.val.1) (p e.val.2)
  let f := fun v : Edge n => if min (p v.val.1) (p v.val.2) = i then w v else 0
  have h := single_le_sum (f := f) (fun v _ => Nat.zero_le (f v)) (mem_univ e)
  simpa [f, i] using h

end DigitsTest

open Finset OMA.S_mo_253185 DigitsTest

theorem OMA.solution : type_of% @OMA.S_mo_253185.main := by
  intro n
  refine ⟨test n, fun d => encode_lt (k := ∑ i, d i) d (fun i => ?_), ?_⟩
  · exact lt_of_le_of_lt (single_le_sum (fun j _ => Nat.zero_le (d j)) (mem_univ i))
      (Nat.lt_two_pow_self)
  · intro bs
    change Graphic (decode bs) ↔ decide (∃ s ∈ bs.foldr advance (start n), good s) = true
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨p, hp⟩, hmax⟩
      refine ⟨diffTable w (decode bs), (reach bs _).mpr ⟨w, fun e => ?_, rfl⟩,
        (good_iff w _).mpr ⟨⟨p, hp⟩, hmax⟩⟩
      have h := weight_le w p e
      rw [hp] at h
      exact lt_of_le_of_lt h (decode_lt bs _)
    · rintro ⟨s, hs, hg⟩
      obtain ⟨w, _, rfl⟩ := (reach bs s).mp hs
      exact ⟨w, (good_iff w _).mp hg⟩
