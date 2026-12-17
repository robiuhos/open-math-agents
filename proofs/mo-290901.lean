import OMAStatements.S_mo_290901
import Mathlib
open OMA.S_mo_290901

private def graph {V : Type} [DecidableEq V] (E : Finset (Finset V)) : Complex V where
  faces := {s | s.card ≤ 1 ∨ ∃ e ∈ E, s ⊆ e}
  empty_mem := Or.inl (by simp)
  singleton_mem _ := Or.inl (by simp)
  downward hs hts := hs.elim (fun h => Or.inl ((Finset.card_le_card hts).trans h))
    (fun ⟨e, he, hse⟩ => Or.inr ⟨e, he, hts.trans hse⟩)
private def path : Finset (Finset (Fin 4)) := {{0,1}, {1,2}, {2,3}}
def triE : Finset (Finset (Fin 5)) := {{0,1}, {1,2}, {0,2}, {3,4}}
def shortP : Finset (Finset (Fin 3)) := {{0,1}, {1,2}}
def matchE : Finset (Finset (Fin 4)) := {{0,1}, {2,3}}

theorem graph_map {V W : Type} [DecidableEq V] [DecidableEq W]
    {E : Finset (Finset V)} {F : Finset (Finset W)} (f : V → W)
    (hi : ∀ a b, f a = f b → a = b)
    (h : ∀ e ∈ E, e.image f ∈ F) : Embeds (graph E) (graph F) := by
  let g : V ↪ W := ⟨f, fun {a b} => hi a b⟩
  refine ⟨g, ?_⟩
  intro s hs
  change s.card ≤ 1 ∨ ∃ e ∈ E, s ⊆ e at hs
  change (s.map g).card ≤ 1 ∨ ∃ e ∈ F, s.map g ⊆ e
  rcases hs with hs | ⟨e, he, hse⟩
  · exact Or.inl (by simpa using hs)
  · exact Or.inr ⟨e.map g, by rw [Finset.map_eq_image]; exact h e he, Finset.map_subset_map.mpr hse⟩
theorem edge_face {V : Type} [DecidableEq V] {E : Finset (Finset V)}
    {e : Finset V} (h : e ∈ E) : e ∈ (graph E).faces :=
  Or.inr ⟨e, h, Finset.Subset.rfl⟩
theorem face_edge {V : Type} [DecidableEq V] {E : Finset (Finset V)}
    (hE : ∀ e ∈ E, e.card ≤ 2) {s : Finset V} (hs : s ∈ (graph E).faces)
    (hc : s.card = 2) : s ∈ E := by
  change s.card ≤ 1 ∨ ∃ e ∈ E, s ⊆ e at hs
  rcases hs with hs | ⟨e, he, hse⟩
  · omega
  · have hh : e.card ≤ s.card := by rw [hc]; exact hE e he
    rwa [Finset.eq_of_subset_of_card_le hse hh]
theorem map_pair {V W : Type} [DecidableEq V] [DecidableEq W]
    (f : V ↪ W) (a b : V) : ({a,b} : Finset V).map f = {f a, f b} := by simp
def match5 (i : Fin 4) : Fin 5 := ⟨i.val + (if 2 ≤ i.val then 1 else 0), by split <;> omega⟩

theorem middle_used : ∀ a b c : Fin 4, a ≠ c →
    ({a,b} : Finset _) ∈ path → ({b,c} : Finset _) ∈ path →
    ({a,b} : Finset _) = {1,2} ∨ ({b,c} : Finset _) = {1,2} := by decide
theorem ends_used : ∀ a b c d : Fin 4, a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    ({a,b} : Finset _) ∈ path → ({c,d} : Finset _) ∈ path →
    (({a,b} : Finset _) = {0,1} ∧ ({c,d} : Finset _) = {2,3}) ∨
    (({a,b} : Finset _) = {2,3} ∧ ({c,d} : Finset _) = {0,1}) := by decide
set_option maxHeartbeats 1200000 in
theorem no_path_in_triangle : ∀ a b c d : Fin 5, a ≠ c → a ≠ d → b ≠ d →
    ({a,b} : Finset _) ∈ triE → ({b,c} : Finset _) ∈ triE →
    ({c,d} : Finset _) ∉ triE := by decide
theorem path_size : ∀ e ∈ path, Finset.card e ≤ 2 := by decide
theorem triangle_size : ∀ e ∈ triE, Finset.card e ≤ 2 := by decide
theorem mapped_edge {V W : Type} [DecidableEq V] [DecidableEq W]
    {A : Complex V} {E : Finset (Finset W)} {f : V ↪ W}
    (hf : ∀ s ∈ A.faces, s.map f ∈ (graph E).faces)
    (hE : ∀ e ∈ E, e.card ≤ 2) {a b : V} (hne : a ≠ b)
    (h : ({a,b} : Finset V) ∈ A.faces) : ({f a,f b} : Finset W) ∈ E := by
  rw [← map_pair]
  apply face_edge hE (hf _ h)
  rw [Finset.card_map]; simp [hne]
theorem lift_edge {V : Type} [DecidableEq V] {A : Complex V} {f : V ↪ Fin 4}
    {i j : Fin 4} (h : ∃ s ∈ A.faces, s.map f = {i,j}) {a b : V}
    (ha : f a = i) (hb : f b = j) : ({a,b} : Finset V) ∈ A.faces := by
  obtain ⟨s, hs, hmap⟩ := h
  apply A.downward hs
  apply (Finset.map_subset_map (f := f)).mp
  rw [map_pair, ha, hb, hmap]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290901.main) := by
  classical
  intro H
  obtain ⟨V, A, ⟨f, hf⟩, ⟨g, hg⟩, hall⟩ := H (graph path) (graph triE)
  obtain ⟨p, hp⟩ := hall _ (graph shortP)
    (graph_map (fun i => i.castSucc) (by decide) (by decide))
    (graph_map (fun i => i.castSucc.castSucc) (by decide) (by decide))
  obtain ⟨m, hm⟩ := hall _ (graph matchE)
    (graph_map id (by decide) (by decide))
    (graph_map match5 (by decide) (by decide))
  have lift {n : ℕ} {E : Finset (Finset (Fin n))} {q : Fin n ↪ V}
      (hq : ∀ s ∈ (graph E).faces, s.map q ∈ A.faces)
      (a b : Fin n) (hne : a ≠ b) (he : ({a,b} : Finset _) ∈ E) :
      ({f (q a), f (q b)} : Finset _) ∈ path ∧
        ∃ s ∈ A.faces, s.map f = {f (q a), f (q b)} := by
    have h := hq _ (edge_face he)
    rw [map_pair] at h
    exact ⟨mapped_edge hf path_size (q.injective.ne hne) h, _, h, map_pair _ _ _⟩
  have P := lift hp 0 1 (by decide) (by decide)
  have Q := lift hp 1 2 (by decide) (by decide)
  have M := lift hm 0 1 (by decide) (by decide)
  have N := lift hm 2 3 (by decide) (by decide)
  have mid : ∃ s ∈ A.faces, s.map f = {1,2} := by
    rcases middle_used _ _ _ (fun h => (by decide : (0 : Fin 3) ≠ 2) ((p.trans f).injective h))
      P.1 Q.1 with h | h
    · rw [← h]; exact P.2
    · rw [← h]; exact Q.2
  have mn (a b : Fin 4) (h : a ≠ b) : f (m a) ≠ f (m b) :=
    fun he => h ((m.trans f).injective he)
  have ends : (∃ s ∈ A.faces, s.map f = {0,1}) ∧ (∃ s ∈ A.faces, s.map f = {2,3}) := by
    rcases ends_used _ _ _ _ (mn 0 2 (by decide)) (mn 0 3 (by decide))
      (mn 1 2 (by decide)) (mn 1 3 (by decide))
      M.1 N.1 with ⟨h,k⟩ | ⟨h,k⟩
    · rw [← h, ← k]; exact ⟨M.2, N.2⟩
    · rw [← k, ← h]; exact ⟨N.2, M.2⟩
  have surj : Function.Surjective (m.trans f) :=
    Finite.surjective_of_injective (m.trans f).injective
  choose a ha using surj
  let u := fun i => m (a i)
  have hu (i) : f (u i) = i := ha i
  have inj : Function.Injective u := (show Function.LeftInverse f u from hu).injective
  have ni := (g.injective.comp inj)
  apply no_path_in_triangle (g (u 0)) (g (u 1)) (g (u 2)) (g (u 3))
    (ni.ne (by decide : (0 : Fin 4) ≠ 2)) (ni.ne (by decide : (0 : Fin 4) ≠ 3))
    (ni.ne (by decide : (1 : Fin 4) ≠ 3))
  · exact mapped_edge hg triangle_size (inj.ne (by decide)) (lift_edge ends.1 (hu 0) (hu 1))
  · exact mapped_edge hg triangle_size (inj.ne (by decide)) (lift_edge mid (hu 1) (hu 2))
  · exact mapped_edge hg triangle_size (inj.ne (by decide)) (lift_edge ends.2 (hu 2) (hu 3))
