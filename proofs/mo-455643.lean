import OMAStatements.S_mo_455643

open OMA.S_mo_455643

theorem OMA.solution : type_of% @OMA.S_mo_455643.main := by
  intro B F _ _ _ _ r U hU X s
  have low (x : B) (w : Word B r) :=
    congrFun (congrArg Subtype.val (X.section_law x (s.value x))) w
  have localDeriv {a b : B → F} (h : Set.EqOn a b U) {x : B} (hx : x ∈ U) :
      fderiv ℝ a x = fderiv ℝ b x :=
    Filter.EventuallyEq.fderiv_eq (Filter.mem_of_superset (hU.mem_nhds hx) h)
  constructor
  · intro hs
    let z : Word B r := ⟨[], Nat.zero_le r⟩
    let f := fun x => (s.value x).val z
    have H (w : List B) (hw : w.length ≤ r + 1) :
        Set.EqOn (fun x => (X.lift x (s.value x)).val ⟨w, hw⟩) (derivativeWord f w) U := by
      induction w with
      | nil => exact fun x _ => low x z
      | cons v w ih =>
        intro x hx
        let t : Word B r := ⟨w, Nat.le_of_succ_le_succ hw⟩
        have e : Set.EqOn (fun y => (s.value y).val t) (derivativeWord f w) U :=
          fun y hy => (low y t).symm.trans (ih (t.property.trans (Nat.le_succ r)) hy)
        refine (hs x hx t v).symm.trans ?_
        rw [localDeriv e hx]
        rfl
    refine ⟨f, s.smooth z, fun x hx => ⟨?_, ?_⟩, fun g hg x hx => (congrFun (hg x hx) z).symm⟩
    · exact funext fun w => (low x w).symm.trans (H w.val (w.property.trans (Nat.le_succ r)) hx)
    · exact funext fun w => H w.val w.property hx
  · rintro ⟨f, _, h, _⟩ x hx w v
    have hw : Set.EqOn (fun y => (s.value y).val w) (derivativeWord f w.val) U :=
      fun y hy => congrFun (h y hy).1 w
    rw [localDeriv hw hx, (h x hx).2]
    rfl
