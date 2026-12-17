import OMAStatements.S_mo_460203
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_460203.main := by
  constructor <;> rintro η ⟨hA, hB, hC⟩
  · have e1 := hA 0 1 1 1 Fin.elim0 fun _ => .inl 0
    have e2 := hA 0 1 1 1 Fin.elim0 fun _ => .inr 0
    have e3 := hC 0 1 0 1 Fin.elim0 fun _ => .inl 0
    have e4 := hB 0 0 1 1 Fin.elim0 fun _ => .inr 0
    have := congrArg (η 1 1 1) (funext fun h : Fin 1 → Fin 0 => (h 0).elim0 :
      (fun _ => .inl 0) = fun _ => .inr 0)
    rcases h3 : η 0 1 0 fun _ => .inl 0 with k | k <;> rcases h4 : η 0 0 1 fun _ => .inr 0 with j | j
    all_goals first | exact (k id).elim0 | exact (j id).elim0 | simp_all
  · have e1 := hB 1 0 1 1 Fin.elim0 fun _ => .inl 0
    have e2 := hB 1 0 1 1 Fin.elim0 fun _ => .inr 0
    have e3 := hC 1 1 0 1 Fin.elim0 fun _ => .inl 0
    have e4 := hA 0 1 1 1 Fin.elim0 fun _ => .inr 0
    have := congrArg (η 1 0 1) (funext fun h : Fin 1 → Fin 0 => (h 0).elim0 :
      (fun _ => .inl 0) = fun _ => .inr 0)
    rcases h3 : η 1 1 0 fun _ => .inl 0 with k | k <;> rcases h4 : η 0 1 1 fun _ => .inr 0 with j | j
    all_goals first | exact (k id).elim0 | exact (j Fin.elim0).elim0 | simp_all
