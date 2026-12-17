import OMAStatements.S_mo_262130

open OMA.S_mo_262130

theorem OMA.solution : type_of% @OMA.S_mo_262130.main := by
  have I {E : CCC} {a b : E.Obj} {α β : Iso E a b} (h1 : α.hom = β.hom) (h2 : α.inv = β.inv) :
      α = β := by
    cases α; cases β; simp_all
  have O (E : CCC) (a b c : E.Obj) (u : E.Hom a b) (n : E.Hom (E.exp a c) (E.exp b c) → False) :
      ¬HasFull2Lift E := fun h =>
    (h Bool (fun x => bif x then c else a) (fun x => bif x then c else b)
      fun | false => u | true => E.id c).elim fun L _ => n (L (.exp (.var false) (.var true)))
  have N : BoolCCC.Hom true false → False := fun ⟨h⟩ => by simp at h
  refine ⟨fun E X f t => ?_, fun E X f g h α β t => ?_, fun E X f g α t => ?_, fun E X f t => ?_,
    fun E X f g h α β t => ?_, O, ⟨N, fun t => ⟨liftPosHom BoolCCC (fun _ => boolArrow) t⟩⟩, N,
    O _ false true false boolArrow N⟩ <;> induction t <;> (try apply I) <;>
    simp_all [liftIso, liftPosHom, Iso.id, Iso.comp, Iso.symm, evalCCC, evalPos, E.prodMap_id,
      E.expMap_id, E.prodMap_comp, E.expMap_comp, E.id_comp]
