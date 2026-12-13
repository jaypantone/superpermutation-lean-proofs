import Triad.NearLength

/-! The normalized selector reads every column, with a fixed
offset correction on the other member of the close pair. -/
namespace Barrier.Lap.Mark
open Hooks
variable {α : Type} {M N : Mark α} {a : List α} {i j : Time}

theorem atHook (h : Good a M) (i : Time) : AtPair a (M.time i) M.x M.y i (M.hook i) := by
  have ne : M.x≠M.y := fun e => h.avoid (by simp [here,pkt,e])
  refine ⟨ne,onHook h i,close h i,
    ⟨_,_,_,hook_def M i,(lengths h i).2.1⟩,?_⟩
  obtain ⟨f,e,g⟩ := h.selected
  rw [pkt,shape_cons,shape_cons] at g
  have l := lengths h i
  have := h.first
  refine ⟨_,e,(g.1 ne.symm).trans (dye_iff.mpr ?_),?_⟩
  · rw [time]
    omega
  rw [hook_def,seam,shape_cons,shape_sum,shape_cons,ink_cons,ink_sum,ink_cons]
  have t : M.time i+(M.mid i).length+2+(M.right i).length=M.p+M.A.length+2+M.B.length := by
    rw [time]
    omega
  rw [t]
  refine ⟨?_,⟨fun z => g.2.1 z.1,g.2.2.weaken (fun _ _ z => z.1)⟩,?_⟩
  · cases d : direct i <;> simp [back,d]
  cases d : direct i <;> simp [shape,Ink,front,d]

theorem hook_id (h : Good a M) (g : Good a N) (same : M.hook i=N.hook i)
    (x : M.x=N.x) (y : M.y=N.y) : M.id=N.id := by
  rw [hook_def,hook_def] at same
  obtain ⟨eq,u,d,_⟩ := seam_eq same
  obtain ⟨v,t⟩ := List.cons.inj d
  obtain ⟨w,s⟩ := Prod.mk.inj v
  have l := lengths h i
  have z := lengths g i
  rw [u,w] at l
  have := h.first
  have := g.first
  have a1 : M.A.length=N.A.length := by omega
  have a2 : M.B.length=N.B.length := by omega
  have ab : M.A++M.B=N.A++N.B := by rw [← partition M i,← partition N i,u,w,eq]
  have bodyEq : body M.pkt=body N.pkt := by
    simp only [pkt,body_cons,t]
    rw [← List.append_assoc,ab,List.append_assoc]
  rw [id,id,bodyEq,x,a1,a2,y,t,s]

theorem hook_unique (b : Base a) (h : Good a M) (g : Good a N)
    (w : List.IsRotated (emit (M.hook i)) (emit (N.hook j))) : M.id=N.id ∧ i=j := by
  obtain ⟨e,x,y,rfl⟩ := AtPair.unique b (atHook h i) (atHook g j) w
  exact ⟨hook_id h g e x y,rfl⟩

theorem separate (h : Good a M) (g : Good a N) {k : ℕ} (m : Interior M k) :
    ¬List.IsRotated (emit (M.regular k)) (emit (N.hook i)) :=
  fun e => (close g i).not_sparse ((regular_size h m).rotate e)

end Barrier.Lap.Mark

