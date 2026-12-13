import Triad.LapMark

/-! The middle of a slide stretch. All gaps are long on these rows. -/
namespace Barrier.Lap.Mark
open Hooks
variable {α : Type} {M N : Mark α} {a : List α} {j k : ℕ}

structure Interior (M : Mark α) (j : ℕ) : Prop where
  min : 2≤j
  max : j+2≤M.A.length

theorem regular_cut (M : Mark α) (j : ℕ) :
    body (M.regular j)= (body M.pkt).rotate (M.A.take j).length := by
  rw [regular_body,pkt,body_cons,body_cons]
  conv => rhs; arg 1; lhs; rw [← M.A.take_append_drop j]
  rw [List.append_assoc (M.A.take j),List.rotate_append_length_eq]

theorem regular_size (h : Good a M) (e : Interior M j) : Sparse (M.regular j) := by
  intro c m
  have := e.min
  have := e.max
  have := h.second
  simp only [regular,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|z|rfl
  · simp;omega
  · exact Nat.le_trans (by decide : 2≤7) h.second
  · exact h.sparse _ z
  simp;omega

theorem regular_on (h : Good a M) (e : Interior M j) : On a (M.slide j) (M.regular j) := by
  have len := e.max
  refine ⟨?_,?_,?_⟩
  · rw [regular_cut,h.offset,List.rotate_rotate,List.length_take,Nat.min_eq_left (by omega)]
    rfl
  · simp [regular,h.size]
  intro i
  have m := h.full i
  simp [here,pkt] at m
  simp [regular,names] at *
  tauto

theorem regular_select (h : Good a M) (e : Interior M j) :
    Picked M.x 2 (M.slide j) (shape (M.regular j)) := by
  obtain ⟨f,p,b⟩ := h.selected
  refine ⟨_,p,?_⟩
  rw [regular,shape_cons,shape_cons,shape_sum]
  rw [pkt,shape_cons,shape_cons] at b
  have := e.max
  have w : M.slide j+(M.A.drop j).length=M.p+M.A.length := by
    rw [slide,List.length_drop]
    omega
  rw [ink_cons,w,ink_cons,ink_sum]
  exact ⟨b.1,b.2.1,b.2.2,by simp [shape,Ink]⟩

theorem regular_id (h : Good a M) (e : Interior M j) (d : Interior N k)
    (u : M.x=N.x) (w : List.IsRotated (emit (M.regular j)) (emit (N.regular k))) :
    M.id=N.id ∧ j=k := by
  have ne : M.x∉names ((M.A.drop j,M.y)::(M.B,M.z)::M.rest) := by
    simpa [here,pkt] using h.avoid
  have t : List.IsRotated
      (emit (((M.A.drop j,M.y)::(M.B,M.z)::M.rest)++[(M.A.take j,M.x)]))
      (emit (((N.A.drop k,N.y)::(N.B,N.z)::N.rest)++[(N.A.take k,M.x)])) := by
    conv => rhs; rw [u]
    exact w
  obtain ⟨v,b⟩ := cut_at ne t
  have key := congrArg List.length b
  have l := e.max
  have l' := d.max
  rw [List.length_take,List.length_take] at key
  simp only [List.cons.injEq,Prod.mk.injEq] at v
  have same : M.A=N.A := by
    rw [← M.A.take_append_drop j,b,v.1.1,List.take_append_drop]
  refine ⟨?_,by omega⟩
  simp only [id,pkt,u,same,v.1.2,v.2.1.1,v.2.1.2,v.2.2]

theorem regular_unique (b : Base a) (h : Good a M) (g : Good a N)
    (e : Interior M j) (d : Interior N k)
    (w : List.IsRotated (emit (M.regular j)) (emit (N.regular k))) :
    M.id=N.id ∧ j=k :=
  regular_id h e d (reading b (regular_on h e) (regular_on g d) w
    (regular_select h e) (regular_select g d)) w

end Barrier.Lap.Mark

