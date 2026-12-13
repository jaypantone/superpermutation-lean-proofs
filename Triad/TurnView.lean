import Triad.FullView

namespace Barrier.Lift
open Passage
variable {α : Type} {g : ℕ} {I J G : α → Bool} {A : Plan α g} {W : Gaps α g}
  {i : Fin g} {o x : α} {U V : List α} {l : Pair α}

namespace Pair
variable (h : l.Fits I (W i)) (e : l.r=U++V)
include h e

theorem other (k : I x=true) (q : apart I J) :
    project J (Function.update W i (showTurn l.p l.a U l.b V x l.q))=project J W := by
  rw [projection_edit]
  have t : (showTurn l.p l.a U l.b V x l.q).filter J=project J W i := by
    simp [showTurn,project,h.eq,text,frame,q _ h.a,q _ k,q _ h.b,e]
  rw [t,Function.update_eq_self]

theorem colored (k : I x=true) :
    Insertion (project I W) x (project I
      (Function.update W i (showTurn l.p l.a U l.b V x l.q))) i 2 := by
  rw [projection_edit]
  refine ⟨⟨[l.a,l.b],[],?_,h.project,rfl⟩,fun _ d => Function.update_of_ne d _ _⟩
  have a := h.r
  rw [e,List.filter_append,List.append_eq_nil_iff] at a
  simp [showTurn,h.p,h.q,a.1,a.2,k,h.a,h.b]

theorem clean (m : Clean G A W) (k : G x=false) :
    Clean G A (Function.update W i (showTurn l.p l.a U l.b V x l.q)) := by
  refine ⟨m.1,?_⟩
  intro j y d
  by_cases f : j=i
  · subst j
    rw [Function.update_self] at d
    have z : y∈x::W i := by
      rw [h.eq,text,e]
      exact (turn_perm _ _ _ _ _ _ _).mem_iff.mp d
    rcases List.mem_cons.mp z with rfl|w
    · exact k
    exact m.2 _ _ w
  rw [Function.update_of_ne f] at d
  exact m.2 _ _ d

end Pair

namespace Trip
variable {T : Trip α g} {r : Row α}

theorem Valid.turn (h : T.Valid G I o)
    (k : Face T.P T.toPair.a T.toPair.r T.toPair.b T.x T.Q r) :
    ∃ Z, Clean G T.A Z ∧ Seen I T r Z := by
  obtain ⟨p,U,V,e,q⟩ := k
  refine ⟨_,Pair.clean h.target e h.clean h.fresh,
    ⟨?_,fun J t => Pair.other h.target e h.mobile t,⟨_,_,Pair.colored h.target e h.mobile,
      visit_last T.i T.j,by simp [p]⟩⟩⟩
  rw [replace]
  simpa only [P,Q,showTurn,List.append_assoc,List.cons_append] using q

theorem Valid.seen (h : T.Valid G I o) (z : T.Sighting r) :
    ∃ Z, Clean G T.A Z ∧ Seen I T r Z := by
  rcases z with ⟨m,w,v⟩ | k
  · rw [h.start] at v
    rw [T.final] at w
    exact h.slide v w
  exact h.turn k

theorem Valid.full (h : T.Valid G I o) (z : T.Sighting r) : r.1.Perm (T.x::T.D) := by
  rcases z with ⟨m,_,v⟩ | ⟨_,U,V,f,t⟩
  · rw [v.form,h.start]
    exact base_perm _ _ _
  rw [← h.start,f]
  exact t.perm.symm.trans (turn_perm ..)

end Trip
end Barrier.Lift

