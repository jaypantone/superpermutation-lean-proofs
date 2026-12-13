import Triad.RawMove

/-! Move the representation of an arbitrary board through an
arbitrary active rotation, forwards or backwards. Neither direction
requires the rest of the sweep to have been realized yet. -/
namespace Barrier.Lift
noncomputable section
open Triad Gap Finset Timeline.Job
open scoped Classical

namespace Plot
variable {α U : Type} {s t g : ℕ} {P : Plot U g s t}
  {f h : Flags g} {r w : Patch U s t} {a b : Fin g}
  {z : Box} {u : U} {i : Site s t} {l : Block s} {k : Fin t}
  {M : Mask g} {W V : Gaps α g} {tag : α → Tag s} {L : Labels α} {v y : Local α g}
  {X Y : Stack (Extra α s) U s t}

theorem Change.out (d : Change (z,u,i) X Y) (e : Y.valid (extendTags tag))
    {x m : α} {m' : Extra α s} (b : X.mobile=.inl x) (p : X.pair z u i=(m',.inl m)) :
    Fits tag i.1 m x := by
  have h := e z u i
  rw [d] at h
  change ((X.plain z u i).board z u).Fit (extendTags tag) i at h
  rw [Stack.board_plain] at h
  simp only [Board.Fit,Board.rear,Board.front,Board.spin_pair,Stack.board,p,b] at h
  exact h

theorem Change.back (d : Change (z,u,i) X Y) (e : X.valid (extendTags tag))
    {x m : α} {m' : Extra α s} (b : Y.mobile=.inl x) (p : Y.pair z u i=(.inl m,m')) :
    Fits tag i.1 x m := by
  have h := e z u i
  rw [d.reverse] at h
  change ((Y.restore z u i).board z u).Fit (extendTags tag) i at h
  rw [Stack.board_restore] at h
  simp only [Board.Fit,Board.rear,Board.front,Board.unspin_pair,Stack.board,p,b] at h
  exact h

theorem Shows.forth (b : P.Shows tag W X v) (d : Change (z,u,i) X Y)
    (e : Y.valid (extendTags tag)) (p : P.pick (P.flags tag W) (z,u,i) a) (L : Labels α) :
    ∃ y, Act (P.rule tag L) v a y ∧ P.Shows tag W Y y := by
  rw [b.same.flags] at p
  obtain ⟨x,m,j,_⟩ := p.good
  have t : X.pair z u i=(.inl x,.inl m) := by rw [b.board];exact p.read j
  have f := d.out e (x:=v.x) (by rw [b.board];rfl) t
  let y : Local α g := ⟨Function.update v.W a [m,v.x],x⟩
  have q : y.W a=[m,v.x] := Function.update_self _ _ _
  have r : Rot v a y := ⟨m,j,q,fun _ ne => Function.update_of_ne ne _ _⟩
  have w : Act (P.rule tag L) v a y := acted p r ⟨_,_,q,f⟩
  exact ⟨y,w,b.next p w d⟩

theorem Shows.rewind (b : P.Shows tag W Y y) (d : Change (z,u,i) X Y)
    (e : X.valid (extendTags tag)) (p : P.pick (P.flags tag W) (z,u,i) a) (L : Labels α) :
    ∃ v, Act (P.rule tag L) v a y ∧ P.Shows tag W X v := by
  rw [b.same.flags] at p
  obtain ⟨m,x,j,f⟩ := p.good
  have t : Y.pair z u i=(.inl m,.inl x) := by rw [b.board];exact p.read j
  have h := d.back e (x:=y.x) (by rw [b.board];rfl) t
  let v : Local α g := ⟨Function.update y.W a [y.x,m],x⟩
  have q : v.W a=[y.x,m] := Function.update_self _ _ _
  have r : Rot v a y := ⟨m,q,j,fun _ ne => (Function.update_of_ne ne _ _).symm⟩
  have z' : P.pick (P.flags tag v.W) (z,u,i) a := by
    rw [←p.same (V:=v.W) ⟨_,_,q,h⟩ (fun _ ne => Function.update_of_ne ne _ _)]
    exact p
  have w : Act (P.rule tag L) v a y := acted z' r ⟨_,_,j,f⟩
  exact ⟨v,w,b.prev z' w d⟩

end Plot
end
end Barrier.Lift

