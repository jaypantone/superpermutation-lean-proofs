import Triad.MainMark

/-! At a final turn the matching kind already gives the two
indices. The clock and payment tests identify the requested section. -/
namespace Barrier.Lift
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail Triad Circle
open scoped Classical

namespace Mount
variable {α U : Type} {g s t i j h k : ℕ} {D : Mount U g s t}
  {tag : α → Triad.Tag s} {f : Flags g} {M : Mask g}
  {J Q : D.Hike tag f M} {z : Box} {u : U} {l : Site s t} {b a : Fin g}

theorem end_point {r : Marker.Tag Signature} (e : active (J.extra i) r) :
    D.c.Point i (J.endgame i).time (J.endgame i).clock (J.endgame i).B
      (J.endgame i).raw.val.light r := by
  exact ⟨by rw [e.1];rfl,by rw [e.1];exact Nat.mod_mod _ _,e.2.1,e.2.2⟩

theorem EndDiff.marked (m : D.EndDiff z u (J.extra i) (Q.extra (i+1)) i) :
    (D.setup tag f M).Marked (J.endgame i) (Q.endgame (i+1)) (J.page i) (Q.page (i+1)) i i i u := by
  obtain ⟨x,y,old,new,pre,post,time,w,s,t,v,z,none,r,h⟩ := m.printed
  refine ⟨x,y,old,new,pre,post,time,w,end_point s,end_point t,v,?_,none,r rfl,h⟩
  exact z.periodic (Nat.mod_mod _ _)

theorem EndDiff.plain (m : D.EndDiff (D.c.box i) u (J.extra i) (Q.extra (i+1)) i)
    (q : D.P.pick f (D.c.box i,u,l) b)
    (w : Plot.Change (D.c.box i,u,l) (J.board (J.n+1+i)).val (Q.board (Q.n+1+i+1)).val) :
    Kit.Plain (D.rig tag f M).static (D.c.box i) u l (J.endgame i).raw (Q.endgame (i+1)).raw := by
  have v : (u,l)∈(D.P.panel f M (D.c.box i)).sites := Plot.listed.mpr ⟨_,q⟩
  refine ⟨v,?_⟩
  rw [Nat.add_assoc (Q.n+1),J.tail_at,Q.tail_at] at w
  have y : (Q.endgame (i+1)).raw.val.light=(J.endgame i).raw.val.light := m.light
  unfold Plot.Change at w
  rw [y] at w
  exact w

end Mount
end
end Barrier.Lift

