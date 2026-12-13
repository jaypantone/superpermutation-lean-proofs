import Triad.TypesAt

/-! Read the high-address, light and ledger conditions in the
notation of the independent-history comparison. -/
namespace Barrier.Lift
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail Triad Circle
open scoped Classical

namespace Mount
variable {α U : Type} {g s t i j h k : ℕ} {D : Mount U g s t}
  {tag : α → Triad.Tag s} {f : Flags g} {M : Mask g}
  {J Q : D.Hike tag f M} {z : Box} {u : U} {l : Site s t} {b a : Fin g}

variable {p : Job} {d : Demand}

theorem TreeDiff.marked (m : D.TreeDiff z u (J.cut i) (Q.cut (j+1)) p h d)
    (e : i<J.n+1) (r : j<Q.n+1) :
    (D.rig tag f M).Printed (Q.f j) (J.f i) p D.K D.c.H h (Q.start.time+j) (J.start.time+i)
      (J.v i).raw (Q.v (j+1)).raw u d Q.start.B J.start.B := by
  refine ⟨m.valid.legal,m.low,m.high,?_⟩
  obtain ⟨enc,x,y,old,new,l,k,t,inj,⟨faceX,hiddenX,valueX⟩,⟨faceY,hiddenY,valueY⟩,
    move,path,sectionEq⟩ := m.printed
  have head : x.face=faceAt x.face.time (J.f i).source := by
    rw [faceX,J.before e]; rfl
  have tail : y.face=faceAt y.face.time (Q.f j).target := by
    rw [faceY,Q.next D.root r];rfl
  refine ⟨enc,x,y,old,new,l,k,t,(J.cut i).path D.c.H,(Q.cut (j+1)).path D.c.H,
    ⟨inj,head,tail,?_,?_,?_,move,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,path,sectionEq⟩
  · rw [valueX,J.before e];rfl
  · rw [valueY,Q.next D.root r];rfl
  · rw [valueY,Q.next D.root r];rfl
  · have w := m.highFields
    rw [J.before e,Q.next D.root r] at w
    exact w
  · rw [faceX,J.before e]
    exact Nat.mod_mod _ _
  · rw [faceY,Q.next D.root r]
    exact Nat.mod_mod _ _
  · rw [hiddenX,J.before e];rfl
  · rw [hiddenY,Q.next D.root r];rfl
  · rw [valueX,J.before e];rfl
  · rw [valueY,Q.next D.root r];rfl
  · rw [Badge.path,J.before e];exact neg_add_cancel _
  rw [Badge.path,Q.next D.root r];exact neg_add_cancel _

theorem TreeDiff.pay (m : D.TreeDiff z u (J.cut i) (Q.cut (j+1)) p h d)
    (e : i<J.n+1) (r : j<Q.n+1) :
    Apply (J.start.time+i) (J.account i) (Q.account (j+1)) d := by
  have w := m.paid
  rw [J.before e,Q.next D.root r] at w
  exact w.periodic (Nat.mod_mod _ _)

theorem TreeDiff.spin (m : D.TreeDiff (p.box h) u (J.cut i) (Q.cut (j+1)) p h d)
    (e : i<J.n+1) (r : j<Q.n+1) (q : D.P.pick f (p.box h,u,l) b)
    (w : Plot.Change (p.box h,u,l) (J.board i).val (Q.board (j+1)).val) :
    Kit.Spin (D.rig tag f M).static p h u l (J.v i).raw (Q.v (j+1)).raw := by
  have v : (u,l)∈(D.P.panel f M (p.box h)).sites := Plot.listed.mpr ⟨_,q⟩
  refine ⟨v,(D.P.band _ _ _ _ q.raw).1,?_⟩
  have y := m.light
  rw [J.before e,Q.next D.root r] at y
  rw [J.tree_at e.le,Q.tree_at r] at w
  unfold Plot.Change at w
  rw [Kit.where_eq m.low]
  change (Q.v (j+1)).raw.val.light=raised (J.v i).raw.val.light (Marker.whereAt p h) at y
  rw [y] at w
  exact w

end Mount
end
end Barrier.Lift

