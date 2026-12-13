import Triad.FinalMark

/-! Exclude two projected visits at a proposed site. In particular
there is no assumption that it belongs to an enabled block. -/
namespace Barrier.Lift
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail Triad Circle
open scoped Classical

namespace Mount
variable {α U : Type} {g s t i j h k : ℕ} {D : Mount U g s t}
  {tag : α → Triad.Tag s} {f : Flags g} {M : Mask g}
  {J Q : D.Hike tag f M} {z : Box} {u : U} {l : Site s t} {b a : Fin g}

variable {p : Job} {d : Demand} {x : Fin g}
theorem spot (r : J.Hit i h l) :
    (D.rig tag f M).static.coordinate (D.floor f) (J.f i) (J.command i) h l=(site J i).val :=
  D.locate _ _ _ _ _ (site_hit r)

theorem reject_tree (m : D.TreeDiff z u (J.cut i) (Q.cut (j+1)) p h d)
    (e : i<J.size) (r : j<Q.size) (pa : prev J i a) (pb : next Q j b)
    (q : D.P.pick f (z,u,l) x) (w : Plot.Change (z,u,l) (J.board i).val (Q.board (j+1)).val)
    (left : Visits a.val (site J i).val ⟨x.val,2⟩) (right : Visits (site Q j).val b.val ⟨x.val,0⟩) :
    False := by
  obtain rfl := m.box
  obtain ⟨g,t⟩ := m.where_ e r
  obtain ⟨k,h,o⟩ := J.find g
  obtain ⟨n,y,v⟩ := Q.find t
  refine Rig.different (D.floor f) Q.trace J.trace Q.tree.tree.1 J.tree.tree.1 t g Q.tree.clock
    J.tree.clock (displays v.proper) v.whereAt v.chose o.whereAt o.chose
    (m.spin g t q w) (m.marked g t) (m.pay g t) a.val b.val (before g pa) (after t pb) ?_ ?_
  · rwa [spot o,D.locate _ _ _ _ _ q]
  rwa [spot v,D.locate _ _ _ _ _ q]

theorem reject_extra (m : D.EndDiff z u (J.cut i) (Q.cut (j+1)) k)
    (e : i<J.size) (r : j<Q.size) (pa : prev J i a) (pb : next Q j b)
    (q : D.P.pick f (z,u,l) x) (w : Plot.Change (z,u,l) (J.board i).val (Q.board (j+1)).val)
    (left : Visits a.val (site J i).val ⟨x.val,2⟩) (right : Visits (site Q j).val b.val ⟨x.val,0⟩) :
    False := by
  obtain rfl := m.box
  obtain ⟨rfl,rfl⟩ := m.where_ e r
  rw [Nat.add_assoc (Q.n+1),J.final_jobs,Q.final_jobs] at m
  obtain ⟨_,o⟩ := J.step k m.valid
  obtain ⟨_,v⟩ := Q.step k m.valid
  refine Setup.different (D.floor f) o v (m.plain q w) m.marked (J.lawful D.root m.valid.le)
    (Q.lawful D.root m.valid.le) (Q.lawful D.root m.valid) (ax:=a.val) (by':=b.val) ?_
  rw [D.locate _ _ _ _ _ (site_end (J:=J) o),D.locate _ _ _ _ _ (site_end (J:=Q) v),
    D.locate _ _ _ _ _ q]
  have z : D.AtEnd f k x := ⟨_,_,q⟩
  exact ⟨.inl ⟨below m.valid (end_here J m.valid) pa,below m.valid z pa⟩,
    above m.valid z (end_here Q m.valid) pb,left,right⟩

theorem reject (m : D.Shift z u (J.cut i) (Q.cut (j+1)))
    (e : i<J.size) (r : j<Q.size) (pa : prev J i a) (pb : next Q j b)
    (q : D.P.pick f (z,u,l) x) (w : Plot.Change (z,u,l) (J.board i).val (Q.board (j+1)).val)
    (left : Visits a.val (site J i).val ⟨x.val,2⟩) (right : Visits (site Q j).val b.val ⟨x.val,0⟩) :
    False := by
  rcases m with ⟨_,_,_,d⟩|⟨_,d⟩
  · exact reject_tree d e r pa pb q w left right
  exact reject_extra d e r pa pb q w left right

end Mount
end
end Barrier.Lift

