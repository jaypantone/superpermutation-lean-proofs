import Triad.Shift

/-! Distinguish the tree and counter jobs even at the two
boundaries where they use the same header kind. -/
namespace Barrier.Lift
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail Triad Circle
open scoped Classical

namespace Mount
variable {α U : Type} {g s t i j h k : ℕ} {D : Mount U g s t}
  {tag : α → Triad.Tag s} {f : Flags g} {M : Mask g}
  {J Q : D.Hike tag f M} {z : Box} {u : U} {l : Site s t} {b a : Fin g}

variable {p : Job} {d : Demand}

theorem main_in (w : i<J.n+1) : (J.cut (i+1)).form=treeIn (J.f i) := by
  rw [J.next D.root w];rfl

theorem main_out (w : i<J.n+1) : (J.cut i).form=treeOut (J.f i) := by
  rw [J.before w];rfl

theorem atEnd (J : D.Hike tag f M) (i : ℕ) :
    (J.cut (J.n+1+i)).form=form D.c i (J.endgame i).clock (D.c.signal (J.endgame i).raw.val.light) := by
  rw [J.final_jobs];rfl

theorem TreeDiff.where_ (m : D.TreeDiff z u (J.cut i) (Q.cut (j+1)) p h d)
    (l : i<J.size) (r : j<Q.size) : i<J.n+1 ∧ j<Q.n+1 := by
  obtain ⟨s,t⟩ := m.roles
  constructor
  · rcases Rig.Journey.parts l with a|⟨k,w,rfl⟩
    · exact a
    exact (source_split m.valid.legal D.root w (s.symm.trans (atEnd J k))).elim
  rcases Rig.Journey.parts r with a|⟨k,w,rfl⟩
  · exact a
  rw [Nat.add_assoc (Q.n+1)] at t
  exact (target_split m.valid.legal (t.symm.trans (atEnd Q (k+1)))).elim

theorem EndDiff.where_ (m : D.EndDiff z u (J.cut i) (Q.cut (j+1)) k)
    (l : i<J.size) (r : j<Q.size) :
    i=J.n+1+k ∧ j=Q.n+1+k := by
  obtain ⟨_,_,a⟩ := m.pre
  obtain ⟨_,_,b⟩ := m.post
  constructor
  · rcases Rig.Journey.parts l with e|⟨v,w,rfl⟩
    · exact (source_split (J.tree.tree.1.legal _ e) D.root m.valid
        ((main_out e).symm.trans a)).elim
    have t : kind D.c.k v=kind D.c.k k := congrArg (fun x => x.phase.1) ((atEnd J v).symm.trans a)
    exact congrArg _ (source_inj w m.valid t)
  rcases Rig.Journey.parts r with e|⟨v,w,rfl⟩
  · exact (target_split (Q.tree.tree.1.legal _ e) ((main_in e).symm.trans b)).elim
  rw [Nat.add_assoc (Q.n+1)] at b
  have t : kind D.c.k (v+1)=kind D.c.k (k+1) :=
    congrArg (fun x => x.phase.1) ((atEnd Q (v+1)).symm.trans b)
  exact congrArg _ (target_inj t)

end Mount
end
end Barrier.Lift

