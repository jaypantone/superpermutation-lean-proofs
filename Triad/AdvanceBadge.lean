import Triad.Encoder

/-! Every actual step satisfies the local encoder hypotheses with
the correct command, including across a time wrap. -/
namespace Barrier.Lift
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail Triad Circle
open scoped Classical

namespace Mount
variable {α U : Type} {g s t i j h k : ℕ} {D : Mount U g s t}
  {tag : α → Triad.Tag s} {f : Flags g} {M : Mask g}
  {J Q : D.Hike tag f M} {z : Box} {u : U} {l : Site s t} {b a : Fin g}

theorem transfer (p : J.Hit i h l) :
    TreeTransfer D.K D.c (J.f i) h (J.cut i) (J.cut (i+1)) (J.bill i) := by
  rw [J.before p.time,J.next D.root p.time]
  refine ⟨p.proper,p.lo,p.hi,⟨rfl,rfl⟩,⟨rfl,rfl⟩,?_,rfl,rfl,p.lights,?_⟩
  · change (J.start.time+(i+1))%64=((J.start.time+i)%64+1)%64
    rw [Nat.mod_add_mod,Nat.add_assoc]
  exact (J.billed i).periodic (Nat.mod_mod _ _).symm

theorem request (p : J.Hit i h l) : J.request i h=
    D.assign ((J.f i).box h) (treeCode D.K (J.f i) (J.cut i) (J.bill i)) := by
  rw [p.request_eq,J.before p.time]
  apply congrArg (D.assign ((J.f i).box h))
  unfold treeCode Rig.Journey.head Badge.pre wanted
  simp only [Nat.mod_mod]
  rw [payment_time (Nat.mod_mod (J.start.time+i) 64).symm]

def payment (J : D.Hike tag f M) (i : ℕ) :=
  bill D.c.H (J.endgame i).time (J.endgame i).R ((D.rig tag f M).static.mass (J.endgame i).raw D.c.root) i

theorem transferEnd (p : (D.setup tag f M).Step i l (J.endgame i) (J.endgame (i+1))) :
    EndTransfer D.c i (J.extra i) (J.extra (i+1)) (payment J i) := by
  refine ⟨p.valid,⟨rfl,rfl⟩,⟨rfl,rfl⟩,?_,p.hidden,p.clock,p.turn.plain.unlit,?_,rfl⟩
  · change ((J.endgame (i+1)).time+(i+1))%64=(((J.endgame i).time+i)%64+1)%64
    rw [p.time,Nat.mod_add_mod,Nat.add_assoc]
  exact (p.ledger (J.lawful D.root p.valid.le) (J.lawful D.root p.valid)).periodic
    (Nat.mod_mod _ _).symm

theorem requestEnd (J : D.Hike tag f M) (i : ℕ) :
    (D.setup tag f M).sectionAt i (J.endgame i)=
      D.tail i (finalCode D.c i (J.extra i) (payment J i)) := by
  apply congrArg (D.tail i)
  unfold finalCode Rig.Journey.extra Badge.endAt
  simp only
  exact Config.stamp_equal (Nat.mod_mod ((J.endgame i).time+i) 64).symm rfl (d:=payment J i) (e:=payment J i) ⟨rfl,rfl⟩

end Mount
end
end Barrier.Lift

