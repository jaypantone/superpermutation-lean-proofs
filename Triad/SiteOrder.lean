import Triad.SiteMove

/-! The actual sites of a complete journey are strictly increasing
in physical order, all final turns after all tree turns. -/
namespace Barrier.Lift
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail Triad Circle
open scoped Classical

namespace Mount
variable {α U : Type} {g s t i j h k : ℕ} {D : Mount U g s t}
  {tag : α → Triad.Tag s} {f : Flags g} {M : Mask g}
  {J Q : D.Hike tag f M} {z : Box} {u : U} {l : Site s t} {b a : Fin g}

theorem site_hit (p : J.Hit i h l) :
    D.P.pick f ((J.f i).box h,J.request i h,l) (site J i) := by
  obtain ⟨b,e,q⟩ := main_move p
  rw [(moved (lt_trans p.time J.length_bound)).unique e]
  exact q

theorem site_end (p : (D.setup tag f M).Step i l (J.endgame i) (J.endgame (i+1))) :
    D.P.pick f (D.c.box i,(D.setup tag f M).sectionAt i (J.endgame i),l) (site J (J.n+1+i)) := by
  obtain ⟨b,e,q⟩ := extra_move (J:=J) p
  have lt := Nat.add_lt_add_left p.valid (J.n+1)
  rw [(moved (J:=J) lt).unique e]
  exact q

theorem inside (p : J.Hit i h l) :
    (D.floor f).inside ((J.f i).box h) (site J i).val :=
  D.treeBox _ _ p.proper _ p.lo p.hi _ _ _ (site_hit p)

theorem during (l : i<J.n+1) :
    ∃ h, (J.f i).g≤h ∧ h≤(J.f i).b ∧ (D.floor f).inside ((J.f i).box h) (site J i).val := by
  obtain ⟨h,_,p⟩ := J.find l
  exact ⟨h,p.low,p.high,inside p⟩

theorem late (J : D.Hike tag f M) (l : i<length D.c.k) :
    (D.floor f).toArena.Final (site J (J.n+1+i)).val := by
  obtain ⟨_,p⟩ := J.step _ l
  exact D.finalBox _ _ l _ _ _ (site_end (J:=J) p)

theorem last (J : D.Hike tag f M) :
    (D.floor f).toArena.Final (site J (J.size-1)).val := by
  rw [show J.size-1=J.n+1+(length D.c.k-1) by unfold Rig.Journey.size length;omega]
  exact late J (by unfold length;omega)

theorem wrap (J Q : D.Hike tag f M) : site J 0<site Q (Q.size-1) := by
  obtain ⟨_,_,m⟩ := J.find (by omega : 0<J.n+1)
  exact last Q _ _ _ m.lo (inside m)

theorem ordered (w : i<j) (d : j<J.size) : site J i<site J j := by
  rcases Rig.Journey.parts d with l|⟨b,m,rfl⟩
  · obtain ⟨_,_,u⟩ := J.find (lt_trans w l)
    obtain ⟨_,_,v⟩ := J.find l
    exact (D.floor f).toArena.earlier J.trace.walk w l u.low u.high v.low (inside u) (inside v)
  rcases Rig.Journey.parts (lt_trans w d) with r|⟨a,r,rfl⟩
  · obtain ⟨_,_,u⟩ := J.find r
    exact late J m _ _ _ u.lo (inside u)
  obtain ⟨_,u⟩ := J.step a r
  obtain ⟨_,v⟩ := J.step b m
  exact D.laterBox _ _ _ (by omega : a<b) m _ _ _ _ _ _ (site_end (J:=J) u) (site_end (J:=J) v)

theorem same (e : J.start=Q.start) (t : i<J.size) : site J i=site Q i := by
  have w := moved t
  obtain ⟨_,s,v⟩ := Rig.Journey.equal e
  unfold moves at w
  rw [v _ t.le,v _ t] at w
  exact moves.unique (J:=Q) w (moved (t.trans_eq s))

end Mount
end
end Barrier.Lift

