import Triad.SiteOrder

/-! A neighbor across an endpoint can come from a different
journey. The tree comparisons use only the side of the physical
boxes on which each neighboring site lies. -/
namespace Barrier.Lift
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail Triad Circle
open scoped Classical

namespace Mount
variable {α U : Type} {g s t i j h k : ℕ} {D : Mount U g s t}
  {tag : α → Triad.Tag s} {f : Flags g} {M : Mask g}
  {J Q : D.Hike tag f M} {z : Box} {u : U} {l : Site s t} {b a : Fin g}

def prev (J : D.Hike tag f M) (i : ℕ) (b : Fin g) :=
  (0< i ∧ site J (i-1)=b) ∨ (i=0 ∧ ∃ Q : D.Hike tag f M, site Q (Q.size-1)=b)
def next (J : D.Hike tag f M) (i : ℕ) (b : Fin g) :=
  (i+1<J.size ∧ site J (i+1)=b) ∨ (i+1=J.size ∧ ∃ Q : D.Hike tag f M, site Q 0=b)

theorem before (q : i<J.n+1) (p : prev J i b) : (D.floor f).toArena.Prev J.f i b.val := by
  rcases p with ⟨u,rfl⟩|⟨_,Q,rfl⟩
  · obtain ⟨_,e,t,m⟩ := during (J:=J) (by omega : i-1<J.n+1)
    exact .inr ⟨_,_,(by omega : i-1< i),e,t,m⟩
  exact .inl (last Q)

theorem after (q : i<J.n+1) (p : next J i b) : (D.floor f).toArena.NextSite J.f (J.n+1) i b.val := by
  have w := J.length_bound
  rcases p with ⟨_,rfl⟩|⟨h,_⟩
  · by_cases d : i+1<J.n+1
    · obtain ⟨_,e,_,m⟩ := during (J:=J) d
      exact .inr ⟨_,_,Nat.lt_succ_self _,d,e,m⟩
    rw [show i+1=J.n+1+0 by omega]
    exact .inl (late J (by unfold length;omega))
  omega

def AtEnd (D : Mount U g s t) (f : Flags g) (i : ℕ) (a : Fin g) :=
  ∃ u l, D.P.pick f (D.c.box i,u,l) a
theorem end_here (J : D.Hike tag f M) (p : i<length D.c.k) :
    D.AtEnd f i (site J (J.n+1+i)) := by
  obtain ⟨_,e⟩ := J.step _ p
  exact ⟨_,_,site_end (J:=J) e⟩

theorem below (p : i<length D.c.k) (x : D.AtEnd f i a) (q : prev J (J.n+1+i) b) : b<a := by
  obtain ⟨u,l,v⟩ := x
  rcases q with ⟨_,rfl⟩|⟨w,_⟩
  · cases i with
    | zero =>
      rw [Nat.add_zero,Nat.add_sub_cancel]
      obtain ⟨_,_,m⟩ := J.find (Nat.lt_succ_self _)
      exact D.finalBox _ _ p _ _ _ v _ _ _ m.lo (inside m)
    | succ i =>
      rw [←Nat.add_assoc,Nat.add_sub_cancel]
      obtain ⟨_,_,m⟩ := end_here J (by omega : i<length D.c.k)
      exact D.laterBox _ _ _ (Nat.lt_succ_self _) p _ _ _ _ _ _ m v
  omega

theorem above (p : i<length D.c.k) (x : D.AtEnd f i a) (y : D.AtEnd f i b)
    {d : Fin g} (q : next J (J.n+1+i) d) : OutsideRight a.val b.val d.val := by
  obtain ⟨u,l,v⟩ := x
  obtain ⟨h,m,w⟩ := y
  rcases q with ⟨r,rfl⟩|⟨_,Q,rfl⟩
  · unfold Rig.Journey.size at r
    have t : i+1<length D.c.k := by omega
    obtain ⟨_,_,b⟩ := end_here J t
    rw [Nat.add_assoc (J.n+1)]
    exact .inl ⟨D.laterBox _ _ _ (Nat.lt_succ_self _) t _ _ _ _ _ _ v b,
      D.laterBox _ _ _ (Nat.lt_succ_self _) t _ _ _ _ _ _ w b⟩
  obtain ⟨_,_,e⟩ := Q.find (by omega : 0<Q.n+1)
  exact .inr ⟨D.finalBox _ _ p _ _ _ v _ _ _ e.lo (inside e),
    D.finalBox _ _ p _ _ _ w _ _ _ e.lo (inside e)⟩

end Mount
end
end Barrier.Lift

