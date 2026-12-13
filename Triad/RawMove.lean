import Triad.Backdrop

/-! The physical rotation at a selected site determines exactly the
same resident data as the board rotation. This also applies to a
hypothetical rotation in a skipped block. -/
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

def Change (r : Patch U s t) (X Y : Stack (Extra α s) U s t) :=
  Y={X.plain r.1 r.2.1 r.2.2 with light:=Y.light}

theorem Change.reverse (d : Change r X Y) :
    X={Y.restore r.1 r.2.1 r.2.2 with light:=X.light} := by
  have e (m n : Marker.Lights) :
      {({X.plain r.1 r.2.1 r.2.2 with light:=m}).restore r.1 r.2.1 r.2.2 with light:=n} =
      {(X.plain r.1 r.2.1 r.2.2).restore r.1 r.2.1 r.2.2 with light:=n} := rfl
  conv => rhs;rw [d,e,Stack.plain_restore]

theorem acted (p : P.pick (P.flags tag v.W) r a) (m : Rot v a y)
    (q : Accept tag r.2.2.1 (y.W a)) : Act (P.rule tag L) v a y := by
  obtain ⟨_,_,_,e⟩ := id m
  have eq := p.same q e
  have t := p
  rw [eq] at t
  exact ⟨m,p.sel,t.sel⟩

theorem changing (p : P.pick (P.flags tag v.W) (z,u,i) a)
    (d : Act (P.rule tag L) v a y) (B C : Marker.Lights) :
    Change (z,u,i) (P.data tag v B) (P.data tag y C) := by
  have q := p
  rw [(same_background d).flags] at q
  obtain ⟨x,e,j,off⟩ := d.rot
  have l := p.read e
  have m := q.read j
  simp only [Change,data,Stack.plain,Stack.turn,l,Stack.mk.injEq,
    true_and,and_true]
  funext b h r
  by_cases nz : b=z
  · subst b
    rw [Function.update_self]
    by_cases nh : h=u
    · subst h
      rw [Function.update_self]
      by_cases nr : r=i
      · subst r;rw [Function.update_self,m]
      rw [Function.update_of_ne nr]
      exact read_away p (by simpa using nr) off
    rw [Function.update_of_ne nh]
    exact read_away p (by simp [nh]) off
  rw [Function.update_of_ne nz]
  exact read_away p (by simp [nz]) off

theorem Shows.next (p : P.pick (P.flags tag v.W) (z,u,i) a)
    (d : Act (P.rule tag L) v a y) (b : P.Shows tag W X v) (e : Change (z,u,i) X Y) :
    P.Shows tag W Y y := by
  refine ⟨b.same.trans (same_background d),?_⟩
  apply Eq.trans e
  rw [b.board]
  exact (changing p d X.light Y.light).symm

theorem Shows.prev (p : P.pick (P.flags tag v.W) (z,u,i) a)
    (d : Act (P.rule tag L) v a y) (b : P.Shows tag W Y y) (e : Change (z,u,i) X Y) :
    P.Shows tag W X v := by
  refine ⟨b.same.trans (same_background d).symm,?_⟩
  apply Eq.trans e.reverse
  rw [b.board]
  exact (changing p d X.light Y.light).reverse.symm

end Plot
end
end Barrier.Lift

