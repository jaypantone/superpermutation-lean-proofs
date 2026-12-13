import Triad.SiteArc

/-! What a full order says about the underlying track. The projected
insertion after the second resident of the exit gap labels exactly
the turn inputs. -/
namespace Barrier.Lift
open Passage Assemble Circle
variable {α : Type} {g : ℕ} {I J G : α → Bool} {A : Plan α g} {W Z : Gaps α g}
  {i j k : Fin g} {a b x o : α} {u v : List α} {n m : ℕ}

structure Insertion (W : Gaps α g) (x : α) (Z : Gaps α g) (i : Fin g) (n : ℕ) : Prop where
  atSite : ∃ s t, Z i=s++x::t ∧ W i=s++t ∧ n=s.length
  off : ∀ j, j≠i → Z j=W j

theorem Insertion.deletes (p : Insertion W x Z i n) : Gap.Labels.Deletes Z i x W := by
  obtain ⟨s,t,c,d,_⟩ := p.atSite
  exact ⟨⟨_,_,c,d⟩,p.off⟩

theorem Insertion.same (p : Insertion W x Z i n) (q : Insertion W x Z j m)
    (h : ∀ k, (Z k).Nodup) : i=j ∧ n=m := by
  obtain ⟨s,t,e,w,rfl⟩ := p.atSite
  have eq : i=j := by
    by_contra ne
    have a := congrArg List.length (q.off _ ne)
    simp [e,w] at a
  subst j
  obtain ⟨u,v,d,_,rfl⟩ := q.atSite
  exact ⟨rfl,congrArg List.length (Gap.same_deletion (e.symm.trans d) (by rw [←e];exact h _)).1⟩

theorem one_gap (d : (word A W).Nodup) (i : Fin g) : (W i).Nodup := by
  rw [pieces _ _ i] at d
  exact d.of_append_right.of_append_left

theorem aside (I : α → Bool) (h : I x=true) (e : W i=u++v) :
    Insertion (project I W) x (project I (Function.update W i (u++x::v))) i
      (u.filter I).length := by
  rw [projection_edit]
  refine ⟨⟨u.filter I,v.filter I,?_,?_,rfl⟩,fun _ d => Function.update_of_ne d _ _⟩
  · simp [h]
  simp [project,e]

theorem other_edit (e : W i=u++v) (ne : J x=false) :
    project J (Function.update W i (u++x::v))=project J W := by
  rw [projection_edit]
  have t : (u++x::v).filter J=project J W i := by simp [ne,project,e]
  rw [t,Function.update_eq_self]

theorem visit_last (i j : Fin g) : Visits i.val j.val ⟨j.val,2⟩ := by
  unfold Visits
  split <;> simp [BeforeEq]
  omega

namespace Trip
variable {T : Trip α g} {r : Row α}

def Sighting (T : Trip α g) (r : Row α) :=
  Input T.P T.toPair.a T.toPair.r T.toPair.b T.x T.Q T.origin r

structure Seen (I : α→Bool) (T : Trip α g) (r : Row α) (Z : Gaps α g) : Prop where
  view : List.IsRotated (word T.A Z) r.1
  others : ∀ J, apart I J → project J Z=project J T.W
  own : ∃ k n, Insertion (project I T.W) T.x (project I Z) k n ∧
    Visits T.i.val T.j.val ⟨k.val,n⟩ ∧ (r.2=2 ↔ k=T.j ∧ n=2)

theorem Valid.slide (h : T.Valid G I o) (v : At T.D T.x m r) (w : span T.origin T.cut m) :
    ∃ Z, Clean G T.A Z ∧ Seen I T r Z := by
  obtain ⟨k,c⟩ := locate (A:=T.A) (W:=T.W) v.pos v.lim
  obtain ⟨s,t,e,d,f⟩ := c.cut T.x
  have range := span_range h.source h.target h.diff e
    (A:=T.A) (by rw [←d];exact w)
  refine ⟨_,h.clean.insert h.fresh e,⟨?_,fun J p => other_edit e (p _ h.mobile),
    ⟨_,_,aside I h.mobile e,range.1,?_⟩⟩⟩
  · rw [←f];exact v.cut
  rw [v.form]
  have q := range.2
  change 0 = 2 ↔ _
  omega

end Trip
end Barrier.Lift

