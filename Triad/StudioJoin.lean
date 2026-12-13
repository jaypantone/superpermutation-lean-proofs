import Triad.Studio

/-! Recognize a join by comparing the incoming and outgoing cuts.
Inside a sweep both sites are forced. At a join they belong to
the last and first jobs of successive sweeps. -/
namespace Barrier.Lift
noncomputable section
open Triad Gap Circle
open scoped Classical

namespace Studio
variable {α U Z : Type} {s t g k i j : ℕ} [AddCommGroup Z] [Module Digit Z]
  {f : Flags g} {a b x y : Fin g} {M : Mask g} {W V : Gaps α g}
  {c : Z} {u v : Local α g} {D E : ℕ → Local α g}
  {J K : Film α U Z g s t} {S : Studio α U Z g s t}
  {C H : Course (Local α g) g}

namespace Show
variable (d : S.Show M c J D) (h : S.Cert k) (e : S.Show M c K E)
include d h e

theorem adj (p : i<J.size) (q : j<K.size) (v : D i=E (j+1)) :
    J.Before (S.eligible (D 0).W M) i (K.site j) ∧
      K.After (S.eligible (E 0).W M) j (J.site i) ∧ K.site j≠J.site i := by
  rcases d.identify h e p.le q v with ⟨eq,r,_⟩|⟨l,u⟩|w
  · change i=j+1 at eq
    have sz := r.size
    have t := r.site j (by omega)
    have ne := (d.moves h).ordered j i (by omega) p
    refine ⟨.inl ⟨by omega,by rw [eq,Nat.add_sub_cancel,t]⟩,
      .inl ⟨by omega,by rw [←eq,←r.site _ p]⟩,?_⟩
    rw [←t];exact ne.ne
  · change j+1=K.size at u
    have x := d.aligned e p.le q v
    refine ⟨.inr ⟨l,K,x,by rw [←u,Nat.add_sub_cancel]⟩,
      .inr ⟨u,J,e.aligned d q p.le v.symm,by rw [l]⟩,?_⟩
    have b := h.wrap _ _ _ _ d.live x
    rw [←u,Nat.add_sub_cancel,←l] at b
    exact b.ne'
  omega

end Show

theorem out (t : (S.play c).firing M v a) :
    ∃ J D i, S.Show M c J D ∧ i<J.size ∧ D i=v ∧ J.site i=a := by
  obtain ⟨_,⟨J,D,d,rfl⟩,p⟩ := t
  obtain ⟨i,e⟩ := Film.fired p
  exact ⟨_,_,_,d,e⟩

theorem into (t : (S.play c).into M v a) :
    ∃ J D i, S.Show M c J D ∧ i<J.size ∧ D (i+1)=v ∧ J.site i=a := by
  obtain ⟨_,⟨J,D,d,rfl⟩,p⟩ := t
  obtain ⟨i,e⟩ := Film.landed p
  exact ⟨_,_,_,d,e⟩

namespace Cert
variable (h : S.Cert k)
include h

theorem incoming (t : (S.play c).into M v a) (r : (S.play c).into M v b) : a=b := by
  obtain ⟨J,D,i,l,p,u,rfl⟩ := into t
  obtain ⟨K,E,j,d,q,v,rfl⟩ := into r
  obtain ⟨rfl,w,_⟩ := l.target h d p q (u.trans v.symm)
  exact w.site _ p

theorem outgoing (t : (S.play c).firing M v a) (r : (S.play c).firing M v b) : a=b := by
  obtain ⟨J,D,i,l,p,u,rfl⟩ := out t
  obtain ⟨K,E,j,d,q,v,rfl⟩ := out r
  obtain ⟨rfl,w,_⟩ := l.source h d p q (u.trans v.symm)
  exact w.site _ p

theorem apart (t : (S.play c).across M v a b) : a≠b := by
  obtain ⟨J,D,i,l,p,u,rfl⟩ := out t.2
  obtain ⟨K,E,j,d,q,v,rfl⟩ := into t.1
  exact (l.adj h d p q (u.trans v.symm)).2.2

theorem earlier (t : (S.play c).across M v a b) :
    ∃ J D i, S.Show M c J D ∧ i<J.size ∧ D i=v ∧ J.site i=b ∧
      J.Before (S.eligible (D 0).W M) i a := by
  obtain ⟨J,D,i,l,p,u,rfl⟩ := out t.2
  obtain ⟨K,E,j,d,q,v,rfl⟩ := into t.1
  exact ⟨_,_,_,l,p,u,rfl,(l.adj h d p q (u.trans v.symm)).1⟩

theorem later (t : (S.play c).across M v a b) :
    ∃ K E j, S.Show M c K E ∧ j<K.size ∧ E (j+1)=v ∧ K.site j=a ∧
      K.After (S.eligible (E 0).W M) j b := by
  obtain ⟨J,D,i,l,p,u,rfl⟩ := out t.2
  obtain ⟨K,E,j,d,q,v,rfl⟩ := into t.1
  exact ⟨_,_,_,d,q,v,rfl,(l.adj h d p q (u.trans v.symm)).2.1⟩

end Cert
end Studio
end
end Barrier.Lift

