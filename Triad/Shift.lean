import Triad.Neighbors

/-! Conditions on a candidate physical difference. These refer
only to the two displays and the fixed assignment. No reachability,
board data, or agreement of the two sweep histories is assumed. -/
namespace Barrier.Lift
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail Triad Circle
open scoped Classical

namespace Mount
variable {α U : Type} {g s t i j h k : ℕ} {D : Mount U g s t}
  {tag : α → Triad.Tag s} {f : Flags g} {M : Mask g}
  {J Q : D.Hike tag f M} {z : Box} {u : U} {l : Site s t} {b a : Fin g}

variable {X Y : Badge}

def active (X : Badge) (q : Marker.Tag Signature) :=
  q.face=X.face ∧ q.hidden=X.B ∧ q.value=X.sign

structure TreeDiff (D : Mount U g s t) (z : Box) (u : U) (X Y : Badge)
    (p : Job) (h : ℕ) (d : Demand) : Prop where
  valid : Proper D.K D.c.H p
  low : p.d≤h
  high : h≤D.c.H
  box : z=p.box h
  paid : Apply X.time X.log Y.log d
  light : Y.light=raised X.light (Marker.whereAt p h)
  highFields : ∀ i, p.d≤ i → (i=p.d → p.op≠3) → placeAt X.place i=placeAt Y.place i
  printed : ∃ (enc : Phase → Stream → Signature → Stream) (x y : Marker.Tag Signature)
    (old new : Stream) (l k : Trit) (time : ℕ),
    (∀ q r s a b, enc q r a=enc q s b → r=s ∧ a=b) ∧ active X x ∧ active Y y ∧
    Move enc x y (faceAt time p.source) (faceAt (time+1) p.target) old new
      ⟨p.fromCount,oldR p,l⟩ ⟨p.toCount,newR p,k⟩ ∧
    Y.path D.c.H=X.path D.c.H-1+correction p.op l ∧
    u=D.assign (p.box h) (proposed time p old new l k d)

structure EndDiff (D : Mount U g s t) (z : Box) (u : U) (X Y : Badge)
    (j : ℕ) : Prop where
  valid : j<length D.c.k
  box : z=D.c.box j
  light : Y.light=X.light
  pre : ∃ x l, X.form=form D.c j x l
  post : ∃ x l, Y.form=form D.c (j+1) x l
  printed : ∃ (x y : Marker.Tag Signature) (old new : Stream) (pre post : Signature)
      (time : ℕ) (w : Demand),
    active X x ∧ active Y y ∧ D.c.Proposal x y j time old new pre post ∧
    Apply X.time X.log Y.log w ∧ w.page.fresh=none ∧
    (X.sign=D.c.mark j X.clock (D.c.signal X.light) → Y.clock=carryOut D.c.A j X.clock pre) ∧
    u=D.tail j (stamp time old new pre post w)

def Shift (D : Mount U g s t) (z : Box) (u : U) (X Y : Badge) :=
  (∃ p h d, D.TreeDiff z u X Y p h d) ∨ ∃ j, D.EndDiff z u X Y j

theorem active.form {q : Marker.Tag Signature} (h : active X q) :
    X.form=seen q := by rw [Badge.form,seen,h.1,h.2.2]

theorem TreeDiff.roles {p : Job} {d : Demand} (m : D.TreeDiff z u X Y p h d) :
    X.form=treeOut p ∧ Y.form=treeIn p := by
  obtain ⟨_,_,_,_,_,_,_,_,inj,r,s,t,_⟩ := m.printed
  rw [r.form,s.form]
  exact exposed t inj

end Mount
end
end Barrier.Lift

