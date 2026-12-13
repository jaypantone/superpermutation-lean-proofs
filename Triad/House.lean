import Triad.AllBoxes

/-! Every candidate of a proper job is present. In particular the
top of a sweep needs only the last height of the layout. -/
namespace Barrier.Lift.Layout
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring
open scoped Classical
set_option synthInstance.maxSize 4096
variable {g s t n i j k h : ℕ} {R : Manifest Display g s t} {K : Arity} {c : Config}
  {d b : Width} {p : Job} {z : Box} {u : Display}

theorem proper_edge (q : Proper K c.H p) (l : p.d≤h) :
    (p.box h).address∈edges K c.H h := by
  rw [edge_iff]
  constructor
  · intro i a u
    rw [box]
    dsimp
    rw [ite_eq_left (And.intro a (l.trans a))]
    exact q.allowed _ (l.trans a) u
  intro i e
  simp only [box]
  split
  · exact q.normal _ (by omega)
  rfl

theorem tree_box (a : Sized K c d b) (q : Proper K c.H p) (l : p.d≤h) (v : h≤c.H) :
    p.box h∈boxes K c.H b := by
  have t := q.legal.level
  have y : (p.box h).kind<slots := by
    rw [slots];exact lt_of_le_of_lt q.legal.kind (by decide : 3<4103)
  have r := a.below l v
  refine boxes_iff.mpr ⟨t.trans l,v,layer_iff.mpr ⟨proper_edge q l,
    local_iff.mpr ⟨rfl,rfl,t,l,y,q.legal.child.trans r,?_⟩⟩⟩
  change (if p.op=2 then p.r else 0)<3^b h
  split
  · exact q.returned.trans_lt (a.below (by omega) v)
  exact Nat.pow_pos (by decide)

theorem final_box (a : Sized K c d b) (e : i<length c.k) : c.box i∈boxes K c.H b := by
  have t := a.tree.positive
  have r : (c.box i).address∈edges K c.H c.H := by
    refine edge_iff.mpr ⟨?_,fun _ _ => rfl⟩
    intro j p v
    exact a.tree.live _ (t.trans p) v
  have j : (c.box i).kind<slots := by
    change 4+i<slots
    rw [slots]
    rw [a.count] at e
    unfold length at e
    omega
  refine boxes_iff.mpr ⟨t,le_rfl,layer_iff.mpr ⟨r,local_iff.mpr ⟨rfl,rfl,t,le_rfl,j,?_,?_⟩⟩⟩ <;>
    exact Nat.pow_pos (by decide)

theorem top_box (a : Sized K c d b) (t : Rig.topBoxes K c z) :
    z∈boxes K c.H b ∧ z.height=c.H := by
  rcases t with ⟨p,e,rfl⟩|⟨i,v,rfl⟩
  · exact ⟨tree_box a e ((e.legal.first.trans e.legal.last).trans e.legal.high) le_rfl,rfl⟩
  exact ⟨final_box a v,rfl⟩

end
end Barrier.Lift.Layout

