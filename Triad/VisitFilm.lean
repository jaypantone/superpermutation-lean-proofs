import Triad.ContinueFilm

/-! Every green leaf is reached with each prescribed combination
of free variables on the given board. -/
namespace Barrier.Lift
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail Triad Circle
open scoped Classical
namespace Mount
variable {α U : Type} {g s t i j h k : ℕ} {D : Mount U g s t}
  {tag : α → Triad.Tag s} {f : Flags g} {M : Mask g}
  {J Q : D.Hike tag f M} {z : Box} {u : U} {l : Site s t} {b a : Fin g}
variable {Z : Type} [AddCommGroup Z] [Module Digit Z]
  {A : Stock D.K D.c} {E : Encoder Z}
variable {L : Gap.Labels α} {v : Local α g} {leaves : Finset Branch} {leaf : Branch} {x : FreeData}

structure Visit (A : Stock D.K D.c) (v : Local α g) (leaf : Branch) (x : FreeData)
    (J : D.Hike tag (D.P.flags tag v.W) M) (i : ℕ) : Prop where
  paid : J.start.free∈A.free
  pos : 0 < i
  valid : i≤J.n+1
  raw : (J.board i).val=D.P.data tag v (J.board i).val.light
  path : (J.cut i).place.path=leaf
  values : J.branchData i=x

theorem visit (r : (D.tests tag leaves).cap v.W M 9) (e : leaf∈(D.tests tag leaves).green v.W M)
    (u : x∈A.free) :
    ∃ (J : D.Hike tag (D.P.flags tag v.W) M) (i : ℕ), Visit A v leaf x J i := by
  let Y : (D.work tag v M).State :=
    ⟨D.P.data tag v x.2.2.2.1,Plot.valid v x.2.2.2.1⟩
  have d := actual (D:=D) (tag:=tag) (M:=M) (v:=v) (X:=Y) rfl
  have cap : (D.work tag v M).cap (Rig.topBoxes D.K D.c) Y 9 := by
    unfold Rig.cap;rw [d];exact r
  have leaf_ok : GoodLeaf D.K D.c.H ((D.work tag v M).static.grade Y) leaf := by
    rw [d]
    exact (Finset.mem_filter.mp e).2
  obtain ⟨_,_,_,_,_,every⟩ := Rig.cover_good D.tree (Rig.covers D.K D.c) Y cap
  obtain ⟨i,call,w⟩ := every leaf leaf_ok
  obtain ⟨_,⟨V,h,_,c⟩,_⟩ := w x.1 x.2.1 x.2.2.2.2
  obtain ⟨J,s,t,y,b⟩ := Rig.Journey.continuation (D.setup tag _ M) D.tree h
    (A.mem.mp u).1 x.2.2.1
  have q : J.v (i+1)=⟨Y,x.2.2.2.2⟩ := (b _ le_rfl).symm.trans c
  have a : J.branchData (i+1)=x := by
    rw [Rig.Journey.branchData,s,q];rfl
  refine ⟨J,i+1,⟨(J.stored A t).mp (by rwa [a]),by omega,t,?_,?_,a⟩⟩
  · rw [J.tree_at t,q];rfl
  rw [J.next D.root t,Rig.Journey.afterCut,←y i (by omega)]
  exact post_path (D:=D) call leaf_ok.1

end Mount
end
end Barrier.Lift

