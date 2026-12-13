import Triad.StudioCert

/-! With the raw board fixed, its grades are exactly the gap tests.
An admissible end board gives another admissible start board. -/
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

abbrev tests (D : Mount U g s t) (tag : α → Triad.Tag s) (leaves : Finset Branch) :=
  D.P.gauges tag D.K D.c leaves

abbrev work (D : Mount U g s t) (tag : α → Triad.Tag s) (v : Local α g) (M : Mask g) :=
  D.rig tag (D.P.flags tag v.W) M

theorem actual {X : (D.work tag v M).State}
    (e : X.val=D.P.data tag v X.val.light) :
    (D.work tag v M).static.grade X=D.P.grade tag v.W M := by
  funext z
  change (D.P.panel (D.P.flags tag v.W) M z).grade (X.val.paint (extendTags tag) z)=_
  rw [e]
  rfl

theorem restart {J : D.Hike tag (D.P.flags tag v.W) M} (p : J.start.free∈A.free)
    (e : (J.board J.size).val=D.P.data tag v (J.board J.size).val.light)
    (r : (D.tests tag leaves).cap v.W M 8) :
    ∃ Q : D.Hike tag (D.P.flags tag v.W) M, Q.start.free∈A.free ∧
      (Q.board 0).val=D.P.data tag v (Q.board 0).val.light ∧ Q.cut 0=J.cut J.size := by
  rw [J.final_at] at e
  have cap : (D.work tag v M).cap (Rig.topBoxes D.K D.c) J.finish.raw 8 := by
    unfold Rig.cap
    rw [actual (D:=D) (tag:=tag) (M:=M) (v:=v) e]
    exact r
  have y := J.finish_mem A p
  obtain ⟨Q,b⟩ := Rig.Journey.exists_of (D.setup tag _ M) D.tree cap (A.mem.mp y).1
  refine ⟨Q,by rwa [b],?_,?_⟩
  · rw [Q.begin_at,b];exact e
  rw [J.last D.root,Q.first D.tree,b]

theorem post_path {d : Log} {n : ℕ} (e : Called d n leaf 1 i) (b : Leaf D.K D.c.H leaf) :
    (d i).target.path=leaf := by
  funext m
  simp only [target,toLevel,e.call,ite_true,e.level,Job.path]
  cases m with
  | zero => exact (b.outside 0 (Or.inl rfl)).symm
  | succ m => exact e.address _ (by omega)

end Mount
end
end Barrier.Lift

