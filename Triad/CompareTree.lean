import Triad.Requests

/-! For a proposed turn in a tree box, the assigned increment
forces all the equations of the hypothetical rotation test. -/
namespace Barrier.Lift.Wiring
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical
set_option synthInstance.maxSize 4096
variable {g s t : ℕ} {D : Mount Display g s t} {A : Stock D.K D.c} {d : Width}
  {X Y V W : Badge} {p : Job} {i j h : ℕ} {w : Demand} {z : Box} {u : Display}

structure Listed (D : Mount Display g s t) (A : Stock D.K D.c) (d : Width) : Prop where
  tree : D.assign=assign A d
  tail : D.tail=assignEnd A d
  listed : ∀ f z u l a, D.P.pick f (z,u,l) a → allowed A d z u

theorem shifted_lamps (e : Y.light-X.light=W.light-V.light) {l : Lamp}
    (t : W.light=raised V.light l) : Y.light=raised X.light l := by
  rw [t,rise,← rise l X.light] at e
  exact sub_left_inj.mp e

theorem shifted_path (e : SameStep D.c X Y V W) (a : TreeTransfer D.K D.c p h V W w) :
    Y.path D.c.H=X.path D.c.H-1+correction p.op V.sign.lamp := by
  rw [sub_eq_iff_eq_add'.mp (e.path.trans (path_change a))]
  abel

theorem tree_stamp (a : TreeTransfer D.K D.c p h V W w) : treeCode D.K p V w=
    proposed V.time p (hidden V) (hidden W) V.sign.lamp W.sign.lamp w := by
  rw [treeCode,wanted,proposed,hidden,hidden,Badge.face,Badge.face,a.pre.1,a.post.1,
    a.latent,a.pre.2,tree_sign a]
  rfl

theorem tree_shift (l : Sufficient A d) (r : Listed D A d)
    (x : Badge.Good A X) (y : Badge.Good A Y) (a : Badge.Good A V) (b : Badge.Good A W)
    (m : TreeTransfer D.K D.c p h V W w) (e : Difference D.c d X Y V W) :
    D.TreeDiff (p.box h) (printAt D.c d W-printAt D.c d V) X Y p h w := by
  have t := tree_next m
  obtain ⟨f,k⟩ := e.recover l x y a b t
  obtain ⟨s,v⟩ := moved_times a k t
  refine ⟨m.job,m.lo,m.hi,rfl,f.paid t m.pay s v,shifted_lamps f.lamps m.light,
    fun _ i g => f.unchanged m i g,?_⟩
  refine ⟨signCode,tagOf x,tagOf y,hidden V,hidden W,V.sign.lamp,W.sign.lamp,V.time,
    sign_inj,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,?_,shifted_path (D:=D) f m,?_⟩
  · unfold Moved tailFace Badge.face at k
    rw [m.pre.1,m.post.1] at k
    have p1 : V.sign.count=p.fromCount := by rw [m.pre.2];rfl
    have p2 : W.sign.count=p.toCount := by rw [m.post.2];rfl
    have p3 : V.sign.terminal=oldR p := by rw [m.pre.2];rfl
    have p4 : W.sign.terminal=newR p := by rw [m.post.2];rfl
    rw [←p1,←p2,←p3,←p4]
    exact k
  rw [r.tree,←tree_stamp (D:=D) m]
  exact sub_eq_iff_eq_add'.mpr (tree_write a b m)

end
end Barrier.Lift.Wiring

