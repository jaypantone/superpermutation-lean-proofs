import Triad.SameRequest

/-! Different occurrences requesting the same section in a box
necessarily propose the same vector, in either part of the sweep. -/
namespace Barrier.Lift.Wiring
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical
set_option synthInstance.maxSize 4096
variable {K : Arity} {c : Config} {A : Stock K c} {X Y V W : Badge}
  {i j k h r n m : ℕ} {p q : Job} {w v : Demand} {z : Box}

variable {d : Width}

theorem tree_common (x : TreeTransfer K c p h X Y w) (y : TreeTransfer K c q j V W v)
    (a : Badge.Good A X) (b : Badge.Good A V) (u : treeCode K p X w=treeCode K q V v) :
    Common X Y V W w v := by
  simp only [treeCode,wanted,Ticket.mk.injEq,Nat.mod_eq_of_lt a.time,Nat.mod_eq_of_lt b.time] at u
  obtain ⟨t,op,lev,_,o,n,s,l,r,k⟩ := u
  have f : X.face.phase=(p.fromKind,p.fromLevel) := by rw [Badge.face,x.pre.1];rfl
  have g : Y.face.phase=(p.toKind,p.toLevel) := by rw [Badge.face,x.post.1];rfl
  have f' : V.face.phase=(q.fromKind,q.fromLevel) := by rw [Badge.face,y.pre.1];rfl
  have g' : W.face.phase=(q.toKind,q.toLevel) := by rw [Badge.face,y.post.1];rfl
  refine ⟨t,?_,?_,?_,?_,?_,?_,r,k⟩
  · rw [f,f',fromKind,fromKind,fromLevel,fromLevel,lev,op]
  · rw [g,g',toKind,toKind,toLevel,toLevel,lev,op]
  · rw [hidden,hidden,f,f',o]
  · rw [hidden,hidden,g,g',x.latent,y.latent,n]
  · rw [x.pre.2,y.pre.2,s]
  rw [tree_sign x,tree_sign y,l]

theorem rise (l : Lamp) (L : Lights) : raised L l-L=(fun i => if i=l then 1 else 0) := by
  funext i
  simp only [Pi.sub_apply,raised]
  split <;> abel

theorem tree_unique (x : TreeTransfer K c p h X Y w) (y : TreeTransfer K c q j V W v)
    (a : Badge.Good A X) (b : Badge.Good A V) (e : p.box h=q.box j)
    (u : treeCode K p X w=treeCode K q V v) : Difference c d X Y V W := by
  have r := tree_common x y a b u
  apply SameStep.difference
  refine r.finish (tree_next x) (tree_next y) x.pay y.pay ?_ ?_ ?_ ?_
  · rw [x.light,y.light,rise,rise,←edge_eq x.lo,←edge_eq y.lo,e]
  · have t : p.op=q.op := congrArg Box.kind e
    rw [path_change x,path_change y,t,r.first]
  · rw [x.count,y.count,sub_self,sub_self]
  rw [index_delta x,index_delta y,e]

theorem final_unique (x : EndTransfer c i X Y w) (y : EndTransfer c i V W v)
    (a : Badge.Good A X) (b : Badge.Good A V)
    (u : finalCode c i X w=finalCode c i V v) : Difference c d X Y V W := by
  have r := final_common x y a b u
  apply SameStep.difference
  refine r.finish (final_next x) (final_next y) x.pay y.pay ?_ ?_ ?_ ?_
  · rw [x.light,y.light,sub_self,sub_self]
  · rw [last_path x,last_path y,sub_self,sub_self]
  · rw [x.count,y.count]
    exact counter_diff (x.pre.2.symm.trans (r.first.trans y.pre.2))
  unfold address
  rw [x.pre.1,x.post.1,y.pre.1,y.post.1]

end
end Barrier.Lift.Wiring

