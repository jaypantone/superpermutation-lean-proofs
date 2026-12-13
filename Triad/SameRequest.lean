import Triad.FixedBox

/-! Equality of the two signature copies, the time and the ledger
request determines the corresponding part of the increment. -/
namespace Barrier.Lift.Wiring
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical
set_option synthInstance.maxSize 4096
variable {K : Arity} {c : Config} {A : Stock K c} {X Y V W : Badge}
  {i j k h r n m : ℕ} {p q : Job} {w v : Demand} {z : Box}

structure Common (X Y V W : Badge) (w v : Demand) : Prop where
  time : X.time=V.time
  left : X.face.phase=V.face.phase
  right : Y.face.phase=W.face.phase
  old : hidden X=hidden V
  new : hidden Y=hidden W
  first : X.sign=V.sign
  last : Y.sign=W.sign
  page : w.page=v.page
  paid : deposit (X.time+62) w.page.retire w.amount=deposit (V.time+62) v.page.retire v.amount

theorem face_eq (m : X.time=V.time) (p : X.face.phase=V.face.phase) : X.face=V.face := by
  unfold Badge.face faceAt
  rw [m,show X.place.kind=V.place.kind from congrArg Prod.fst p,
    show X.place.level=V.place.level from congrArg Prod.snd p]

theorem mark_eq (e : X.face=V.face) (h : hidden X=hidden V) (s : X.sign=V.sign) : shown X=shown V := by
  change showAt X.face (signCode X.face.phase (hidden X) X.sign) =
    showAt V.face (signCode V.face.phase (hidden V) V.sign)
  rw [e,h,s]

theorem Common.finish (e : Common X Y V W w v) (a : Next X Y) (b : Next V W)
    (x : Apply X.time X.log Y.log w) (y : Apply V.time V.log W.log v)
    (l : Y.light-X.light=W.light-V.light)
    (p : Y.path c.H-X.path c.H=W.path c.H-V.path c.H)
    (cl : counter c Y.clock-counter c X.clock=counter c W.clock-counter c V.clock)
    (t : address Y-address X=address W-address V) : SameStep c X Y V W := by
  have f := face_eq e.time e.left
  have g := face_eq (X:=Y) (V:=W) (by rw [a.time,b.time,e.time]) e.right
  obtain ⟨r,s,u⟩ := (bill_iff a).mp x
  obtain ⟨r',s',u'⟩ := (bill_iff b).mp y
  refine ⟨⟨by rw [f,g],?_,l,p,cl,u.trans (e.paid.trans u'.symm)⟩,t,?_,?_,?_⟩
  · rw [a.swap,b.swap,e.left,e.right,e.old,e.new]
  · rw [mark_eq f e.old e.first,mark_eq g e.new e.last]
  · rw [r,r',e.time,e.page]
  rw [s,s',e.time,e.page]

theorem final_common (x : EndTransfer c i X Y w) (y : EndTransfer c i V W v)
    (a : Badge.Good A X) (b : Badge.Good A V) (u : finalCode c i X w=finalCode c i V v) :
    Common X Y V W w v := by
  simp only [finalCode,stamp,Tail.Label.mk.injEq,Nat.mod_eq_of_lt a.time,Nat.mod_eq_of_lt b.time] at u
  obtain ⟨t,o,n,s,l,r,q⟩ := u
  have f : X.face.phase=c.phases i := by rw [Badge.face,x.pre.1];rfl
  have g : Y.face.phase=c.phases (i+1) := by rw [Badge.face,x.post.1];rfl
  have f' : V.face.phase=c.phases i := by rw [Badge.face,y.pre.1];rfl
  have g' : W.face.phase=c.phases (i+1) := by rw [Badge.face,y.post.1];rfl
  refine ⟨t,f.trans f'.symm,g.trans g'.symm,?_,?_,?_,?_,r,q⟩
  · rw [hidden,hidden,f,f',o]
  · rw [hidden,hidden,g,g',x.latent,y.latent,n]
  · rw [x.pre.2,y.pre.2,s]
  rw [x.post.2,y.post.2,x.light,y.light,x.count,y.count,l]

end
end Barrier.Lift.Wiring

