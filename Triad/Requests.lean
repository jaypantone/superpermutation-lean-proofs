import Triad.SameIncrement

/-! Only differences of locally admissible pairs of records need
be listed. These finite lists can be specified before there are
any actual letters, flags, or masks. The spare header is impossible
between two well-formed displays. -/
namespace Barrier.Lift.Wiring
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical
set_option synthInstance.maxSize 4096
variable {K : Arity} {c : Config} {A : Stock K c} {X Y V W : Badge}
  {i j k h r n m : ℕ} {p q : Job} {w v : Demand} {z : Box}

variable {d : Width} {u : Display} {s : Ticket} {f : Tail.Label}

def requested (A : Stock K c) (d : Width) (z : Box) (s : Ticket) (u : Display) :=
  ∃ p h X Y w, Badge.Good A X ∧ Badge.Good A Y ∧ TreeTransfer K c p h X Y w ∧
    z=p.box h ∧ s=treeCode K p X w ∧ u=printAt c d Y-printAt c d X

def counterRequest (A : Stock K c) (d : Width) (i : ℕ) (f : Tail.Label) (u : Display) :=
  ∃ X Y w, Badge.Good A X ∧ Badge.Good A Y ∧ EndTransfer c i X Y w ∧
    f=finalCode c i X w ∧ u=printAt c d Y-printAt c d X

def allowed (A : Stock K c) (d : Width) (z : Box) (u : Display) :=
  u=spare ∨ (∃ s, requested A d z s u) ∨ ∃ i f, z=c.box i ∧ counterRequest A d i f u

def chooseOne (p : Display → Prop) : Display := if h : ∃ u, p u then h.choose else spare
def assign (A : Stock K c) (d : Width) (z : Box) (s : Ticket) := chooseOne (requested A d z s)
def assignEnd (A : Stock K c) (d : Width) (i : ℕ) (f : Tail.Label) := chooseOne (counterRequest A d i f)

theorem either (p : Display → Prop) : chooseOne p=spare ∨ p (chooseOne p) := by
  unfold chooseOne
  split
  · next h => exact .inr h.choose_spec
  exact .inl rfl

theorem grant : allowed A d z (assign A d z s) := by
  rcases either (requested A d z s) with l|r
  · exact .inl l
  exact .inr (.inl ⟨s,r⟩)

theorem endGrant : allowed A d (c.box i) (assignEnd A d i f) := by
  rcases either (counterRequest A d i f) with l|r
  · exact .inl l
  exact .inr (.inr ⟨i,f,rfl,r⟩)

theorem requested.value (a : requested A d z s u) : u=assign A d z s := by
  have e := show ∃ k, requested A d z s k from ⟨_,a⟩
  rw [assign,chooseOne,dite_eq_left e]
  obtain ⟨p,h,X,Y,w,x,_,b,rfl,rfl,rfl⟩ := a
  obtain ⟨q,j,V,W,v,y,_,t,z,g,k⟩ := e.choose_spec
  exact (tree_unique b t x y z g).trans k.symm

theorem counterRequest.value (a : counterRequest A d i f u) : u=assignEnd A d i f := by
  have e := show ∃ k, counterRequest A d i f k from ⟨_,a⟩
  rw [assignEnd,chooseOne,dite_eq_left e]
  obtain ⟨X,Y,w,x,_,b,rfl,rfl⟩ := a
  obtain ⟨V,W,v,y,_,t,g,k⟩ := e.choose_spec
  exact (final_unique b t x y g).trans k.symm

theorem tree_write (a : Badge.Good A X) (b : Badge.Good A Y) (e : TreeTransfer K c p h X Y w) :
    printAt c d Y=printAt c d X+assign A d (p.box h) (treeCode K p X w) :=
  sub_eq_iff_eq_add'.mp (requested.value ⟨p,h,X,Y,w,a,b,e,rfl,rfl,rfl⟩)

theorem final_write (a : Badge.Good A X) (b : Badge.Good A Y) (e : EndTransfer c i X Y w) :
    printAt c d Y=printAt c d X+assignEnd A d i (finalCode c i X w) :=
  sub_eq_iff_eq_add'.mp (counterRequest.value ⟨X,Y,w,a,b,e,rfl,rfl⟩)

end
end Barrier.Lift.Wiring

