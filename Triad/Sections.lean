import Triad.BatchMember

/-! One finite set of allowed vectors per box, independent of the
alphabet. Equal vectors are identified. -/
namespace Barrier.Lift.Wiring
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical
set_option synthInstance.maxSize 4096
open Finset
variable {K : Arity} {c : Config} {d b : Width} {X Y : Badge}
  {i j k h r n m : ℕ} {p q : Job} {w v : Demand} {z : Box}

def ticketOf (z : Box) (e : Batch) : Ticket :=
  ⟨e.1%64,z.kind,z.level,z.child,e.2.1.1,e.2.2.1.1,e.2.1.2,e.2.2.1.2,
    e.2.2.2.page,deposit (e.1+62) e.2.2.2.page.retire e.2.2.2.amount⟩

def labelOf (e : Batch) : Tail.Label :=
  stamp e.1 e.2.1.1 e.2.2.1.1 e.2.1.2 e.2.2.1.2 e.2.2.2

theorem exact_ticket (e : TreeTransfer K c p h X Y w) :
    ticketOf (p.box h) (packet X Y w)=treeCode K p X w := by
  rw [packet,ticketOf]
  dsimp only
  rw [hidden,hidden,Badge.face,Badge.face,e.pre.1,e.post.1,e.latent,e.pre.2,tree_sign e]
  rfl

theorem exact_stamp (e : EndTransfer c i X Y w) :
    labelOf (packet X Y w)=finalCode c i X w := by
  rw [packet,labelOf]
  dsimp only
  rw [hidden,hidden,Badge.face,Badge.face,e.pre.1,e.post.1,e.latent,e.pre.2,e.post.2,e.count,e.light]
  rfl

def choices (K : Arity) (c : Config) (d b : Width) (z : Box) :=
  let S := batches b z.height
  insert spare ((S.image (fun r => assign (stock K c) d z (ticketOf z r))) ∪
    S.image (fun r => assignEnd (stock K c) d (z.kind-4) (labelOf r)))

def sections (K : Arity) (c : Config) (d b : Width) (z : Box) :=
  (choices K c d b z).filter (allowed (stock K c) d z)

theorem tree_member {s : Ticket} {u : Display} (a : Sized K c d b)
    (r : requested (stock K c) d z s u) : u∈choices K c d b z := by
  have f := r.value
  obtain ⟨p,h,X,Y,w,x,y,m,rfl,rfl,_⟩ := r
  have h' : X.place.level≤h := by
    rw [m.pre.1]
    have := m.lo
    change p.fromLevel≤h
    unfold fromLevel;split <;> omega
  have k : Y.place.level≤h := by
    rw [m.post.1]
    have := m.lo
    change p.toLevel≤h
    unfold toLevel;split <;> omega
  rw [choices,mem_insert,mem_union]
  exact .inr (.inl (mem_image.mpr ⟨packet X Y w,batch_mem a x y h' k m.pay,by rw [exact_ticket m,f]⟩))

theorem tail_member {s : Tail.Label} {u : Display} (a : Sized K c d b)
    (r : counterRequest (stock K c) d i s u) : u∈choices K c d b (c.box i) := by
  have f := r.value
  obtain ⟨X,Y,w,x,y,m,rfl,_⟩ := r
  have h' : X.place.level≤c.H := by rw [m.pre.1];exact le_rfl
  have k : Y.place.level≤c.H := by rw [m.post.1];exact le_rfl
  have g : (c.box i).kind-4=i := Nat.add_sub_cancel_left 4 i
  rw [choices,mem_insert,mem_union]
  refine .inr (.inr (mem_image.mpr ⟨packet X Y w,batch_mem a x y h' k m.pay,?_⟩))
  rw [g,exact_stamp m,f]

theorem section_iff {u : Display} (a : Sized K c d b) :
    u∈sections K c d b z ↔ allowed (stock K c) d z u := by
  rw [sections,mem_filter,and_iff_right_iff_imp]
  rintro (rfl|⟨_,t⟩|⟨_,_,rfl,t⟩)
  · exact mem_insert_self _ _
  · exact tree_member a t
  exact tail_member a t

theorem section_bound (a : Sized K c d b) (l : z.height≤c.H) :
    (sections K c d b z).card≤3^(12*b z.height) := by
  have v := a.lower _ l
  have n := batches_card b _ v
  apply le_trans (card_filter_le _ _)
  unfold choices
  dsimp only
  apply le_trans (card_insert_le _ _)
  refine le_trans (Nat.add_le_add_right ((card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans n) (card_image_le.trans n))) 1) ?_
  have p := Nat.pow_pos (n:=11*b z.height) (by decide : 0<3)
  refine le_trans ?_ (Nat.pow_le_pow_right (n:=3) (by decide) (by omega : 11*b z.height+1≤12*b z.height))
  rw [pow_succ];omega

end
end Barrier.Lift.Wiring

