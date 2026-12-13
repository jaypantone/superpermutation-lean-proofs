import Triad.Install

/-! A convenient overestimate. At an edge reserve all local child
and return indices, even in kinds which do not use them. -/
namespace Barrier.Lift.Layout
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring
open scoped Classical
set_option synthInstance.maxSize 4096
variable {g s t n i j k h : ℕ} {R : Manifest Display g s t} {K : Arity} {c : Config}
  {d b : Width} {p : Job} {z : Box} {u : Display}

def edges (K : Arity) (H h : ℕ) : Finset Branch :=
  rangeSet (Icc h H) (fun i => range (K i)) (fun _ => 0)

@[irreducible] def slots := 4103

def localBoxes (b : Width) (h : ℕ) (r : Branch) :=
  (Icc 1 h ×ˢ range slots ×ˢ range (3^b h) ×ˢ range (3^b h)).image
    fun u => Box.mk h r u.1 u.2.1 u.2.2.1 u.2.2.2

def layer (K : Arity) (H : ℕ) (b : Width) (h : ℕ) :=
  (edges K H h).biUnion (localBoxes b h)
def boxes (K : Arity) (H : ℕ) (b : Width) :=
  (Icc 1 H).biUnion (layer K H b)

variable {r : Branch} {H : ℕ}

theorem edge_iff : r∈edges K H h ↔
    (∀ i, h≤ i → i≤H → r i<K i) ∧ ∀ i, i<h ∨ H < i → r i=0 := by
  simp only [edges,in_range,mem_Icc,mem_range]
  constructor
  · rintro ⟨t,y⟩
    exact ⟨fun i a b => t i ⟨a,b⟩,fun i d => y _ (by omega)⟩
  rintro ⟨t,y⟩
  exact ⟨fun _ h => t _ h.1 h.2,fun i e => y _ (by omega)⟩

theorem local_iff : z∈localBoxes b h r ↔ z.height=h ∧ z.address=r ∧
    1≤z.level ∧ z.level≤h ∧ z.kind<slots ∧ z.child<3^b h ∧ z.terminal<3^b h := by
  rw [localBoxes,mem_image]
  constructor
  · rintro ⟨⟨i,k,l,t⟩,e,rfl⟩
    simp only [mem_product,mem_Icc,mem_range] at e
    exact ⟨rfl,rfl,e.1.1,e.1.2,e.2⟩
  rintro ⟨e,t,v,w,j,n,m⟩
  refine ⟨(z.level,z.kind,z.child,z.terminal),?_,?_⟩
  · simp only [mem_product,mem_Icc,mem_range]
    exact ⟨⟨v,w⟩,j,n,m⟩
  rw [←e,←t]

theorem layer_iff : z∈layer K H b h ↔
    z.address∈edges K H h ∧ z∈localBoxes b h z.address := by
  rw [layer,mem_biUnion]
  constructor
  · rintro ⟨r,a,u⟩
    rw [((local_iff.mp u).2.1)]
    exact ⟨a,u⟩
  exact fun e => ⟨_,e.1,e.2⟩

theorem boxes_iff : z∈boxes K H b ↔
    1≤z.height ∧ z.height≤H ∧ z∈layer K H b z.height := by
  rw [boxes,mem_biUnion]
  constructor
  · rintro ⟨j,e,h⟩
    have k := (local_iff.mp (layer_iff.mp h).2).1
    rw [k]
    exact ⟨(mem_Icc.mp e).1,(mem_Icc.mp e).2,h⟩
  exact fun e => ⟨_,mem_Icc.mpr ⟨e.1,e.2.1⟩,e.2.2⟩

theorem local_card (b : Width) (h : ℕ) (r : Branch) (t : h+41≤b h) :
    (localBoxes b h r).card≤3^(3*b h) := by
  apply le_trans card_image_le
  simp only [card_product,card_range,Nat.card_Icc,Nat.add_sub_cancel]
  have u : h≤3^h := (Nat.lt_two_pow_self (n:=h)).le.trans (Nat.pow_le_pow_left (by decide) h)
  have k : slots≤3^8 := by rw [slots];decide
  refine le_trans (Nat.mul_le_mul u (Nat.mul_le_mul_right _ k)) ?_
  simp only [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end
end Barrier.Lift.Layout

