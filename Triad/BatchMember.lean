import Triad.RequestBatches

/-! The values on any admissible transfer belong to the indicated
finite packet sets. -/
namespace Barrier.Lift.Wiring
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical
set_option synthInstance.maxSize 4096
open Finset
variable {K : Arity} {c : Config} {d b : Width} {X Y : Badge}
  {i j k h r n m : ℕ} {p q : Job} {w v : Demand} {z : Box}

local instance : Nonempty Signature := ⟨⟨0,0,0⟩⟩

theorem packet_mem (a : Sized K c d b) (x : Badge.Good (stock K c) X) (t : X.place.level≤h) :
    (hidden X,X.sign)∈packets (b h) := by
  let enc := fun v : Stream × Signature => signCode (0,0) v.1 v.2
  have u : Function.Injective enc := fun _ _ e =>
    Prod.ext (sign_inj _ _ _ _ _ e).1 (sign_inj _ _ _ _ _ e).2
  have m := sig_fit a x X.face.parity
  rw [shown,showAt,ite_eq_left rfl] at m
  have n : short (enc (hidden X,X.sign)) (3*b h+1) :=
    m.extend (Nat.add_le_add_right (Nat.mul_le_mul_left _ (a.mono t)) _)
  exact mem_image.mpr ⟨_,string_mem.mpr n,Function.leftInverse_invFun u _⟩

theorem notes_mem {r : Record} (q : inRange k j r) (l : j≤h) : r∈notes h := by
  have t := (note_limit q).extend (Nat.add_le_add_right l 41)
  exact mem_image.mpr ⟨_,string_mem.mpr t,Function.leftInverse_invFun code_injective _⟩

theorem demand_mem (x : Badge.Good (stock K c) X) (y : Badge.Good (stock K c) Y)
    (u : X.place.level≤h) (v : Y.place.level≤h) (p : Apply X.time X.log Y.log w) :
    w∈demands h := by
  have m := p.slots.read
  have e : w.page∈edits h := by
    refine mem_image.mpr ⟨(w.page.fresh,w.page.retire,w.page.erase),?_,rfl⟩
    simp only [mem_product,m.new,m.retired,m.erased]
    exact ⟨notes_mem y.copies.1 v,notes_mem x.copies.2.1 u,notes_mem x.copies.2.2 u⟩
  rw [demands,mem_image]
  refine ⟨(w.page,w.amount),?_,rfl⟩
  simp only [mem_product,mem_univ,and_true]; exact e

def packet (X Y : Badge) (w : Demand) : Batch :=
  (X.time,(hidden X,X.sign),(hidden Y,Y.sign),w)

theorem batch_mem (a : Sized K c d b) (x : Badge.Good (stock K c) X) (y : Badge.Good (stock K c) Y)
    (u : X.place.level≤h) (v : Y.place.level≤h) (p : Apply X.time X.log Y.log w) :
    packet X Y w∈batches b h := by
  simp only [packet,batches,mem_product]
  exact ⟨mem_times.mpr x.time,packet_mem a x u,packet_mem a y v,demand_mem x y u v p⟩

end
end Barrier.Lift.Wiring

