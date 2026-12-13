import Triad.Equipped

/-! Bounds on the number of sections in one box, including the
spare. The tag map and the actual gaps do not enter this count. -/
namespace Barrier.Lift.Wiring
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical
set_option synthInstance.maxSize 4096
open Finset
variable {K : Arity} {c : Config} {d b : Width} {X Y : Badge}
  {i j k h r n m : ℕ} {p q : Job} {w v : Demand} {z : Box}

local instance : Nonempty Signature := ⟨⟨0,0,0⟩⟩

def packets (n : ℕ) : Finset (Stream × Signature) :=
  (strings (3*n+1)).image (Function.invFun (fun v : Stream × Signature => signCode (0,0) v.1 v.2))

def notes (h : ℕ) : Finset Record := (strings (h+41)).image (Function.invFun code)
def edits (h : ℕ) : Finset Write :=
  ((notes h) ×ˢ (notes h) ×ˢ (notes h)).image (fun v => Write.mk v.1 v.2.1 v.2.2)
def demands (h : ℕ) : Finset Demand :=
  ((edits h) ×ˢ (univ : Finset Message)).image (fun v => Demand.mk v.1 v.2)

abbrev Batch := ℕ × (Stream × Signature) × (Stream × Signature) × Demand
def batches (b : Width) (h : ℕ) : Finset Batch :=
  times ×ˢ packets (b h) ×ˢ packets (b h) ×ˢ demands h

theorem packets_card (n : ℕ) : (packets n).card≤3^(3*n+1) := by
  unfold packets; exact card_image_le.trans_eq (strings_card _)

theorem notes_card (h : ℕ) : (notes h).card≤3^(h+41) := by
  unfold notes;exact card_image_le.trans_eq (strings_card _)

theorem edits_card (h : ℕ) : (edits h).card≤3^(3*(h+41)) := by
  unfold edits
  apply le_trans card_image_le
  rw [card_product,card_product,show 3*(h+41)=(h+41)+(h+41+(h+41)) by omega,
    pow_add,pow_add (3:ℕ) (h+41) (h+41)]
  exact Nat.mul_le_mul (notes_card _) (Nat.mul_le_mul (notes_card _) (notes_card _))

theorem message_card : (univ : Finset Message).card=3^36 := by
  simp only [card_univ,Message,Tests,Fintype.card_fun,Fintype.card_prod,ZMod.card,
    Fintype.card_fin,Fintype.card_bool]
  norm_num

theorem demands_card (h : ℕ) : (demands h).card≤3^(3*(h+41)+36) := by
  unfold demands
  apply le_trans card_image_le
  rw [card_product,pow_add,message_card]
  exact Nat.mul_le_mul_right _ (edits_card _)

theorem batches_card (b : Width) (h : ℕ) (e : h+41≤b h) :
    (batches b h).card≤3^(11*b h) := by
  have t : times.card≤3^4 := by rw [times,card_range];decide
  simp only [batches,card_product]
  refine le_trans (Nat.mul_le_mul t (Nat.mul_le_mul (packets_card _) (Nat.mul_le_mul
    (packets_card _) (demands_card _)))) ?_
  simp only [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end
end Barrier.Lift.Wiring

