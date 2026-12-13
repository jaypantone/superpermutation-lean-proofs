import Triad.LeafPrice

/-! Apart from the volume of the index fields, the ratio of the
two counts is bounded above and below by fixed constants. -/
namespace Barrier.Lift.Wiring
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical
set_option synthInstance.maxSize 4096
open Finset
variable {K : Arity} {c : Config} {d b : Width} {X Y : Badge}
  {i j k h r n m : ℕ} {p q : Job} {w v : Demand} {z : Box}

def rent (extra : ℕ) := heads.card*3*3^extra
def base (K : Arity) (c : Config) := c.A^c.k*((lights K c.H).card*(files c.H).card)

theorem deck_card (a : Sized K c d b) :
    (deck K c d).card=rent (d 0)*volume d c.H*((phaseDeck c.H).card*base K c) := by
  simp only [deck,card_product,card_univ,clocks_card a,lines_card,rent,base,ZMod.card]
  ac_rfl

theorem free_card (K : Arity) (c : Config) :
    (stock K c).free.card=64*((options c.H).card*base K c) := (stock K c).card

theorem rent_pos (n : ℕ) : 0<rent n := by
  have a : Flat heads := Flat.padSet
  exact Nat.mul_pos (Nat.mul_pos (card_pos.mpr a.room) (by decide)) (Nat.pow_pos (by decide))

theorem volume_cost (a : Sized K c d b) :
    volume d c.H*(stock K c).free.card≤64*(deck K c d).card := by
  rw [deck_card a,free_card,Nat.mul_left_comm (volume _ _)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (rent_pos _))
     (Nat.mul_le_mul_right _ (phase_card _).1))

theorem leaf_cost (a : Sized K c d b) (h : ∀ j, 1≤j → j≤c.H → j+2≤d j) :
    (deck K c d).card ≤ rent (d 0)*((branches K c.H).card*(stock K c).free.card) := by
  rw [deck_card a,free_card,Nat.mul_assoc]
  refine Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul (leaf_bounds a h).2
    (Nat.mul_le_mul_right (base K c) (phase_card c.H).2)) ?_)
  have aux (l f b : ℕ) : 2*l*(2*f*b)≤l*(64*(f*b)) := by
    calc
      _ = l*(4*(f*b)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide))
  exact aux _ _ _

end
end Barrier.Lift.Wiring

