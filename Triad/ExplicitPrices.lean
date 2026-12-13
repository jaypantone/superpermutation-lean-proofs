import Triad.GeometricFee
import Triad.ExplicitAccuracy

/-! An integer dominating the cost, dilution and the reciprocal
success probability of every trial. -/
namespace Barrier.Effective
noncomputable section
open Finset Filter Triad Sampling Lift Lift.Growth Lift.Wiring
open scoped Classical
set_option synthInstance.maxSize 4096

variable {k n j t D R S L Z T : ℕ} {q : ℝ}

def reserve (S : ℕ) := 3^(100101*S)
def denom (S : ℕ) := 3072*rent (extra S)

theorem heads_size : heads.card=3^(64*4102) := by
  have e : times.card=64 := by rw [times,card_range]
  have v : (times ×ˢ range kinds).card=64*4102 :=
    (card_product _ _).trans (congrArg₂ Nat.mul e ((card_range _).trans (by rw [kinds])))
  exact (pad_card _).trans (congrArg₂ (fun a b : ℕ => a^b) (ZMod.card 3) v)

theorem reserve_denominator (v : 10100≤S) : 514*denom S≤reserve S := by
  have shuffle (x y : ℕ) : 514*(3072*(x*3*y))=514*3072*3*x*y := by ring
  rw [denom,rent,heads_size]
  calc
    _ = 514*3072*3*3^(64*4102)*3^(extra S) := shuffle _ _
    _ ≤ 3^15*3^(64*4102)*3^(extra S) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    _ = 3^(15+64*4102+extra S) := by rw [←pow_add,←pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold extra;omega)

theorem reserve_fee (v : 10100≤S) : 64*(12*capital S)≤reserve S := by
  calc
    _ = 768*3^(extra S) := by rw [←mul_assoc];rfl
    _ ≤ 3^7*3^(extra S) := Nat.mul_le_mul_right _ (by decide)
    _ = 3^(7+extra S) := by rw [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold extra;omega)

theorem reserve_large (v : 10100≤S) : 4000000≤reserve S :=
  le_trans (by decide : 4000000≤3^15) (Nat.pow_le_pow_right (by decide) (by omega))

theorem reserve_cap (v : 10100≤S) : maxFee S≤reserve S := by
  unfold maxFee
  exact_mod_cast reserve_fee v

theorem trial_rate (S : ℕ) : Rate (rejection S) (denom S) := by
  have p := rent_pos (extra S)
  refine ⟨Nat.mul_pos (by decide) p,(rejection_bounds _).1,?_⟩
  rw [rejection,minChance,Wiring.delta,sub_sub_cancel,denom]
  push_cast
  have a : (0:ℝ)<rent (extra S) := by exact_mod_cast p
  apply le_of_eq
  field_simp
  ring

theorem trial_fee (v : 10100≤S) :
    Odds.coefficient (rejection S) (maxFee S)≤scoreLimit (reserve S) :=
  score_bound (trial_rate S) ((Nat.mul_le_mul_right _ (by decide : 14≤514)).trans
    (reserve_denominator v)) (reserve_cap v)
end
end Barrier.Effective

