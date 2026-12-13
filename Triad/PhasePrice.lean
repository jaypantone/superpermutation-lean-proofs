import Triad.ProductLoss

/-! All phase restrictions together cost at most a factor two.
Only three kinds are needed at low levels but allowing all of them
at every level simplifies the estimate. -/
namespace Barrier.Lift.Wiring
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical
set_option synthInstance.maxSize 4096
open Finset
variable {K : Arity} {c : Config} {d b : Width} {X Y : Badge}
  {i j k h r n m : ℕ} {p q : Job} {w v : Demand} {z : Box}

theorem phase_loss (H : ℕ) :
    ∑ u∈stages H, 1/(3:ℝ)^width u.2 ≤ 1/2 := by
  rw [stages,sum_product]
  simp only [sum_const,card_range,nsmul_eq_mul]
  have e := mul_le_mul_of_nonneg_left (geom 20 (H+1)) (Nat.cast_nonneg (α:=ℝ) kinds)
  exact e.trans (by rw [kinds];norm_num)

theorem phase_card (H : ℕ) :
    (options H).card≤(phaseDeck H).card ∧ (phaseDeck H).card≤2*(options H).card := by
  simp only [phaseDeck,options,range_card,card_erase_of_mem (strings_zero _),strings_card]
  exact ⟨prod_le_prod (fun _ _ => Nat.sub_le _ _),half_product _ (phase_loss H)⟩

end
end Barrier.Lift.Wiring

