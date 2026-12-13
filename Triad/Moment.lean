import Triad.Lottery
import Mathlib.Analysis.SpecificLimits.Normed

/-! A single constant controls the weighted sum for all numbers
of tracks. -/
namespace Barrier.Lift
noncomputable section
open Finset

def feeScale (q : ℝ) (i : ℕ) := ((i:ℝ)+2)*((i:ℝ)+1)^4*q^i
def wholeScale (q : ℝ) := ∑' i : ℕ, feeScale q i

variable {q : ℝ}
theorem fee_summable (h : 0≤q) (e : q<1) : Summable (feeScale q) := by
  have p : ‖q‖<1 := by rw [Real.norm_of_nonneg h];exact e
  have z (k : ℕ) := summable_pow_mul_geometric_of_norm_lt_one k p
  refine ((((((z 5).add ((z 4).mul_left 6)).add ((z 3).mul_left 14)).add
    ((z 2).mul_left 16)).add ((z 1).mul_left 9)).add ((z 0).mul_left 2)).congr ?_
  intro i
  simp only [feeScale]
  ring

theorem fee_bound (h : 0≤q) (e : q<1) (n : ℕ) :
    ∑ i∈range n, feeScale q i ≤ wholeScale q :=
  (fee_summable h e).sum_le_tsum _ (fun _ _ => by unfold feeScale;positivity)

theorem scale_pos (h : 0≤q) : 0≤wholeScale q :=
  tsum_nonneg fun _ => by unfold feeScale;positivity

theorem larger (c : ℝ) : ∃ n : ℕ, c≤n := exists_nat_ge _

end
end Barrier.Lift

