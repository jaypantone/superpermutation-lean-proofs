import Triad.GeometricPower

/-! Price all tracks using a telescoping majorant. -/
namespace Barrier.Effective
noncomputable section
open Finset Filter Triad Sampling Lift Lift.Growth Lift.Wiring
open scoped Classical
set_option synthInstance.maxSize 4096

variable {k n j t D R S L Z T : ℕ} {q : ℝ}

namespace Rate
variable (h : Rate q Z) (u : 14*Z≤R)
include h u

theorem fee (i : ℕ) :
    feeScale q i≤4*(R:ℝ)^7/(i+1)-4*(R:ℝ)^7/(i+2) := by
  have q0 := h.nonneg
  have e : (2:ℝ)*(↑(7:ℕ):ℝ)*Z≤R := by norm_num;exact_mod_cast u
  have w := (h.polynomial i (by decide : 0<7)).trans (pow_le_pow_left₀ (by positivity) e 7)
  have t : ((i:ℝ)+2)^2≤(2*((i:ℝ)+1))^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
  have v := mul_le_mul_of_nonneg_right t (by positivity : (0:ℝ)≤((i:ℝ)+1)^5*q^i)
  rw [div_sub_div _ _ (by positivity) (by positivity),le_div_iff₀ (by positivity),feeScale]
  linarith only [v,w]

theorem subtotal (n : ℕ) :
    ∑ i∈range n, feeScale q i≤4*(R:ℝ)^7-4*(R:ℝ)^7/(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ,add_assoc (n:ℝ),one_add_one_eq_two]
    exact (add_le_add ih (h.fee u n)).trans_eq (by ring)

theorem fee_bound : wholeScale q≤4*(R:ℝ)^7 := by
  have q0 := h.nonneg
  exact (fee_summable q0 h.below).tsum_le_of_sum_range_le
    (fun n => (h.subtotal u n).trans (sub_le_self _ (by positivity)))

end Rate

def scoreLimit (R : ℕ) := 7+8*R^8

theorem score_bound {C : ℝ} (h : Rate q Z) (u : 14*Z≤R) (v : C≤R) :
    Odds.coefficient q C≤scoreLimit R := by
  have t := mul_le_mul v (h.fee_bound u) (scale_pos h.nonneg) (Nat.cast_nonneg _)
  rw [Odds.coefficient,scoreLimit]
  push_cast
  linarith only [t]

theorem final_error (v : 4000000≤R) :
    Assemble.error (scoreLimit R) 2≤R^9 := by
  have a : 1≤R^8 := Nat.pow_pos (by omega)
  rw [pow_succ' R 8]
  apply le_trans _ (Nat.mul_le_mul_right (R^8) v)
  unfold Assemble.error Cost.budget Cost.allowance scoreLimit
  omega

end
end Barrier.Effective

