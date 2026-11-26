import Round4.Rate

namespace Round4.Rate
open Real

/-- Halfar's stated onset for bound 51 precedes the Round 4 onset. -/
theorem bound_51_onset : 2904*10400^2*6^20*4^2 ≤ onset := by decide

/-- On the full range of the Round 4 claim the proposed normalized error
is strictly smaller than the upper error in Almanac bound 51. -/
theorem improves_bound_51 (n : Nat) (range : onset ≤ n) :
    1833*(n:ℝ)^(-(2/13:ℝ)) <
      214*(log (n:ℝ))^(1/10:ℝ)*(n:ℝ)^(-(1/20:ℝ)) := by
  have size : 16^10 ≤ n := (by decide : 16^10≤onset).trans range
  have large : (16:ℝ)^10 ≤ n := by exact_mod_cast size
  have positive : 0<(n:ℝ) := by linarith [show (1:ℝ) ≤ 16^10 by norm_num]
  have one : 1≤(n:ℝ) := by linarith [show (1:ℝ) ≤ 16^10 by norm_num]
  have four : (4:ℝ) ≤ n := by linarith [show (4:ℝ) ≤ 16^10 by norm_num]
  have root : (16:ℝ) ≤ (n:ℝ)^(1/10:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 10) (by decide) (by positivity)
    rw [← rpow_mul_natCast positive.le]
    norm_num
    exact size
  have exponent : (16:ℝ) ≤ (n:ℝ)^(27/260:ℝ) :=
    root.trans (rpow_le_rpow_of_exponent_le one (by norm_num))
  have logLow : 1≤log (n:ℝ) := by
    have a := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    have b := log_le_log (by norm_num : (0:ℝ)<4) four
    rw [show (4:ℝ)=2^2 by norm_num,log_pow] at b
    norm_num at a b; linarith
  have logPower := one_le_rpow logLow (by norm_num : (0:ℝ)≤1/10)
  have identity : (n:ℝ)^(-(1/20:ℝ)) = (n:ℝ)^(27/260:ℝ)*(n:ℝ)^(-(2/13:ℝ)) := by
    rw [← rpow_add positive]; norm_num
  rw [identity,← mul_assoc]
  apply mul_lt_mul_of_pos_right _ (rpow_pos_of_pos positive _)
  nlinarith [mul_le_mul_of_nonneg_right logPower (rpow_nonneg positive.le (27/260:ℝ))]

end Round4.Rate
