import AlmanacDefs
import ConstAsym.Remainder8
import Round4.Main

namespace Round4.Rate

/-- The shortest ordinary superpermutation length lies within
`1833 (n−4)! n^(−2/13)` of `n! + (n−1)! + (n−2)! + 2(n−4)!`. -/
def AlmanacErrorBound : Prop :=
  ∀ n : Nat, 141089932134383763795094681710210024888237833 ≤ n →
    (∃ w : Almanac.Word n, Almanac.IsSuperpermutation n w ∧
      (w.length : ℝ) ≤ (Almanac.fact n : ℝ) + (Almanac.fact (n - 1) : ℝ) +
        (Almanac.fact (n - 2) : ℝ) + 2 * (Almanac.fact (n - 4) : ℝ) +
        1833 * (Almanac.fact (n - 4) : ℝ) * (n : ℝ) ^ (-2 / 13 : ℝ)) ∧
    ∀ w : Almanac.Word n, Almanac.IsSuperpermutation n w →
      (Almanac.fact n : ℝ) + (Almanac.fact (n - 1) : ℝ) +
        (Almanac.fact (n - 2) : ℝ) + 2 * (Almanac.fact (n - 4) : ℝ) -
        1833 * (Almanac.fact (n - 4) : ℝ) * (n : ℝ) ^ (-2 / 13 : ℝ) ≤ (w.length : ℝ)

private theorem judge_fact (k : Nat) : Almanac.fact k = k.factorial := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Almanac.fact, Nat.factorial, ih]

private theorem judge_covers {n : Nat} (w : Almanac.Word n) :
    SuperpermutationBounds.Covers w ↔ Almanac.IsSuperpermutation n w := by
  constructor <;> intro cover p h₁ h₂ <;>
    obtain ⟨pre, post, eq⟩ := cover p h₂ h₁ <;> exact ⟨pre, post, eq.symm⟩

/-- For n ≥ 8 the relative deficit in Theorem B is at most the stated error. -/
private theorem lower_error {n : Nat} (hn : 8 ≤ n) :
    2 / ((n : ℝ) - 4) ≤ 1833 * (n : ℝ) ^ (-2 / 13 : ℝ) := by
  have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hpow := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ n by linarith)
    (by norm_num : (-1 : ℝ) ≤ -2 / 13)
  rw [Real.rpow_neg_one] at hpow
  calc
    2 / ((n : ℝ) - 4) ≤ 1833 / (n : ℝ) := by
      apply (div_le_div_iff₀ (by linarith : 0 < (n : ℝ) - 4) hn0).2
      linarith
    _ ≤ _ := by simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 1833)

theorem almanac_error_bound : AlmanacErrorBound := by
  intro n hn
  simp only [judge_fact]
  constructor
  · obtain ⟨w, cover, length⟩ := effective_upper n hn
    refine ⟨w, (judge_covers w).1 cover, ?_⟩
    unfold baseline at length
    rw [show (-2 / 13 : ℝ) = -(2 / 13 : ℝ) by ring]
    linarith only [length]
  · intro w cover
    have hn8 : 8 ≤ n := by omega
    have lower := ConstAsym.lower2_ratio (n := n) (by omega)
    unfold SuperpermutationBounds.F3 at lower
    have scaled := (Rat.cast_le (K := ℝ)).2 lower
    push_cast at scaled
    have hf : 0 < ((n - 4).factorial : ℝ) := by positivity
    have hlen : (ConstAsym.L n : ℝ) ≤ (w.length : ℝ) := by
      exact_mod_cast ConstAsym.L_le_length ((judge_covers w).2 cover)
    have deficit := mul_le_mul_of_nonneg_right (lower_error hn8) hf.le
    linarith only [(le_div_iff₀ hf).1 scaled, deficit, hlen]

end Round4.Rate
