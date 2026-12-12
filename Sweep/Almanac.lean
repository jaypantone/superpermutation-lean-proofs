import AlmanacDefs
import ConstAsym.Remainder8
import Sweep.Upper

/-! Adapted from Pantone, Round4.Almanac. The two-sided consequence
uses the existing lower estimate of Fritsch and Halfar. -/

namespace Sweep
set_option exponentiation.threshold 15000

/-- The shortest ordinary superpermutation length lies within
`(n−4)! n^(−1/3) exp(sqrt(192 log 2 log n))` of `n! + (n−1)! + (n−2)! + 2(n−4)!`. -/
def AlmanacErrorBound : Prop :=
  ∀ n : Nat, 50466870 ≤ Nat.log 2 n →
    (∃ w : Almanac.Word n, Almanac.IsSuperpermutation n w ∧
      (w.length : ℝ) ≤ (Almanac.fact n : ℝ) + (Almanac.fact (n - 1) : ℝ) +
        (Almanac.fact (n - 2) : ℝ) + 2 * (Almanac.fact (n - 4) : ℝ) +
        (Almanac.fact (n - 4) : ℝ) * Wave.error n) ∧
    ∀ w : Almanac.Word n, Almanac.IsSuperpermutation n w →
      (Almanac.fact n : ℝ) + (Almanac.fact (n - 1) : ℝ) +
        (Almanac.fact (n - 2) : ℝ) + 2 * (Almanac.fact (n - 4) : ℝ) -
        (Almanac.fact (n - 4) : ℝ) * Wave.error n ≤ (w.length : ℝ)

private theorem judge_fact (k : Nat) : Almanac.fact k = k.factorial := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Almanac.fact, Nat.factorial, ih]

private theorem judge_covers {n : Nat} (w : Almanac.Word n) :
    SuperpermutationBounds.Covers w ↔ Almanac.IsSuperpermutation n w := by
  constructor <;> intro cover p h₁ h₂ <;>
    obtain ⟨pre, post, eq⟩ := cover p h₂ h₁ <;> exact ⟨pre, post, eq.symm⟩

theorem onset_small {n : Nat} (hn : 50466870 ≤ Nat.log 2 n) : 16 ≤ n :=
  by
  have nz : n ≠ 0 := by intro h; rw [h] at hn; simp at hn
  exact (Nat.pow_le_pow_right (by decide : 0<2) ((by decide : 4≤50466870).trans hn)).trans
    (Nat.pow_log_le_self 2 nz)

/-- The ratio in the Fritsch–Halfar lower bound is smaller than
the new allowance for every n ≥ 16. -/
private theorem lower_error {n : Nat} (hn : 16 ≤ n) :
    2 / ((n : ℝ) - 4) ≤ Wave.error n := by
  have lo : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  calc
    2 / ((n : ℝ) - 4) ≤ 4 / (n : ℝ) := by
      apply (div_le_div_iff₀ (by linarith : 0 < (n : ℝ) - 4) hn0).2
      linarith
    _ ≤ (n:ℝ)^(-(1/3:ℝ)) := by
      apply (div_le_iff₀ hn0).mpr
      have four : 4 ≤ (n:ℝ)^(1/2:ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
      rw [← Real.rpow_add_one hn0.ne']
      exact four.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))

    _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr (Real.sqrt_nonneg _))

theorem almanac_error_bound : AlmanacErrorBound := by
  intro n hn
  simp only [judge_fact]
  constructor
  · obtain ⟨w, cover, length⟩ := effective_upper n hn
    refine ⟨w, (judge_covers w).1 cover, ?_⟩
    linarith only [length]
  · intro w cover
    have hn8 : 16 ≤ n := onset_small hn
    have lower := ConstAsym.lower2_ratio (n := n) (by omega)
    unfold SuperpermutationBounds.F3 at lower
    have scaled := (Rat.cast_le (K := ℝ)).2 lower
    push_cast at scaled
    have hf : 0 < ((n - 4).factorial : ℝ) := by positivity
    have hlen : (ConstAsym.L n : ℝ) ≤ (w.length : ℝ) := by
      exact_mod_cast ConstAsym.L_le_length ((judge_covers w).2 cover)
    have deficit := mul_le_mul_of_nonneg_right (lower_error hn8) hf.le
    linarith only [(le_div_iff₀ hf).1 scaled, deficit, hlen]

end Sweep
