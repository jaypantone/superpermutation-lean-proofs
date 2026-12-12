import Sweep.Almanac

namespace Sweep

/-- Conversion to any fixed exponent strictly below a third. -/
theorem every_exponent (ε : ℝ) (pos : 0<ε) (n : ℕ) (hn : 50466870≤Nat.log 2 n)
    (large : 192≤ε^2*(Nat.log 2 n:ℝ)) :
    Wave.error n ≤ (n:ℝ)^(-(1/3:ℝ)+ε) := by
  have h := onset_small hn
  have one : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have np : 0<(n:ℝ) := by linarith
  have ln : 0≤Real.log n := Real.log_nonneg one
  have l2 : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  have m : (2:ℝ)^(Nat.log 2 n) ≤ n := by
    exact_mod_cast (Nat.pow_log_le_self 2 (by omega : n≠0))
  have tl := Real.log_le_log (by positivity) m
  rw [Real.log_pow] at tl
  have v : 192*Real.log 2 ≤ ε^2*Real.log n := calc
    _ ≤ ε^2*(Nat.log 2 n:ℝ)*Real.log 2 := mul_le_mul_of_nonneg_right large l2
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left tl (sq_nonneg _)
  have b : Wave.extra n ≤ Real.log n * ε := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    exact (mul_le_mul_of_nonneg_right v ln).trans_eq (by ring)
  unfold Wave.error
  rw [Real.rpow_add np _ _]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.rpow_def_of_pos np ε]
  exact Real.exp_le_exp.mpr b

theorem fixed_power_word (ε : ℝ) (pos : 0<ε) (n : ℕ) (hn : 50466870≤Nat.log 2 n)
    (large : 192≤ε^2*(Nat.log 2 n:ℝ)) :
    ∃ w : List (Fin n), SuperpermutationBounds.Covers w ∧
      (w.length:ℝ) ≤ (n.factorial:ℝ) + (n-1).factorial + (n-2).factorial +
        (2+(n:ℝ)^(-(1/3:ℝ)+ε))*(n-4).factorial := by
  obtain ⟨w,cover,bound⟩ := effective_upper n hn
  have c := every_exponent ε pos n hn large
  refine ⟨w,cover,bound.trans ?_⟩
  gcongr

theorem sharpens (n : ℕ) (hn : 50466870≤Nat.log 2 n) :
    Wave.error n < (n:ℝ)^(-33/100:ℝ) := by
  have h := onset_small hn
  have pos : 1 < (n:ℝ) := by exact_mod_cast (by omega : 1<n)
  have d : (50466870:ℝ) ≤ Nat.log 2 n := by exact_mod_cast hn
  exact (every_exponent (1/400) (by norm_num) n hn (by linarith only [d])).trans_lt
    (Real.rpow_lt_rpow_of_exponent_lt pos (by norm_num))

theorem improves_59 (n : ℕ) (hn : 50466870≤Nat.log 2 n) :
    Round4.Rate.onset ≤ n ∧ Wave.error n < 1833*(n:ℝ)^(-2/13:ℝ) := by
  have h := onset_small hn
  have p : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1≤n)
  have x := Real.rpow_le_rpow_of_exponent_le p (by norm_num : (-33/100:ℝ) ≤ -2/13)
  have u := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one p) (-33/100:ℝ)
  have low : 2^200 ≤ n :=
    (Nat.pow_le_pow_right (by decide : 0<2) ((by decide : 200≤50466870).trans hn)).trans
      (Nat.pow_log_le_self 2 (by omega))
  exact ⟨(by decide : Round4.Rate.onset≤2^200).trans low,by linarith only [x,u,sharpens n hn]⟩

end Sweep
