import Triad.Minimum

/-! Equivalent normalized statement, with an explicit inverse-linear
rate and the limiting coefficient. -/
namespace Barrier
open Filter Asymptotics
noncomputable section

def normalized (n : ℕ) : ℝ :=
  ((shortest n:ℝ)-((n.factorial:ℝ)+(n-1).factorial+(n-2).factorial)) /
    (n-4).factorial

theorem ratio_error :
    ∃ C N : ℕ, ∀ n ≥ N, |normalized n-2|≤(C:ℝ)/n := by
  obtain ⟨C,N,h⟩ := absolute_error
  refine ⟨2*C,max N 8,fun n q => ?_⟩
  obtain ⟨p,e⟩ := max_le_iff.mp q
  have t : normalized n-2 = ((shortest n:ℝ)-centre n)/(n-4).factorial := by
    have z : ((n-4).factorial:ℝ)≠0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    rw [normalized,div_sub' z]
    unfold centre;push_cast;ring
  have y : (n-4).factorial=(n-4)*(n-5).factorial := by
    conv_lhs => rw [show n-4=n-5+1 by omega,Nat.factorial_succ]
    rw [show n-5+1=n-4 by omega]
  have a : (n:ℝ)≤2*((n-4:ℕ):ℝ) := by exact_mod_cast (show n≤2*(n-4) by omega)
  rw [t,abs_div,abs_of_nonneg (show (0:ℝ)≤(n-4).factorial by positivity)]
  have u : (0:ℝ)<(n-4).factorial := by exact_mod_cast Nat.factorial_pos _
  have v : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  rw [div_le_div_iff₀ u v]
  refine (mul_le_mul (h n p) a v.le (by positivity)).trans ?_
  rw [y,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem inverse_linear :
    (fun n : ℕ => normalized n-2) =O[atTop] (fun n : ℕ => 1/(n:ℝ)) := by
  obtain ⟨C,N,h⟩ := ratio_error
  refine IsBigO.of_bound (C:ℝ) (eventually_atTop.mpr ⟨N,fun n e => ?_⟩)
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (by positivity : (0:ℝ)≤1/n),mul_one_div]
  exact h n e

theorem leading_coefficient : Tendsto normalized atTop (nhds 2) := by
  obtain ⟨C,N,h⟩ := ratio_error
  apply Metric.tendsto_atTop.mpr
  intro ε v
  obtain ⟨k,t⟩ := exists_nat_gt ((C:ℝ)/ε)
  refine ⟨max N k,fun n w => ?_⟩
  obtain ⟨p,u⟩ := max_le_iff.mp w
  have b := t.trans_le (Nat.cast_le.mpr u)
  have m := lt_of_le_of_lt (by positivity : (0:ℝ)≤C/ε) b
  rw [Real.dist_eq]
  exact (h n p).trans_lt (by rw [div_lt_iff₀ m,mul_comm];exact (div_lt_iff₀ v).mp b)

end
end Barrier

