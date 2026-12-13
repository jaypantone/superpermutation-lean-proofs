import Triad.LeafHealth

/-! Concentration for singleton gaps with ample mean. An elementary
estimate by grouping trials replaces an exponential approximation. -/
namespace Barrier.Sampling
noncomputable section
open Finset
open scoped Classical

variable {p q : ℝ} {A g n j : ℕ}

theorem exponential_decay (k : ℕ) (a : 0≤q) (b : q<1) :
    ∃ N : ℕ, ∀ m : ℕ, N≤m → (m:ℝ)^k*q^m≤1 := by
  have h : ‖q‖<1 := by rw [Real.norm_of_nonneg a];exact b
  exact Filter.eventually_atTop.mp
    ((summable_pow_mul_geometric_of_norm_lt_one k h).tendsto_atTop_zero.eventually_le_const
      (by norm_num : (0:ℝ)<1))

theorem group_charge (a : 0≤p) (b : p≤1/5) (u : 0<A) (l : 9*(A:ℝ)≤10*g*p) :
    8/5≤((2*g/A:ℕ):ℝ)*p := by
  have t : (2*g:ℝ)≤((2*g/A:ℕ):ℝ)*A+A := by exact_mod_cast (Nat.lt_div_mul_add (a:=2*g) u).le
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<A)
  linarith only [l,mul_le_mul_of_nonneg_right t a,mul_le_mul_of_nonneg_left b
    (show (0:ℝ)≤A by positivity)]

theorem burden (a : 0≤p) (b : p≤1/5) (l : 8/5≤(j:ℝ)*p) :
    (1-p/4)^j≤5/7 := by
  have v := one_add_mul_le_pow (by linarith : -2≤p/4) j
  have e : (1-p/4)^j*(1+p/4)^j≤1 := by
    rw [←mul_pow]
    exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
  have w : 7/5≤(1+p/4)^j := by linarith
  linarith only [e,mul_le_mul_of_nonneg_left w (pow_nonneg (by linarith : 0≤1-p/4) j)]

theorem burden_many (a : 0≤p) (b : p≤1/5) (u : 0<A) (l : 9*(A:ℝ)≤10*g*p) :
    (1-p/4)^(2*g)≤(5/7)^A := by
  have h := pow_le_pow_of_le_one (by linarith : 0≤1-p/4) (by linarith)
    (Nat.div_mul_le_self (2*g) A)
  rw [pow_mul _ (2*g/A) A] at h
  exact h.trans (pow_le_pow_left₀ (pow_nonneg (by linarith) _)
    (burden a b (group_charge a b u l)) _)

theorem small_count (z : 0≤q) (a : 0≤p) (b : p≤1/5) (u : 0<A)
    (l : 9*(A:ℝ)≤10*g*p) (e : q*(3/4)^(A/2)≤(1-p/4)^g) : q^2≤(20/21)^A := by
  have h := pow_le_pow_left₀ (by positivity) e 2
  rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm g 2] at h
  have t := pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤3/4) (by norm_num)
    (Nat.div_mul_le_self A 2)
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<(3/4)^A)
  rw [←mul_pow,show (20:ℝ)/21*(3/4)=5/7 by norm_num]
  exact (mul_le_mul_of_nonneg_left t (sq_nonneg q)).trans (h.trans (burden_many a b u l))

theorem polynomial_bound (u : n≤A^2) (t : (A:ℝ)^80*(20/21)^A≤1)
    (h : q^2≤(20/21)^A) : (n:ℝ)^20*q≤1 := by
  have v : (n:ℝ)≤(A:ℝ)^2 := by exact_mod_cast u
  apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (by norm_num)
  rw [one_pow,mul_pow,←pow_mul]
  apply le_trans _ t
  have w := pow_le_pow_left₀ (by positivity) v (20*2)
  rw [←pow_mul] at w
  exact mul_le_mul w h (sq_nonneg q) (by positivity)

end
end Barrier.Sampling

