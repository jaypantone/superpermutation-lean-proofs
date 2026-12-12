import Wave.Window

namespace Wave
open Sweep

noncomputable def extra (n : ℕ) := Real.sqrt (192*Real.log 2*Real.log n)
noncomputable def error (n : ℕ) := (n:ℝ)^(-(1/3:ℝ))*Real.exp (extra n)

variable [Plan] {n : ℕ}

theorem cut (hi : n<2^(start (depth+2))) :
    8^3*n ≤ (2^(24*depth+21)*accuracy units)^3 := by
  have q : 9 + start (depth+2) ≤ (24*depth+21+(units-14*depth))*3 := by
    have h := funds
    have t : start (depth+2) = 3*units+30*depth+54 := by unfold start units; ring
    omega
  calc
    _ ≤ 2^9*2^(start (depth+2)) := Nat.mul_le_mul_left _ hi.le
    _ = 2^(9+start (depth+2)) := (pow_add ..).symm
    _ ≤ 2^((24*depth+21+max 15 (units-14*depth))*3) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    _ = _ := by rw [pow_mul 2 _ 3,pow_add 2 (24*depth+21)]; rfl

theorem overhead (level : 2^(start depth)≤n) :
    (2:ℝ)^(24*depth+21) ≤ Real.exp (extra n) := by
  have pos : 0<Real.log 2 := Real.log_pos (by norm_num)
  have size : (2:ℝ)^(start depth) ≤ (n:ℝ) := by exact_mod_cast level
  have large := Real.log_le_log (by positivity) size
  rw [Real.log_pow] at large
  have e : (24*depth+21)^2 ≤ 192*start depth := by
    unfold start; nlinarith only [long]
  have sq : ((↑(24*depth+21):ℝ))^2 ≤ 192*(start depth:ℝ) := by exact_mod_cast e
  have h : ((↑(24*depth+21):ℝ))*Real.log 2 ≤ extra n := by
    apply Real.le_sqrt (by positivity) (by positivity) |>.mpr
    rw [mul_pow]
    apply (mul_le_mul_of_nonneg_right sq (sq_nonneg _)).trans
    rw [show 192*(start depth:ℝ)*(Real.log 2)^2=192*Real.log 2*((start depth:ℝ)*Real.log 2) by ring]
    exact mul_le_mul_of_nonneg_left large (by positivity)
  have z := Real.exp_le_exp.mpr h
  rwa [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)] at z

theorem coefficient (level : 2^(start depth)≤n) (hi : n<2^(start (depth+2))) :
    4175/(1000*(accuracy units:ℝ)) ≤ error n := by
  have np : 0<n := (by positivity : 0<(2:ℕ)^(start depth)).trans_le level
  have pos : 0<(n:ℝ) := by exact_mod_cast np
  have root : ((n:ℝ)^(1/3:ℝ))^3 = (n:ℝ)^1 := by
    rw [← Real.rpow_mul_natCast pos.le]; norm_num
  have cost : 8*(n:ℝ)^(1/3:ℝ) ≤ (2:ℝ)^(24*depth+21)*accuracy units := by
    apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by positivity)
    rw [mul_pow,root,pow_one]; exact_mod_cast cut hi
  have bound := cost.trans (mul_le_mul_of_nonneg_right (overhead level) (Nat.cast_nonneg _))
  have ap := (accuracy_bounds height).1
  unfold error
  rw [Real.rpow_neg pos.le,← div_eq_inv_mul]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  linarith only [bound,show 0≤(n:ℝ)^(1/3:ℝ) by positivity]
end Wave
