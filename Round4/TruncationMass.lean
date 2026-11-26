import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace Round4.Catalogue
open Real

/-- The uniform logarithm estimate at the bottom of the admissible range. -/
theorem log_sqrt_bound {r : ℝ} (hr : 4096 ≤ r) : log (3*r) ≤ 0.15*√r := by
  have pos : 0<r := by linarith
  have root := sq_sqrt pos.le
  have large : 64 ≤ √r := by nlinarith [sqrt_nonneg r]
  have taylor := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.2) 5
  norm_num [Finset.sum_range_succ,Nat.factorial] at taylor
  have raise := pow_le_pow_left₀ (by norm_num) taylor 8
  have base : log 12288 ≤ 9.6 := by
    apply (log_le_iff_le_exp (by norm_num)).2
    rw [show (9.6:ℝ) = 8*(1.2:ℝ) by norm_num,show (8:ℝ)=(8:Nat) by norm_num,Real.exp_nat_mul]
    linarith
  have zpos : 0<√r/64 := by positivity
  have split : 3*r=12288*(√r/64)^2 := by nlinarith
  rw [split,log_mul (by norm_num) (by positivity),log_pow]
  have bound := log_le_sub_one_of_pos zpos
  norm_num at *; linarith

/-- Bounds on the truncation width, including its integral ceiling. The
construction has more than the size M ≥ 10000 r used here. -/
theorem truncation_width (r M : Nat) (hr : 4096 ≤ r) (hM : 10000*r ≤ M) :
    let d := r-3
    let b := log (3*(r:ℝ))
    let h := ⌈(M:ℝ)*b/d⌉₊
    let x := (h:ℝ)/M
    b ≤ d*x ∧ d*x ≤ b+0.0001 ∧ x ≤ 0.003 ∧ x*√(r:ℝ) ≤ 0.151 ∧
      (d:ℝ)*x^2 ≤ 0.023*(1-x) := by
  let d := r-3
  let b := log (3*(r:ℝ))
  let h := ⌈(M:ℝ)*b/d⌉₊
  let x := (h:ℝ)/M
  have rr : (4096:ℝ) ≤ r := by exact_mod_cast hr
  have dd : (d:ℝ) = r-3 := by dsimp [d]; rw [Nat.cast_sub (by omega : 3≤r)]; norm_num
  have dp : 0<(d:ℝ) := by linarith
  have rrM : 10000*(r:ℝ) ≤ M := by exact_mod_cast hM
  have mp : 0<(M:ℝ) := by linarith
  have bpos : 0≤b := log_nonneg (by linarith)
  have hc := Nat.le_ceil ((M:ℝ)*b/d)
  have hc' := Nat.ceil_lt_add_one (show 0≤(M:ℝ)*b/d by positivity)
  change _ ≤ (h:ℝ) at hc
  change (h:ℝ) < _ at hc'
  have low : b ≤ d*x := by
    have hcopy := (div_le_iff₀ dp).mp hc
    dsimp [x]; rw [← mul_div_assoc,le_div_iff₀ mp]; linarith
  have high : (d:ℝ)*x ≤ b+0.0001 := by
    have hh : ((h:ℝ)-1)*d ≤ M*b := (le_div_iff₀ dp).mp (by linarith)
    dsimp [x]; rw [← mul_div_assoc,div_le_iff₀ mp]; nlinarith
  have xp : 0≤x := by dsimp [x]; positivity
  have sp := sqrt_nonneg (r:ℝ)
  have root := sq_sqrt (show 0≤(r:ℝ) by positivity)
  have big : 64≤√(r:ℝ) := by nlinarith
  have sr : √(r:ℝ) ≤ r := by nlinarith
  have sb := log_sqrt_bound rr
  change b ≤ _ at sb
  have s1 : (d:ℝ)*x*√(r:ℝ) ≤ 0.15*r+0.0001*√(r:ℝ) := by
    have hx := mul_le_mul_of_nonneg_right (high.trans (show b+0.0001 ≤ 0.15*√(r:ℝ)+0.0001 by linarith)) sp
    nlinarith
  have prod : x*√(r:ℝ) ≤ 0.151 := by
    apply (le_of_mul_le_mul_left (a := (d:ℝ)) · dp)
    nlinarith
  have small : x ≤ 0.003 := by nlinarith [mul_le_mul_of_nonneg_left big xp]
  have x2 := mul_self_le_mul_self (mul_nonneg xp sp) prod
  have xx : (r:ℝ)*x^2 ≤ 0.151^2 := by
    calc
      _ = (x*√(r:ℝ))*(x*√(r:ℝ)) := by linear_combination -x^2*root
      _ ≤ _ := by linarith
  exact ⟨low,high,small,prod,by nlinarith [sq_nonneg x]⟩

/-- At least .976/(3r) of all labelled draws survive the actual iid
truncation, including the rounding of its length. -/
theorem truncation_mass (r M : Nat) (hr : 4096 ≤ r) (hM : 10000*r ≤ M) :
    let d := r-3
    let h := ⌈(M:ℝ)*log (3*(r:ℝ))/d⌉₊
    let J := M-h
    0.976/(3*(r:ℝ)) ≤ ((J:ℝ)/M)^d := by
  let d := r-3
  let b := log (3*(r:ℝ))
  let h := ⌈(M:ℝ)*b/d⌉₊
  let x := (h:ℝ)/M
  obtain ⟨_,hi,small,_,sq⟩ := truncation_width r M hr hM
  change (d:ℝ)*x ≤ b+0.0001 at hi
  change x≤0.003 at small
  change (d:ℝ)*x^2 ≤ 0.023*(1-x) at sq
  have mp : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have xp : 0≤x := by dsimp [x]; positivity
  have xpos : 0<1-x := by linarith
  have hle : h≤M := by
    have t : (h:ℝ)/M ≤ 1 := by change x ≤ 1; linarith
    rw [div_le_one mp] at t; exact_mod_cast t
  have ratio : ((M-h:Nat):ℝ)/M = 1-x := by rw [Nat.cast_sub hle]; dsimp [x]; field_simp
  have logBound : -(b+0.0231) ≤ (d:ℝ)*log (1-x) := by
    have t := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos xpos) (show 0≤(d:ℝ) by positivity)
    apply le_trans _ t
    rw [show 1-(1-x)⁻¹ = -x/(1-x) by field_simp; ring,← mul_div_assoc,le_div_iff₀ xpos]
    nlinarith [mul_le_mul_of_nonneg_right hi xpos.le]
  have grow := exp_le_exp.mpr logBound
  rw [exp_nat_mul,exp_log xpos] at grow
  have rp : 0<3*(r:ℝ) := by exact_mod_cast (show 0<3*r by omega)
  have constant := add_one_le_exp (-0.0231)
  have bt : exp (-(b+0.0231)) = exp (-0.0231)/(3*(r:ℝ)) := by
    rw [show -(b+0.0231) = -0.0231-b by ring,exp_sub,exp_log rp]
  rw [bt] at grow
  change 0.976/(3*(r:ℝ)) ≤ (((M-h:Nat):ℝ)/M)^d
  rw [ratio]
  exact (div_le_div_of_nonneg_right (by linarith) rp.le).trans grow

end Round4.Catalogue
