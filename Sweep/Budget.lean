import Sweep.Parameters
import Quantitative.DenseStageIteration

/-! Use the same projective directions at every stage. The field order
is 2^s, and a small part of the palette gain pays for the logarithmic
number of contractions and for all density constants. -/
variable [Wave.Plan]
namespace Sweep
set_option exponentiation.threshold 5000
open CoefficientTwoPrecision

def accuracy (s : ℕ) := 2^(max 15 (s-14*Wave.depth))
def origin (n R : ℕ) := n-51*n/(100*R)
def steps (n R r : ℕ) := n/(8*r^2*R)
def used (n R D r : ℕ) := steps n R r*(r*(D+r))

theorem accuracy_bounds {s : ℕ} (hs : 1240000≤s) :
    18377 ≤ accuracy s ∧ accuracy s ≤ 2^s := by
  unfold accuracy
  exact ⟨(show 18377≤2^15 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega)),
    Nat.pow_le_pow_right (by decide) (by omega)⟩

private theorem pay_constants (l : ℕ) (hl : 4098≤l) :
    2^1186*(l*(l+1)+12) ≤ 2^l := by
  induction l,hl using Nat.le_induction with
  | base => decide
  | succ l hl ih =>
    rw [pow_succ (2:ℕ) l]
    apply le_trans _ (Nat.mul_le_mul_right 2 ih)
    rw [mul_assoc (2^1186)]
    exact Nat.mul_le_mul_left (2^1186) (by nlinarith)

theorem funds : 14*Wave.depth+15 ≤ Wave.units := by
  have := Wave.long
  dsimp only [Wave.units]; nlinarith

theorem amplification {s r A : ℕ} (pars : Parameters r (2^s) A) (_hs : 1240000 ≤ s) :
    2^1186*accuracy s*(s+12) ≤ A := by
  have cap : 2^1186*(s+12) ≤ 2^Wave.depth := by
    rw [pars.exp]; exact pay_constants _ Wave.long
  rw [Nat.mul_right_comm]
  apply (Nat.mul_le_mul_right _ cap).trans
  apply le_trans _ pars.power
  unfold accuracy
  rw [←pow_add,pars.exp]
  exact Nat.pow_le_pow_right (by decide) (by have := funds; omega)

theorem start_range {n R r : ℕ} (hr : 18377≤R) (fit : R≤r) (size : Growth r n) :
    n≤2*origin n R ∧ 49≤origin n R := by
  have depth : 2^385*r^3≤n := size.fixed
  have a := Nat.div_mul_le_self n R
  have b := Nat.mul_le_mul_left (n/R) (by omega : 2≤R)
  have c := Nat.one_le_pow 3 r (by omega)
  have small : 51*n/(100*R) ≤ n/R := by
    apply (Nat.le_div_iff_mul_le (by omega : 0<R)).mpr
    have h := Nat.div_mul_le_self (51*n) (100*R)
    nlinarith only [h]
  unfold origin
  omega

private theorem steps_lower {r R n : ℕ} (hr : 4096≤r) (fit : R≤r) (rp : 0<R) (size : Growth r n) :
    n ≤ steps n R r * (16*r^2*R) := by
  let w := 8*r^2*R
  have wp : 0<w := by dsimp only [w]; positivity
  have one : w≤n := calc
    _ ≤ 8*r^2*r := Nat.mul_le_mul_left _ fit
    _ = 8*r^3 := by ring
    _ ≤ scale*r^3 := Nat.mul_le_mul ((by decide : 8≤2^385).trans scale_lb) (Nat.pow_le_pow_right (by omega) (by decide))
    _ ≤ _ := size.lower
  have h : 1≤n/w := (Nat.le_div_iff_mul_le wp).mpr (by simpa using one)
  have above : n < (n/w+1)*w := (Nat.lt_mul_div_succ n wp).trans_eq (Nat.mul_comm ..)
  calc
    _ ≤ (n/w+1)*w := above.le
    _ ≤ (n/w)*2*w := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by change _ = (n/w)*_; rw [Nat.mul_assoc]; dsimp only [w]; ring

theorem capacity {n r s A : ℕ} (pars : Parameters r (2^s) A) (hs : 1240000 ≤ s)
    (size : Growth r n) :
    (s+12)*(2^1180*n) ≤ steps n (accuracy s) r*(A*(2^s)^2) := by
  let R := accuracy s
  let N := steps n R r
  have rr := pars.width
  have D := pars.two
  obtain ⟨pos,fit⟩ := accuracy_bounds hs
  have cut := steps_lower pars.hr (fit.trans pars.narrow) (by omega) size
  have tot : r^2≤4*(2^s)^2 := (Nat.pow_le_pow_left (show r≤2*2^s by omega) 2).trans_eq (by ring)
  calc
    _ ≤ (s+12)*(2^1180*(N*(16*r^2*R))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cut)
    _ ≤ (s+12)*(2^1180*(N*(16*(4*(2^s)^2)*R))) := by gcongr
    _ = N*((2^1186*R*(s+12))*(2^s)^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left N (Nat.mul_le_mul_right _ (amplification pars hs))

theorem exposure {n r s A : ℕ} (pars : Parameters r (2^s) A) (hs : 1240000 ≤ s)
    (size : Growth r n) :
    Real.exp (-((steps n (accuracy s) r:ℕ):ℝ)*(((A:ℝ)*((2^s:ℕ):ℝ)^2)/(2^1180*(n:ℝ)))) ≤ 1/(4096*(accuracy s:ℝ)) := by
  have cap : ((s:ℝ)+12)*(2^1180*n) ≤ (steps n (accuracy s) r:ℝ)*(A*((2^s:ℕ):ℝ)^2) := by
    exact_mod_cast capacity pars hs size
  have dp := pars.hr
  have np : 0<n := lt_of_lt_of_le (by positivity) size.fixed
  have np' : 0<(n:ℝ) := by exact_mod_cast np
  have e : (s:ℝ)+12 ≤ (steps n (accuracy s) r:ℝ)*(((A:ℝ)*((2^s:ℕ):ℝ)^2)/(2^1180*(n:ℝ))) := by
    rw [← mul_div_assoc]; exact (le_div_iff₀ (by positivity)).mpr cap
  have two : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  have high : 4096*(accuracy s:ℝ) ≤ Real.exp ((s:ℝ)+12) := calc
    _ ≤ (2:ℝ)^(s+12) := by
      have h : (accuracy s:ℝ) ≤ (2:ℝ)^s := by exact_mod_cast (accuracy_bounds hs).2
      rw [pow_add,mul_comm]
      exact mul_le_mul h (by norm_num) (by norm_num) (by positivity)
    _ ≤ (Real.exp 1)^(s+12) := pow_le_pow_left₀ (by norm_num) two _
    _ = _ := by rw [← Real.exp_nat_mul]; push_cast; rw [mul_one]
  rw [neg_mul,Real.exp_neg,← one_div]
  have pos := (accuracy_bounds hs).1
  exact one_div_le_one_div_of_le (by positivity) (high.trans (Real.exp_le_exp.mpr e))

end Sweep
