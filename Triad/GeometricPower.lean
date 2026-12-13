import Triad.FifthFactorial

/-! An elementary bound for polynomial factors times a geometric
sequence. Using groups of equal length avoids a separate log estimate. -/
namespace Barrier.Effective
noncomputable section
open Finset Filter Triad Sampling Lift Lift.Growth Lift.Wiring
open scoped Classical
set_option synthInstance.maxSize 4096

variable {k n j t D R S L Z T : ℕ} {q : ℝ}

structure Rate (q : ℝ) (Z : ℕ) : Prop where
  positive : 0<Z
  nonneg : 0≤q
  gap : 1≤(1-q)*Z

namespace Rate
variable (h : Rate q Z)
include h

theorem below : q<1 := by
  have p := h.positive
  have t : 0<(1-q)*Z := lt_of_lt_of_le (by norm_num) h.gap
  exact sub_pos.mp (pos_of_mul_pos_left t (by positivity))

theorem segment (j : ℕ) : ((j:ℝ)+1)*q^j≤2*Z := by
  have q0 := h.nonneg
  have z : (1:ℝ)≤Z := by exact_mod_cast h.positive
  have b := no_hit_bound (sub_nonneg.mpr h.below.le) (sub_le_self _ q0) j
  rw [sub_sub_cancel] at b
  have e := mul_le_mul_of_nonneg_left h.gap (by positivity : (0:ℝ)≤j*q^j)
  linarith only [z,e,pow_le_one₀ q0 h.below.le (n:=j),
    mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α:=ℝ) Z)]

theorem polynomial (n : ℕ) (v : 0<k) :
    ((n:ℝ)+1)^k*q^n≤(2*(k:ℝ)*Z)^k := by
  let j := n/k
  have q0 := h.nonneg
  have a : (n:ℝ)+1≤k*((j:ℝ)+1) := by
    have e : n+1≤k*(j+1) := by
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm k j]
      exact Nat.lt_div_mul_add v
    exact_mod_cast e
  calc
    _ ≤ (k*((j:ℝ)+1))^k*q^(j*k) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) a _)
        (pow_le_pow_of_le_one q0 h.below.le (Nat.div_mul_le_self n k)) (by positivity) (by positivity)
    _ = (k*(((j:ℝ)+1)*q^j))^k := by rw [pow_mul,←mul_pow,mul_assoc]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by
      have t := mul_le_mul_of_nonneg_left (h.segment j) (Nat.cast_nonneg (α:=ℝ) k)
      linarith only [t]) _

theorem threshold (v : 2*(k+1)*Z≤R) (b : R^(k+1)≤n) :
    (n:ℝ)^k*q^n≤1 := by
  have q0 := h.nonneg
  have a : (2:ℝ)*(↑(k+1:ℕ):ℝ)*Z≤R := by exact_mod_cast v
  have p : (R:ℝ)^(k+1)≤n := by exact_mod_cast b
  have t := (h.polynomial n (Nat.succ_pos k)).trans ((pow_le_pow_left₀ (by positivity) a _).trans p)
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<n+1)
  calc
    _ ≤ ((n:ℝ)+1)^k*q^n*(n+1) := by gcongr;linarith
    _ = ((n:ℝ)+1)^k.succ*q^n := by rw [pow_succ];ring
    _ ≤ _ := t.trans (by linarith)

end Rate
end
end Barrier.Effective

