import Triad.Gap
import Triad.Multinomial

/-! Quantitative recurrence for the balanced suffix condition. -/
namespace Triad.Walk
noncomputable section
open Nat

def central (k : ℕ) := wt (3*k) k k k

theorem central_step (k : ℕ) : k * central k ≤ (k+1:ℝ) * central (k+1) := by
  have e : (9*(k+1:ℝ)^2) * central (k+1) =
      ((3*k+1:ℝ)*(3*k+2)) * central k := by
    unfold central wt
    rw [show 3*(k+1)=3*k+3 by omega, factorial_succ (3*k+2),
      factorial_succ (3*k+1), factorial_succ (3*k), factorial_succ k, pow_add]
    push_cast
    field_simp
    ring
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<9*(k+1) by positivity)
  linarith only [e,show 0 < central k from wt_pos _ _ _ _]

theorem central_floor (k : ℕ) (hk : 1 ≤ k) : (1:ℝ)/5 ≤ k * central k := by
  induction k,hk using Nat.le_induction with
  | base => norm_num [central,wt,factorial]
  | succ n _ ih => rw [Nat.cast_succ];exact ih.trans (central_step n)

theorem visits_triple (k : ℕ) (d : Point) :
    visits (3*k) d + returns (3*(k+1)) d ≤ visits (3*(k+1)) d := by
  rw [show 3*(k+1)=3*k+2+1 by omega,visits_succ (3*k+2)]
  exact add_le_add_left (visits_mono d (by omega)) _

theorem central_visit (k : ℕ) :
    visits (3*k) 0 + central (k+1) ≤ visits (3*(k+1)) 0 := by
  let j := k+1
  have a := visits_triple k (target j j j)
  rw [at_zero _ (target_center j),at_zero (3*(k+1)) (target_center j)] at a
  exact le_trans (add_le_add_right (lower (3*j) j j j (by omega)) _) a

theorem block (k : ℕ) (hk : 1 ≤ k) :
    visits (3*k) 0 + 1/10 ≤ visits (3*(k+k)) 0 := by
  have many (i : ℕ) (hi : i ≤ k) :
      (10*(k:ℝ))*visits (3*k) 0 + i ≤ 10*k*visits (3*(k+i)) 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have a := central_visit (k+i)
      have b := central_floor (k+i+1) (by omega)
      have c := ih (by omega)
      have e : (k:ℝ)+i+1 ≤ 2*k := by exact_mod_cast (show k+i+1≤2*k by omega)
      push_cast at b ⊢
      rw [← Nat.add_assoc]
      linarith only [c, mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) k), b,
        mul_le_mul_of_nonneg_right e (show 0 ≤ central (k+i+1) from (wt_pos _ _ _ _).le)]
  apply le_of_mul_le_mul_left _ (show 0 < 10*(k:ℝ) by positivity)
  linarith only [many k le_rfl]

theorem growth (m : ℕ) : (m:ℝ)/10 ≤ visits (3*2^m) 0 := by
  induction m with
  | zero => simpa using (zero_le_start 3).trans' (show (0:ℝ) ≤ 1 by norm_num)
  | succ m ih =>
    have u := block (2^m) (show 0 < 2^m by positivity)
    rw [pow_succ,Nat.mul_two,Nat.cast_succ]
    linarith

theorem chance_bound (t m : ℕ) (h : 3*2^m ≤ t) (c : Color) :
    (1 - chance t (fun a => -bit c a)) * m ≤ 120 := by
  have b := (growth m).trans (visits_mono 0 h)
  linarith only [misses t c, mul_le_mul_of_nonneg_left b
    (sub_nonneg.mpr (chance_le_one t (fun a => -bit c a)))]

end
end Triad.Walk
