import Triad.Walk
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp

namespace Triad.Walk
noncomputable section
open Nat

def target (a b c : ℕ) : Point :=
  fun d => -((a:ℤ) * bit 0 d + (b:ℤ) * bit 1 d + (c:ℤ) * bit 2 d)

def wt (n a b c : ℕ) : ℝ :=
  (n.factorial:ℝ) / ((3:ℝ)^n * a.factorial * b.factorial * c.factorial)

theorem target_a (a b c : ℕ) : Incr (target (a+1) b c) 0 = target a b c := by
  funext d;unfold Incr target; push_cast;ring
theorem target_b (a b c : ℕ) : Incr (target a (b+1) c) 1 = target a b c := by
  funext d;unfold Incr target; push_cast;ring
theorem target_c (a b c : ℕ) : Incr (target a b (c+1)) 2 = target a b c := by
  funext d;unfold Incr target; push_cast;ring
theorem target_center (a : ℕ) : Zero (target a a a) := by
  have p : ∀ d : Color, bit 0 d + bit 1 d + bit 2 d = 1 := by decide
  have h : ∀ d, target a a a d = -(a:ℤ) := by
    intro d
    rw [target,← mul_add,← mul_add,p,mul_one]
  exact fun x y => (h x).trans (h y).symm

theorem wt_pos (n a b c : ℕ) : 0 < wt n a b c := by
  unfold wt
  positivity

theorem wt_a (n a b c : ℕ) :
    (a+1:ℝ) * wt (n+1) (a+1) b c = (n+1:ℝ) * wt n a b c / 3 := by
  unfold wt
  rw [factorial_succ n, factorial_succ a, pow_succ]
  push_cast
  field_simp

theorem wt_b (n a b c : ℕ) :
    (b+1:ℝ) * wt (n+1) a (b+1) c = (n+1:ℝ) * wt n a b c / 3 := by
  unfold wt
  rw [factorial_succ n, factorial_succ b, pow_succ]
  push_cast
  field_simp

theorem wt_c (n a b c : ℕ) :
    (c+1:ℝ) * wt (n+1) a b (c+1) = (n+1:ℝ) * wt n a b c / 3 := by
  unfold wt
  rw [factorial_succ n, factorial_succ c, pow_succ]
  push_cast
  field_simp

theorem lower (n a b c : ℕ) (eq : a+b+c=n) : wt n a b c ≤ returns n (target a b c) := by
  induction n generalizing a b c with
  | zero =>
    obtain ⟨rfl,rfl,rfl⟩ : a=0 ∧ b=0 ∧ c=0 := by omega
    rw [returns,atZero,ite_eq_left (target_center 0)]
    norm_num [wt]
  | succ n ih =>
    have step (d : Color) : 0 ≤ (n+1:ℝ) * returns n (Incr (target a b c) d) / 3 :=
      div_nonneg (mul_nonneg (by positivity) (returns_nonneg _ _)) (by norm_num)
    have la : (a:ℝ) * wt (n+1) a b c ≤ (n+1:ℝ)*returns n (Incr (target a b c) 0)/3 := by
      cases a with
      | zero => simpa using step 0
      | succ a =>
        rw [Nat.cast_succ, wt_a, target_a]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (ih a b c (by omega)) (by positivity)) (by norm_num)
    have lb : (b:ℝ) * wt (n+1) a b c ≤ (n+1:ℝ)*returns n (Incr (target a b c) 1)/3 := by
      cases b with
      | zero => simpa using step 1
      | succ b =>
        rw [Nat.cast_succ, wt_b, target_b]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (ih a b c (by omega)) (by positivity)) (by norm_num)
    have lc : (c:ℝ) * wt (n+1) a b c ≤ (n+1:ℝ)*returns n (Incr (target a b c) 2)/3 := by
      cases c with
      | zero => simpa using step 2
      | succ c =>
        rw [Nat.cast_succ, wt_c, target_c]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (ih a b c (by omega)) (by positivity)) (by norm_num)
    have e : (a:ℝ)+b+c=n+1 := by exact_mod_cast eq
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<n+1 by positivity)
    rw [returns,avg]
    linarith only [la,lb,lc,congrArg (· * wt (n+1) a b c) e]

end
end Triad.Walk
