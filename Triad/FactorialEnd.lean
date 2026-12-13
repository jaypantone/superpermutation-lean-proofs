import Triad.Estimate
import Mathlib.Data.Nat.Factorial.Basic

/-! Endpoint at the factorial scale, conditional on finite walk
counts and the literal assembly inequalities. -/
namespace Barrier.Cost
open Nat

def firstThree (n : ℕ) := n.factorial+(n-1).factorial+(n-2).factorial

theorem main_cost (h : ℕ) :
    firstThree (h+3)=price h*h.factorial := by
  simp only [firstThree,show h+3-1=h+2 by omega,
    show h+3-2=h+1 by omega,factorial_succ]
  unfold price
  ring

theorem finish {t : Totals} {a : Pre} {k h B C L : ℕ}
    (p : Assembly t a k h (h-1).factorial B L) (z : Goals t k C) :
    L ≤ firstThree (h+3)+2*(h-1).factorial+2*budget B C*(h-2).factorial := by
  have big := p.size
  have lo := p.between.1
  have m : h.factorial=h*(h-1).factorial := by
    conv => lhs; rw [show h=h-1+1 by omega,Nat.factorial_succ]
    rw [show h-1+1=h by omega]
  have q : (h-1).factorial=(h-1)*(h-2).factorial := by
    conv => lhs; rw [show h-1=h-2+1 by omega,Nat.factorial_succ]
    rw [show h-2+1=h-1 by omega]
  rw [main_cost,m]
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<k)
  apply le_trans (p.bound z)
  rw [Nat.mul_add k (price h*(h*(h-1).factorial)+2*(h-1).factorial)]
  apply Nat.add_le_add_left
  calc
    _ = budget B C*((h-1)*(h-2).factorial) := by rw [q]
    _ ≤ budget B C*((2*k)*(h-2).factorial) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.sub_le _ _) p.twice))
    _ = _ := by ring

def envelope (n C : ℕ) := firstThree n+2*(n-4).factorial+C*(n-5).factorial

theorem endpoint {t : Totals} {a : Pre} {n k h c d B L : ℕ}
    (nval : n=h+3) (r : Records t k c d)
    (p : Assembly t a k h (h-1).factorial B L) :
    L ≤ envelope n (2*budget B (allowance c d)) := by
  rw [envelope,nval,show h+3-4=h-1 by omega,show h+3-5=h-2 by omega]
  exact finish p r.goals

end Barrier.Cost

