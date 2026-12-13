import Triad.FifthFactorial
import LowerBounds.TheoremBWords

/-! Consequence of the Fritsch–Halfar lower bound for actual words.
Only the upper bound is new. -/
namespace Barrier
open SuperpermutationBounds SuperpermLowerBounds

def centre (n : ℕ) : ℕ :=
  n.factorial+(n-1).factorial+(n-2).factorial+2*(n-4).factorial

theorem round_down (m : ℕ) :
    2*m*m.factorial ≤
      (2*((m+3).factorial-(m+3))+(m*m+6*m+6)-1)/(m*m+6*m+6) := by
  rw [Nat.le_div_iff_mul_le (by omega : 0<m*m+6*m+6)]
  have t : 2*m*m.factorial*(m*m+6*m+6)+(10*m+12)*m.factorial =
      2*(m+3).factorial := by
    rw [Nat.factorial_succ,Nat.factorial_succ,Nat.factorial_succ]
    ring
  have l := Nat.le_mul_of_pos_right (10*m+12) (Nat.factorial_pos m)
  omega

theorem floor_cost {n : ℕ} (v : 7≤n) :
    centre n≤boundB n+2*(n-5).factorial := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+5 := ⟨n-5,by omega⟩
  have h : (m+5)*(m+5)-4*(m+5)+1=m*m+6*m+6 := by
    have t : (m+5)*(m+5)=m*m+10*m+25 := by ring
    omega
  have z : 2*(m+1).factorial=2*m*m.factorial+2*m.factorial := by
    rw [Nat.factorial_succ];ring
  rw [centre,boundB,hpv,h,show m+5-4=m+1 by omega,show m+5-2=m+3 by omega,
    show m+5-5=m by omega,z]
  have := round_down m
  omega

theorem fifth_factorial_lower {n : ℕ} (v : 7≤n) (w : List (Fin n)) (h : Covers w) :
    centre n≤w.length+2*(n-5).factorial :=
  (floor_cost v).trans (Nat.add_le_add_right (covers_length_ge_boundB v w h) _)

end Barrier

