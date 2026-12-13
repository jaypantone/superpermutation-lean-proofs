import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Ring

/-! Finite quantitative bookkeeping. U counts orders with no winner,
E open lists, W the sum of (i+1) N_i, V all emitted runs. Ω-u is
encoded by an equality to avoid truncated subtraction. -/
namespace Barrier.Cost
structure Totals where
  Ω : ℕ
  U : ℕ
  E : ℕ
  W : ℕ
  V : ℕ
  u : ℕ
  P : ℕ
  J : ℕ
  D : ℕ
  Q : ℕ

structure Records (t : Totals) (k c d : ℕ) : Prop where
  pos : 2 ≤ k
  splitΩ : t.Ω=t.u+t.P
  mass : (k-1)*t.V ≤ t.u+(k-1)*(t.W+2*t.E)
  miss : t.Ω ≤ t.U+2*(k-1)*t.E+(k-1)*t.V
  rare : k^8*(t.U+t.E) ≤ c*t.Ω
  first : k^2*t.W ≤ c*t.Ω
  pieces : k^6*t.J ≤ k^6*t.E+t.W
  close : t.D ≤ d*k^3*t.E
  charge : t.Q ≤ 2*t.V+2*t.W+2*t.D

structure Goals (t : Totals) (k C : ℕ) : Prop where
  missing : k*t.P ≤ C*t.Ω
  charge : k^2*t.Q ≤ 2*k*t.Ω+C*t.Ω
  contours : k^4*t.J ≤ C*t.Ω
  extras : k^5*t.D ≤ C*t.Ω

variable {t : Totals} {k c d : ℕ}

namespace Records
variable (r : Records t k c d)
include r

theorem tall {a : ℕ} (h : a≤8) : k^a*(t.U+t.E) ≤ c*t.Ω :=
  le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by have := r.pos; omega) h)) r.rare

theorem ends {a : ℕ} (h : a≤8) : k^a*t.E ≤ c*t.Ω :=
  le_trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) (r.tall h)

theorem extra : k^5*t.D ≤ d*c*t.Ω := by
  calc
    _ ≤ k^5*(d*k^3*t.E) := Nat.mul_le_mul_left _ r.close
    _ = d*(k^8*t.E) := by ring
    _ ≤ d*(c*t.Ω) := Nat.mul_le_mul_left _ (r.ends le_rfl)
    _ = _ := by ring

theorem counts : k^4*t.J ≤ 2*c*t.Ω := by
  have p : 1≤k := by have := r.pos; omega
  have a : k^4*t.J ≤ k^6*t.J :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right p (by decide))
  have b : t.W ≤ k^2*t.W := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right t.W (show 1≤k^2 from Nat.one_le_pow _ _ p)
  have := r.ends (by decide : 6≤8)
  have := r.first
  have := r.pieces
  rw [Nat.mul_assoc 2]
  omega

theorem missing : k*t.P ≤ 6*c*t.Ω := by
  have b : t.P ≤ t.U+(k-1)*(t.W+4*t.E) := by
    have := r.splitΩ
    have m := r.mass
    have z := r.miss
    rw [Nat.mul_add,Nat.mul_left_comm (k-1) 2] at m
    rw [Nat.mul_assoc 2] at z
    rw [Nat.mul_add,Nat.mul_left_comm (k-1) 4]
    omega
  calc
    _ ≤ k*(t.U+k*(t.W+4*t.E)) := Nat.mul_le_mul_left _ (le_trans b
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _))
    _ = k*t.U+k^2*t.W+4*(k^2*t.E) := by ring
    _ ≤ c*t.Ω+c*t.Ω+4*(c*t.Ω) := by
      have z := r.tall (by decide : 1≤8)
      rw [pow_one,Nat.mul_add] at z
      exact Nat.add_le_add (Nat.add_le_add (by omega) r.first)
        (Nat.mul_le_mul_left _ (r.ends (by decide)))
    _ = _ := by ring

end Records
end Barrier.Cost

