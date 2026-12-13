import Triad.MassBudget

/-! Convert the run and path inequalities to all four input estimates
of the assembly, with a common constant and no limiting notation. -/
namespace Barrier.Cost
def allowance (c d : ℕ) := 4+8*c+2*d*c

variable {t : Totals} {k c d : ℕ}

theorem widen (l h n : ℕ) (p : l ≤ h) : l*n ≤ h*n := Nat.mul_le_mul_right n p

namespace Records
variable (r : Records t k c d)
include r

theorem runs : k^2*t.V ≤ (k+2)*t.Ω+3*c*t.Ω := by
  have p := r.pos
  have a : t.u ≤ t.Ω := by rw [r.splitΩ]; omega
  have b : k^2 ≤ (k+2)*(k-1) := by
    rw [Nat.mul_sub,Nat.mul_one,Nat.add_mul,pow_two]
    omega
  have h : k^2*(t.W+2*t.E) ≤ 3*c*t.Ω := by
    rw [Nat.mul_add,Nat.mul_left_comm (k^2) 2,Nat.mul_assoc 3]
    have := r.first
    have := r.ends (by decide : 2≤8)
    omega
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<k-1)
  calc
    _ = k^2*((k-1)*t.V) := by ring
    _ ≤ k^2*(t.u+(k-1)*(t.W+2*t.E)) := Nat.mul_le_mul_left _ r.mass
    _ = k^2*t.u+(k-1)*(k^2*(t.W+2*t.E)) := by ring
    _ ≤ (k+2)*(k-1)*t.Ω+(k-1)*(3*c*t.Ω) := Nat.add_le_add
      (Nat.mul_le_mul b a) (Nat.mul_le_mul_left _ h)
    _ = _ := by ring

theorem bill : k^2*t.Q ≤ 2*k*t.Ω+allowance c d*t.Ω := by
  have x : k^2*t.D ≤ d*c*t.Ω := le_trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by have := r.pos;omega : 0<k) (by decide : 2≤5))) r.extra
  calc
    _ ≤ k^2*(2*t.V+2*t.W+2*t.D) := Nat.mul_le_mul_left _ r.charge
    _ = 2*(k^2*t.V)+2*(k^2*t.W)+2*(k^2*t.D) := by ring
    _ ≤ 2*((k+2)*t.Ω+3*c*t.Ω)+2*(c*t.Ω)+2*(d*c*t.Ω) := Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_left _ r.runs) (Nat.mul_le_mul_left _ r.first))
      (Nat.mul_le_mul_left _ x)
    _ = _ := by unfold allowance; ring

theorem goals : Goals t k (allowance c d) := by
  refine ⟨r.missing.trans ?_,r.bill,r.counts.trans ?_,r.extra.trans ?_⟩ <;>
    apply widen <;> unfold allowance <;> rw [Nat.mul_assoc 2] <;> omega

end Records
end Barrier.Cost

