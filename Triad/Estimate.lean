import Triad.AssemblyCost

/-! Keep the leading coefficient of the row charge exactly two. -/
namespace Barrier.Cost

def budget (B C : ℕ) := 38+(300+4*B)*C

namespace Assembly
variable {t : Totals} {a : Pre} {k h F B C L : ℕ}
variable (p : Assembly t a k h F B L) (z : Goals t k C)
include p z

theorem charge_estimate :
    k^2*h*t.Q ≤ 2*k^2*t.Ω+(38+2*C)*k*t.Ω := by
  calc
    _ = h*(k^2*t.Q) := by ring
    _ ≤ h*(2*k*t.Ω+C*t.Ω) := Nat.mul_le_mul_left _ z.charge
    _ = h*(2*k*t.Ω)+h*(C*t.Ω) := Nat.mul_add _ _ _
    _ ≤ (k+19)*(2*k*t.Ω)+(2*k)*(C*t.Ω) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ p.between.2) (Nat.mul_le_mul_right _ p.twice)
    _ = _ := by ring

theorem extra_estimate : k^2*price h*t.D*h ≤ 54*C*k*t.Ω := by
  calc
    _ ≤ k^2*(27*k^3)*t.D*(2*k) := Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ p.coeff)) p.twice
    _ = 54*k*(k^5*t.D) := by ring
    _ ≤ 54*k*(C*t.Ω) := Nat.mul_le_mul_left _ z.extras
    _ = _ := by ring

theorem cycle_estimate : k^2*h^2*(k-1)*t.J ≤ 4*C*k*t.Ω := by
  calc
    _ ≤ k^2*(2*k)^2*k*t.J := Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left p.twice _)) (Nat.sub_le _ _))
    _ = 4*k*(k^4*t.J) := by ring
    _ ≤ 4*k*(C*t.Ω) := Nat.mul_le_mul_left _ z.contours
    _ = _ := by ring

theorem miss_estimate :
    60*k*h*t.P + 30*h^2*t.P + 2*k*h*B*t.P ≤ (240+4*B)*C*k*t.Ω := by
  calc
    _ ≤ 60*k*(2*k)*t.P+30*(2*k)^2*t.P+2*k*(2*k)*B*t.P :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ p.twice))
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left p.twice _))))
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ p.twice)))
    _ = (240+4*B)*k*(k*t.P) := by ring
    _ ≤ (240+4*B)*k*(C*t.Ω) := Nat.mul_le_mul_left _ z.missing
    _ = _ := by ring

theorem estimate : extras t k h B ≤ 2*k^2*t.Ω + budget B C*k*t.Ω := by
  calc
    _ = k^2*h*t.Q + k^2*price h*t.D*h + k^2*h^2*(k-1)*t.J +
        (60*k*h*t.P + 30*h^2*t.P + 2*k*h*B*t.P) := by unfold extras; ring
    _ ≤ (2*k^2*t.Ω+(38+2*C)*k*t.Ω)+54*C*k*t.Ω+4*C*k*t.Ω+(240+4*B)*C*k*t.Ω :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (p.charge_estimate z)
        (p.extra_estimate z)) (p.cycle_estimate z)) (p.miss_estimate z)
    _ = _ := by unfold budget; ring

theorem bound :
    k*L ≤ k*(price h*(h*F)+2*F)+budget B C*F := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by have := p.size;omega : 0<k) p.positive)
  calc
    _ = k^2*t.Ω*L := by ring
    _ ≤ k^2*t.Ω*(price h*(h*F)) + extras t k h B*F := p.raw
    _ ≤ k^2*t.Ω*(price h*(h*F)) + (2*k^2*t.Ω + budget B C*k*t.Ω)*F :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (p.estimate z)) _
    _ = _ := by ring

end Assembly
end Barrier.Cost

