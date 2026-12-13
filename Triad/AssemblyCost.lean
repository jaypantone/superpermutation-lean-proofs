import Triad.RunCharge

/-! Assembly bookkeeping before the last insertion. h=n-3. F stands
for (h-1)!, and the main term at this stage is h F full rows. -/
namespace Barrier.Cost

def price (h : ℕ) := (h+4)*(h+1)*(h+2)+(h+1)

structure Pre where
  N : ℕ
  Q : ℕ
  J : ℕ
  R : ℕ

structure Assembly (t : Totals) (a : Pre) (k h F B L : ℕ) : Prop where
  positive : 0<t.Ω
  size : 23 ≤ k
  between : k≤h ∧ h≤k+19
  rows : t.Ω*a.N=(t.Ω+t.D)*(h*F)
  charge : k*t.Ω*a.Q ≤ k*t.Q*(h*F)+60*t.P*(h*F)
  cycles : k^2*t.Ω*a.J ≤ k^2*(k-1)*t.J*F+30*t.P*F
  charts : k*t.Ω*a.R ≤ B*t.P*F
  length : L ≤ price h*a.N+a.Q+h^2*a.J+2*h*a.R

def extras (t : Totals) (k h B : ℕ) :=
  k^2*price h*t.D*h + k^2*h*t.Q + 60*k*h*t.P +
    k^2*h^2*(k-1)*t.J + 30*h^2*t.P + 2*k*h*B*t.P

variable {t : Totals} {a : Pre} {k h F B L : ℕ}

theorem price_cube (h : ℕ) : price h ≤ (h+4)^3 := by
  have e : (h+4)^3=price h+(5*h^2+33*h+55) := by unfold price; ring
  rw [e]
  exact Nat.le_add_right _ _

namespace Assembly
variable (p : Assembly t a k h F B L)
include p

theorem twice : h ≤ 2*k := by have := p.size; have := p.between; omega

theorem coeff : price h ≤ 27*k^3 := by
  calc
    _ ≤ (h+4)^3 := price_cube h
    _ ≤ (3*k)^3 := Nat.pow_le_pow_left (by have := p.size; have := p.twice; omega) _
    _ = _ := by ring

theorem raw :
    k^2*t.Ω*L ≤ k^2*t.Ω*(price h*(h*F)) + extras t k h B*F := by
  calc
    _ ≤ k^2*t.Ω*(price h*a.N+a.Q+h^2*a.J+2*h*a.R) := Nat.mul_le_mul_left _ p.length
    _ = k^2*price h*(t.Ω*a.N) + k*(k*t.Ω*a.Q) +
        h^2*(k^2*t.Ω*a.J) + (2*k*h)*(k*t.Ω*a.R) := by ring
    _ ≤ k^2*price h*((t.Ω+t.D)*(h*F)) + k*(k*t.Q*(h*F)+60*t.P*(h*F)) +
        h^2*(k^2*(k-1)*t.J*F+30*t.P*F) + (2*k*h)*(B*t.P*F) := by
      rw [p.rows]
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ p.charge))
        (Nat.mul_le_mul_left _ p.cycles)) (Nat.mul_le_mul_left _ p.charts)
    _ = _ := by unfold extras; ring

end Assembly
end Barrier.Cost

