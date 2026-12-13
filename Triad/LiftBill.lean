import Triad.AssemblyCost

/-! Exact counts for the three contributions to the spelling.
V extensions per small order, A designated by the hooks, Z left over. -/
namespace Barrier.Cost

structure Width where
  V : ℕ
  A : ℕ
  Z : ℕ

structure Parts where
  N₀ : ℕ
  N₁ : ℕ
  Q₀ : ℕ
  Q₁ : ℕ
  J₀ : ℕ
  J₁ : ℕ

structure Output (t : Totals) (w : Width) (p : Parts) (a : Pre) (k h F B L : ℕ) : Prop where
  pos : 0<t.Ω
  v : 0<w.V
  size : 23 ≤ k
  between : k ≤ h ∧ h ≤ k+19
  old : t.Ω=t.u+t.P
  cover : w.V=w.A+w.Z
  residue : k*w.Z ≤ B*w.V
  base : t.Ω*p.N₀=(t.u+t.D)*(h*F)
  extra : t.Ω*w.V*p.N₁=t.P*w.A*(h*F)
  fill : t.Ω*w.V*a.R=t.P*w.Z*F
  count : a.N=p.N₀+p.N₁+h*a.R
  main : t.Ω*p.Q₀=t.Q*(h*F)
  hooks : t.Ω*w.V*(k+77)*p.Q₁=60*t.P*w.A*(h*F)
  charge : a.Q=p.Q₀+p.Q₁
  direct : t.Ω*p.J₀ ≤ (k-1)*t.J*F
  orbit : t.Ω*w.V*k*(k+77)*p.J₁ ≤ 30*t.P*w.A*F
  pieces : a.J=p.J₀+p.J₁
  length : L ≤ price h*a.N+a.Q+h^2*a.J+2*h*a.R

namespace Output
variable {t : Totals} {w : Width} {p : Parts} {a : Pre} {k h F B L : ℕ}
variable (o : Output t w p a k h F B L)
include o

theorem rows : t.Ω*a.N=(t.Ω+t.D)*(h*F) := by
  apply Nat.eq_of_mul_eq_mul_left o.v
  rw [o.count]
  calc
    _ = w.V*(t.Ω*p.N₀)+(t.Ω*w.V*p.N₁)+h*(t.Ω*w.V*a.R) := by ring
    _ = w.V*((t.u+t.D)*(h*F))+t.P*w.A*(h*F)+h*(t.P*w.Z*F) := by
      rw [o.base,o.extra,o.fill]
    _ = _ := by rw [o.old,o.cover]; ring

theorem charts : k*t.Ω*a.R ≤ B*t.P*F := by
  apply Nat.le_of_mul_le_mul_left _ o.v
  calc
    _ = k*(t.Ω*w.V*a.R) := by ring
    _ = t.P*F*(k*w.Z) := by rw [o.fill]; ring
    _ ≤ t.P*F*(B*w.V) := Nat.mul_le_mul_left _ o.residue
    _ = _ := by ring

theorem turns : k*t.Ω*a.Q ≤ k*t.Q*(h*F)+60*t.P*(h*F) := by
  have s : w.A ≤ w.V := by rw [o.cover]; omega
  apply Nat.le_of_mul_le_mul_left _ o.v
  rw [o.charge]
  calc
    _ = w.V*k*(t.Ω*p.Q₀)+t.Ω*w.V*k*p.Q₁ := by ring
    _ ≤ w.V*k*(t.Ω*p.Q₀)+t.Ω*w.V*(k+77)*p.Q₁ :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))) _
    _ = w.V*k*(t.Q*(h*F))+60*t.P*w.A*(h*F) := by rw [o.hooks,o.main]
    _ ≤ w.V*k*(t.Q*(h*F))+60*t.P*w.V*(h*F) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ s)) _
    _ = _ := by ring

theorem cycles : k^2*t.Ω*a.J ≤ k^2*(k-1)*t.J*F+30*t.P*F := by
  have s : w.A ≤ w.V := by rw [o.cover]; omega
  apply Nat.le_of_mul_le_mul_left _ o.v
  rw [o.pieces]
  calc
    _ = w.V*k^2*(t.Ω*p.J₀)+t.Ω*w.V*k*k*p.J₁ := by ring
    _ ≤ w.V*k^2*((k-1)*t.J*F)+t.Ω*w.V*k*(k+77)*p.J₁ :=
      Nat.add_le_add (Nat.mul_le_mul_left _ o.direct)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
    _ ≤ w.V*k^2*((k-1)*t.J*F)+30*t.P*w.V*F :=
      Nat.add_le_add_left (le_trans o.orbit (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ s))) _
    _ = _ := by ring

theorem combine : Assembly t a k h F B L :=
  ⟨o.pos,o.size,o.between,o.rows,o.turns,o.cycles,o.charts,o.length⟩
end Output
end Barrier.Cost

