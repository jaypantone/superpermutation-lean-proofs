import Triad.SparseTail

/-! Below the cut into upper levels, there are many more independent
edges than needed for concentration. -/
namespace Barrier.Lift.Growth
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring _root_.Barrier.Lift.Layout
open scoped Classical
set_option synthInstance.maxSize 4096
variable {S H n j i k l h g t B : ℕ} {b d m : Width} {K : Arity} {c : Config}

def rate (S h : ℕ) := 3^(upper S h+h+2)
def highBand (S B h : ℕ) := B≤500000*depths S h

theorem rate_pos (S h : ℕ) : 0<rate S h := Nat.pow_pos (by decide)

theorem rate_large (v : 10100≤S) (p : 1≤h) :
    4*rate S h≤3^(100000000000*depths S h) := by
  have l := depth_linear v p
  unfold rate
  rw [upper_at _ p]
  apply le_trans (Nat.mul_le_mul_right _ (by decide : 4≤3^2))
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem exponent_slack (B : ℕ) : 800*B≤3^(7+B/2) := by
  have e : B/2<3^(B/2) := Nat.lt_pow_self (by decide)
  rw [pow_add]
  omega

theorem plentiful (v : Reach S B H) (p : 1≤h) (q : h≤H) (r : ¬highBand S B h) :
    2*rate S h*(200*B)≤(edges (arity (digits S B H)) H h).card := by
  let l := total (digits S B H) (h-1)
  have t := upper_sum v p
  have e := depth_linear v.base p
  have f := v.base
  have y : 7+B/2+(upper S h+h+2+l)≤B := by
    rw [upper_at _ p]
    unfold highBand at r
    unfold l
    omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2*3^l)
  refine le_trans ?_ (show 3^B≤2*3^l*(edges (arity (digits S B H)) H h).card by
    rw [mul_assoc,Nat.mul_comm (3^l)];exact edge_lower v p q)
  calc
    _ = (800*B)*(3^(upper S h+h+2)*3^l) := by unfold rate;ring
    _ ≤ _ := Nat.mul_le_mul_right _ (exponent_slack B)
    _ ≤ _ := by rw [←pow_add,←pow_add];exact Nat.pow_le_pow_right (by decide) y

theorem edge_count (v : Reach S B H) (p : 1≤h) (q : h≤H) :
    (edges (arity (digits S B H)) H h).card≤3^B := by
  have y := edge_upper (d:=digits S B H) p q
  rw [digits_total v] at y
  exact (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))).trans y

theorem top_high (v : Reach S B H) : highBand S B H := by
  unfold highBand
  have e := v.ceiling
  omega

end
end Barrier.Lift.Growth

