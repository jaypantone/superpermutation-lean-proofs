import Triad.PayHeights

/-! Convert the actual track index and word length to an integral
ternary width. A quadratic threshold in the per-track scale suffices. -/
namespace Barrier.Lift.Growth
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring _root_.Barrier.Lift.Layout
open scoped Classical
set_option synthInstance.maxSize 4096
variable {S H n j i k l h g t B : ℕ} {b d m : Width} {K : Arity} {c : Config}

theorem bucket {x : ℕ} (p : 0<x) (h : (3*x)^2≤n) :
    ∃ B, x*3^B≤n ∧ n<3*x*3^B ∧ 3*x≤3^B ∧ n≤3^(2*B) := by
  let P j := n<x*3^j
  have u : ∃ j, P j := by
    refine ⟨n,?_⟩
    exact Nat.lt_two_pow_self.trans_le ((Nat.pow_le_pow_left (by decide : 2≤3) n).trans
      (Nat.le_mul_of_pos_left _ p))
  have r : 0<Nat.find u := by
    have e := Nat.find_spec u
    by_contra t
    rw [show Nat.find u=0 by omega] at e
    unfold P at e
    rw [pow_zero,mul_one] at e
    nlinarith
  let j := Nat.find u-1
  have b : x*3^j≤n := not_lt.mp (Nat.find_min u (by unfold j;omega))
  have a := Nat.find_spec u
  unfold P at a
  rw [←Nat.sub_add_cancel r,pow_succ',←mul_assoc,Nat.mul_comm x 3] at a
  have v : 3*x≤3^j := by
    have d := h.trans_lt a
    rw [pow_two] at d
    exact (Nat.lt_of_mul_lt_mul_left d).le
  refine ⟨j,b,a,v,?_⟩
  rw [mul_comm,pow_mul,pow_two]
  exact a.le.trans (Nat.mul_le_mul_right _ v)

def price (S i : ℕ) := 4*capital S*(i+1)^4

theorem price_pos (S i : ℕ) : 0<price S i :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (Nat.pow_pos (by omega))

theorem capital_le (S i : ℕ) : capital S≤price S i :=
  (Nat.le_mul_of_pos_left _ (by decide : 0<4)).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))

structure SizedTrack (S i n B H : ℕ) : Prop extends Reach S B H where
  lower : price S i*3^B≤n
  upper : n<3*price S i*3^B
  digits : 3*price S i≤3^B
  scale : n≤3^(2*B)

theorem choose_track (a : 10100≤S) (h : (3*price S i)^2≤n) :
    ∃ B H, SizedTrack S i n B H := by
  obtain ⟨B,l,r,v,u⟩ := bucket (price_pos _ _) h
  have t : 3^extra S≤3^B := (capital_le S i).trans ((Nat.le_mul_of_pos_left _ (by decide : 0<3)).trans v)
  have w := (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp t
  unfold extra at w
  obtain ⟨H,q⟩ := reach a (show 3000*S≤B by omega)
  exact ⟨B,H,q,l,r,v,u⟩

end
end Barrier.Lift.Growth

