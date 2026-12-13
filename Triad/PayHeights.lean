import Triad.EdgeVolume

/-! Sum the geometric savings over heights using integer arithmetic. -/
namespace Barrier.Lift.Growth
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring _root_.Barrier.Lift.Layout
open scoped Classical
set_option synthInstance.maxSize 4096
variable {S H n j i k l h g t B : ℕ} {b d m : Width} {K : Arity} {c : Config}

theorem geometric_budget (f : ℕ → ℕ) (A : ℕ) (e : ∀ i, 1≤ i → i≤H → 3^i*f i≤A) :
    ∑ i∈Icc 1 H, f i≤A := by
  have h (n : ℕ) (u : n≤H) : 3^n*(∑ i∈Icc 1 n, f i)+A≤3^n*A := by
    induction n with
    | zero => simp
    | succ n ih =>
      have p := ih (by omega)
      have t := e (n+1) (by omega) u
      rw [sum_Icc_succ_top (by omega),Nat.mul_add]
      rw [pow_succ',Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc] at *
      omega
  exact Nat.le_of_mul_le_mul_left ((Nat.le_add_right _ _).trans (h H le_rfl)) (Nat.pow_pos (by decide))

def capital (S : ℕ) := 3^extra S

theorem pay_height (a : Reach S B H) (p : 1≤h) (q : h≤H) :
    3^h*((edges (arity (digits S B H)) H h).card*3^(22*upper S h))≤capital S*3^B := by
  have r := lower_sum a p
  have := a.base
  have t := depth_linear a.base p
  let d := digits S B H
  have i := edge_upper (d:=d) p q
  rw [digits_total a] at i
  have u : h+22*upper S h≤extra S+total d (h-1) := by
    unfold d;rw [upper_at _ p];omega
  rw [Nat.mul_left_comm,←pow_add]
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<3) u)).trans ?_
  rw [pow_add,Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ i

theorem pay_all (a : Reach S B H) :
    ∑ h∈Icc 1 H, (edges (arity (digits S B H)) H h).card*3^(22*upper S h)≤capital S*3^B :=
  geometric_budget _ _ (fun _ p q => pay_height a p q)

theorem reserve (a : Reach S B H) (e : t≤3^S) : depths S H*t≤3^B := by
  have p : depths S H≤3^depths S H :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) _)
  have l := initial (S:=S) a.pos
  have v := a.floor
  apply le_trans (Nat.mul_le_mul p e)
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end
end Barrier.Lift.Growth

