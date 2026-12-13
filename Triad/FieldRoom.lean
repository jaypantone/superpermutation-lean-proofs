import Triad.Distribute

/-! Explicit field widths meet every finite sizing requirement,
including overlap at consecutive levels and the clock period. -/
namespace Barrier.Lift.Growth
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring _root_.Barrier.Lift.Layout
open scoped Classical
set_option synthInstance.maxSize 4096
variable {S H n j i k l h g t B : ℕ} {b d m : Width} {K : Arity} {c : Config}

theorem start_lower (a : 10100≤S) (B H j : ℕ) :
    100000*depths S (j+1)≤start (digits S B H) (j+1) := by
  have t := (geom a j).1
  have p := total_lower S B H j
  have z : digits S B H 0=100000*S := rfl
  rw [full_start,z]
  omega

theorem overlay_room (a : 10100≤S) (B H j : ℕ) :
    10*(3*upper S j+1)≤start (digits S B H) (max 1 (j-1)) := by
  have t := start_lower a B H 0
  rw [depths] at t
  rcases j with _|(_|k)
  · rw [upper,depths]
    exact le_trans (by omega) t
  · rw [upper,depths]
    exact le_trans (by omega) t
  have h := start_lower a B H k
  have l := initial (S:=S) (by omega : 1≤k+1)
  rw [upper_at _ (by omega),step _ (by omega : 1≤k+1),show max 1 (k+2-1)=k+1 by omega]
  omega

def arity (d : Width) : Arity := fun j => if j=0 then 0 else 3^(d j)-1
def setup (d : Width) (H : ℕ) : Config :=
  ⟨H,arity d H,3^(d H),2048,Nat.pow_pos (by decide)⟩

theorem arity_eq (d : Width) (p : 1≤j) : arity d j+1=3^(d j) := by
  have l := Nat.pow_pos (n:=d j) (by decide : 0<3)
  rw [arity,ite_eq_right (by omega : j≠0)]
  omega

theorem dimensions (a : Reach S B H) :
    Sized (arity (digits S B H)) (setup (digits S B H) H) (digits S B H) (upper S) := by
  refine ⟨⟨a.pos,rfl,?_⟩,rfl,rfl,fun _ h _ => arity_eq _ h,rfl,upper_mono _,?_,
    fun j _ => upper_big a.base j,fun j _ => overlay_room a.base B H j⟩
  · intro j p _
    have t := digits_big (H:=H) (B:=B) a.base p
    have h := Nat.pow_lt_pow_right (by decide : 1<3) (by omega : 0<digits S B H j)
    rw [pow_zero,←arity_eq _ p] at h
    omega
  intro j h _
  rw [upper_at _ h]
  exact (digits_size _ _ _ _ h).2

set_option exponentiation.threshold 4096 in
theorem counter (a : Reach S B H) (scale : n≤3^(2*B)) :
    let c := setup (digits S B H) H
    n^6≤c.A^c.k := by
  change n^6≤(3^digits S B H H)^2048
  have p := a.ceiling
  have l := (digits_size S B H H a.pos).1
  refine le_trans (Nat.pow_le_pow_left scale 6) ?_
  rw [←pow_mul,←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end
end Barrier.Lift.Growth

