import Triad.DepthGrowth

/-! Choose the height for a given total width, before deciding how
to distribute that width between individual levels. -/
namespace Barrier.Lift.Growth
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring _root_.Barrier.Lift.Layout
open scoped Classical
set_option synthInstance.maxSize 4096
variable {S H n j i k l h g t B : ℕ} {b d m : Width} {K : Arity} {c : Config}

structure Reach (S B H : ℕ) : Prop where
  base : 10100≤S
  high : 2≤H
  room : 1000*total (depths S) H≤B
  full : B<1000*total (depths S) (H+1)

theorem reach (a : 10100≤S) (w : 3000*S≤B) : ∃ H, Reach S B H := by
  let P j := B<1000*total (depths S) j
  have e : ∃ j, P j := by
    refine ⟨B+1,?_⟩
    have u := depth_linear (h:=B+1) a (by omega)
    have r := term_le (depths S) B
    unfold P;omega
  have l : 2<Nat.find e := by
    have z := Nat.find_spec e
    unfold P at z
    by_contra p
    have t := total_mono (depths S) (not_lt.mp p)
    have r : total (depths S) 2≤3*S := by
      rw [total_succ,total_succ,total_zero,depths,depths,depths];omega
    omega
  refine ⟨Nat.find e-1,a,by omega,?_,?_⟩
  · exact not_lt.mp (Nat.find_min e (by omega))
  rw [Nat.sub_add_cancel (by omega)]
  exact Nat.find_spec e

namespace Reach
variable (a : Reach S B H)
include a

theorem pos : 1≤H := le_trans (by decide) a.high

theorem floor : 1000*depths S H≤B := by
  have l : depths S H≤total (depths S) H := by
    have h := a.pos
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : H≠0)
    exact term_le _ _
  exact (Nat.mul_le_mul_left _ l).trans a.room

theorem ceiling : B≤105000*depths S H := by
  have l := (geom a.base H).2
  rw [step S a.pos] at l
  have t := a.full
  rw [total_succ,step S a.pos] at t
  omega

theorem spare : B≤2000*total (depths S) H := by
  have h := a.high
  have l := (geom a.base (H-1)).1
  rw [Nat.sub_add_cancel a.pos] at l
  have t : S≤total (depths S) (H-1) := by
    have u := total_mono (depths S) (by omega : 1≤H-1)
    rw [total_succ,total_zero,depths] at u
    omega
  have y : total (depths S) H=total (depths S) (H-1)+depths S H := by
    have y := total_succ (depths S) (H-1)
    rwa [Nat.sub_add_cancel a.pos] at y
  have v := a.full
  rw [total_succ,step S a.pos] at v
  omega

end Reach
end
end Barrier.Lift.Growth

