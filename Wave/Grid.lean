import Wave.Plan

namespace Wave
variable [Plan]

abbrev units := depth*(depth+1)
abbrev side := 2^depth
abbrev dims := depth+2
abbrev save := depth-11
abbrev baseline := 2^units

theorem long : 4098 ≤ depth := by have := big; dsimp [depth,few]; omega

theorem side_eq : side = 4*U := by
  unfold side depth few U
  rw [pow_succ 2 (Plan.p+1),pow_succ 2 Plan.p]; ring

theorem dside : dims+1 ≤ side := by
  rw [side_eq]
  have := dep
  have := long
  unfold dims; omega

theorem base_eq : side^(depth+1) = baseline := (pow_mul (2:ℕ) depth (depth+1)).symm

theorem base_cover : baseline+1 ≤ side^dims := by
  have sp : 1<side := by have := dside; unfold dims at *; omega
  have pos : 0<baseline := by unfold baseline; positivity
  rw [show dims=depth+1+1 by rfl,pow_succ,base_eq]
  nlinarith

theorem split : 12+save=depth+1 := by have := long; unfold save; omega

theorem height : 1240000 ≤ units := by
  have h := long
  unfold units; nlinarith

theorem spend : (2:ℕ)^(units-12*depth) ≤ side^save := by
  unfold side
  rw [←pow_mul 2 depth save]
  refine Nat.pow_le_pow_right (by decide) ?_
  have s := congrArg (fun x => depth*x) split
  dsimp only [units] at *
  rw [Nat.mul_add,Nat.mul_comm depth 12] at s
  omega

end Wave
