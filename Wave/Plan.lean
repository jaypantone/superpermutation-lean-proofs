import Round4.NativeGaps

/-! A variable number of independent tests, a grid of the same dimension
and enough local changes of speed to avoid all the surviving tests. -/
namespace Wave

class Plan where
  p : ℕ
  big : 4096 ≤ p

variable [Plan]

abbrev few : ℕ := Plan.p+1
abbrev depth : ℕ := few+1
abbrev U : ℕ := 2^Plan.p
abbrev reach : ℕ := 512*U^2
abbrev floor : ℕ := 2^128+(reach+2)^2
abbrev errors : ℕ := few * depth^2 * (64 * 90112)

theorem big : 4096 ≤ Plan.p := Plan.big
theorem ud : 2^192 ≤ U := Nat.pow_le_pow_right (by decide) ((by decide : 192≤4096).trans big)
theorem up : 0 < U := by unfold U; positivity

theorem plenty (a : ℕ) (ha : 64 ≤ a) :
    64*(a+2)^3*(64*90112)+1 ≤ 2^a := by
  induction a,ha using Nat.le_induction with
  | base => decide
  | succ a h ih =>
    rw [pow_succ 2 a]
    have x : 64*(a+1+2)^3*(64*90112)+1 ≤ 2*(64*(a+2)^3*(64*90112)+1) := by
      have t := Nat.mul_le_mul_right (a^2) h
      nlinarith
    exact x.trans (by simpa only [Nat.mul_comm 2] using Nat.mul_le_mul_left 2 ih)

theorem err : 64*errors < U := by
  have x := plenty Plan.p ((by decide : 64 ≤ 4096).trans big)
  dsimp [U,errors,depth,few]
  nlinarith only [x, Nat.zero_le ((Plan.p+2)^2)]

theorem dep : depth ≤ U := by
  have x := err
  dsimp [errors,depth,few] at *
  nlinarith [Nat.zero_le (Plan.p^3)]

theorem cap {r : ℕ} (hr : floor ≤ r) : reach+2 ≤ Round4.GuardSampling.allowanceLoss r := by
  apply Nat.le_floor
  apply Real.le_sqrt (by positivity) (by positivity) |>.mpr
  have t : (reach+2)^2 ≤ r := (Nat.le_add_left ..).trans hr
  exact_mod_cast t

theorem dep_cap {r : ℕ} (hr : floor ≤ r) : depth ≤ Round4.GuardSampling.allowanceLoss r :=
  dep.trans ((show U ≤ reach+2 by dsimp [reach]; nlinarith [up]).trans (cap hr))

theorem giant {r : ℕ} (hr : floor ≤ r) : 2^128 ≤ r :=
  (Nat.le_add_right ..).trans hr

theorem size {r : ℕ} (hr : floor ≤ r) : 2*(reach+2) ≤ r :=
  (Nat.mul_le_mul_left 2 (cap hr)).trans (Round4.GuardSampling.lossHalf ((by decide : 4096 ≤ 2^128).trans (giant hr)))

end Wave
