import Round4.Rate

namespace Round4.Catalogue
open Real

set_option exponentiation.threshold 500 in
/-- The four original-law deletion budgets consume less than half the
sample. The guard-only budget already includes the shared-mobile case.
All square-root powers are normalized using z=√R. -/
theorem deletion_constants {m n R r D : Nat} (hr : 4096≤r) (rR : r≤R) (Rmin : 18377≤R)
    (stage : Round4.Rate.scale^2*R^13≤n^2) (remain : n*(R-1)≤m*R)
    (width : D≤12*2^20*R^2) :
    let W := (r:ℝ)*D
    80*(D:ℝ)^2*(r:ℝ)^2*√(r:ℝ)≤0.47*m ∧
    2^56*W*(r:ℝ)^22*√(r:ℝ)≤0.005*(m:ℝ)^4 ∧
    2^305*W^16*(r:ℝ)^48≤0.005*(m:ℝ)^15 ∧
    2^28*W*(r:ℝ)^3≤0.005*m := by
  intro W
  let z := √(R:ℝ)
  let C : ℝ := 12*2^20
  let A : ℝ := 0.999*(3*2^53)
  have z0 : 0≤z := sqrt_nonneg _
  have z2 : z^2=R := sq_sqrt (by positivity)
  have rr : (18377:ℝ)≤R := by exact_mod_cast Rmin
  have z100 : 100≤z := by nlinarith
  have rz : (r:ℝ)≤z^2 := by rw [z2]; exact_mod_cast rR
  have rt : √(r:ℝ)≤z := sqrt_le_sqrt (by exact_mod_cast rR)
  have dw : (D:ℝ)≤C*z^4 := by
    rw [show z^4=(z^2)^2 by ring,z2]; dsimp [C]; exact_mod_cast width
  have w : W≤C*z^6 := calc
    _ ≤ z^2*(C*z^4) := mul_le_mul rz dw (by positivity) (by positivity)
    _ = _ := by ring
  have nr : (3*2^53:ℝ)*z^13≤n := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    calc
      _ = ((Round4.Rate.scale:Nat):ℝ)^2*(R:ℝ)^13 := by rw [← z2]; norm_num [Round4.Rate.scale]; ring
      _ ≤ _ := by exact_mod_cast stage
  have nn : 0.999*(n:ℝ)≤m := by
    apply (mul_le_mul_iff_left₀ (by exact_mod_cast (show 0<R by omega) : 0<(R:ℝ))).mp
    have frac : 0.999*(R:ℝ)≤R-1 := by linarith
    have lower : (n:ℝ)*(R-1)≤(m:ℝ)*R := by
      have le := Nat.cast_le (α := ℝ).mpr remain; simpa only [Nat.cast_mul,Nat.cast_sub (by omega : 1≤R),Nat.cast_one] using le
    linarith [mul_le_mul_of_nonneg_left frac (show 0≤(n:ℝ) by positivity)]
  have big : A*z^13≤m := by dsimp [A]; nlinarith only [nr,nn]
  have grow (i j : Nat) (le : i≤j) : z^i≤z^j := pow_le_pow_right₀ (by linarith) le
  refine ⟨?_,?_,?_,?_⟩
  · calc
      _ ≤ 80*(C*z^4)^2*(z^2)^2*z := by gcongr
      _ = (80*C^2)*z^13 := by ring
      _ ≤ (0.47*A)*z^13 := mul_le_mul_of_nonneg_right (by norm_num [C,A]) (by positivity)
      _ ≤ _ := by rw [mul_assoc]; gcongr
  · calc
      _ ≤ 2^56*(C*z^6)*(z^2)^22*z := by gcongr
      _ = (2^56*C)*z^51 := by ring
      _ ≤ (0.005*A^4)*z^52 := mul_le_mul (by norm_num [C,A]) (grow _ _ (by decide)) (by positivity) (by positivity)
      _ = 0.005*(A*z^13)^4 := by ring
      _ ≤ _ := by gcongr
  · calc
      _ ≤ 2^305*(C*z^6)^16*(z^2)^48 := by gcongr
      _ = (2^305*C^16)*z^192 := by ring
      _ ≤ (0.005*A^15)*z^195 := mul_le_mul (by norm_num [C,A]) (grow _ _ (by decide)) (by positivity) (by positivity)
      _ = 0.005*(A*z^13)^15 := by ring
      _ ≤ _ := by gcongr
  · calc
      _ ≤ 2^28*(C*z^6)*(z^2)^3 := by gcongr
      _ = (2^28*C)*z^12 := by ring
      _ ≤ (0.005*A*100)*z^12 := mul_le_mul_of_nonneg_right (by norm_num [A,C]) (by positivity)
      _ ≤ (0.005*A*z)*z^12 := by gcongr
      _ = 0.005*(A*z^13) := by ring
      _ ≤ _ := by gcongr

end Round4.Catalogue

