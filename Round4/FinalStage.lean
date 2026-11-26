import Round4.JoinedEndpoint

namespace Round4.Rate
open CoefficientTwoPrecision.StageState

/-- The normalized sparse-stage budget and the three terminal estimates
imply (9) for a single joined word with the published numerator 5213. -/
theorem final_stage_word {m R : Nat} (S : BuiltStage m) (hr : 18377≤R)
    (size : scale^2*R^13≤(m+3)^2)
    (price : ((m+3:Nat):ℝ)*(S.X:ℝ)≤(2+3.15/R)/(1-1/(R:ℝ))+1/(16*R))
    (circles : ((m+3:Nat):ℝ)*(S.zmass:ℝ)≤6*R/(m+3:Nat)+8/(((m+3:Nat):ℝ)*R))
    (pending : ((m+3:Nat):ℝ)*(S.p:ℝ)≤1/((m+3:Nat):ℝ)^2) :
    ∃ w : List (Fin (m+3)), SuperpermutationBounds.Covers w ∧
      (w.length:ℝ)≤baseline (m+3)+(2+5213/(1000*(R:ℝ)))*((m+3)-4).factorial := by
  let n := m+3
  have R1 : 1≤R := by omega
  have power := Nat.pow_le_pow_right (by omega : 0<R) (by decide : 4≤13)
  have lower : 1000000*R^2≤n := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (Nat.zero_le n)
    calc
      _ = 1000000^2*R^4 := by ring
      _ ≤ scale^2*R^13 := Nat.mul_le_mul (by decide) power
      _ ≤ _ := size
  have rn : (18377:ℝ)≤R := by exact_mod_cast hr
  have nr : 1000000*(R:ℝ)^2≤n := by exact_mod_cast lower
  have rp : 0<(R:ℝ) := by linarith
  have np : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by dsimp [n]; omega)
  have high : (R:ℝ)≤(R:ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr (show (1:ℝ)≤R by linarith)) rp.le]
  have nm : 1000000*(R:ℝ)≤n := by linarith
  have npos := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) np
  have xratio : (2+3.15/(R:ℝ))/(1-1/(R:ℝ))+1/(16*R)+0.0001/R≤2+5213/(1000*(R:ℝ)) := by
    have pos : 0<1-1/(R:ℝ) := sub_pos.mpr ((div_lt_one rp).mpr (by linarith))
    have rr : 0<(R:ℝ)-1 := by linarith
    have identity : (2+3.15/(R:ℝ))/(1-1/(R:ℝ))=2+5.15/((R:ℝ)-1) := by
      apply (div_eq_iff pos.ne').mpr
      field_simp [rp.ne',rr.ne']; ring
    have cap : 5.15/((R:ℝ)-1)≤5.1504/R := by rw [div_le_div_iff₀ rr rp]; linarith
    rw [identity]; apply (add_le_add_right cap 2 |> fun z => add_le_add_left z (1/(16*(R:ℝ))) |> fun z => add_le_add_left z (0.0001/(R:ℝ))).trans
    field_simp [rp.ne']; linarith
  have term1 : 6*(R:ℝ)/n≤0.00001/R := by
    rw [div_le_div_iff₀ npos rp]; nlinarith
  have term2 : 8/((n:ℝ)*R)≤0.00001/R := by
    rw [div_le_div_iff₀ (mul_pos npos rp) rp]
    nlinarith [mul_le_mul_of_nonneg_right nm rp.le]
  have term3 : 2/(n:ℝ)^2≤0.00001/R := by
    rw [div_le_div_iff₀ (by positivity) rp]
    have nn : (n:ℝ)≤(n:ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr np) npos.le]
    linarith
  obtain ⟨w,covers,length⟩ := joined_endpoint S
  refine ⟨w,covers,length.trans ?_⟩
  apply add_le_add_right; apply mul_le_mul_of_nonneg_right _ (by positivity)
  change (n:ℝ)*(S.X:ℝ)+(n:ℝ)*(S.zmass:ℝ)+2*n*(S.p:ℝ)≤_
  change (n:ℝ)*(S.X:ℝ)≤_ at price
  change (n:ℝ)*(S.zmass:ℝ)≤6*R/(n:ℝ)+8/((n:ℝ)*R) at circles
  change (n:ℝ)*(S.p:ℝ)≤1/(n:ℝ)^2 at pending
  have small : 3*(0.00001/(R:ℝ))≤0.0001/R := by rw [← mul_div_assoc]; gcongr <;> norm_num
  have two := mul_le_mul_of_nonneg_left pending (by norm_num : (0:ℝ)≤2)
  rw [← mul_div_assoc, mul_one] at two
  rw [mul_assoc (2:ℝ)]; linarith only [price,circles,two,term1,term2,term3,small,xratio]

end Round4.Rate

