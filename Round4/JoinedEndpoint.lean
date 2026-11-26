import Quantitative.StageState
import Quantitative.WordBounds
import Round4.Rate

namespace Round4.Rate
open CoefficientTwoPrecision StageState SuperpermutationUpperBound

/-- Close all pending charts and spell a single covering word. Its price
is expressed in the three normalized quantities used by the sparse and
dense estimates of Section 5, with no loss from rounding a coefficient. -/
theorem joined_endpoint {m : Nat} (S : BuiltStage m) :
    let n := m+3
    ∃ w : List (Fin n), SuperpermutationBounds.Covers w ∧
      (w.length:ℝ)≤baseline n+((n:ℝ)*(S.X:ℝ)+n*(S.zmass:ℝ)+2*n*(S.p:ℝ))*(n-4).factorial := by
  intro n
  have hm : 2≤m := by simpa only [S.size] using S.valid.two
  have mass : S.R+S.P*S.A0.length=S.A0.length.factorial := by simpa only [S.size,Nat.mul_comm S.P] using S.mass
  have spell := StageEndpoints.word_of_stage S.valid mass S.labels 2 (by decide) (by rw [S.size]; omega)
  rw [S.size] at spell
  obtain ⟨w,covers,length⟩ := spell
  refine ⟨w,(covers_iff_isSuperpermutation w).mpr covers,?_⟩
  have bound : w.length≤F3 n+S.Q+2*m*(S.c+S.P) := by
    simp only [Nat.sub_self,Nat.zero_mul,Nat.add_zero] at length
    apply length.trans
    change _≤F3 (m+3)+S.Q+2*m*(S.c+S.P)
    have tail := Nat.mul_le_mul (show m+1-2≤m by omega) (min_le_left (S.c+S.P) ((m+3-1).descFactorial (m+1-2)))
    rw [two_mul,Nat.add_mul]; omega
  let fac := (m-1).factorial
  have fact : (m.factorial:ℝ)=m*(fac:ℝ) := by exact_mod_cast (Nat.mul_factorial_pred (show m≠0 by omega)).symm
  have positive : 0<(fac:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have pay : ((m:ℝ)*(S.X:ℝ)+m*(S.zmass:ℝ)+2*m*(S.p:ℝ))*(fac:ℝ)=(S.Q:ℝ)+2*m*(S.c+S.P:Nat) := by
    unfold BuiltStage.X BuiltStage.y BuiltStage.zmass BuiltStage.p
    push_cast
    rw [fact]; dsimp [fac] at positive ⊢
    field_simp [positive.ne',show (m:ℝ)≠0 by exact_mod_cast (show m≠0 by omega)]
    ring
  have bigger : (m:ℝ)*(S.X:ℝ)+m*(S.zmass:ℝ)+2*m*(S.p:ℝ)≤
      (n:ℝ)*(S.X:ℝ)+n*(S.zmass:ℝ)+2*n*(S.p:ℝ) := by
    have le : (m:ℝ)≤n := by exact_mod_cast (show m≤n by dsimp [n]; omega)
    have hx : 0≤(S.X:ℝ) := by exact_mod_cast S.X_nonneg
    have hz : 0≤(S.zmass:ℝ) := by exact_mod_cast S.zmass_nonneg
    have hp : 0≤(S.p:ℝ) := by exact_mod_cast S.p_nonneg
    gcongr
  have scale : n-4=m-1 := by dsimp [n]; omega
  rw [scale]; change _≤baseline n+_*(fac:ℝ)
  calc
    _ ≤ ((F3 n:Nat):ℝ)+((S.Q:ℝ)+2*m*(S.c+S.P:Nat)) := by exact_mod_cast (show w.length≤F3 n+(S.Q+2*m*(S.c+S.P)) by omega)
    _ ≤ _ := by rw [← pay]; unfold F3 baseline; push_cast; gcongr

end Round4.Rate

