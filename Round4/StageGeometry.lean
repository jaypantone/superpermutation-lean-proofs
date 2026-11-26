import Round4.SectionOne
import Round4.MeetingWindows

namespace Round4.AffineBlocks
open Finset Round4.Catalogue Round4.GuardSampling
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {n R m M r d h J : Nat}

theorem total_guards (x : Fin (d+3) ↪ K) (a : Line K) :
    Fintype.card (Guards x a)=(d+3)*Fintype.card K-(d+3) := by
  rw [Fintype.card_coe,Finset.card_compl,block_card,Fintype.card_prod,Fintype.card_fin]

/-- All local window, guard, and exact-time size hypotheses follow
before sampling, uniformly in the old order and the current line. -/
theorem stage_geometry (x : Fin (d+3) ↪ K) (a : Line K) (s : SampleScale r M d h J)
    (st : M=m+Fintype.card (Guards x a)) (rR : r≤R) (Rmin : 18377≤R)
    (stage : Round4.Rate.scale^2*R^13≤n^2) (remain : n*(R-1)≤m*R)
    (width : Fintype.card K≤12*2^20*R^2) (two : 2≤Fintype.card K) :
    0<m ∧ d+1≤Fintype.card (Guards x a) ∧ M≤2*m ∧
    (r:ℝ)*(4*r+Fintype.card (Guards x a)+2)/M≤0.009 ∧
    (r:ℝ)*(4*r+2*(6500*r)+Fintype.card (Guards x a)+2)/M≤0.25 ∧
    (d+2)^4≤m ∧ 1000000000000*r^6≤M ∧ 0<h-1 ∧ 2*(d+2)<M := by
  let G := Fintype.card (Guards x a)
  have hr := s.roles
  have dr := s.labels
  have lower : 1000000000000*R^6≤m := catalogue_stage_size (by omega) le_rfl stage remain le_rfl
  have powers (i) (hi : i≤6) : R^i≤R^6 := Nat.pow_le_pow_right (by omega) hi
  have line := total_guards x a; change G=_ at line
  have many : d+1≤G := by have := Nat.mul_le_mul_left (d+3) two; omega
  have cap : G≤12582912*R^3 := calc
    _ ≤ r*Fintype.card K := by rw [line,dr]; exact Nat.sub_le ..
    _ ≤ R*(12*2^20*R^2) := Nat.mul_le_mul rR width
    _ = _ := by ring
  have rG : r*G≤12582912*R^4 := (Nat.mul_le_mul rR cap).trans_eq (by ring)
  have smallR : r≤R^6 := rR.trans (by simpa using powers 1 (by decide))
  have sq : r^2≤R^6 := (Nat.pow_le_pow_left rR 2).trans (powers 2 (by decide))
  have rG' := rG.trans (Nat.mul_le_mul_left _ (powers 4 (by decide)))
  have mM : m≤M := by omega
  have foot : 4000*r^2+1000*(r*G)+2000*r≤M := by omega
  have span : 4*(13004*r^2+r*G+2*r)≤M := by omega
  have pos : 0<m := by have h := powers 0 (by decide); simp only [pow_zero] at h; omega
  have positive : (0:ℝ)<M := by exact_mod_cast pos.trans_le mM
  have deep := (Nat.mul_le_mul_left 1000000000000 (Nat.pow_le_pow_left rR 6)).trans (lower.trans mM)
  have num := (Nat.cast_le (α := ℝ)).mpr foot
  have wide := (Nat.cast_le (α := ℝ)).mpr span
  push_cast at num wide
  have space := cap.trans (Nat.mul_le_mul_left _ (powers 3 (by decide)))
  have kth : (d+2)^4≤R^6 := (Nat.pow_le_pow_left (by omega) 4).trans (powers 4 (by decide))
  have height := sample_height_large s
  refine ⟨pos,many,by change M=m+G at st; omega,?_,?_,by omega,deep,by omega,by omega⟩
  · rw [div_le_iff₀ positive]; change (r:ℝ)*(4*r+G+2)≤_; nlinarith
  · rw [div_le_iff₀ positive]; change (r:ℝ)*(4*r+2*(6500*r)+G+2)≤_; nlinarith

end Round4.AffineBlocks

