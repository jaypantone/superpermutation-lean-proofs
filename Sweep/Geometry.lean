import Sweep.Constants
import Round4.StageSurvival
import Round4.StageGeometry

variable [Wave.Plan]

/-! Adapted from Pantone, Round4.StageGeometry. -/
namespace Sweep
open Round4 Round4.AffineBlocks
open Finset Round4.Catalogue Round4.GuardSampling
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {n R m M r d h J : Nat}

/-- All local window, guard, and exact-time size hypotheses follow
before sampling, uniformly in the old order and the current line. -/
theorem geometry (x : Fin (d+3) ≃ Option K) (a : Line K) (s : SampleScale r M d h J)
    (st : M=m+Fintype.card (Guards x a)) (stage : Growth r n) (remain : n≤2*m)
    (width : Fintype.card K≤r) (two : 2≤Fintype.card K) :
    0<m ∧ d+1≤Fintype.card (Guards x a) ∧ M≤2*m ∧
    (r:ℝ)*(4*r+Fintype.card (Guards x a)+2)/M≤0.009 ∧
    (r:ℝ)*(4*r+2*(2^60*r)+Fintype.card (Guards x a)+2)/M≤0.25 ∧
    (d+2)^3≤m ∧ 2^120*r^2*radial r≤M ∧ 0<h-1 ∧ 2*(d+2)<M := by
  let G := Fintype.card (Guards x a)
  have hr := s.roles
  have dr := s.labels
  obtain ⟨lower,span⟩ := width_room hr stage remain width
  have line := total_guards x a; change G=_ at line
  have many : d+1≤G := by have := Nat.mul_le_mul_left (d+3) two; omega
  have cap : G≤r*Fintype.card K := by rw [line,dr]; exact Nat.sub_le ..
  have mM : m≤M := by omega
  have rp : 0<r := by omega
  have smallR : r≤r^3 := by simpa using Nat.pow_le_pow_right rp (show 1≤3 by decide)
  have sq : G≤r^3 := cap.trans ((Nat.mul_le_mul_left r width).trans
    (by rw [← sq]; exact Nat.pow_le_pow_right rp (by decide)))
  have pos : 0<m := by omega
  have positive : (0:ℝ)<M := by exact_mod_cast pos.trans_le mM
  have wide : 1000*r*(4*r+2*(2^60*r)+G+2) ≤ M :=
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_left cap _) _)).trans (span.trans mM)
  have num := (Nat.cast_le (α := ℝ)).mpr wide
  push_cast at num
  have kth : (d+2)^3≤r^3 := Nat.pow_le_pow_left (by omega) _
  have height := sample_height_large s
  refine ⟨pos,many,by change M=m+G at st; omega,?_,?_,by omega,stage_size stage remain mM,by omega,by omega⟩
  · rw [div_le_iff₀ positive]; change (r:ℝ)*(4*r+G+2)≤_
    nlinarith only [num,positive,sq_nonneg (r:ℝ)]
  · rw [div_le_iff₀ positive]; change (r:ℝ)*(4*r+2*(2^60*r)+G+2)≤_
    linarith only [num,positive]

end Sweep
