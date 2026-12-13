import Triad.FiberBound

/-! Numerical hypotheses on one track stated using integer counts. -/
namespace Barrier.Sampling
noncomputable section
open Finset
open scoped Classical

variable {r : Rates} {L i g A b n : ℕ}

structure Shares (L i g A n : ℕ) : Prop where
  anchors : 98*n≤100*g
  outside : L*(n-g)≤2*n
  resident : n≤2*L*(i+1)^2*A
  positive : 0<A
  scale : n≤A^2
  decay : (A:ℝ)^80*(20/21)^A≤1

namespace Shares
variable (v : Shares L i g A n) (c : Composition r g A b n)
include v c

theorem ratio : 98/100≤r.x := by
  have p := c.alphabet
  have t : 98*(n:ℝ)≤100*g := by exact_mod_cast v.anchors
  rw [c.first,le_div_iff₀ (by positivity)]
  linarith

theorem proportions : Proportions r L i := by
  have p := c.alphabet
  refine ⟨by linarith [v.ratio c],?_,?_⟩
  · rw [c.second,←mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast v.resident
  have e : L*b≤2*n := by
    have h := c.size
    exact (Nat.mul_le_mul_left _ (by omega : b≤n-g)).trans v.outside
  rw [c.third,←mul_div_assoc,div_le_iff₀ (by positivity)]
  exact_mod_cast e

theorem abundant : Abundant r g A n := by
  have p := c.alphabet
  have y : (g:ℝ)*(r.x*r.y)=A*r.x^2 := by
    rw [c.first,c.second]
    field_simp
  have l := v.ratio c
  have e : r.x+r.y≤1 := by linarith [r.outside,r.total]
  refine ⟨v.positive,?_,?_,v.scale,v.decay⟩
  · have u : 9/10≤r.x^2 := by nlinarith
    linarith only [y,mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) A)]
  have u := r.inside
  nlinarith

end Shares
end
end Barrier.Sampling

