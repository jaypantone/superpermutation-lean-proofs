import Triad.Quarter

/-! A power-saving tail bound for the count of clean singletons. -/
namespace Barrier.Sampling
noncomputable section
open Finset
open scoped Classical
open Triad Lift
variable {g s t : ℕ} {U α : Type}

variable {A k n : ℕ} {r : Rates} {μ : Lottery (Field g s)}

def shortfall (A : ℕ) (X : Field g s) :=
  2*(univ.filter (fun j => Alone (X j))).card<A

theorem IID.trial (b : IID (r.cell s (k+3)) μ) (j : Fin g) :
    μ.prob (fun x => Alone (x j))=r.x*r.y :=
  (b.coordinate j (fun u => flag (Alone u))).trans (r.isolated (k+1))

theorem IID.single_moment (b : IID (r.cell s (k+3)) μ) :
    μ.prob (shortfall A)*(3/4)^(A/2)≤(1-r.x*r.y/4)^g := by
  have h := weighted μ (shortfall A) (fun x => (3/4)^(univ.filter (fun j => Alone (x j))).card)
    (b:=(3/4:ℝ)^(A/2)) (fun _ => by positivity)
    (fun x t => pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold shortfall at t; omega))
  have v : (↑(univ : Finset (Fin g)) : Set (Fin g)).PairwiseDisjoint (fun j => ({j} : Finset _)) :=
    fun _ _ _ _ d => disjoint_singleton.mpr d
  rw [b.moment (3/4) (E:=fun j x => Alone (x j)) (fun j _ => depend_one j Alone) v] at h
  simp only [b.trial,prod_const,card_univ,Fintype.card_fin] at h
  exact h.trans_eq (by congr 1;ring)

structure Abundant (r : Rates) (g A n : ℕ) : Prop where
  pos : 0<A
  many : 9*(A:ℝ)≤10*g*(r.x*r.y)
  rare : r.x*r.y≤1/5
  scale : n≤A^2
  decay : (A:ℝ)^80*(20/21)^A≤1

theorem IID.short_prob (b : IID (r.cell s (k+3)) μ) (e : Abundant r g A n) :
    (n:ℝ)^20*μ.prob (shortfall A)≤1 :=
  polynomial_bound e.scale e.decay (small_count (μ.prob_pos _) (mul_nonneg r.stop.le r.inside)
    e.rare e.pos e.many b.single_moment)

end
end Barrier.Sampling

