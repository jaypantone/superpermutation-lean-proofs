import Triad.PhasePrice

/-! Size of the address and the available leaf paths. -/
namespace Barrier.Lift.Wiring
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical
set_option synthInstance.maxSize 4096
open Finset
variable {K : Arity} {c : Config} {d b : Width} {X Y : Badge}
  {i j k h r n m : ℕ} {p q : Job} {w v : Demand} {z : Box}
theorem clocks_card (a : Sized K c d b) : (clocks c d).card=c.A^c.k := by
  rw [clocks,range_card,a.chunk]
  simp


def volume (d : Width) (H : ℕ) := ∏ i∈Icc 1 H, 3^(d i)

theorem lines_card (d : Width) (H : ℕ) : (lines H d).card=3^(d 0)*volume d H := by
  have t : range (H+1)=insert 0 (Icc 1 H) := by ext i;simp;omega
  simp only [lines,range_card,strings_card,t,prod_insert (by simp : 0∉Icc (1:ℕ) H),volume]

theorem volume_eq (d : Width) (H : ℕ) : volume d H=3^(∑ i∈Icc 1 H, d i) :=
  prod_pow_eq_pow_sum _ _ _

def branches (K : Arity) (H : ℕ) := rangeSet (Icc 1 H) (fun i => range (K i)) (fun _ => 0)

theorem branch_mem {l : Branch} {H : ℕ} : l∈branches K H ↔ Leaf K H l := by
  simp only [branches,in_range,mem_Icc,mem_range]
  exact ⟨fun ⟨m,e⟩ => ⟨fun i a b => m _ ⟨a,b⟩,fun i r => e _ (by omega)⟩,
    fun p => ⟨fun _ m => p.bounded _ m.1 m.2,fun _ e => p.outside _ (by omega)⟩⟩

theorem branch_card (K : Arity) (H : ℕ) :
    (branches K H).card=∏ i∈Icc 1 H, K i := by simp only [branches,range_card,card_range]

theorem few_missing (d : Width) (H : ℕ) (h : ∀ j, 1≤j → j≤H → j+2≤d j) :
    ∑ i∈Icc 1 H, 1/(3:ℝ)^d i≤1/2 := by
  calc
    _ ≤ ∑ i∈Icc 1 H, 1/(3:ℝ)^(i+2) := by
      refine sum_le_sum fun i e => ?_
      obtain ⟨l,u⟩ := mem_Icc.mp e
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (h _ l u))
    _ ≤ ∑ i∈range (H+1), 1/(3:ℝ)^(i+2) := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact fun i t => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp t).2)
      intros;positivity
    _ ≤ _ := (geom 2 _).trans (by norm_num)

theorem leaf_bounds (a : Sized K c d b) (h : ∀ j, 1≤j → j≤c.H → j+2≤d j) :
    (branches K c.H).card≤volume d c.H ∧ volume d c.H≤2*(branches K c.H).card := by
  rw [branch_card]
  constructor
  · exact prod_le_prod (fun i e => (a.arity (mem_Icc.mp e).1 (mem_Icc.mp e).2).le)
  have e : ∏ i∈Icc 1 c.H, K i=∏ i∈Icc 1 c.H, (3^d i-1:ℕ) := by
    refine prod_congr rfl fun i t => ?_
    rw [←a.children i (mem_Icc.mp t).1 (mem_Icc.mp t).2,Nat.add_sub_cancel]
  rw [e]
  exact half_product _ (few_missing _ _ h)

end
end Barrier.Lift.Wiring


