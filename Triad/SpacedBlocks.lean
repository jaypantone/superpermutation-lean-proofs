import Triad.ResidentBlocks
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

namespace Barrier.Ext
noncomputable section
open Finset
open scoped Classical
variable {b : ℕ}

def safe (b : ℕ) := univ \ pairs.biUnion (defective b)

theorem block_bound (h : 3 ≤ b) : b*b^15 ≤ b*(safe b).card + 525*b^15 := by
  let U := pairs.biUnion (defective b)
  have e : (safe b).card + U.card=b^15 := by
    rw [safe,card_sdiff_add_card_eq_card (subset_univ U)]
    simp [Pattern,J]
  have w : b*U.card ≤ 525*b^15 := by
    calc
      _ ≤ (∑ y ∈ pairs, (defective b y).card)*b := by
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ y ∈ pairs, (defective b y).card*b := sum_mul _ _ _
      _ ≤ ∑ _y ∈ pairs, 5*b^15 := sum_le_sum (fun _ v => one_pair h v)
      _ = _ := by rw [sum_const,pair_count,smul_eq_mul];ring
  have q := congrArg (b*·) e
  rw [Nat.mul_add] at q
  omega

theorem separated {p : Pattern b} (m : p ∈ safe b) {i j : J} (ne : i≠j) :
    apart b (p i).val (p j).val := by
  have e (i j : J) (l : i < j) : apart b (p i).val (p j).val := by
    by_contra r
    apply (mem_sdiff.mp m).2
    exact mem_biUnion.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,l⟩,
      mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,r⟩⟩⟩
  rcases lt_or_gt_of_ne ne with l|l
  · exact e _ _ l
  exact (e _ _ l).symm

def gap (p : Pattern b) (f : J → Fin 4) (i : J) := 4*(p i).val+(f i).val

theorem spaced {p : Pattern b} (m : p ∈ safe b) (f : J → Fin 4) {i j : J} (ne : i ≠ j) :
    gap p f i < 4*b ∧
    ((gap p f i+9 ≤ gap p f j ∧ gap p f j+9 ≤ gap p f i+4*b) ∨
     (gap p f j+9 ≤ gap p f i ∧ gap p f i+9 ≤ gap p f j+4*b)) := by
  have z := separated m ne
  unfold apart at z
  unfold gap
  omega

theorem checkpoint_estimate (h : 3 ≤ b) :
    (4*b)*(4*b)^15 ≤ (4*b)*((safe b).card*4^15)+2100*(4*b)^15 := by
  calc
    _ = 4^16*(b*b^15) := by ring
    _ ≤ 4^16*(b*(safe b).card+525*b^15) := Nat.mul_le_mul_left _ (block_bound h)
    _ = _ := by ring

end
end Barrier.Ext

