import Triad.Priority
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Passage
open Finset

variable {G I : Type*} [Fintype G] [DecidableEq I]

def total (c : I → G → ℕ) (W : Finset I) (g : G) : ℕ := ∑ i ∈ W, c i g

def mask (c d : I → G → ℕ) (W V : Finset I) (g : G) : ℕ :=
  ∑ i ∈ W, if i ∈ V then d i g else c i g

theorem excess (c d : I → G → ℕ) (W V : Finset I)
    (unit : ∀ i, ∑ g, (c i g - d i g) ≤ 1)
    (A : Finset G) (ok : ∀ g ∈ A, mask c d W V g = 0) :
    ∑ g ∈ A, total c W g ≤ V.card := by
  have h (g : G) (hg : g ∈ A) :
      total c W g ≤ ∑ i ∈ V, (c i g - d i g) := by
    have e (i : I) (hi : i ∈ W) :
        (if i ∈ V then d i g else c i g) = 0 := by
      have b := single_le_sum (f:=fun i => if i ∈ V then d i g else c i g)
          (fun _ _ => Nat.zero_le _) hi
      change _ ≤ mask c d W V g at b
      rw [ok g hg] at b
      exact Nat.eq_zero_of_le_zero b
    calc
      _ = ∑ i ∈ W ∩ V, (c i g - d i g) := by
        rw [← filter_mem_eq_inter, sum_filter]
        apply sum_congr rfl
        intro i hi
        specialize e i hi
        by_cases t : i ∈ V <;> simp [t] at e ⊢ <;> simp [e]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right (by intros;omega)
  calc
    _ ≤ ∑ g ∈ A, ∑ i ∈ V, (c i g - d i g) := sum_le_sum h
    _ = ∑ i ∈ V, ∑ g ∈ A, (c i g - d i g) := sum_comm
    _ ≤ ∑ _i ∈ V, (1:ℕ) := by
      apply sum_le_sum
      intro i _
      exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ A)
           (fun _ _ _ => Nat.zero_le _)) (unit i)
    _ = _ := by simp

end Passage
