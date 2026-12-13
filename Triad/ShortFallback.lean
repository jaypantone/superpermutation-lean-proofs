import Triad.FifthFactorial

/-! A bound valid even before the alphabet is large enough for
the track design. -/
namespace Barrier.Effective
noncomputable section
open Finset Filter Triad Sampling Lift Lift.Growth Lift.Wiring
open scoped Classical
set_option synthInstance.maxSize 4096

variable {k n j t D R S L Z T : ℕ} {q : ℝ}

open SuperpermutationUpperBound

theorem each_length {α : Type} {xs : List (List α)} (h : ∀ x∈xs, x.length=n) :
    xs.flatten.length=xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatten_cons,List.length_append,h _ List.mem_cons_self,
      ih (fun _ u => h _ (List.mem_cons_of_mem _ u)),List.length_cons,add_mul,one_mul,add_comm]

theorem concatenation (n : ℕ) : HasSuperpermutationOfLengthAtMost n (n.factorial*n) := by
  refine ⟨(List.finRange n).permutations.flatten,isSuperpermutation_flatten _
    (fun p h => ⟨p,List.mem_permutations.mpr ((isPermutation_iff_perm_finRange p).mp h),
      ⟨[],[],by simp⟩⟩),?_⟩
  rw [each_length (n:=n),List.length_permutations,List.length_finRange]
  intro x e
  exact (List.mem_permutations.mp e).length_eq.trans List.length_finRange

theorem coarse (v : 5≤n) : n.factorial*n≤n^6*(n-5).factorial := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+5 := ⟨n-5,by omega⟩
  simp only [Nat.factorial_succ,show m+5-5=m by omega]
  calc
    _ ≤ (m+5)*((m+5)*((m+5)*((m+5)*((m+5)*m.factorial))))*(m+5) := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega)
        (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))))))
    _ = _ := by ring
end
end Barrier.Effective

