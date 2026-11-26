import Round4.IntervalMoments
import Mathlib.Algebra.BigOperators.Intervals

namespace Round4.Catalogue
open Finset

private theorem window_sum {K : Type*} [AddCommMonoid K] {k lo hi : Nat} (ends : hi ≤ k) (f : Nat → K) :
    (∑ i : Fin k, if lo ≤ i.val ∧ i.val < hi then f i.val else 0) =
      ∑ u ∈ range (hi-lo), f (lo+u) := by
  rw [Fin.sum_univ_eq_sum_range (fun n => if lo ≤ n ∧ n < hi then f n else 0)]
  rw [← sum_filter]
  have seteq : (range k).filter (fun n => lo ≤ n ∧ n < hi) = Ico lo hi := by
    ext n; simp; omega
  rw [seteq,sum_Ico_eq_sum_range]

/-- A signed interval compensated at the omitted coordinate. Here the
overall sign has already been absorbed into U. Equality of both prime
moments and of the integer sum forces all displacements to vanish. -/
theorem interval_erasure {p k lo hi : Nat} [Fact p.Prime] (hp : k < p)
    (start : 1 ≤ lo) (order : lo ≤ hi) (ends : hi ≤ k) (j : Fin k) (U : Fin k → Int)
    (sumU : ∑ i, U i = 0)
    (agree : ∀ i, i ≠ j → U i = if lo ≤ i.val ∧ i.val < hi then 1 else 0)
    (m1 : (∑ i : Fin k, (i.val : ZMod p)*(U i : ZMod p)) = 0)
    (m2 : (∑ i : Fin k, (i.val : ZMod p)^2*(U i : ZMod p)) = 0) : ∀ i, U i = 0 := by
  let a := hi-lo
  let I (i : Fin k) : ℤ := if lo ≤ i.val ∧ i.val < hi then 1 else 0
  have count : ∑ i, I i = a := by
    simpa [I,a] using window_sum ends (lo := lo) (fun _ => (1:Int))
  let V (i : Fin k) : ℤ := I i - if i = j then (a : ℤ) else 0
  have sumV : ∑ i, V i = 0 := by simp [V,sum_sub_distrib,count]
  have oth (i : Fin k) (h : i ≠ j) : U i = V i := by simpa [V,I,h] using agree i h
  have atJ : U j = V j := by
    have h : (∑ i, (U i - V i)) = U j - V j := sum_eq_single j (fun i _ hij => by rw [oth i hij,sub_self]) (by simp)
    rw [sum_sub_distrib,sumU,sumV] at h; omega
  have rep (i : Fin k) : U i = V i := by by_cases h : i=j; exact h ▸ atJ; exact oth i h
  have test (f : Nat → ZMod p) (h : ∑ i : Fin k, f i.val*(U i : ZMod p) = 0) :
      (∑ u ∈ range a, f (lo+u)) = (a:ZMod p)*f j.val := by
    calc
      _ = ∑ i : Fin k, if lo ≤ i.val ∧ i.val < hi then f i.val else 0 := (window_sum ends f).symm
      _ = ∑ i : Fin k, f i.val * ((U i : ZMod p) + (if i=j then (a:ZMod p) else 0)) := by
        apply sum_congr rfl
        intro i _
        rw [rep i]
        simp only [V,I,Int.cast_sub,apply_ite (fun z : Int => (z : ZMod p)),Int.cast_one,Int.cast_zero,Int.cast_natCast,
          sub_add_cancel,mul_ite,mul_one,mul_zero]
      _ = _ := by simp [mul_add,sum_add_distrib,h,mul_ite,mul_comm]
  by_cases hz : a = 0
  · have hh : lo = hi := by dsimp [a] at hz; omega
    intro i; simp [rep i,V,I,hh,hz]
  · have ma := test (fun n => (n:ZMod p)) m1
    have mb := test (fun n => (n:ZMod p)^2) m2
    simp only [Nat.cast_add] at ma mb
    obtain ⟨one,loc⟩ := interval_of_two_moments (lo:ZMod p) (j.val:ZMod p) a (by omega)
      (by dsimp [a]; omega) ma mb
    have raw := congrArg ZMod.val loc
    rw [ZMod.val_natCast_of_lt (show lo < p by omega),ZMod.val_natCast_of_lt (j.isLt.trans hp)] at raw
    have hh : hi=lo+1 := by dsimp [a] at one; omega
    intro i
    have same : (lo ≤ i.val ∧ i.val < hi) ↔ i=j := by
      constructor
      · intro h; apply Fin.ext; omega
      · rintro rfl; omega
    simp only [rep i,V,I,same,one,Nat.cast_one,sub_self]

end Round4.Catalogue
