import Triad.ExplicitThreshold
import Triad.ShortFallback

/-! Carry the finite inequalities all the way to a word, including
the range below the threshold of the track construction. -/
namespace Barrier.Effective
noncomputable section
open Finset Filter Triad Sampling Lift Lift.Growth Lift.Wiring
open scoped Classical
set_option synthInstance.maxSize 4096

variable {k n j t D R S L Z T : ℕ} {q : ℝ}

open SuperpermutationUpperBound

theorem weaken {x y : ℕ} (h : HasSuperpermutationOfLengthAtMost n x) (b : x≤y) :
    HasSuperpermutationOfLengthAtMost n y := by
  obtain ⟨w,v,u⟩ := h
  exact ⟨w,v,u.trans b⟩

theorem relax {x y : ℕ} (h : HasSuperpermutationOfLengthAtMost n (Cost.envelope n x))
    (b : x≤y) : HasSuperpermutationOfLengthAtMost n (Cost.envelope n y) :=
  weaken h (Nat.add_le_add_left (Nat.mul_le_mul_right _ b) _)

theorem by_design (a : Accuracy S L t D) (b : L≤3^S)
    (fine : 10000000000000000≤D) (l : reserve S^4112+45≤n) :
    HasSuperpermutationOfLengthAtMost n (Cost.envelope n (reserve S^9)) := by
  have v : 45≤n := (Nat.le_add_left _ _).trans l
  obtain ⟨_,_,t⟩ := Assemble.core_data (n:=n) (by omega)
  have c : reserve S^4112≤Assemble.core n := by omega
  exact relax (Assemble.endpoint v (explicit_sufficient a b fine c))
    (final_error (reserve_large a.start))

set_option exponentiation.threshold 30000 in
theorem by_listing (v : 5≤n) (u : 4000000≤R) (p : n<R^4112+45) :
    HasSuperpermutationOfLengthAtMost n (Cost.envelope n (R^24678)) := by
  have a : R≤R^4112 := Nat.le_self_pow (by decide) _
  have t : n≤R^4113 := by
    rw [pow_succ R 4112]
    have b := Nat.mul_le_mul_left (R^4112) (by omega : 2≤R)
    omega
  have f : n^6≤R^24678 := by
    have g := Nat.pow_le_pow_left t 6
    rw [←pow_mul] at g
    exact g
  exact weaken (concatenation n) ((coarse v).trans
    ((Nat.mul_le_mul_right _ f).trans (Nat.le_add_left _ _)))

theorem coefficient_size (D : ℕ) :
    reserve (3^(D+10))^24678≤3^(3^(D+30)) := by
  rw [reserve,←pow_mul,show D+30=D+10+20 by omega,pow_add _ (D+10) 20]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.mul_comm 100101,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by decide)

set_option exponentiation.threshold 30000 in
theorem quantitative (fine : 10000000000000000≤D) (v : 5≤n) :
    HasSuperpermutationOfLengthAtMost n (Cost.envelope n (3^(3^(D+30)))) := by
  obtain ⟨L,t,a,b⟩ := explicit_accuracy D
  have p := reserve_large a.start
  apply relax _ (coefficient_size D)
  rcases le_or_gt (reserve (3^(D+10))^4112+45) n with r|r
  · exact relax (by_design a b fine r) (Nat.pow_le_pow_right (by omega) (by decide))
  exact by_listing v p r

end
end Barrier.Effective

