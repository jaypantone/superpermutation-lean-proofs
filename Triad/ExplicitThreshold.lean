import Triad.ExplicitPrices

/-! A single integer threshold for the track construction. -/
namespace Barrier.Effective
noncomputable section
open Finset Filter Triad Sampling Lift Lift.Growth Lift.Wiring
open scoped Classical
set_option synthInstance.maxSize 4096

variable {k n j t D R S L Z T : ℕ} {q : ℝ}

theorem single_rate : Rate (20/21) 21 := by constructor <;> norm_num

set_option exponentiation.threshold 4112 in
theorem explicit_windows (a : Accuracy S L t D) (b : L≤3^S)
    (l : reserve S^4112≤n) : ∃ T, WindowSize S L n T := by
  have v := a.start
  have m := reserve_large v
  have e := reserve_fee v
  have p : 3^S≤reserve S := Nat.pow_le_pow_right (by decide) (by omega)
  have g : reserve S≤reserve S^257 := Nat.le_self_pow (by decide) _
  have h : (reserve S^257)^16≤n := by rw [←pow_mul];exact l
  obtain ⟨T,u,r,w⟩ := root_size (M:=reserve S^257) (by omega) h
  refine ⟨T,by omega,by omega,a.dilute,by omega,r,?_,?_⟩
  · have c : (n:ℝ)≤(T:ℝ)^32 := by exact_mod_cast w
    have f := pow_le_pow_left₀ (by positivity) c 8
    rw [←pow_mul] at f
    have y := (trial_rate S).threshold (k:=256) (reserve_denominator v) u
    exact (mul_le_mul_of_nonneg_right f (pow_nonneg (trial_rate S).nonneg T)).trans y
  intro j z
  have y : reserve S^81≤reserve S^257 := Nat.pow_le_pow_right (by omega) (by decide)
  exact single_rate.threshold (R:=reserve S) (by omega) (y.trans (u.trans z))

theorem explicit_sufficient (a : Accuracy S L t D) (b : L≤3^S)
    (fine : 10000000000000000≤D) (l : reserve S^4112≤k) :
    Assemble.Sufficient k (scoreLimit (reserve S)) := by
  intro n v d e
  obtain ⟨T,w⟩ := explicit_windows a b (n:=v.length) (e.symm ▸ l)
  obtain ⟨_,_,_,_,_,_,_,p⟩ := tracks_available a fine w d
  obtain ⟨_,_,_,_,_,_,s⟩ := p.samples
  exact s.report _ (trial_fee a.start)
end
end Barrier.Effective

