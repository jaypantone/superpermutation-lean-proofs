import Triad.TestTape

/-! Choose the tape size, dilution and initial band before the
alphabet grows. D is the requested precision in ternary digits. -/
namespace Barrier.Sampling
noncomputable section
open Finset
open scoped Classical
open Triad Lift
variable {g s t : ℕ} {U α : Type}
variable {L D S m n i h : ℕ}

structure Accuracy (S L t D : ℕ) : Prop where
  start : 10100≤S
  tape : 0<t
  budget : t≤3^S
  dilute : 100≤L
  outside : 6*t*3^(D+1)≤L
  enough : 2*(2*L)^2*t*3^(D+1)≤3^(2*S)
  matchers : ∀ c : Color, (missed t c).card*3^(D+1)≤3^t

theorem tune (D : ℕ) : ∃ S L t, Accuracy S L t D := by
  obtain ⟨t,u,v⟩ := as_small_as (D+1)
  let L := 100+6*t*3^(D+1)
  let S := 10100+t+2*(2*L)^2*t*3^(D+1)
  have p : 10100≤S := by unfold S;omega
  have q : t≤S := by unfold S;omega
  have r : 2*(2*L)^2*t*3^(D+1)≤2*S := by unfold S;omega
  exact ⟨S,L,t,p,u,q.trans (Nat.lt_pow_self (by decide)).le,by unfold L;omega,
    by unfold L;omega,r.trans (Nat.lt_pow_self (by decide)).le,fun c => (v c).le⟩

structure Proportions (r : Rates) (L i : ℕ) : Prop where
  anchors : 1≤2*r.x
  share : 1≤2*(L:ℝ)*((i:ℝ)+1)^2*r.y
  hidden : L*r.z≤2

namespace Accuracy
variable (a : Accuracy S L t D)
include a
theorem mass_room (u : S≤m) (v : n≤m) :
    2*(2*(L:ℝ))^2*t*3^(D+1)*3^(2*n)≤3^(4*m) := by
  have b := Nat.mul_le_mul_right (3^(2*n)) a.enough
  rw [←pow_add] at b
  exact_mod_cast b.trans (Nat.pow_le_pow_right (by decide) (by omega : 2*S+2*n≤4*m))

theorem small_mask {r : Rates} (e : Proportions r L i) :
    (t:ℝ)*(3*r.z)*3^(D+1)≤1 := by
  have b : 6*(t:ℝ)*3^(D+1)≤L := by exact_mod_cast a.outside
  have w := mul_le_mul_of_nonneg_right b r.outside
  linarith only [w,e.hidden]

theorem tiny (c : Color) : (missed t c).card*(1/(3:ℝ)^t)*3^(D+1)≤1 := by
  have w : ((missed t c).card:ℝ)*3^(D+1)≤3^t := by exact_mod_cast a.matchers c
  rw [mul_one_div,mul_comm,←mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

end Accuracy
end
end Barrier.Sampling

