import Triad.TrackLengths

/-! A sixteenth root suffices for the number of tracks. This makes
all eventual estimates integer power comparisons. -/
namespace Barrier.Lift.Growth
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring _root_.Barrier.Lift.Layout
open scoped Classical
set_option synthInstance.maxSize 4096
open Sampling
variable {n i j g S L A T D t M : ℕ} {q : ℝ}

theorem squeeze (v : 2≤T) : (T+1)^16≤T^32 := by
  have t : T+1≤T^2 := by nlinarith
  rw [show (32:ℕ)=2*16 by decide,pow_mul T 2 16]
  exact Nat.pow_le_pow_left t 16

theorem root_size (u : 2≤M) (v : M^16≤n) :
    ∃ T, M≤T ∧ T^16≤n ∧ n≤T^32 := by
  have f : ∃ j : ℕ, n<j^16 := by
    refine ⟨n+1,lt_of_lt_of_le (Nat.lt_succ_self n) ?_⟩
    exact Nat.le_self_pow (by decide) _
  have a : M<Nat.find f := by
    by_contra t
    exact (Nat.find_spec f).not_ge ((Nat.pow_le_pow_left (not_lt.mp t) 16).trans v)
  let T := Nat.find f-1
  have l : M≤T := by unfold T;omega
  have w : n<(T+1)^16 := by
    rw [show T+1=Nat.find f by unfold T;omega]
    exact Nat.find_spec f
  exact ⟨T,l,not_lt.mp (Nat.find_min f (by unfold T;omega)),w.le.trans (squeeze (u.trans l))⟩

structure WindowSize (S L n T : ℕ) : Prop where
  two : 2≤T
  room : 12*capital S≤T
  dilute : 100≤L
  small : L≤T
  lower : T^16≤n
  rate : (n:ℝ)^8*rejection S^T≤1
  single : ∀ m : ℕ, T≤m → (m:ℝ)^80*(20/21)^m≤1

theorem windows (S : ℕ) (v : 100≤L) :
    ∃ K, ∀ n : ℕ, K≤n → ∃ T, WindowSize S L n T := by
  obtain ⟨q,h⟩ := rejection_bounds S
  obtain ⟨r,t⟩ := exponential_decay 256 q h
  obtain ⟨w,p⟩ := exponential_decay 80 (by norm_num : (0:ℝ)≤20/21) (by norm_num)
  let M := 2+12*capital S+L+r+w
  refine ⟨M^16,fun n a => ?_⟩
  obtain ⟨T,u,l,b⟩ := root_size (by unfold M;omega : 2≤M) a
  unfold M at u
  refine ⟨T,by omega,by omega,v,by omega,l,?_,fun j z => p j (by omega)⟩
  have c : (n:ℝ)≤(T:ℝ)^32 := by exact_mod_cast b
  have f := pow_le_pow_left₀ (by positivity) c 8
  rw [←pow_mul] at f
  exact (mul_le_mul_of_nonneg_right f (pow_nonneg q T)).trans (t T (by omega))

end
end Barrier.Lift.Growth

