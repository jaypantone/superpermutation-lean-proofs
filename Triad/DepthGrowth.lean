import Triad.Room

/-! A wholly integral schedule, using a rounded one-percent
increment at each new height. -/
namespace Barrier.Lift.Growth
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring _root_.Barrier.Lift.Layout
open scoped Classical
set_option synthInstance.maxSize 4096
variable {S H n j i k l h g t B : ℕ} {b d m : Width} {K : Arity} {c : Config}

def depths (S : ℕ) : Width
  | 0 => 0
  | 1 => S
  | j+2 => depths S (j+1)+depths S (j+1)/100

def total (m : Width) (h : ℕ) := ∑ i∈Icc 1 h, m i

@[simp] theorem total_zero (m : Width) : total m 0=0 := by simp [total]

theorem total_succ (m : Width) (h : ℕ) : total m (h+1)=total m h+m (h+1) :=
  sum_Icc_succ_top (by omega) m

theorem total_mono (m : Width) : Monotone (total m) := by
  apply monotone_nat_of_le_succ
  intro i;rw [total_succ];omega

theorem term_le (m : Width) (h : ℕ) : m (h+1)≤total m (h+1) := by rw [total_succ];omega

theorem depths_mono (S : ℕ) : Monotone (depths S) := by
  apply monotone_nat_of_le_succ
  rintro (_|i)
  · exact Nat.zero_le _
  rw [depths];omega

theorem initial (u : 1≤h) : S≤depths S h := depths_mono S u

theorem step (S : ℕ) (p : 1≤j) : depths S (j+1)=depths S j+depths S j/100 := by
  cases j with
  | zero => omega
  | succ j => rw [depths]

theorem initial_step (S : ℕ) (j : ℕ) : depths S (j+1)≤2*max S (depths S j) := by
  by_cases e : j=0
  · rw [e,depths,depths];omega
  rw [step _ (by omega)]
  omega

theorem depth_linear (a : 10100≤S) (u : 1≤h) : S+(h-1)≤depths S h := by
  induction h,u using Nat.le_induction with
  | base => rw [depths];omega
  | succ j h ih => rw [step _ h];omega

theorem depth_growth (a : 10100≤S) (u : 1≤h) :
    18≤depths S h-depths S (h-1) ∧ depths S h≤120*(depths S h-depths S (h-1)) := by
  cases h with
  | zero => omega
  | succ j =>
    rw [Nat.add_sub_cancel]
    by_cases q : j=0
    · rw [q,depths,depths];omega
    have y := initial (S:=S) (by omega : 1≤j)
    rw [step _ (by omega)];omega

theorem geom (a : 10100≤S) (h : ℕ) :
    100*depths S (h+1) ≤ total (depths S) h+100*S ∧
    total (depths S) h+101*S ≤ 101*depths S (h+1) := by
  induction h with
  | zero => rw [total_zero,depths];omega
  | succ i ih =>
    have l := initial (S:=S) (by omega : 1≤ i+1)
    rw [total_succ,step S (by omega : 1≤ i+1)]
    omega

end
end Barrier.Lift.Growth

