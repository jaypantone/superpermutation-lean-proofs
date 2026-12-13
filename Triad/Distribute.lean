import Triad.Reach

/-! Distribute the excess one field at a time. The extra field
uses a constant depending only on the initial depth. -/
namespace Barrier.Lift.Growth
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring _root_.Barrier.Lift.Layout
open scoped Classical
set_option synthInstance.maxSize 4096
variable {S H n j i k l h g t B : ℕ} {b d m : Width} {K : Arity} {c : Config}

def extra (S : ℕ) := 100000*S
def upper (S : ℕ) : Width := fun j => 2000*max S (depths S j)

def fillDigits (S w : ℕ) : Width := fun j =>
  if j=0 then extra S
  else 1000*depths S j+min (1000*depths S j) (w-1000*total (depths S) (j-1))

def digits (S B H : ℕ) := fillDigits S (B-1000*total (depths S) H)

theorem fill_eq (S w h : ℕ) :
    total (fillDigits S w) h=1000*total (depths S) h+min (1000*total (depths S) h) w := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [total_succ,ih,total_succ,fillDigits,ite_eq_right (Nat.succ_ne_zero h),Nat.add_sub_cancel]
    omega

theorem digits_total (a : Reach S B H) : total (digits S B H) H=B := by
  have := a.room
  have := a.spare
  rw [digits,fill_eq]
  omega

theorem digits_volume (a : Reach S B H) : volume (digits S B H) H=3^B := by
  rw [volume_eq,←total,digits_total a]

theorem digits_size (S B H h : ℕ) (p : 1≤h) :
    1000*depths S h≤digits S B H h ∧ digits S B H h≤2000*depths S h := by
  rw [digits,fillDigits,ite_eq_right (by omega : h≠0)]
  omega

theorem digits_big (a : 10100≤S) (p : 1≤h) : h+2≤digits S B H h := by
  have l := depth_linear a p
  have t := (digits_size S B H h p).1
  omega

theorem upper_mono (S : ℕ) : Monotone (upper S) :=
  fun _ _ e => Nat.mul_le_mul_left _ (max_le_max le_rfl (depths_mono S e))

theorem upper_at (S : ℕ) (p : 1≤h) : upper S h=2000*depths S h := by
  rw [upper,max_eq_right (initial p)]

theorem upper_big (a : 10100≤S) (j : ℕ) : j+41≤upper S j := by
  by_cases t : j=0
  · rw [t,upper];omega
  have h := depth_linear a (by omega : 1≤j)
  rw [upper_at _ (by omega)]
  omega

theorem total_lower (S B H j : ℕ) : 1000*total (depths S) j≤total (digits S B H) j := by
  rw [digits,fill_eq]
  omega

theorem full_start (d : Width) (h : ℕ) : start d (h+1)=d 0+total d h := by
  induction h with
  | zero => rw [start,start,total_zero];omega
  | succ k ih =>
    rw [start,ih,total_succ,Nat.add_assoc]

end
end Barrier.Lift.Growth

