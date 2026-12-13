import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Only elementary finite expectations are needed. We keep track of
the existence of a choice at most the average under composition. -/
namespace Barrier
noncomputable section
open Finset
open scoped Classical

structure Lottery (α : Type) where
  avg : (α → ℝ) → ℝ
  const : ∀ t, avg (fun _ => t)=t
  mono : ∀ {f g}, (∀ x, f x≤g x) → avg f≤avg g
  add : ∀ f g, avg (fun x => f x+g x)=avg f+avg g
  mul : ∀ t f, avg (fun x => t*f x)=t*avg f
  choice : ∀ f, ∃ x, f x≤avg f

def flag (P : Prop) : ℝ := if P then 1 else 0
theorem flag_pos (P : Prop) : 0≤flag P := by unfold flag;split <;> simp
theorem flag_le (P : Prop) : flag P≤1 := by unfold flag;split <;> simp
theorem flag_mono {P Q : Prop} (h : P → Q) : flag P≤flag Q := by
  unfold flag;split_ifs <;> first | simp | tauto
theorem flag_and (P Q : Prop) : flag (P ∧ Q)=flag P*flag Q := by
  by_cases p : P <;> simp [flag,p]
theorem flag_not (P : Prop) : flag (¬P)=1-flag P := by
  by_cases p : P <;> simp [flag,p]

namespace Lottery
variable {α β ι : Type}
variable (p : Lottery α)

def prob (P : α → Prop) := p.avg (fun x => flag (P x))
theorem nonneg {f} (h : ∀ x, 0≤f x) : 0≤p.avg f := by
  rw [←p.const 0];exact p.mono h
theorem le {f} {a : ℝ} (h : ∀ x, f x≤a) : p.avg f≤a := (p.mono h).trans (p.const _).le
theorem ge {f} {a : ℝ} (h : ∀ x, a≤f x) : a≤p.avg f := (p.const _).ge.trans (p.mono h)
theorem prob_mono {P Q} (h : ∀ x, P x → Q x) : p.prob P≤p.prob Q :=
  p.mono fun _ => flag_mono (h _)
theorem prob_pos (P) : 0≤p.prob P := p.nonneg fun _ => flag_pos _
theorem prob_le (P) : p.prob P≤1 := p.le fun _ => flag_le _
theorem congr {f g} (e : ∀ x, f x=g x) : p.avg f=p.avg g := congrArg _ (funext e)
theorem mul_right (f : α→ℝ) (t : ℝ) : p.avg (fun x => f x*t)=p.avg f*t := by
  simp_rw [mul_comm _ t,p.mul]
theorem sub (f g : α→ℝ) : p.avg (fun x => f x-g x)=p.avg f-p.avg g := by
  have t := p.add f (fun x => -1*g x)
  rw [p.mul] at t
  simpa only [sub_eq_add_neg,neg_one_mul] using t
theorem sum (s : Finset ι) (f : ι→α→ℝ) :
    p.avg (fun x => ∑ i∈s, f i x)=∑ i∈s, p.avg (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [p.const]
  | insert i s ne ih => simp only [sum_insert ne,p.add,ih]

def pure (x : α) : Lottery α where
  avg f := f x
  const _ := rfl
  mono h := h _
  add _ _ := rfl
  mul _ _ := rfl
  choice _ := ⟨x,le_rfl⟩

def bind (q : α → Lottery β) : Lottery β where
  avg f := p.avg fun x => (q x).avg f
  const t := by simp only [const]
  mono h := p.mono fun x => (q x).mono h
  add f g := by simp only [add]
  mul c f := by simp only [mul]
  choice f := by
    obtain ⟨x,e⟩ := p.choice (fun x => (q x).avg f)
    obtain ⟨y,r⟩ := (q x).choice f
    exact ⟨y,r.trans e⟩

def map (f : α → β) := p.bind fun x => pure (f x)
def both (q : Lottery β) := p.bind fun x => q.map (fun y => (x,y))

end Lottery
end
end Barrier

