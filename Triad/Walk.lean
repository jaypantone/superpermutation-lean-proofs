import Triad.Heights
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A finite potential argument for first visits, without an infinite product space. -/
namespace Triad.Walk
abbrev Point := Color → ℤ

def Zero (d : Point) := ∀ a b, d a = d b
def Incr (d : Point) (c : Color) : Point := fun a => d a + bit c a

noncomputable def avg (f : Color → ℝ) : ℝ := (f 0 + f 1 + f 2) / 3

theorem avg_mono {f g : Color → ℝ} (h : ∀ c, f c ≤ g c) :
    avg f ≤ avg g := by
  unfold avg
  linarith [h 0,h 1,h 2]

@[simp] theorem avg_const (x : ℝ) : avg (fun _ => x) = x := by unfold avg;ring

theorem avg_nonneg {f : Color → ℝ} (h : ∀ c, 0 ≤ f c) : 0 ≤ avg f := by
  simpa using avg_mono (f := fun _ => 0) h

theorem avg_congr {f g : Color → ℝ} (h : ∀ c, f c = g c) :
    avg f = avg g := congrArg avg (funext h)

noncomputable section
open Classical

def atZero (d : Point) : ℝ := if Zero d then 1 else 0

def returns : ℕ → Point → ℝ
 | 0,d => atZero d
 | n+1,d => avg fun c => returns n (Incr d c)

def visits : ℕ → Point → ℝ
 | 0,d => atZero d
 | n+1,d => atZero d + avg fun c => visits n (Incr d c)

def chance : ℕ → Point → ℝ
 | 0,d => atZero d
 | n+1,d => if Zero d then 1 else avg fun c => chance n (Incr d c)

variable (t : ℕ) (d : Point)

theorem returns_nonneg : 0 ≤ returns t d := by
  induction t generalizing d with
  | zero => simp only [returns,atZero];split <;> norm_num
  | succ n ih => exact avg_nonneg (fun c => ih _)

theorem visits_succ : visits (t+1) d = visits t d + returns (t+1) d := by
  induction t generalizing d with
  | zero => rfl
  | succ n ih =>
    rw [visits,returns]
    conv_rhs => lhs; rw [visits]
    unfold avg
    simp only [ih]
    ring

theorem visits_mono {a b : ℕ} (h : a ≤ b) : visits a d ≤ visits b d := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [visits_succ]
    exact le_add_of_le_of_nonneg ih (returns_nonneg _ _)

theorem congr_visits : ∀ n (p q : Point), (∀ a b, p a-p b = q a-q b) → visits n p = visits n q := by
  intro n
  induction n with
  | zero =>
    intro p q h
    have : Zero p ↔ Zero q := iff_of_eq (propext (by
      unfold Zero
      exact forall_congr' fun a => forall_congr' fun b => by have := h a b; omega))
    simp [visits,atZero,this]
  | succ n ih =>
    intro p q h
    have : Zero p ↔ Zero q := by
      unfold Zero
      exact forall_congr' fun a => forall_congr' fun b => by have := h a b; omega
    simp only [visits,atZero,this]
    apply congrArg (fun x : ℝ => (if Zero q then (1 : ℝ) else 0) + x)
    apply avg_congr
    intro c
    apply ih
    intro a b
    unfold Incr
    have := h a b
    omega

theorem at_zero {d : Point} (e : Zero d) : visits t d = visits t 0 := by
  exact congr_visits t d 0 fun a b => by simp [e a b]

theorem chance_nonneg : 0 ≤ chance t d := by
  induction t generalizing d with
  | zero => simp only [chance,atZero];split <;> norm_num
  | succ n ih =>
    rw [chance]
    split
    · norm_num
    · exact avg_nonneg fun _ => ih _

theorem chance_le_one : chance t d ≤ 1 := by
  induction t generalizing d with
  | zero => simp only [chance,atZero];split <;> norm_num
  | succ n ih =>
    rw [chance]
    split
    · exact le_rfl
    · simpa using avg_mono (g := fun _ => 1) (f := fun c => chance n (Incr d c)) fun c => ih _

theorem zero_le_start : 1 ≤ visits t 0 := by
  have h : Zero 0 := fun _ _ => rfl
  simpa [visits,atZero,h] using (visits_mono 0 (Nat.zero_le t))

theorem first_hit : visits t d ≤ chance t d * visits t 0 := by
  induction t generalizing d with
  | zero => rw [chance,visits];exact le_mul_of_one_le_right (returns_nonneg 0 d) (zero_le_start _)
  | succ n ih =>
    by_cases h : Zero d
    · rw [at_zero _ h,chance,ite_eq_left h,one_mul]
    rw [visits,atZero,ite_eq_right h,zero_add,chance,ite_eq_right h]
    refine le_trans (avg_mono (g := fun c => chance n (Incr d c) * visits (n+1) 0) ?_) ?_
    · intro c
      exact (ih _).trans (mul_le_mul_of_nonneg_left (visits_mono 0 (Nat.le_succ n))
        (chance_nonneg _ _))
    · unfold avg
      exact le_of_eq (by ring)

theorem visits_bound : visits t d ≤ visits t 0 := by
  exact (first_hit t d).trans (mul_le_of_le_one_left
    (by linarith [zero_le_start t]) (chance_le_one t d))

end
end Triad.Walk
