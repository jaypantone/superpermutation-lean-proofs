import Triad.Walk

namespace Triad.Walk
noncomputable section
variable (t : ℕ) (d : Point)

theorem avg_gap (f : Color → ℝ) (u : ℝ) (h : ∀ c, f c ≤ u) (c : Color) :
    u - f c ≤ 3 * (u - avg f) := by
  unfold avg
  have cases : ∀ a : Color, a=0 ∨ a=1 ∨ a=2 := by decide
  rcases cases c with rfl|rfl|rfl <;> linarith [h 0,h 1,h 2]

theorem step_gap (c : Color) :
    visits t 0 - visits t (Incr d c) ≤ 3*(visits t 0 - visits t d + 1) := by
  have u := avg_gap (fun a => visits t (Incr d a)) (visits t 0)
    (fun _ => visits_bound _ _) c
  have h := visits_mono d (Nat.le_succ t)
  rw [visits] at h
  have h' : atZero d ≤ 1 := by
    unfold atZero
    split <;> norm_num
  linarith

theorem other (c : Color) : ∀ a, Incr (Incr 0 (up c)) (down c) a + bit c a = 1 := by
  decide +revert

theorem near_origin (c : Color) :
    visits t 0 - visits t (fun a => -bit c a) ≤ 12 := by
  have e : visits t (Incr (Incr 0 (up c)) (down c)) = visits t (fun a => -bit c a) := by
    apply congr_visits
    intro a b
    have u := other c a
    have v := other c b
    omega
  rw [← e]
  linarith [step_gap t 0 (up c),step_gap t (Incr 0 (up c)) (down c)]

theorem misses (c : Color) :
    (1 - chance t (fun a => -bit c a)) * visits t 0 ≤ 12 := by
  linarith [first_hit t (fun a => -bit c a), near_origin t c]
end
end Triad.Walk
