import Triad.Probability
import Triad.Green

/-! Balanced suffix matching, with an explicit finite failure estimate.
The condition that a right endpoint chose an earlier site is measured even
if the left state would otherwise have been left unmatched. -/
namespace Triad
noncomputable section
open Classical Walk

def missed (t : ℕ) (c : Color) : Finset (Tape t) :=
  Finset.univ.filter (fun w => ¬ ∃ i, Left w c i)

theorem missed_iff {t : ℕ} {w : Tape t} {c : Color} :
    w ∈ missed t c ↔ ¬ ∃ i, Left w c i := by
  simp [missed]

theorem missed_reverse {t : ℕ} {w : Tape t} {c : Color} :
    w ∈ missed t c ↔ ¬ ∃ i, Right w c i := by
  rw [missed_iff,left_exists,right_exists]

theorem missed_card (t : ℕ) (c : Color) :
    ((missed t c).card:ℝ) =
      (1 - chance t (fun a => -bit c a)) * (3:ℝ)^t := by
  let d := fun a => -bit c a
  have eq (w : Tape t) : (if ¬ ∃ i, Left w c i then (1:ℝ) else 0) = 1 - score w d := by
    simp only [score,d,hit_iff,left_exists]
    by_cases e : ∃ i, Hit w c i <;> simp [e]
  calc
    _ = ∑ w : Tape t, (if ¬ ∃ i, Left w c i then (1:ℝ) else 0) := by
      rw [← Finset.sum_filter];simp [missed]
    _ = ∑ w : Tape t, (1-score w d) := Finset.sum_congr rfl (fun w _ => eq w)
    _ = _ := by
      rw [Finset.sum_sub_distrib,score_sum]
      have h : ∑ _w : Tape t, (1:ℝ) = 3^t := by simp [Tape,Color]
      rw [h]
      unfold d
      ring

/-- For t ≥ 3·2^m at most a fraction 120/m of ternary words
fail to supply a site, for any given mobile color. -/
theorem failure_bound (t m : ℕ) (h : 3*2^m ≤ t) (c : Color) :
    (missed t c).card * m ≤ 120 * 3^t := by
  have u : ((missed t c).card:ℝ) * m ≤ 120 * (3:ℝ)^t := by
    rw [missed_card,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (chance_bound t m h c) (by positivity)
  exact_mod_cast u

theorem as_small_as (K : ℕ) :
    ∃ t, 0 < t ∧ ∀ c : Color, (missed t c).card * (3^K) < 3^t := by
  let m := 120*3^K+1
  let t := 3*2^m
  refine ⟨t, by unfold t; positivity,fun c => ?_⟩
  have a := failure_bound t m le_rfl c
  by_contra! he
  have pos : 0 < (missed t c).card := by
    by_contra! bad
    rw [Nat.le_zero.mp bad,zero_mul] at he
    exact (show 0 < 3^t by positivity).not_ge he
  unfold m at a
  nlinarith

theorem no_block {t : ℕ} {w v : Tape t} {c : Color} {i l : Fin t}
    (e : Switch w v c i) (b : Right v (up c) l) (lt : l.val < i.val) :
    ∃ j, Left w c j ∧ j.val < i.val := by
  obtain ⟨he,ha⟩ := e.earlier b lt
  obtain ⟨j,a⟩ := left_exists.mpr he
  exact ⟨j,a,ha _ a⟩

end
end Triad

#print axioms Triad.left_exists
#print axioms Triad.right_exists
#print axioms Triad.Left.unique
#print axioms Triad.Right.unique
#print axioms Triad.Switch.chosen
#print axioms Triad.no_block
#print axioms Triad.missed_reverse
#print axioms Triad.failure_bound
#print axioms Triad.as_small_as
