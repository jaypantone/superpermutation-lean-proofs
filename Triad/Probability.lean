import Triad.Walk
import Triad.Exist
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card

namespace Triad.Walk
noncomputable section
open Classical

variable {t : ℕ}

def Reach (w : Tape t) (d : Point) : Prop :=
  ∃ i, i ≤ t ∧ Zero (fun a => d a + tally w i a)

theorem hit_iff (w : Tape t) (c : Color) :
    Reach w (fun a => -bit c a) ↔ ∃ i, Hit w c i := by
  constructor
  · rintro ⟨i,_,h⟩
    refine ⟨i,fun a b => ?_⟩
    have s := h a b
    dsimp at s
    omega
  · rintro ⟨i,h⟩
    refine ⟨i,h.lt.le,fun a b => ?_⟩
    have s := h a b
    dsimp
    omega

def join (x : Color) (w : Tape t) : Tape (t+1) :=
  Fin.snocEquiv (fun _ : Fin (t+1) => Color) (x,w)

theorem join_tally (x : Color) (w : Tape t) {i : ℕ} (hi : i ≤ t) (a : Color) :
    tally (join x w) i a = tally w i a + bit x a := by
  unfold tally
  rw [Fin.sum_univ_castSucc]
  simp [join,Fin.snocEquiv,hi]

theorem reach_zero (w : Tape t) (d : Point) (h : Zero d) : Reach w d := by
  refine ⟨t,le_rfl,fun a b => ?_⟩
  simp [tally_end w t le_rfl,h a b]

theorem reach_join (x : Color) (w : Tape t) (d : Point) (h : ¬Zero d) :
    Reach (join x w) d ↔ Reach w (Incr d x) := by
  have step (i : ℕ) (hi : i ≤ t) :
      (fun a => d a + tally (join x w) i a) = (fun a => Incr d x a + tally w i a) := by
    funext a
    rw [join_tally x w hi,Incr]
    omega
  constructor
  · rintro ⟨i,ht,e⟩
    by_cases hi : i ≤ t
    · exact ⟨i,hi,step i hi ▸ e⟩
    · have eq : i=t+1 := by omega
      subst i
      simp [tally_end (join x w) (t+1) le_rfl] at e
      exact False.elim (h e)
  · rintro ⟨i,hi,e⟩
    exact ⟨i,by omega, (step i hi).symm ▸ e⟩

theorem sum_colors (f : Color → ℝ) : ∑ c : Color, f c = (f 0+f 1+f 2) := by
  simp [Color, Fin.sum_univ_succ,add_assoc]

def score (w : Tape t) (d : Point) : ℝ := if Reach w d then 1 else 0

theorem score_sum (t : ℕ) (d : Point) :
    ∑ w : Tape t, score w d = (3:ℝ)^t * chance t d := by
  induction t generalizing d with
  | zero =>
    have e (w : Tape 0) : Reach w d ↔ Zero d := by
      refine ⟨?_,reach_zero w d⟩
      rintro ⟨i,hi,h⟩
      simpa [tally_end w i (Nat.zero_le _)] using h
    simp [score,e,chance,atZero]
  | succ t ih =>
    by_cases z : Zero d
    · simp [chance,z,score,fun w : Tape (t+1) => reach_zero w d z]
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (t+1) => Color))
        (fun w => score w d), Fintype.sum_prod_type]
    change ∑ x : Color, ∑ w : Tape t, score (join x w) d = _
    have eq (x : Color) (w : Tape t) :
        score (join x w) d = score w (Incr d x) := by simp [score,reach_join x w d z]
    simp_rw [eq,ih]
    rw [sum_colors,chance,ite_eq_right z,avg,pow_succ]
    ring

end
end Triad.Walk
