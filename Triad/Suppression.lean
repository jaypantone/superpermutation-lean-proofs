import Triad.Independent
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! Condition on all residues, then expose the other parameters.
The rejection event at a track may use the entire residue vector.
Only its bound has to depend on a single residue. -/
namespace Barrier.Lottery
noncomputable section
open Finset
open scoped Classical
variable {A B : ℕ→Type} {k n : ℕ} {q : ℝ}

structure Suppress (p : (i : ℕ) → Lottery (A i)) (r : (i : ℕ) → Lottery (B i))
    (n : ℕ) (q : ℝ) (block : (i : ℕ) → ((j : ℕ) → A j) → B i → Prop) where
  factor : (i : ℕ) → A i → ℝ
  cap : ∀ i<n, ∀ x, (r i).prob (block i x) ≤ factor i (x i)
  mean : ∀ i<n, (p i).avg (factor i) ≤ q

variable {p : (i : ℕ) → Lottery (A i)} {r : (i : ℕ) → Lottery (B i)}
  {block : (i : ℕ) → ((j : ℕ) → A j) → B i → Prop}

namespace Suppress
variable (h : Suppress p r n q block)

theorem positive (l : k<n) (t : A k) : 0≤h.factor k t := by
  let x := Function.update (fun i => defaultOf (p i)) k t
  have e := ((r k).prob_pos (block k x)).trans (h.cap _ l x)
  simpa [x] using e

theorem bound (l : k≤n) : (∏ i∈range k, (p i).avg (h.factor i))≤q^k := by
  calc
    _ ≤ ∏ _∈range k, q := prod_le_prod₀
      (fun i m => (p i).nonneg (h.positive ((mem_range.mp m).trans_le l)))
      (fun i m => h.mean _ ((mem_range.mp m).trans_le l))
    _ = _ := by simp

theorem fixed (l : k≤n) (x : (j : ℕ) → A j) :
    (∏ i∈range k, (r i).prob (block i x)) ≤ ∏ i∈range k, h.factor i (x i) :=
  prod_le_prod₀ (fun i _ => (r i).prob_pos _) (fun i m => h.cap i ((mem_range.mp m).trans_le l) _)

include h
theorem none (l : k≤n) {P : ((i : ℕ) → A i) → ((i : ℕ) → B i) → Prop}
    (test : ∀ x y, P x y → ∀ i∈range k, block i x (y i)) :
    (draws p n).avg (fun x => (draws r n).prob (P x)) ≤ q^k := by
  refine le_trans ?_ (h.bound l)
  rw [← product p h.factor l]
  apply mono
  intro x
  refine le_trans ((draws r n).prob_mono (test x)) ?_
  simp only [prob,every_flag]
  rw [product r (fun i t => flag (block i x t)) l]
  exact h.fixed l x

theorem chosen (l : k<n) {P : ((i : ℕ) → A i) → ((i : ℕ) → B i) → Prop}
    (T : A k → B k → Prop)
    (test : ∀ x y, P x y → (∀ i∈range k, block i x (y i)) ∧ T (x k) (y k)) :
    (draws p n).avg (fun x => (draws r n).prob (P x)) ≤
      q^k*(p k).avg (fun u => (r k).prob (T u)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.bound l.le) ((p k).nonneg
    (fun u => (r k).prob_pos (T u))))
  rw [← together p h.factor (fun u => (r k).prob (T u)) l]
  apply mono
  intro x
  refine le_trans ((draws r n).prob_mono (test x)) ?_
  simp only [prob,flag_and,every_flag]
  rw [together r (fun i t => flag (block i x t)) (fun v => flag (T (x k) v)) l]
  exact mul_le_mul_of_nonneg_right (h.fixed l.le x) ((r k).prob_pos _)

end Suppress
end
end Barrier.Lottery

