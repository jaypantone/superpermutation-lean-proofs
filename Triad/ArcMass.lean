import Triad.Arcs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A potential for the omitted arcs. The gap of a departing turn
has two residents, so every projected insertion in it is visited.
Charge one full circumference only at the wrap. -/
namespace Barrier.Circle
noncomputable section
open Finset
open scoped Classical
def toll (entry exit : ℕ) := if exit < entry then 1 else 0

theorem potential (a b : ℕ) (z : Position) (h : z.gap=b → z.left ≤ 2) :
    (if Visits a b z then 0 else 1)+(if z.gap<a then 1 else 0) ≤
    (if z.gap<b then 1 else 0)+toll a b := by
  unfold Visits BeforeEq toll
  split_ifs <;> simp only at * <;> omega

variable {ι : Type*} (W : Finset ι) (p : ι → Position) (w : ι → ℕ)

def before (s : ℕ) := ∑ i ∈ W, if (p i).gap < s then w i else 0
def loss (a b : ℕ) := ∑ i ∈ W, if Visits a b (p i) then 0 else w i

theorem step_loss (a b : ℕ) (h : ∀ i ∈ W, (p i).gap=b → (p i).left ≤ 2) :
    loss W p w a b + before W p w a ≤ before W p w b + toll a b * ∑ i ∈ W, w i := by
  unfold loss before
  rw [Finset.mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i l
  have k := Nat.mul_le_mul_right (w i) (potential a b (p i) (h i l))
  simpa only [Nat.add_mul,ite_mul,Nat.zero_mul,Nat.one_mul] using k

variable (g : ℕ → ℕ)
def omitted (n : ℕ) := ∑ j ∈ range n, loss W p w (g j) (g (j+1))
def wraps (n : ℕ) := ∑ j ∈ range n, toll (g j) (g (j+1))

theorem chain (n : ℕ) (h : ∀ j<n, ∀ i ∈ W, (p i).gap=g (j+1) → (p i).left ≤ 2) :
    omitted W p w g n + before W p w (g 0) ≤
      before W p w (g n) + wraps g n * ∑ i ∈ W, w i := by
  induction n with
  | zero => simp [omitted,wraps]
  | succ n ih =>
    have l := step_loss W p w (g n) (g (n+1)) (h _ (Nat.lt_succ_self _))
    specialize ih (fun j b => h j (by omega))
    unfold omitted wraps at *
    rw [sum_range_succ,sum_range_succ (fun j => toll (g j) (g (j+1))),Nat.add_mul]
    omega

theorem cyclic (n : ℕ) (loop : g n=g 0)
    (h : ∀ j<n, ∀ i ∈ W, (p i).gap=g (j+1) → (p i).left ≤ 2) :
    omitted W p w g n ≤ wraps g n * ∑ i ∈ W, w i := by
  have z := chain W p w g n h
  rw [loop] at z
  omega

theorem open_chain (n : ℕ) (h : ∀ j<n, ∀ i ∈ W, (p i).gap=g (j+1) → (p i).left ≤ 2) :
    omitted W p w g n ≤ (wraps g n+1) * ∑ i ∈ W, w i := by
  have z := chain W p w g n h
  have e : before W p w (g n) ≤ ∑ i ∈ W, w i := by
    apply sum_le_sum
    intros
    split <;> omega
  rw [Nat.succ_mul]
  omega
end
end Barrier.Circle

