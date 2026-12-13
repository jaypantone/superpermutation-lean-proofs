import Triad.Availability

/-! A batch of q² raw sites succeeds with probability at least 1/2.
Repeat r times on disjoint batches, using integer inequalities throughout. -/
namespace Triad
noncomputable section
open Classical Finset

theorem double (v : ℕ) : 2 * v^(v+1) ≤ (v+1)^(v+1) := by
  have a (j : ℕ) : (v+j) * v^j ≤ v * (v+1)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.add_succ,pow_succ,pow_succ,Nat.succ_mul,Nat.mul_succ ((v+1)^j)]
      rw [Nat.mul_add _ _ ((v+1)^j),← mul_assoc,← mul_assoc]
      exact add_le_add (Nat.mul_le_mul_right v ih)
        ((mul_comm _ _).le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ v) j)))
  calc
    _ = (v+v) * v^v := by rw [pow_succ,← two_mul]; ac_rfl
    _ ≤ v * (v+1)^v := a _
    _ ≤ (v+1)^(v+1) := by rw [pow_succ',Nat.succ_mul];exact Nat.le_add_right _ _

theorem many_double (q r : ℕ) (hq : 0 < q) :
    2^r * (q-1)^(q*r) ≤ q^(q*r) := by
  rw [pow_mul,pow_mul,← mul_pow]
  apply Nat.pow_le_pow_left
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  exact double _

namespace Board
variable {α : Type*} [Fintype α] {s M t : ℕ} (T : Board α s M)

theorem shortage_repeat (h : T.Separate) (r : ℕ) (enough : t * (3^s*3^s*r) ≤ M) :
    (T.missing t).card * 2^r ≤
      (s * 3^s * t) * Fintype.card (α → Tag s) := by
  obtain ⟨B⟩ := Batches.exists_of_le enough
  let q := 3^s * 3^s
  have hq : 0 < q-1 ∨ q = 1 := by
    have a : 0 < q := by unfold q; positivity
    omega
  rcases hq with hq|hq
  · apply Nat.le_of_mul_le_mul_right _ (pow_pos hq (q*r))
    rw [mul_assoc _ (2^r),mul_assoc _ (Fintype.card _)]
    exact (Nat.mul_le_mul_left _ (many_double q r (by omega))).trans (T.shortage h B)
  · have e : s = 0 := by
      by_contra ne
      have u : 3 ≤ 3^s := Nat.le_self_pow ne _
      have := Nat.mul_le_mul u u
      unfold q at hq
      omega
    subst s
    have u : T.missing t = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun _ hf => (mem_filter.mp hf).2 fun b => Fin.elim0 b.level
    rw [u];simp

end Board
end
end Triad

