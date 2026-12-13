import Triad.AllPairs

namespace Triad
noncomputable section
open Classical Finset
variable {α : Type*} [Fintype α] {s M t : ℕ}

/-- Use t q² r candidate positions per prefix. There is no conditioning
on which qualify, and the chosen block length t is uniform in s. -/
theorem rated_pairs (K : ℕ) :
    ∃ t, 0 < t ∧ ∀ {α : Type*} [Fintype α] {s M : ℕ} (T : Board α s M), T.Separate →
      ∀ r, t * (3^s*3^s*r) ≤ M → s * 3^s * t * (3^s)^K ≤ 2^r →
        (T.denied t).card * (3^s)^K ≤ 2 * Fintype.card (α → Tag s) := by
  obtain ⟨k,hk,e⟩ := as_small_as K
  refine ⟨k,hk,?_⟩
  intro α inst s M T h r enough b
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by decide : 0 < 2) r)
  have c := T.raw_bound h K r enough e
  apply c.trans
  rw [mul_right_comm 2,two_mul]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right b _)

end
end Triad

