import Triad.Shortfall

namespace Triad.Board
noncomputable section
open Classical Finset
variable {α : Type*} [Fintype α] {s M t : ℕ} (T : Board α s M)

def viable (t : ℕ) (f : α → Tag s) : Prop :=
  Ample t (T.qualified f) ∧
  (∃ a, (T.allocate t (T.qualified f)).emits f a) ∧
  (∃ a, (T.allocate t (T.qualified f)).receives f a)

def denied (t : ℕ) : Finset (α → Tag s) :=
  univ.filter fun f => ¬ T.viable t f

theorem raw_bound (h : T.Separate) (K r : ℕ)
    (enough : t * (3^s*3^s*r) ≤ M)
    (size : ∀ c, (missed t c).card * 3^K < 3^t) :
    (T.denied t).card * (3^s)^K * 2^r ≤
      (s * 3^s * t * (3^s)^K + 2^r) * Fintype.card (α → Tag s) := by
  let G : Finset (α → Tag s) := univ.filter fun f => Ample t (T.qualified f)
  let D := G.filter fun f => ¬ ∃ a, (T.allocate t (T.qualified f)).emits f a
  have e : ∀ f, f ∈ G ↔ T.qualified f ∈ {q | Ample t q} := by simp [G]
  have W' := T.class_bound h {q | Ample t q} (fun _ x => x) G e K size
  have W : D.card * (3^s)^K ≤ G.card := by
    convert W' using 3
    all_goals
      dsimp only [D]
      congr 4
  have cov : T.denied t ⊆ T.missing t ∪ D := by
    intro f hf
    have n := (mem_filter.mp hf).2
    by_cases u : Ample t (T.qualified f)
    · refine mem_union_right _ ?_
      dsimp only [D]
      rw [mem_filter]
      refine ⟨(e f).mpr u,?_⟩
      intro e
      apply n
      exact ⟨u,e,Classical.byContradiction fun z => same_exception.mpr z e⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,u⟩)
  have b := (card_le_card cov).trans (card_union_le _ _)
  apply le_trans (Nat.mul_le_mul_right (2^r) (Nat.mul_le_mul_right ((3^s)^K) b))
  rw [add_mul,add_mul,add_mul]
  apply add_le_add
  · exact (by
      simpa only [mul_comm,mul_assoc,mul_left_comm] using
        Nat.mul_le_mul_right ((3^s)^K) (T.shortage_repeat h r enough))
  · rw [mul_comm (2^r)]
    exact Nat.mul_le_mul_right _ (W.trans (card_le_univ _))

end
end Triad.Board
