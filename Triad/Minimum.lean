import Triad.FifthFloor

/-! The endpoint estimate for the least actual word length. -/
namespace Barrier
open SuperpermutationBounds Filter Asymptotics
noncomputable section

def shortest (n : ℕ) : ℕ :=
  sInf {m | ∃ w : List (Fin n), Covers w ∧ w.length=m}

theorem shortest_spec {n : ℕ} {w : List (Fin n)} (h : Covers w) :
    (∃ v : List (Fin n), Covers v ∧ v.length=shortest n) ∧ shortest n≤w.length :=
  ⟨Nat.sInf_mem (s:={m | ∃ v : List (Fin n), Covers v ∧ v.length=m}) ⟨_,w,h,rfl⟩,
    Nat.sInf_le ⟨w,h,rfl⟩⟩

theorem sandwich :
    ∃ C N : ℕ, ∀ n ≥ N, centre n≤shortest n+2*(n-5).factorial ∧
      shortest n≤centre n+C*(n-5).factorial := by
  obtain ⟨C,N,h⟩ := fifth_factorial_upper
  refine ⟨C,max 7 N,fun n e => ?_⟩
  obtain ⟨w,m,l⟩ := h n (le_trans (le_max_right _ _) e)
  obtain ⟨⟨v,u,r⟩,t⟩ := shortest_spec (w:=w) m
  exact ⟨r ▸ fifth_factorial_lower (le_trans (le_max_left _ _) e) v u,t.trans l⟩

theorem absolute_error :
    ∃ C N : ℕ, ∀ n ≥ N, |(shortest n:ℝ)-(centre n:ℝ)|≤(C:ℝ)*(n-5).factorial := by
  obtain ⟨C,N,h⟩ := sandwich
  refine ⟨max 2 C,N,fun n e => abs_le.mpr ?_⟩
  obtain ⟨l,u⟩ := h n e
  have a := l.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (le_max_left 2 C)) _)
  have b := u.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (le_max_right 2 C)) _)
  have r : (centre n:ℝ)≤shortest n+((max 2 C:ℕ):ℝ)*(n-5).factorial := by exact_mod_cast a
  have s : (shortest n:ℝ)≤centre n+((max 2 C:ℕ):ℝ)*(n-5).factorial := by exact_mod_cast b
  constructor <;> linarith

/-- The shortest length differs from the four displayed terms by
at most a constant multiple of (n-5)! for all sufficiently large n. -/
theorem fifth_factorial :
    (fun n : ℕ => (shortest n:ℝ) -
      ((n.factorial:ℝ)+(n-1).factorial+(n-2).factorial+2*(n-4).factorial))
      =O[atTop] (fun n : ℕ => ((n-5).factorial:ℝ)) := by
  obtain ⟨C,N,h⟩ := absolute_error
  refine IsBigO.of_bound (C:ℝ) (eventually_atTop.mpr ⟨N,fun n e => ?_⟩)
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have y := h n e
  unfold centre at y
  push_cast at y
  exact y

end
end Barrier

