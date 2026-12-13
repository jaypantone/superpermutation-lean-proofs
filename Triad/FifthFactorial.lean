import Triad.AllTracks

/-! The new upper bound, written without project-specific definitions. -/
namespace Barrier

/-- There is a single constant C, independent of n, such that for
every sufficiently large n one finite word on n symbols contains all
permutations as contiguous factors and has the stated length bound. -/
theorem fifth_factorial_upper :
    ∃ C N : ℕ, ∀ n : ℕ, N ≤ n → ∃ w : List (Fin n),
      (∀ p : List (Fin n), p.length=n → p.Nodup →
        ∃ u v : List (Fin n), w=u++p++v) ∧
      w.length ≤ n.factorial+(n-1).factorial+(n-2).factorial+
        2*(n-4).factorial+C*(n-5).factorial := by
  obtain ⟨C,N,h⟩ := Lift.Growth.upper_word
  refine ⟨C,N,fun n v => ?_⟩
  obtain ⟨w,q,t⟩ := h n v
  refine ⟨w,fun p a b => ?_,t⟩
  obtain ⟨u,z,e⟩ := q p ⟨a,b⟩
  exact ⟨u,z,e.symm⟩

end Barrier

