import Wave.Construction
import Wave.Error

namespace Sweep

/-- The exponent tends to one third. Natural log and base-two Nat.log
are used in the envelope and the threshold respectively. -/
theorem effective_upper (n : ℕ) (hn : 50466870 ≤ Nat.log 2 n) :
    ∃ w : List (Fin n), SuperpermutationBounds.Covers w ∧
      (w.length:ℝ) ≤ (n.factorial:ℝ) + (n-1).factorial + (n-2).factorial +
        (2 + Wave.error n)*(n-4).factorial := by
  obtain ⟨p,hp,ev,lo,hi⟩ := Wave.bracket n hn
  letI : Wave.Plan := ⟨p,hp⟩
  obtain ⟨w,cover,bound⟩ := precision_bound ev lo hi
  have c := Wave.coefficient lo hi
  refine ⟨w,cover,bound.trans ?_⟩
  unfold Round4.Rate.baseline
  gcongr

end Sweep
