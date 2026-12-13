import AlmanacDefs
import Triad.Universal

/-! Connect the uniform upper bound to the ordinary superpermutation
predicate used by the Superpermutation Almanac. -/
namespace Barrier

/-- The excess over n! + (n-1)! + (n-2)! + 2(n-4)! is at most
a fixed multiple of (n-5)! for every n ≥ 5. -/
def FifthBound : Prop :=
  ∀ n : Nat, 5 ≤ n →
    ∃ w : Almanac.Word n, Almanac.IsSuperpermutation n w ∧
      w.length ≤ Almanac.fact n + Almanac.fact (n-1) + Almanac.fact (n-2) +
        2 * Almanac.fact (n-4) + multiplier * Almanac.fact (n-5)

theorem judge_fact (k : Nat) : Almanac.fact k = k.factorial := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Almanac.fact, Nat.factorial, ih]

theorem almanac_result : FifthBound := by
  intro n e
  obtain ⟨w,p,u⟩ := explicit_upper e
  simp only [judge_fact]
  refine ⟨w,fun x a b => ?_,u⟩
  obtain ⟨s,t,f⟩ := p x b a
  exact ⟨s,t,f.symm⟩

end Barrier

