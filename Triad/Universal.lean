import Triad.ExplicitWord
import Triad.Minimum

/-! An explicit pair of inequalities for the least length. -/
namespace Barrier
noncomputable section
open SuperpermutationBounds

/-- The deliberately loose multiplier covers the finite initial
range of alphabet sizes as well. -/
noncomputable def factor (D : ℕ) : ℕ := 3^(3^(D+30:ℕ):ℕ)
noncomputable def multiplier : ℕ := factor 10000000000000000

theorem with_factor {D n : ℕ} (d : 10000000000000000≤D) (h : 5≤n) :
    ∃ w : List (Fin n), Covers w ∧ w.length≤centre n+factor D*(n-5).factorial := by
  obtain ⟨w,v,r⟩ := Effective.quantitative d h
  refine ⟨w,fun p q t => ?_,r⟩
  obtain ⟨a,b,e⟩ := v p ⟨q,t⟩
  exact ⟨a,b,e.symm⟩

theorem explicit_upper {n : ℕ} (h : 5≤n) :
    ∃ w : List (Fin n), Covers w ∧ w.length≤centre n+multiplier*(n-5).factorial :=
  with_factor (D:=10000000000000000) le_rfl h

theorem explicit_sandwich {n : ℕ} (h : 7≤n) :
    centre n≤shortest n+2*(n-5).factorial ∧
      shortest n≤centre n+multiplier*(n-5).factorial := by
  obtain ⟨w,m,l⟩ := explicit_upper (n:=n) (by omega)
  obtain ⟨⟨v,u,r⟩,t⟩ := shortest_spec (w:=w) m
  exact ⟨r ▸ fifth_factorial_lower h v u,t.trans l⟩

end
end Barrier

