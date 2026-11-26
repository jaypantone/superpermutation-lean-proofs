import Round4.VirtualCircle

namespace Round4.PeriodicRepair
variable {k M : Nat}

/-- A proper sweep has one interior break, with gap zero reserved for a
constant vector. The direction says which side of the break has moved. -/
def raised (gap : Fin k) (descending : Bool) (i : Fin k) : Bool :=
  decide (gap.val ≠ 0 ∧ (if descending then gap.val ≤ i.val else i.val < gap.val))

def before (i : Fin k) : Fin k :=
  ⟨if i.val=0 then k-1 else i.val-1,by have := i.isLt; split <;> omega⟩

theorem before_injective : Function.Injective (@before k) := by
  intro i j e; have h := congrArg Fin.val e; apply Fin.ext
  dsimp only [before] at h; split_ifs at h <;> omega

private theorem jump (g i : Fin k) (dir : Bool) :
    raised g dir (before i)≠raised g dir i ↔ g.val≠0 ∧ (i.val=0 ∨ i=g) := by
  have gi := g.isLt; have ii := i.isLt
  by_cases z : g.val=0
  · simp [raised,z]
  · cases dir <;> simp only [raised,before,Bool.false_eq_true,ite_true,ite_false,Fin.ext_iff,ne_eq,
        z,not_false_eq_true,true_and,decide_eq_decide]
    all_goals split_ifs <;> omega

/-- An interior gap is determined by the height vector. If one slot is
unobserved, two distinct inferred gaps must be precisely its two sides.
The argument also covers comparisons with a constant vector at the seam. -/
theorem gaps_at_missing_slot {g g' j : Fin k} (a b : Bool) {x y : ZMod M} (nontrivial : (0:ZMod M)≠1)
    (height : ∀ i, i≠j → x+(raised g a i).toNat=y+(raised g' b i).toNat) :
    g=g' ∨ (g=j ∧ before g'=j) ∨ (before g=j ∧ g'=j) := by
  have bits (c d : Bool) (z : ZMod M) : z+c.toNat=z+d.toNat ↔ c=d := by
    cases c <;> cases d <;> simp_all [eq_comm]
  have persists (i : Fin k) (left : before i≠j) (right : i≠j) :
      (g.val≠0 ∧ (i.val=0 ∨ i=g)) ↔ (g'.val≠0 ∧ (i.val=0 ∨ i=g')) := by
    rw [← jump g i a,← jump g' i b]; simp only [ne_eq]
    rw [← bits (raised g a (before i)) (raised g a i) x,← bits (raised g' b (before i)) (raised g' b i) y,height _ left,height _ right]
  by_cases same : g=g'
  · exact Or.inl same
  have endpoints (i : Fin k) (different : ¬((g.val≠0 ∧ (i.val=0 ∨ i=g)) ↔
        (g'.val≠0 ∧ (i.val=0 ∨ i=g')))) : i=j ∨ before i=j := by
    by_contra! h; exact different (persists i h.2 h.1)
  have atG : g=j ∨ before g=j := by
    apply endpoints
    by_cases z : g.val=0
    · have ne : g'.val≠0 := fun h => same (Fin.ext (z.trans h.symm))
      simp [z,ne]
    · simp [z,same]
  have atG' : g'=j ∨ before g'=j := by
    apply endpoints
    by_cases z : g'.val=0
    · have ne : g.val≠0 := fun h => same (Fin.ext (h.trans z.symm))
      simp [z,ne]
    · simp [z,Ne.symm same]
  rcases atG with e|e <;> rcases atG' with f|f
  · exact False.elim (same (e.trans f.symm))
  · exact Or.inr (Or.inl ⟨e,f⟩)
  · exact Or.inr (Or.inr ⟨e,f⟩)
  · exact False.elim (same (before_injective (e.trans f.symm)))

end Round4.PeriodicRepair

