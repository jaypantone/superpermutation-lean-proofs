import Round4.FrozenPhases
import Round4.ExceptionalErasure
import Round4.ExactPrefixes

namespace Round4.RendererRanks
open Finset Round4.Catalogue
variable {M d r h g : Nat} [NeZero M]
attribute [local instance 10] Classical.propDecidable

/-- Inserting one mobile shifts a suffix of the stationary ranks.
The cut is determined by the number of tracked names before the mobile;
it has at most one more value than the number of stationary names. -/
theorem threshold_code {I : Type} [Fintype I] (rank pos : I → Nat) (unique : Function.Injective rank)
    (order : ∀ i j, pos i≤pos j → rank i≤rank j) (gap : Nat) :
    ∃ cut : Fin (Fintype.card I+1), ∀ i, pos i<gap ↔
      (univ.filter (fun l => rank l<rank i)).card<cut.val := by
  classical
  let before := univ.filter (fun i => pos i<gap)
  have small : before.card≤Fintype.card I := by simpa using card_le_univ before
  refine ⟨⟨before.card,by omega⟩,fun i => ?_⟩
  have iff (j i) : pos j<pos i ↔ rank j<rank i := by
    refine ⟨fun lt => lt_of_le_of_ne (order j i lt.le) (fun eq => lt.ne (congrArg pos (unique eq))),?_⟩
    intro lt; by_contra! no; exact lt.not_ge (order i j no)
  by_cases early : pos i<gap
  · refine ⟨fun _ => card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩),fun _ => early⟩
    · intro j hj; exact mem_filter.mpr ⟨mem_univ _,((iff j i).mpr (mem_filter.mp hj).2).trans early⟩
    · intro eq
      have inB : i∈before := mem_filter.mpr ⟨mem_univ _,early⟩
      rw [← eq] at inB; exact (Nat.lt_irrefl _) (mem_filter.mp inB).2
  · have sub : before⊆univ.filter (fun l => rank l<rank i) := by
      intro j hj; exact mem_filter.mpr ⟨mem_univ _,(iff j i).mp ((mem_filter.mp hj).2.trans_le (by omega))⟩
    exact ⟨fun h => False.elim (early h),fun lt => False.elim (lt.not_ge (card_le_card sub))⟩

def observedSet {I : Type} [Fintype I] (M : Nat) (rank : I → Nat) (cut : Nat) : Finset (ZMod M) :=
  univ.image fun i => ((rank i+(if (univ.filter (fun l => rank l<rank i)).card<cut then 0 else 1):Nat):ZMod M)

/-- One exact-time list. The shape, guard placement, foreign mobile and
shared slot are fixed. The current frame may use *any* Boolean phases.
The foreign translation and proper sweep prefix may vary. -/
def SingleTime (q : Shape (d+1) M) (t : ZMod M) (j u : Fin (d+2)) (y : Fin (d+2) → Fin M)
    (v : Shape (d+1) M) : Prop :=
  ∃ (p : Fin (d+2) → Bool) (cut : Fin (d+3)) (s : Prefix (d+1)) (a : ZMod M),
    fullSites v s.mask a=observedSet M (frozenRank q t j u y p) cut.val

end Round4.RendererRanks
