import Radius.Change
import Round4.LocalHits

/-! To condition on a minor, keep all but its columns fixed. Delete the
fixed private sites, then insert just as many bare cuts. The transformed
rank increases strictly on the remaining positions and always lies in
the original interval. -/
namespace Radius
open Finset Round4.Catalogue Round4.GuardPatterns Round4.GuardSampling Round4.AffineBlocks
open Round4.RendererRanks
variable {S : Type} [Fintype S] {d n M : ℕ} [NeZero M]

def placedRank (q : Shape (d+1) M) (t : ZMod M) (U : Finset (Fin (d+2)))
    (Y : Finset (Fin M)) (x : Fin M) : ℕ :=
  ((Iio x)\Y).card + (U.filter fun i => (((q i).val:ZMod M)+t).val<x.val).card

omit [NeZero M] in
theorem placed_lt {q : Shape (d+1) M} {t : ZMod M} {U : Finset (Fin (d+2))}
    {Y : Finset (Fin M)} (cards : Y.card=U.card)
    {x : Fin M} (free : x∉Y) : placedRank q t U Y x < M := by
  have inside : (Iio x)\Y ⊂ univ\Y := by
    refine ⟨sdiff_subset_sdiff (subset_univ _) (Subset.refl _),fun bad => ?_⟩
    have h := bad (mem_sdiff.mpr ⟨mem_univ x,free⟩)
    exact (lt_irrefl x) (mem_Iio.mp (mem_sdiff.mp h).1)
  have count := card_lt_card inside
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at count
  exact (Nat.add_le_add_left (card_filter_le ..) _).trans_lt (by omega)

omit [NeZero M] in
theorem placed_strict (q : Shape (d+1) M) (t : ZMod M) (U : Finset (Fin (d+2))) (Y : Finset (Fin M))
    {x y : Fin M} (free : x∉Y) (lt : x<y) : placedRank q t U Y x < placedRank q t U Y y := by
  have inside : (Iio x)\Y ⊂ (Iio y)\Y := by
    refine ⟨sdiff_subset_sdiff (Iio_subset_Iio lt.le) (Subset.refl _),fun bad => ?_⟩
    have h := bad (mem_sdiff.mpr ⟨mem_Iio.mpr lt,free⟩)
    exact (lt_irrefl x) (mem_Iio.mp (mem_sdiff.mp h).1)
  apply Nat.add_lt_add_of_lt_of_le (card_lt_card inside)
  apply card_le_card
  exact fun _ hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,lt_trans (mem_filter.mp hi).2 lt⟩

theorem placed_inj (q : Shape (d+1) M) (t : ZMod M) {U : Finset (Fin (d+2))}
    {Y : Finset (Fin M)} (cards : Y.card=U.card)
    {x y : Fin M} (fx : x∉Y) (fy : y∉Y)
    (eq : (placedRank q t U Y x:ZMod M)=placedRank q t U Y y) : x=y := by
  have e := congrArg ZMod.val eq
  rw [ZMod.val_natCast_of_lt (placed_lt cards fx),ZMod.val_natCast_of_lt (placed_lt cards fy)] at e
  exact le_antisymm (le_of_not_gt fun lt => (placed_strict q t U Y fy lt).ne e.symm)
    (le_of_not_gt fun lt => (placed_strict q t U Y fx lt).ne e)

omit [NeZero M] in
private theorem rank_eq (q : Shape (d+1) M) (t : ZMod M) (U : Finset (Fin (d+2))) (Y : Finset (Fin M))
    (x : Fin M) :
    (placedRank q t U Y x:ℤ) = (x.val:ℤ)-(Y.filter (·<x)).card+
      (U.filter fun i => (((q i).val:ZMod M)+t).val<x.val).card := by
  have eq : Iio x ∩ Y = Y.filter (·<x) := by ext; simp [and_comm]
  have h := card_sdiff_add_card_inter (Iio x) Y
  rw [eq,Fin.card_Iio] at h
  unfold placedRank; omega

omit [NeZero M] in
theorem rank_close (q : Shape (d+1) M) (t : ZMod M) (U : Finset (Fin (d+2)))
    (y : Fin (d+2) → Fin M) (j : Fin (d+2)) (x : Fin M) (amount : (Uᶜ).card≤n) :
    |reference q t j (univ.image y) x - placedRank q t U (U.image y) x| ≤ (n:ℤ)+1 := by
  rw [rank_eq,reference]
  have less := card_le_card (filter_subset_filter (·<x) (image_mono y (subset_univ U) : U.image y⊆univ.image y))
  have more : ((univ.image y).filter (·<x)).card ≤ ((U.image y).filter (·<x)).card+n := by
    have sub : (univ.image y).filter (·<x)⊆(U.image y).filter (·<x)∪(Uᶜ).image y := by
      intro v hv; obtain ⟨mem,lt⟩ := mem_filter.mp hv; obtain ⟨i,_,rfl⟩ := mem_image.mp mem
      by_cases s : i∈U
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_image_of_mem _ s,lt⟩)
      exact mem_union_right _ (mem_image_of_mem _ (mem_compl.mpr s))
    exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left (card_image_le.trans amount) _))
  have low : (U.filter (fun i => (((q i).val:ZMod M)+t).val<x.val)).card ≤ (univ.filter (fun i => (((q i).val:ZMod M)+t).val<x.val ∧ i≠j)).card+1 := by
    apply le_trans _ (card_insert_le j _)
    apply card_le_card
    exact fun i hi => mem_insert.mpr (or_iff_not_imp_left.mpr fun ne =>
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2,ne⟩)
  have high : (univ.filter (fun i => (((q i).val:ZMod M)+t).val<x.val ∧ i≠j)).card ≤ (U.filter (fun i => (((q i).val:ZMod M)+t).val<x.val)).card+n := by
    have sub : univ.filter (fun i => (((q i).val:ZMod M)+t).val<x.val ∧ i≠j) ⊆ U.filter (fun i => (((q i).val:ZMod M)+t).val<x.val) ∪ Uᶜ := by
      intro i hi
      by_cases s : i∈U
      · exact mem_union_left _ (mem_filter.mpr ⟨s,(mem_filter.mp hi).2.1⟩)
      exact mem_union_right _ (mem_compl.mpr s)
    exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left amount _))
  rw [abs_le]; omega

end Radius
