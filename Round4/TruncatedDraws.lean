import Round4.IndependentPairLoss

namespace Round4.Catalogue
open Finset
variable {M d : Nat} [NeZero M]

theorem mem_truncated {J : Nat} (hJ : J ≤ M) (x : ZMod M) :
    x ∈ truncatedSites M J ↔ x.val < J := by
  constructor
  · intro h; obtain ⟨n,hn,rfl⟩ := mem_image.mp h
    have lt := mem_range.mp hn
    simpa [ZMod.val_natCast_of_lt (lt.trans_le hJ)] using lt
  · intro lt; exact mem_image.mpr ⟨x.val,mem_range.mpr lt,ZMod.natCast_zmod_val x⟩

omit [NeZero M] in
theorem truncated_card (J : Nat) (hJ : J ≤ M) : (truncatedSites M J).card = J := by
  rw [truncatedSites,card_image_of_injOn,card_range]
  intro a ha b hb e; have eq := congrArg ZMod.val e
  simpa [ZMod.val_natCast_of_lt ((mem_range.mp ha).trans_le hJ),
    ZMod.val_natCast_of_lt ((mem_range.mp hb).trans_le hJ)] using eq

omit [NeZero M] in
def truncatedDraws (M J d : Nat) : Finset (Fin d → ZMod M) :=
  Fintype.piFinset fun _ => truncatedSites M J

omit [NeZero M] in
theorem truncated_draws_card (J : Nat) (hJ : J ≤ M) :
    (truncatedDraws M J d).card = J^d := by
  simp [truncatedDraws,Fintype.card_piFinset,truncated_card J hJ]

omit [NeZero M] in
/-- Revealing all but one coordinate bounds the mass of every forbidden set
for the dependent negative sum by its cardinality times the other choices. -/
theorem dependent_site_loss (J : Nat) (hJ : J ≤ M) (B : Finset (ZMod M)) :
    ((truncatedDraws M J (d+1)).filter fun w => -∑ i, w i ∈ B).card ≤ B.card * J^d := by
  classical
  let U := (truncatedDraws M J (d+1)).filter fun w => -∑ i, w i ∈ B
  let encode (w : Fin (d+1) → ZMod M) := (-∑ i, w i, fun i : Fin d => w i.succ)
  have maps (w) (hw : w ∈ U) : encode w ∈ B ×ˢ truncatedDraws M J d := by
    obtain ⟨hw,hit⟩ := mem_filter.mp hw
    exact mem_product.mpr ⟨hit,Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp hw i.succ⟩
  have inj : Function.Injective encode := by
    intro a b e
    have same : (fun i : Fin d => a i.succ) = (fun i : Fin d => b i.succ) := congrArg Prod.snd e
    have total := congrArg Prod.fst e
    change -∑ i, a i = -∑ i, b i at total
    rw [neg_inj,Fin.sum_univ_succ,Fin.sum_univ_succ,same] at total
    funext i; exact Fin.cases (add_right_cancel total) (fun i => congrFun same i) i
  simpa [card_product,truncated_draws_card J hJ] using card_le_card_of_injOn encode maps inj.injOn

/-- All coordinates lie below the upper endpoint of the required occupied band. -/
theorem upper_band_loss (J h : Nat) (hJ : J ≤ M) :
    ((truncatedDraws M J d).filter fun w => ∀ i, (w i).val < J-h).card = (J-h)^d := by
  have eq : ((truncatedDraws M J d).filter fun w => ∀ i, (w i).val < J-h) =
      truncatedDraws M (J-h) d := by
    ext w; constructor
    · intro hw; exact Fintype.mem_piFinset.mpr fun i =>
        (mem_truncated ((Nat.sub_le J h).trans hJ) _).mpr ((mem_filter.mp hw).2 i)
    · intro hw
      have all (i) := (mem_truncated ((Nat.sub_le J h).trans hJ) _).mp (Fintype.mem_piFinset.mp hw i)
      exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => (mem_truncated hJ _).mpr (by
        have := all i; omega),all⟩
  rw [eq,truncated_draws_card _ ((Nat.sub_le J h).trans hJ)]

end Round4.Catalogue
