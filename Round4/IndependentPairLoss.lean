import Round4.SlopeWindow
import Round4.ExceptionSampling

namespace Round4.Catalogue
open Finset
variable {M free : Nat} [NeZero M]

def truncatedSites (M J : Nat) : Finset (ZMod M) := (range J).image (Nat.cast : Nat → ZMod M)

/-- The h−6 sites preceding the right endpoint in the truncated line. -/
def holeBefore (h : Nat) (v : ZMod M) : Finset (ZMod M) :=
  (Ico (v.val-(h-6)) v.val).image (Nat.cast : Nat → ZMod M)

theorem hole_count (h J : Nat) (hJ : J ≤ M) (v : ZMod M) (left : h-6 ≤ v.val) (right : v.val < J) :
    ((truncatedSites M J) \ holeBefore h v).card = J-(h-6) := by
  have inj (a b : Nat) (ha : a < M) (hb : b < M) (e : (a:ZMod M) = b) : a=b := by
    have hh := congrArg ZMod.val e; simpa [ZMod.val_natCast_of_lt ha,ZMod.val_natCast_of_lt hb] using hh
  have sub : holeBefore h v ⊆ truncatedSites M J := by
    apply image_subset_image
    intro n hn; exact mem_range.mpr ((mem_Ico.mp hn).2.trans right)
  have ct : (truncatedSites M J).card = J := by
    rw [truncatedSites,card_image_of_injOn,card_range]
    intro a ha b hb; exact inj a b ((mem_range.mp ha).trans_le hJ) ((mem_range.mp hb).trans_le hJ)
  have ch : (holeBefore h v).card = h-6 := by
    rw [holeBefore,card_image_of_injOn,Nat.card_Ico]
    · omega
    · intro a ha b hb; exact inj a b ((mem_Ico.mp ha).2.trans v.val_lt) ((mem_Ico.mp hb).2.trans v.val_lt)
  rw [card_sdiff_of_subset sub,ct,ch]

private def placements (allowed : Finset (ZMod M)) (h : Nat)
    (i j : Fin free) (u v : ZMod M) : Finset (Fin free → ZMod M) :=
  Fintype.piFinset fun n => if n=i then {u} else if n=j then {v} else allowed \ holeBefore h v

omit [NeZero M] in
private theorem placements_card (allowed : Finset (ZMod M)) (h : Nat)
    (i j : Fin free) (ij : i ≠ j) (u v : ZMod M) :
    (placements allowed h i j u v).card = (allowed \ holeBefore h v).card^(free-2) := by
  let f (n : Fin free) := (if n=i then ({u} : Finset (ZMod M)) else if n=j then {v} else allowed \ holeBefore h v).card
  change (Fintype.piFinset _).card = _
  rw [Fintype.card_piFinset]
  change (∏ n, f n) = _
  rw [← mul_prod_erase univ f (mem_univ i),← mul_prod_erase (univ.erase i) f (mem_erase.mpr ⟨ij.symm,mem_univ j⟩)]
  simp only [show f i=1 by simp [f],show f j=1 by simp [f,ij.symm],one_mul]
  calc
    _ = ∏ _n ∈ (univ.erase i).erase j, (allowed \ holeBefore h v).card := by
      apply prod_congr rfl; intro n hn
      obtain ⟨nj,hi⟩ := mem_erase.mp hn
      simp [f,(mem_erase.mp hi).1,nj]
    _ = _ := by
      rw [prod_const,card_erase_of_mem (mem_erase.mpr ⟨ij.symm,mem_univ j⟩),
        card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,Nat.sub_sub]

/-- This is the finite numerator of the union bound before conditioning
on discrepancy, sorting, or successful geometry. The right endpoint
determines the excluded interval for every other independent coordinate. -/
theorem independent_pair_loss (J r h : Nat) (hJ : J ≤ M) (hr : 0 < r) (div : r ∣ M)
    (long : 22*r+2 < h) (start : ZMod M) (bad : Finset (Fin free → ZMod M))
    (necessary : ∀ q ∈ bad, (∀ n, q n ∈ truncatedSites M J) ∧ ∃ i j : Fin free,
      i ≠ j ∧ (q i).val < (q j).val ∧ (q j).val-(q i).val ≤ h ∧
      h-6 ≤ (q j).val ∧ (q j).val < J ∧
      (∃ t < 2*h+20*r+1, q i + ((r-1:Nat):ZMod M)*q j = start+t) ∧
      ∀ n, n≠i → n≠j → q n ∉ holeBefore h (q j)) :
    bad.card ≤ free*(free-1) * (6*h^2) * (J-(h-6))^(free-2) := by
  classical
  let A := truncatedSites M J
  let P := (exceptionalPairs r h start (2*h+20*r+1)).filter fun ab => h-6 ≤ ab.2.val ∧ ab.2.val < J
  let I := (univ : Finset (Fin free)).offDiag
  let family (ij : Fin free × Fin free) := P.biUnion fun uv => placements A h ij.1 ij.2 uv.1 uv.2
  have cover : bad ⊆ I.biUnion family := by
    intro q hq
    obtain ⟨allowed,i,j,ij,order,spacing,left,right,scale,rest⟩ := necessary q hq
    have pair := pair_mem order spacing start (by simpa only [ZMod.natCast_zmod_val] using scale) hr
    simp only [ZMod.natCast_zmod_val] at pair
    refine mem_biUnion.mpr ⟨(i,j),mem_offDiag.mpr ⟨mem_univ _,mem_univ _,ij⟩,
      mem_biUnion.mpr ⟨(q i,q j),mem_filter.mpr ⟨pair,left,right⟩,Fintype.mem_piFinset.mpr ?_⟩⟩
    intro n; by_cases ni : n=i
    · subst n; simp
    · by_cases nj : n=j
      · subst n; simp [ni]
      · simpa [ni,nj] using mem_sdiff.mpr ⟨allowed n,rest n ni nj⟩
  have cp : P.card ≤ 6*h^2 := (card_le_card (filter_subset ..)).trans (exceptional_pairs_count r h hr div start long)
  have one (ij) (hm : ij ∈ I) : (family ij).card ≤ (6*h^2)*(J-(h-6))^(free-2) := by
    apply (card_biUnion_le_card_mul P _ ((J-(h-6))^(free-2)) ?_).trans (Nat.mul_le_mul_right _ cp)
    intro uv huv
    rw [placements_card _ _ _ _ (mem_offDiag.mp hm).2.2,hole_count h J hJ uv.2
      (mem_filter.mp huv).2.1 (mem_filter.mp huv).2.2]
  have cap := (card_le_card cover).trans (card_biUnion_le_card_mul I family _ one)
  simpa [I,Nat.mul_sub,Nat.mul_assoc] using cap

end Round4.Catalogue
