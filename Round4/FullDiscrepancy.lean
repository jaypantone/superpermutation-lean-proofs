import Round4.PrefixMaximal
import Round4.TruncatedDraws

namespace Round4.Catalogue
open Finset Real
variable {J d M : Nat}
attribute [local instance 10] Classical.propDecidable

def reflectDraw (w : Fin d → Fin J) : Fin d → Fin J := fun i => (w i).rev

theorem reflect_center (w : Fin d → Fin J) (x : Nat) (hx : x≤J) (jp : 0<J) :
    centered (reflectDraw w) (J-x) = -centered w x := by
  have indicator (i : Fin d) : (if ((reflectDraw w) i).val<J-x then (1:ℝ) else 0) =
      1-(if (w i).val<x then 1 else 0) := by
    have eq : ((reflectDraw w) i).val<J-x ↔ ¬(w i).val<x := by
      simp only [reflectDraw,Fin.val_rev]; have := (w i).isLt; omega
    by_cases t : (w i).val<x <;> simp [eq,t]
  simp only [centered,countBelow,indicator,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,Nat.cast_sub hx]
  have ne : (J:ℝ) ≠ 0 := by exact_mod_cast jp.ne'
  field_simp; ring

private theorem reflect_card (S : Finset (Fin d → Fin J)) : (S.image reflectDraw).card = S.card := by
  apply card_image_of_injective
  intro w v eq; funext i
  have h := congrArg Fin.rev (congrFun eq i)
  simpa [reflectDraw] using h

/-- Both signs and both halves of the line are controlled on the same
iid sample. The achieved bound is at most 1/36 at 12√r for d≤r. -/
theorem full_prefix_loss (d J r : Nat) (jp : 0<J) (rp : 0<r) (dr : d≤r) :
    let z := 12*√(r:ℝ)
    ((univ.filter (fun w : Fin d → Fin J => ∃ x≤J, z < |centered w x|)).card:ℝ) ≤ (J:ℝ)^d/36 := by
  classical
  let T := J/2
  let z := 12*√(r:ℝ)
  let P := crossed d J T 1 z
  let N := crossed d J T (-1) z
  let B := univ.filter (fun w : Fin d → Fin J => ∃ x≤J, z < |centered w x|)
  have signed (w : Fin d → Fin J) {x} (lo : x≤T) (hit : z < |centered w x|) : w∈P ∨ w∈N := by
    rcases (lt_abs.mp hit) with plus|minus
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _,x,lo,by simpa using plus.le⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_univ _,x,lo,by simp; linarith⟩)
  have cover : B ⊆ ((P ∪ N) ∪ P.image reflectDraw) ∪ N.image reflectDraw := by
    intro w hw; obtain ⟨x,hx,hit⟩ := (mem_filter.mp hw).2
    by_cases left : x≤T
    · exact mem_union_left _ (mem_union_left _ (mem_union.mpr (signed w left hit)))
    · have other : J-x≤T := by dsimp [T] at *; omega
      have reflected : z < |centered (reflectDraw w) (J-x)| := by rw [reflect_center _ _ hx jp,abs_neg]; exact hit
      have inv : reflectDraw (reflectDraw w)=w := by funext i; simp [reflectDraw]
      rcases signed _ other reflected with p|n
      · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_,p,inv⟩))
      · exact mem_union_right _ (mem_image.mpr ⟨_,n,inv⟩)
  have ct : B.card ≤ 2*(P.card+N.card) := by
    have := card_le_card cover
    have h₁ := card_union_le P N; have h₂ := card_union_le (P∪N) (P.image reflectDraw)
    have h₃ := card_union_le ((P∪N)∪P.image reflectDraw) (N.image reflectDraw)
    rw [reflect_card] at h₂ h₃; omega
  have cp : (B.card:ℝ) ≤ 2*((P.card:ℝ)+N.card) := by exact_mod_cast ct
  have pos : 0≤z := by dsimp [z]; positivity
  have half : 2*T≤J := by dsimp [T]; omega
  have a : z^2*(P.card:ℝ) ≤ (J:ℝ)^d*d := half_prefix_loss d J T 1 z (by norm_num : (1:ℝ)^2=1) pos jp half
  have b : z^2*(N.card:ℝ) ≤ (J:ℝ)^d*d := half_prefix_loss d J T (-1) z (by norm_num : (-1:ℝ)^2=1) pos jp half
  have sr : z^2 = 144*(r:ℝ) := by dsimp [z]; rw [mul_pow,sq_sqrt (by positivity)]; norm_num
  have rr : 0<(r:ℝ) := by exact_mod_cast rp
  change (B.card:ℝ) ≤ _
  apply (mul_le_mul_iff_left₀ rr).mp
  have c := mul_le_mul_of_nonneg_left cp (sq_nonneg z)
  rw [sr] at a b c
  have le : (d:ℝ) ≤ r := by exact_mod_cast dr
  nlinarith [mul_le_mul_of_nonneg_left le (show 0≤(J:ℝ)^d by positivity)]

def DrawDiscrepancy (J r : Nat) (w : Fin d → ZMod M) : Prop :=
  ∀ x≤J, |(∑ i, if (w i).val<x then (1:ℝ) else 0) - d*((x:ℝ)/J)| ≤ 12*√(r:ℝ)

/-- The same loss for the truncated modular coordinates themselves. -/
theorem draw_discrepancy_loss [NeZero M] (J r : Nat) (jp : 0<J) (hJ : J≤M) (rp : 0<r) (dr : d≤r) :
    (((truncatedDraws M J d).filter fun w => ¬DrawDiscrepancy J r w).card:ℝ) ≤ (J:ℝ)^d/36 := by
  classical
  let B := univ.filter (fun w : Fin d → Fin J => ∃ x≤J, 12*√(r:ℝ) < |centered w x|)
  let embed (v : Fin d → Fin J) (i : Fin d) : ZMod M := (v i).val
  have cover : ((truncatedDraws M J d).filter fun w => ¬DrawDiscrepancy J r w) ⊆ B.image embed := by
    intro w hw; obtain ⟨good,bad⟩ := mem_filter.mp hw
    let v (i) : Fin J := ⟨(w i).val,(mem_truncated hJ _).mp (Fintype.mem_piFinset.mp good i)⟩
    have eq : embed v=w := by funext i; exact ZMod.natCast_zmod_val _
    refine mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,?_⟩,eq⟩
    simp only [DrawDiscrepancy,not_forall,not_le,exists_prop] at bad
    simpa [centered,countBelow,v] using bad
  exact (Nat.cast_le.mpr ((card_le_card cover).trans card_image_le)).trans (full_prefix_loss _ _ _ jp rp dr)

end Round4.Catalogue
