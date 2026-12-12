import Round4.NativeGaps
import Round4.GuardConditioning

namespace Round4.GuardSampling
open Finset Real Round4.Catalogue
variable {S O : Type} [Fintype S] [Fintype O] {M m d r h J T s : Nat} [NeZero M]
attribute [local instance 10] Classical.propDecidable

/-- An arbitrary fixed set of original placements may be retained before
testing a block, provided membership only uses its outside guards.
The conditional estimate retains the factor from the tested empty arc. -/
theorem conditional_screen (scale : SampleScale r M d h J) (st : M=m+Fintype.card S) (mp : 0<m)
    (enough : d≤s+allowanceLoss r+1) (wide : (r:ℝ)*(4*r+2*T+Fintype.card S+2)/M≤0.25)
    (B : Nat) (part : O ⊕ Fin (s+1) ≃ S) (Ω₀ : Finset (S ↪ Sites M))
    (respects : ∀ w∈Ω₀, ∀ w' : S ↪ Sites M, (∀ i, w (part (.inl i))=w' (part (.inl i))) → w'∈Ω₀)
    (mark : (O ↪ Sites M) → ZMod M) (off : (O ↪ Sites M) → (Fin s → ZMod M) → ZMod M) :
    let split := (Equiv.embeddingCongr part.symm (Equiv.refl (Sites M))).trans (splitGuards (Sites M) O (Fin (s+1)))
    let E := Ω₀.filter (fun w => (split w).2 ∈ screened (available (Sites M) (split w).1)
      (precedingArc (mark (split w).1) (h-4*r-2*T)) B (off (split w).1))
    (m:ℝ)*E.card ≤ (2*(B:ℝ)+1)/r*Ω₀.card := by
  classical
  intro split E
  let X := Ω₀.image fun w => (split w).1
  let H (y : O ↪ Sites M) := screened (available (Sites M) y) (precedingArc (mark y) (h-4*r-2*T)) B (off y)
  have base (p : Σ y : O ↪ Sites M, Fin (s+1) ↪ available (Sites M) y) (hp : p.1∈X) : split.symm p∈Ω₀ := by
    obtain ⟨w,hw,eq⟩ := mem_image.mp hp
    apply respects w hw; intro i
    have val := congrArg (fun y : O ↪ Sites M => y i) eq
    have back := congrArg (fun v : Σ y : O ↪ Sites M, Fin (s+1) ↪ available (Sites M) y => v.1 i) (split.apply_symm_apply p)
    exact val.trans back.symm
  have A : Ω₀.image split=X.sigma (fun _ => univ) := by
    ext p; constructor
    · rintro hp; obtain ⟨w,hw,rfl⟩ := mem_image.mp hp
      exact mem_sigma.mpr ⟨mem_image.mpr ⟨w,hw,rfl⟩,mem_univ _⟩
    · intro hp; exact mem_image.mpr ⟨split.symm p,base p (mem_sigma.mp hp).1,split.apply_symm_apply _⟩
  have C : E.image split=X.sigma H := by
    ext p; constructor
    · rintro hp; obtain ⟨w,hw,rfl⟩ := mem_image.mp hp
      exact mem_sigma.mpr ⟨mem_image.mpr ⟨w,(mem_filter.mp hw).1,rfl⟩,(mem_filter.mp hw).2⟩
    · intro hp
      refine mem_image.mpr ⟨split.symm p,mem_filter.mpr ⟨base p (mem_sigma.mp hp).1,?_⟩,split.apply_symm_apply _⟩
      change (split (split.symm p)).2∈H (split (split.symm p)).1
      rw [split.apply_symm_apply]; exact (mem_sigma.mp hp).2
  have ct : E.card=∑ y∈X, (H y).card := by simpa [card_image_of_injective _ split.injective,card_sigma] using congrArg card C
  have total : Ω₀.card=∑ y∈X, Fintype.card (Fin (s+1) ↪ available (Sites M) y) := by
    simpa [card_image_of_injective _ split.injective,card_sigma] using congrArg card A
  have size : Fintype.card S=Fintype.card O+(s+1) := by simpa using (Fintype.card_congr part).symm
  have bound (y : O ↪ Sites M) : (m:ℝ)*(H y).card≤(2*(B:ℝ)+1)/r*Fintype.card (Fin (s+1) ↪ available (Sites M) y) := by
    have ac : (available (Sites M) y).card=m+s := by rw [available_card]; simp only [Sites,card_erase_of_mem (mem_univ _),card_univ,ZMod.card]; omega
    have span := available_in_arc y (mark y) (h-4*r-2*T) (by have := scale.h_le_J; have := scale.cutoff; omega)
    change h-4*r-2*T-(Fintype.card O+1)≤((available (Sites M) y)∩precedingArc (mark y) (h-4*r-2*T)).card at span
    have decay := local_arc_decay (G := Fintype.card S) scale enough (by omega :
      h≤((available (Sites M) y)∩precedingArc (mark y) (h-4*r-2*T)).card+(4*r+2*T+Fintype.card S+2)) wide
    have localLaw := screened_guard_loss (available (Sites M) y) (precedingArc (mark y) (h-4*r-2*T)) B (off y) (by omega)
    rw [show (available (Sites M) y).card-s=m by omega] at localLaw
    apply localLaw.trans
    rw [div_eq_mul_inv (2*(B:ℝ)+1),← one_div]; gcongr
  rw [ct,total,Nat.cast_sum,Nat.cast_sum,mul_sum,mul_sum]; exact sum_le_sum (fun i _ => bound i)

end Round4.GuardSampling
