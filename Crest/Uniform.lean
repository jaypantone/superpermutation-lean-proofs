import Crest.Stripes
import Round4.MeetingWindows

/-! Restricting a uniform guard placement to the private guards of
a particular line gives the uniform distribution on those guards. -/
namespace Crest
open Finset Round4.Catalogue Round4.GuardSampling Round4.AffineBlocks
variable {M k r d : ℕ} [NeZero M]
attribute [local instance 10] Classical.propDecidable

theorem uniform {S : Type} [Fintype S] (f : Fin k ↪ S) (A : Finset (SitesDraw k M))
    (z : ℕ) (rare : z*A.card ≤ Fintype.card (SitesDraw k M)) :
    z*((univ : Finset (S ↪ Sites M)).filter fun w => f.trans w ∈ A).card ≤
      Fintype.card (S ↪ Sites M) := by
  classical
  let O := (Set.range f)ᶜ
  let e : Fin k ⊕ (↥O) ≃ S :=
    (Equiv.sumCongr (Equiv.ofInjective f f.injective) (Equiv.refl _)).trans (Equiv.Set.sumCompl _)
  let split := (Equiv.embeddingCongr e.symm (Equiv.refl (↥(Sites M)))).trans
    (splitGuards (Sites M) (Fin k) (↥O))
  let B := (univ : Finset (S ↪ Sites M)).filter fun w => f.trans w ∈ A
  let Z := ((Sites M).card-k).descFactorial (Fintype.card (↥O))
  have size (y : SitesDraw k M) : Fintype.card ((↥O) ↪ available (Sites M) y) = Z := by
    rw [Fintype.card_embedding_eq,Fintype.card_coe,available_card,Fintype.card_fin]
  have sub : B.image split ⊆ A.sigma (fun _ => univ) := by
    intro p h
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    exact mem_sigma.mpr ⟨(mem_filter.mp hw).2,mem_univ _⟩
  have count := card_le_card sub
  rw [card_image_of_injective _ split.injective,card_sigma] at count
  simp only [card_univ,size,sum_const,smul_eq_mul] at count
  have total : Fintype.card (S ↪ Sites M) = Fintype.card (SitesDraw k M)*Z := by
    rw [Fintype.card_congr split,Fintype.card_sigma]
    simp only [size,sum_const,card_univ,smul_eq_mul]
  rw [total]
  exact (Nat.mul_le_mul_left _ count).trans (by rw [←mul_assoc]; exact Nat.mul_le_mul_right _ rare)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {x : Fin (d+3) ≃ Option K} {a : Line K}

theorem unsteady (q : Shape (d+1) M) (rel : Reliable r q)
    (dr : d+3=r) (width : Fintype.card K≤r) :
    let B := (univ : Finset (Guards x a ↪ Sites M)).filter fun w =>
      ∃ b : Neighbour x a, ¬Steady r q (positions ((privateGuards b).trans w))
    r^4*B.card ≤ Fintype.card (Guards x a ↪ Sites M) := by
  classical
  intro B
  let bad := (univ : Finset (SitesDraw (d+2) M)).filter fun y => ¬Steady r q (positions y)
  let E (b : Neighbour x a) := (univ : Finset (Guards x a ↪ Sites M)).filter fun w =>
    (privateGuards b).trans w ∈ bad
  have sub : B ⊆ univ.biUnion E := by
    intro w h
    obtain ⟨b,hb⟩ := (mem_filter.mp h).2
    exact mem_biUnion.mpr ⟨b,mem_univ _,mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,hb⟩⟩⟩
  have c : Fintype.card (Neighbour x a) ≤ r^2 :=
    (neighbour_count x a).trans (by rw [dr,sq]; exact Nat.mul_le_mul_left _ width)
  have rp : 0<r := by omega
  apply (Nat.mul_le_mul_left_iff (by positivity : 0<r^2)).mp
  calc
    _ = r^6*B.card := by ring
    _ ≤ r^6*∑ b, (E b).card := Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)
    _ = ∑ b, r^6*(E b).card := mul_sum ..
    _ ≤ ∑ _b : Neighbour x a, Fintype.card (Guards x a ↪ Sites M) :=
      sum_le_sum fun b _ => uniform (privateGuards b) bad _ rel
    _ ≤ _ := by rw [sum_const,card_univ,smul_eq_mul]; exact Nat.mul_le_mul_right _ c
end Crest
