import Round4.SurvivorContours
import Round4.InventoryPrice

namespace Round4.AffineBlocks
open Finset Round4.Catalogue Round4.GuardSampling Round4.PeriodicRepair CoefficientTwoPrecision
open FiniteRoles SourceUniverse
variable {K α Θ E : Type} [Field K] [Fintype K] [DecidableEq K] [DecidableEq α] [Fintype Θ] [Nonempty Θ] [Fintype E]
variable {M m n R d r h J G : Nat} [NeZero M] {x : Fin (d+3) ↪ K}
attribute [local instance 10] Classical.propDecidable

private theorem placements_card {S : Type} [Fintype S] (st : M=m+G) (mp : 0<m) (card : Fintype.card S=G) :
    Fintype.card (S ↪ Sites M)=risingCount m G := by
  rw [Fintype.card_embedding_eq,Fintype.card_coe]
  simp only [Sites,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,card,st]
  have falling (j : Nat) : (m+j-1).descFactorial j=risingCount m j := by
    induction j with
    | zero => simp [risingCount]
    | succ j hj =>
      have s : m+(j+1)-1=(m+j-1)+1 := by omega
      rw [s,Nat.succ_descFactorial_succ,hj,risingCount,show m+j-1+1=m+j by omega,Nat.mul_comm]
  exact falling _

/-- Fix one catalogue assignment for every line and every retained role
linearization. Guards are counted as labelled nonzero placements, so the
factor is precisely the insertion product of the old alphabet. -/
theorem grid_supply (embed : Point (d+3) K ↪ α) (s : SampleScale r M d h J)
    (st : M=m+G) (guards : ∀ a : Line K, Fintype.card (Guards x a)=G)
    (rR : r≤R) (Rmin : 18377≤R) (stage : Round4.Rate.scale^2*R^13≤n^2)
    (remain : n*(R-1)≤m*R) (width : Fintype.card K≤12*2^20*R^2) (two : 2≤Fintype.card K)
    (stock : Finset (Shape (d+1) M)) (cat : Θ → Finset (Shape (d+1) M)) (valid : ∀ q∈stock, RawGeometry r h q)
    (subset : ∀ θ, cat θ⊆stock)
    (marg : ∀ v, 72*r^2*(univ.filter (fun θ => v∈cat θ)).card≤Fintype.card Θ)
    (avg : stock.card*Fintype.card Θ≤87*r^2*∑ θ, (cat θ).card) (axes : E → Role (d+2) ≃ Fin (d+3)) :
    let inventory (i : Line K × E) (draw : Line K → Θ) := ∑ q∈cat (draw i.1),
      (univ.filter (fun w : Guards x i.1 ↪ Sites M =>
        Survives embed q r h (sharedRole (axes i.2)) (fun j => j.rev.val) w (fun b => cat (draw b.val)))).card
    ∃ draw, (Fintype.card K)^2*Fintype.card E*stock.card*risingCount m G≤174*r^2*∑ i, inventory i draw := by
  classical
  intro inventory
  let supply := stock.card*risingCount m G
  have mp : 0<m := (stage_geometry x (0:Line K) s (by rw [guards]; exact st) rR Rmin stage remain width two).1
  have each (i : Line K × E) : supply*Fintype.card (Line K → Θ)≤174*r^2*∑ draw, inventory i draw := by
    have lower := stage_survival_average embed s (by rw [guards i.1]; exact st) rR Rmin stage remain width two
      stock cat valid subset marg avg (sharedRole (axes i.2)) (fun j => j.rev.val)
    have pop := placements_card (S := Guards x i.1) st mp (guards i.1)
    dsimp only at lower; rw [pop] at lower
    apply lower.trans; apply Nat.mul_le_mul_left; apply sum_le_sum
    intro draw _; apply sum_le_sum; intro q _; apply card_le_card; intro w hw
    simp only [mem_filter,mem_univ,true_and] at hw ⊢; exact hw
  obtain ⟨draw,count⟩ := choose_global_draw inventory supply (174*r^2) each
  refine ⟨draw,le_trans (le_of_eq ?_) count⟩
  simp only [Fintype.card_prod,Line,supply]; ring

end Round4.AffineBlocks

