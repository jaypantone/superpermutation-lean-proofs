import Sweep.Stage
import Arrow.Shared
import Quantitative.CountingRatios

variable [Wave.Plan]

/-! Adapted from Pantone, Round4.GridSupply. -/
namespace Sweep
set_option exponentiation.threshold 5000
open Round4 Round4.AffineBlocks
open Finset Round4.Catalogue Round4.GuardSampling Round4.PeriodicRepair CoefficientTwoPrecision
open FiniteRoles SourceUniverse
variable {K α Θ E : Type} [Field K] [Fintype K] [DecidableEq K] [DecidableEq α] [Fintype Θ] [Nonempty Θ] [Fintype E]
variable {gain M m n R d r h J G : Nat} [NeZero M] [NeZero r] {x : Fin (d+3) ≃ Option K}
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
theorem grid_count (embed : Point (d+3) K ↪ α) (s : SampleScale r M d h J)
    (st : M=m+G) (guards : ∀ a : Line K, Fintype.card (Guards x a)=G)
    (large : floorRoles≤r) (stage : Growth r n)
    (remain : n≤2*m)
    (width : Fintype.card K≤r) (two : 2≤Fintype.card K)
    (stock : Finset (Shape (d+1) M)) (cat : (Θ × ZMod r) → Finset (Shape (d+1) M)) (valid : ∀ q∈stock, RawGeometry r h q ∧ Crest.Good r q)
    (subset : ∀ θ, cat θ⊆stock)
    (ev : Even (d+2)) (div : r ∣ M) (mono : ∀ θ, ∀ v∈cat θ, RawGeometry r h v ∧ Radius.tint r v = θ.2)
    (avg : gain*stock.card*Fintype.card (Θ × ZMod r)≤2^1104*r^3*∑ θ, (cat θ).card) (axes : E → Role (d+2) ≃ Fin (d+3)) :
    let inventory (i : Line K × E) (draw : Line K → (Θ × ZMod r)) := ∑ q∈cat (draw i.1),
      (univ.filter (fun w : Guards x i.1 ↪ Sites M =>
        Survives embed q r h (sharedRole (axes i.2)) (fun j => j.rev.val) w (fun b => cat (draw b.val)))).card
    ∃ draw, gain*(Fintype.card K)^2*Fintype.card E*stock.card*risingCount m G≤2^1105*r^3*∑ i, inventory i draw := by
  classical
  intro inventory
  let supply := gain*stock.card*risingCount m G
  have mp : 0<m := (geometry x (0:Line K) s (by rw [guards]; exact st) stage remain width two).1
  have each (i : Line K × E) : supply*Fintype.card (Line K → (Θ × ZMod r))≤2^1105*r^3*∑ draw, inventory i draw := by
    have lower := stage_average embed s (by rw [guards i.1]; exact st) large stage remain width two
      stock cat valid subset ev div mono avg (sharedRole (axes i.2)) (fun j => j.rev.val) (Radius.reversed s.labels)
    have pop := placements_card (S := Guards x i.1) st mp (guards i.1)
    dsimp only at lower; rw [pop] at lower
    apply lower.trans; apply Nat.mul_le_mul_left; apply sum_le_sum
    intro draw _; apply sum_le_sum; intro q _; apply card_le_card; intro w hw
    simp only [mem_filter,mem_univ,true_and] at hw ⊢; exact hw
  obtain ⟨draw,count⟩ := choose_global_draw inventory supply (2^1105*r^3) each
  refine ⟨draw,le_trans (le_of_eq ?_) count⟩
  simp only [Fintype.card_prod,Line,supply]; ring

end Sweep
