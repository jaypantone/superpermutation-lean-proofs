import Sweep.GridCount
import Round4.ContourSupply
import Round4.CircleParity

variable [Wave.Plan]

/-! Adapted from Pantone, Round4.ContourSupply. -/
namespace Sweep
set_option exponentiation.threshold 5000
open Round4 Round4.AffineBlocks
open Finset Round4.Catalogue Round4.GuardSampling Round4.PeriodicRepair CoefficientTwoPrecision
open FiniteRoles SourceUniverse
variable {K α Θ : Type} [Field K] [Fintype K] [DecidableEq K] [DecidableEq α] [Fintype Θ] [Nonempty Θ]
variable {gain M m n R d r h J G : Nat} [NeZero M] [NeZero r] {x : Fin (d+3) ≃ Option K}
attribute [local instance 10] Classical.propDecidable

omit [DecidableEq α] in
private theorem index_count (embed : Point (d+3) K ↪ α) (r h : Nat) (E : Finset (Equiv.Perm (Fin (d+2))))
    (cats : Line K → Finset (Shape (d+1) M)) :
    Fintype.card (SurvivorIndex (x := x) embed r h E cats)=
      ∑ i : Line K × ↥E, ∑ q∈cats i.1, (univ.filter (fun w : Guards x i.1 ↪ Sites M =>
        Survives embed q r h (sharedRole (axis i.2.val)) (fun j => j.rev.val) w (fun b => cats b.val))).card := by
  classical
  simp only [SurvivorIndex,Fintype.card_sigma,Fintype.card_coe]
  apply sum_congr rfl; intro i _; rw [← sum_attach (cats i.1)]
  rfl

private theorem expand_count (r d D P stock circles entries M : Nat) (dr : d+3=r) (period : Radius.period∣r)
    (shapes : M^d≤224*(d+1).factorial*stock) (circle : (d+2).factorial≤2*circles)
    (selected : D*circles*stock*P≤2^1105*r^3*entries) :
    D*P*(r-1)*M^d≤(224*2^1105*2*Radius.period)*r^2*(entries*(r/Radius.period)) := by
  have hfac : (d+2).factorial=(d+2)*(d+1).factorial := Nat.factorial_succ _
  have offsets := Nat.div_mul_cancel period
  calc
    _ ≤ D*P*(d+2)*(224*(d+1).factorial*stock) := by rw [show r-1=d+2 by omega]; exact Nat.mul_le_mul_left _ shapes
    _ = 224*(D*P*stock)*(d+2).factorial := by rw [hfac]; ring
    _ ≤ 224*(D*P*stock)*(2*circles) := Nat.mul_le_mul_left _ circle
    _ = 448*(D*circles*stock*P) := by ring
    _ ≤ 448*(2^1105*r^3*entries) := Nat.mul_le_mul_left _ selected
    _ = _ := by
      rw [show r^3=r^2*((r/Radius.period)*Radius.period) by rw [offsets]; ring]
      ring

/-- The global draw has the manuscript's full contour *index* count,
including the retained periodic offsets. Pairwise separation is needed
to pass the contours indexed by this type to the width constructor. -/
theorem contour_count (embed : Point (d+3) K ↪ α) (s : SampleScale r M d h J)
    (st : M=m+G) (guards : ∀ a : Line K, Fintype.card (Guards x a)=G)
    (large : floorRoles≤r) (stage : Growth r n)
    (remain : n≤2*m)
    (width : Fintype.card K≤r) (two : 2≤Fintype.card K) (period : Radius.period∣r)
    (stock : Finset (Shape (d+1) M)) (cat : (Θ × ZMod r) → Finset (Shape (d+1) M)) (valid : ∀ q∈stock, RawGeometry r h q ∧ Crest.Good r q)
    (shapes : M^d≤224*(d+1).factorial*stock.card) (subset : ∀ θ, cat θ⊆stock)
    (ev : Even (d+2)) (div : r ∣ M) (mono : ∀ θ, ∀ v∈cat θ, RawGeometry r h v ∧ Radius.tint r v = θ.2)
    (avg : gain*stock.card*Fintype.card (Θ × ZMod r)≤2^1104*r^3*∑ θ, (cat θ).card) :
    ∃ (draw : Line K → (Θ × ZMod r)) (E : Finset (Equiv.Perm (Fin (d+2)))),
      (∀ σ∈E, ∀ τ∈E, Equiv.Perm.sign (circlePerm (axis σ))=Equiv.Perm.sign (circlePerm (axis τ))) ∧
      gain*(Fintype.card K)^2*risingCount m G*(r-1)*M^d≤(224*2^1105*2*Radius.period)*r^2*
        Fintype.card (SurvivorIndex (x := x) embed r h E (fun b => cat (draw b)) × Fin (r/Radius.period)) := by
  classical
  obtain ⟨E,many,sign⟩ := common_parity_axes (d+2)
  obtain ⟨draw,number⟩ := grid_count embed s st guards large stage remain width two stock cat valid subset ev div mono avg
    (fun σ : ↥E => axis σ.val)
  refine ⟨draw,E,sign,?_⟩
  rw [Fintype.card_prod,Fintype.card_fin]
  apply expand_count _ _ _ _ stock.card E.card _ _ s.labels period shapes many
  rw [index_count]; simpa only [Fintype.card_coe] using number

end Sweep
