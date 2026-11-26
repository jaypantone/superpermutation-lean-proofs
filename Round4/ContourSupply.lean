import Round4.GridSupply
import Round4.CircleParity

namespace Round4.AffineBlocks
open Finset Round4.Catalogue Round4.GuardSampling Round4.PeriodicRepair CoefficientTwoPrecision
open FiniteRoles SourceUniverse
variable {K α Θ : Type} [Field K] [Fintype K] [DecidableEq K] [DecidableEq α] [Fintype Θ] [Nonempty Θ]
variable {M m n R d r h J G : Nat} [NeZero M] {x : Fin (d+3) ↪ K}
attribute [local instance 10] Classical.propDecidable

/-- One selected shape, guard injection, and anchored circle of the
chosen sign, all on one actual line of one common catalogue realization. -/
abbrev SurvivorIndex (embed : Point (d+3) K ↪ α) (r h : Nat) (E : Finset (Equiv.Perm (Fin (d+2))))
    (cats : Line K → Finset (Shape (d+1) M)) :=
  Σ i : Line K × ↥E, Σ q : ↥(cats i.1), ↥((univ : Finset (Guards x i.1 ↪ Sites M)).filter
    (fun w => Survives embed q.val r h (sharedRole (axis i.2.val)) (fun j => j.rev.val) w (fun b => cats b.val)))

private theorem index_count (embed : Point (d+3) K ↪ α) (r h : Nat) (E : Finset (Equiv.Perm (Fin (d+2))))
    (cats : Line K → Finset (Shape (d+1) M)) :
    Fintype.card (SurvivorIndex (x := x) embed r h E cats)=
      ∑ i : Line K × ↥E, ∑ q∈cats i.1, (univ.filter (fun w : Guards x i.1 ↪ Sites M =>
        Survives embed q r h (sharedRole (axis i.2.val)) (fun j => j.rev.val) w (fun b => cats b.val))).card := by
  classical
  simp only [SurvivorIndex,Fintype.card_sigma,Fintype.card_coe]
  apply sum_congr rfl; intro i _; rw [← sum_attach (cats i.1)]
  rfl

private theorem expand_count (r d D P stock circles entries M : Nat) (dr : d+3=r) (period : 391∣r)
    (shapes : M^d≤7*r*(d+1).factorial*stock) (circle : (d+2).factorial≤2*circles)
    (selected : D^2*circles*stock*P≤174*r^2*entries) :
    D^2*P*(r-1)*M^d≤(7*87*2*782)*r^2*(entries*(r/391)) := by
  have hfac : (d+2).factorial=(d+2)*(d+1).factorial := Nat.factorial_succ _
  have offsets := Nat.div_mul_cancel period
  calc
    _ ≤ D^2*P*(d+2)*(7*r*(d+1).factorial*stock) := by rw [show r-1=d+2 by omega]; exact Nat.mul_le_mul_left _ shapes
    _ = 7*r*(D^2*P*stock)*(d+2).factorial := by rw [hfac]; ring
    _ ≤ 7*r*(D^2*P*stock)*(2*circles) := Nat.mul_le_mul_left _ circle
    _ = 14*r*(D^2*circles*stock*P) := by ring
    _ ≤ 14*r*(174*r^2*entries) := Nat.mul_le_mul_left _ selected
    _ = _ := by
      conv_lhs => rw [show 14*r=14*((r/391)*391) by rw [offsets]]
      ring

/-- The global draw has the manuscript's full contour *index* count,
including the retained periodic offsets. Pairwise separation is needed
to pass the contours indexed by this type to the width constructor. -/
theorem contour_index_supply (embed : Point (d+3) K ↪ α) (s : SampleScale r M d h J)
    (st : M=m+G) (guards : ∀ a : Line K, Fintype.card (Guards x a)=G)
    (rR : r≤R) (Rmin : 18377≤R) (stage : Round4.Rate.scale^2*R^13≤n^2)
    (remain : n*(R-1)≤m*R) (width : Fintype.card K≤12*2^20*R^2) (two : 2≤Fintype.card K) (period : 391∣r)
    (stock : Finset (Shape (d+1) M)) (cat : Θ → Finset (Shape (d+1) M)) (valid : ∀ q∈stock, RawGeometry r h q)
    (shapes : M^d≤7*r*(d+1).factorial*stock.card) (subset : ∀ θ, cat θ⊆stock)
    (marg : ∀ v, 72*r^2*(univ.filter (fun θ => v∈cat θ)).card≤Fintype.card Θ)
    (avg : stock.card*Fintype.card Θ≤87*r^2*∑ θ, (cat θ).card) :
    ∃ (draw : Line K → Θ) (E : Finset (Equiv.Perm (Fin (d+2)))),
      (∀ σ∈E, ∀ τ∈E, Equiv.Perm.sign (circlePerm (axis σ))=Equiv.Perm.sign (circlePerm (axis τ))) ∧
      (Fintype.card K)^2*risingCount m G*(r-1)*M^d≤(7*87*2*782)*r^2*
        Fintype.card (SurvivorIndex (x := x) embed r h E (fun b => cat (draw b)) × Fin (r/391)) := by
  classical
  obtain ⟨E,large,sign⟩ := common_parity_axes (d+2)
  obtain ⟨draw,number⟩ := grid_supply embed s st guards rR Rmin stage remain width two stock cat valid subset marg avg
    (fun σ : ↥E => axis σ.val)
  refine ⟨draw,E,sign,?_⟩
  rw [Fintype.card_prod,Fintype.card_fin]
  apply expand_count _ _ _ _ stock.card E.card _ _ s.labels period shapes large
  rw [index_count]; simpa only [Fintype.card_coe] using number

end Round4.AffineBlocks

