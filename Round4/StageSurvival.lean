import Round4.StageGeometry
import Round4.HalfSurvive
import Round4.CatalogueAverage

namespace Round4.AffineBlocks
open Finset Round4.Catalogue Round4.GuardSampling Round4.PeriodicRepair
open CoefficientTwoPrecision.RepairIntervals
variable {K α Θ : Type} [Field K] [Fintype K] [DecidableEq K] [DecidableEq α] [Fintype Θ]
variable {M m n R d r h J : Nat} [NeZero M] {x : Fin (d+3) ↪ K} {a : Line K}
attribute [local instance 10] Classical.propDecidable

def Survives (embed : Point (d+3) K ↪ α) (q : Shape (d+1) M) (r h : Nat)
    (role : Neighbour x a → Option Nat) (slot : Fin (d+2) → Nat)
    (w : Guards x a ↪ Sites M) (cat : Neighbour x a → Finset (Shape (d+1) M)) : Prop :=
  let flags := stationaryFlags embed q r h role slot w cat
  ¬GuardOnlyHit x a embed r h w ∧ 100*r*(forbiddenCuts flags 393).card≤M ∧
    WindowCover flags (6500*r) (32*r) 195

/-- Fix one actual line, old ordering and role linearization. Sum its
available labelled backgrounds over all full-grid catalogue draws.
The current line's own coordinate selects its shapes. Its neighbours'
coordinates in the very same draw determine the flags. -/
theorem stage_survival_average (embed : Point (d+3) K ↪ α) (s : SampleScale r M d h J)
    (st : M=m+Fintype.card (Guards x a)) (rR : r≤R) (Rmin : 18377≤R)
    (stage : Round4.Rate.scale^2*R^13≤n^2) (remain : n*(R-1)≤m*R)
    (width : Fintype.card K≤12*2^20*R^2) (two : 2≤Fintype.card K)
    (stock : Finset (Shape (d+1) M)) (cat : Θ → Finset (Shape (d+1) M))
    (valid : ∀ q∈stock, RawGeometry r h q) (subset : ∀ θ, cat θ⊆stock)
    (marg : ∀ v, 72*r^2*(univ.filter (fun θ => v∈cat θ)).card≤Fintype.card Θ)
    (avg : stock.card*Fintype.card Θ≤87*r^2*∑ θ, (cat θ).card)
    (role : Neighbour x a → Option Nat) (slot : Fin (d+2) → Nat) :
    let U := Guards x a ↪ Sites M
    let Grid := Line K → Θ
    let inventory (draw : Grid) := ∑ q∈cat (draw a),
      (univ.filter (fun w : U => Survives embed q r h role slot w (fun b => cat (draw b.val)))).card
    stock.card*Fintype.card U*Fintype.card Grid≤174*r^2*∑ draw, inventory draw := by
  classical
  intro U Grid inventory
  obtain ⟨mp,many,short,overhead,wide,room,deep,gp,size⟩ := stage_geometry x a s st rR Rmin stage remain width two
  let V := Neighbour x a → Θ
  let good (q) (w : U×V) := Survives embed q r h role slot w.1 (fun b => cat (w.2 b))
  have half (q) (mem : q∈stock) : Fintype.card (U×V)≤2*(univ.filter (good q)).card := by
    apply le_trans (half_survive embed s st mp many short overhead wide room deep rR Rmin stage remain width
      q (valid q mem) stock cat subset (fun v hv => (valid v hv).coding.gaps) gp size marg role slot)
    apply Nat.mul_le_mul_left; apply card_le_card; intro w hw
    simp only [mem_filter,mem_univ,true_and] at hw ⊢; exact hw
  let inc : Neighbour x a ↪ Line K := Function.Embedding.subtype _
  obtain ⟨O,instO,e,reads⟩ := independent_coordinates (Θ := Θ) a inc (fun j => j.property.1)
  letI := instO
  have count := selected_background_average (U := U) e stock cat subset r avg good half
  apply count.trans; apply Nat.mul_le_mul_left; apply sum_le_sum
  intro draw _; dsimp only [inventory]
  rw [(reads draw).1]
  apply sum_le_sum; intro q _; apply card_le_card; intro w hw
  have pr : (e draw).2.1=(fun b => draw b.val) := funext (reads draw).2
  simp only [mem_filter,mem_univ,true_and,good,pr] at hw ⊢; exact hw

end Round4.AffineBlocks

