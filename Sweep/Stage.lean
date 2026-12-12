import Sweep.Geometry
import Sweep.Survive

variable [Wave.Plan]

/-! Adapted from Pantone, Round4.StageSurvival and Round4.CatalogueAverage. -/
namespace Sweep
set_option exponentiation.threshold 5000
open Round4 Round4.AffineBlocks
open Finset Round4.Catalogue Round4.GuardSampling Round4.PeriodicRepair
open CoefficientTwoPrecision.RepairIntervals
variable {K α Θ : Type} [Field K] [Fintype K] [DecidableEq K] [DecidableEq α] [Fintype Θ]
variable {gain M m n R d r h J : Nat} [NeZero M] [NeZero r] {x : Fin (d+3) ≃ Option K} {a : Line K}
attribute [local instance 10] Classical.propDecidable

/-- Average the actual number of available backgrounds for the selected
shapes of one line. The catalogue draw for that line is common across
all its backgrounds. Other lines may have different good subsets. -/
theorem background_average {U V Θ O X G : Type} [Fintype U] [Fintype V] [Fintype Θ]
    [Fintype O] [Fintype G] [DecidableEq X] (coordinates : G ≃ Θ × V × O)
    (raw : Finset X) (cat : Θ → Finset X) (stock : ∀ θ, cat θ⊆raw) (r : Nat) {gain : ℕ}
    (size : gain*raw.card*Fintype.card Θ≤2^1104*r^3*∑ θ, (cat θ).card)
    (good : X → U × V → Prop)
    (half : ∀ q∈raw, Fintype.card (U×V)≤2*(univ.filter (good q)).card) :
    let inventory (draw : G) := ∑ q∈cat (coordinates draw).1,
      (univ.filter (fun w : U => good q (w,(coordinates draw).2.1))).card
    gain*raw.card*Fintype.card U*Fintype.card G≤2^1105*r^3*∑ draw, inventory draw := by
  classical
  intro inventory
  let num (q : X) (v : V) := (univ.filter (fun u : U => good q (u,v))).card
  have each (q) (hq : q∈raw) : Fintype.card U*Fintype.card V≤2*∑ v, num q v := by
    have val : (univ.filter (good q)).card=∑ v, num q v := by simp only [num,card_filter,Fintype.sum_prod_type]; rw [sum_comm]
    simpa only [Fintype.card_prod,val] using half q hq
  have perDraw (θ) : (cat θ).card*(Fintype.card U*Fintype.card V)≤2*∑ v, ∑ q∈cat θ, num q v := calc
    _ = ∑ _q∈cat θ, (Fintype.card U*Fintype.card V) := by simp
    _ ≤ ∑ q∈cat θ, 2*∑ v, num q v := sum_le_sum (fun q hq => each q (stock θ hq))
    _ = _ := by rw [← mul_sum,sum_comm]
  let total := ∑ θ, ∑ v, ∑ q∈cat θ, num q v
  have counted : ∑ draw, inventory draw=total*Fintype.card O := by
    rw [← coordinates.symm.sum_comp inventory]
    simp only [inventory,Equiv.apply_symm_apply,Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul]
    dsimp [total,num]; rw [mul_comm]; simp_rw [mul_sum]
  have times : (∑ θ, (cat θ).card)*(Fintype.card U*Fintype.card V)≤2*total := by
    rw [sum_mul,mul_sum]; exact sum_le_sum (fun θ _ => perDraw θ)
  have branch := Nat.mul_le_mul_left (2^1104*r^3) times
  have grand := Nat.mul_le_mul_right (Fintype.card U*Fintype.card V) size
  have base : (gain*raw.card*Fintype.card Θ)*(Fintype.card U*Fintype.card V)≤2^1105*r^3*total := by
    apply grand.trans; convert branch using 1 <;> ring
  have same := Fintype.card_congr coordinates
  rw [Fintype.card_prod,Fintype.card_prod] at same
  rw [same,counted]; convert Nat.mul_le_mul_right (Fintype.card O) base using 1 <;> ring

/-- Fix one actual line, old ordering and role linearization. Sum its
available labelled backgrounds over all full-grid catalogue draws.
The current line's own coordinate selects its shapes. Its neighbours'
coordinates in the very same draw determine the flags. -/
theorem stage_average (embed : Point (d+3) K ↪ α) (s : SampleScale r M d h J)
    (st : M=m+Fintype.card (Guards x a)) (large : floorRoles≤r)
    (stage : Growth r n) (remain : n≤2*m)
    (width : Fintype.card K≤r) (two : 2≤Fintype.card K)
    (stock : Finset (Shape (d+1) M)) (cat : (Θ × ZMod r) → Finset (Shape (d+1) M))
    (valid : ∀ q∈stock, RawGeometry r h q ∧ Crest.Good r q) (subset : ∀ θ, cat θ⊆stock)
    (ev : Even (d+2)) (div : r ∣ M) (mono : ∀ θ, ∀ v∈cat θ, RawGeometry r h v ∧ Radius.tint r v = θ.2)
    (avg : gain*stock.card*Fintype.card (Θ × ZMod r)≤2^1104*r^3*∑ θ, (cat θ).card)
    (role : Neighbour x a → Option Nat) (slot : Fin (d+2) → Nat) (ord : Radius.SlotOrder r slot) :
    let U := Guards x a ↪ Sites M
    let Grid := Line K → (Θ × ZMod r)
    let inventory (draw : Grid) := ∑ q∈cat (draw a),
      (univ.filter (fun w : U => Survives embed q r h role slot w (fun b => cat (draw b.val)))).card
    gain*stock.card*Fintype.card U*Fintype.card Grid≤2^1105*r^3*∑ draw, inventory draw := by
  classical
  intro U Grid inventory
  obtain ⟨mp,many,short,overhead,wide,room,deep,gp,size⟩ := geometry x a s st stage remain width two
  let V := Neighbour x a → (Θ × ZMod r)
  let good (q) (w : U×V) := Survives embed q r h role slot w.1 (fun b => cat (w.2 b))
  have half (q) (mem : q∈stock) : Fintype.card (U×V)≤2*(univ.filter (good q)).card := by
    exact survive embed s st mp many short overhead wide deep large stage remain width ev div
      q (valid q mem).1 (valid q mem).2 cat gp mono role slot ord
  let inc : Neighbour x a ↪ Line K := Function.Embedding.subtype _
  obtain ⟨O,instO,e,reads⟩ := independent_coordinates (Θ := Θ × ZMod r) a inc (fun j => j.property.1)
  let := instO
  have count := background_average (U := U) e stock cat subset r avg good half
  apply count.trans; apply Nat.mul_le_mul_left; apply sum_le_sum
  intro draw _; dsimp only [inventory]
  rw [(reads draw).1]
  apply sum_le_sum; intro q _; apply card_le_card; intro w hw
  have pr : (e draw).2.1=(fun b => draw b.val) := funext (reads draw).2
  simp only [mem_filter,mem_univ,true_and,good,pr] at hw ⊢; exact hw

end Sweep
