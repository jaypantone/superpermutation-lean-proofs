import Crest.Palette
import Crest.Uniform
import Radius.Independent

/-! Integrate the foreign palette against the fixed-line event. -/
namespace Crest
open Finset Round4.Catalogue Round4.GuardSampling Round4.AffineBlocks
variable {M m d r h J : ℕ} [NeZero M] [NeZero r]
variable {K Θ α : Type} [Field K] [Fintype K] [DecidableEq K] [Fintype Θ] [DecidableEq α]
variable {x : Fin (d+3) ≃ Option K} {a : Line K}
attribute [local instance 10] Classical.propDecidable

def marked (embed : Point (d+3) K ↪ α) (q : Shape (d+1) M) (r h : ℕ) [NeZero r]
    (w : (Guards x a ↪ Sites M) × (Neighbour x a → Θ × ZMod r)) (b : Neighbour x a) :=
  LineHit b embed r h w.1 ∧ (w.2 b).2 ∈ swatches r (positions ((privateGuards b).trans w.1)) q

set_option maxHeartbeats 1000000 in
theorem marked_cost (Θ : Type) [Fintype Θ] (s : SampleScale r M d h J)
    (b : Neighbour x a) (embed : Point (d+3) K ↪ α) (q : Shape (d+1) M)
    (many : d+1 ≤ Fintype.card (Guards x a)) (st : M=m+Fintype.card (Guards x a)) (mp : 0<m)
    (overhead : (r:ℝ)*(4*r+Fintype.card (Guards x a)+2)/M≤0.009) :
    let U := Guards x a ↪ Sites M
    let V := Neighbour x a → Θ × ZMod r
    let E := (univ : Finset (U×V)).filter fun w => marked embed q r h w b
    m*E.card ≤ (80*root r)*(2^11*root r*bits r)*Fintype.card (U×V) := by
  classical
  intro U V E
  let inc : Fin 1 ↪ Neighbour x a := ⟨fun _ => b, fun _ _ _ => Subsingleton.elim ..⟩
  let ok := LineHit (M:=M) b embed r h
  let menu (w : U) (_ : Fin 1) := swatches r (positions ((privateGuards b).trans w)) q
  have opt (w : U) (i : Fin 1) : (menu w i).card≤2^11*root r*bits r := swatches_card s.roles _ _
  have bill : m^1*(univ.filter ok).card ≤ (80*root r*Fintype.card (ZMod r))^1*Fintype.card U := by
    rw [pow_one,pow_one,ZMod.card]
    have h0 := line_budget s b embed many st mp overhead
    have h1 : (m:ℝ)*(univ.filter ok).card≤80*(root r:ℝ)*r*Fintype.card U := calc
      _ ≤ 80*(r:ℝ)*Real.sqrt r*Fintype.card U := h0
      _ ≤ 80*(r:ℝ)*root r*Fintype.card U := by
        have e : Real.sqrt r ≤ (root r:ℝ) := Nat.le_ceil _
        gcongr
      _ = _ := by ring
    exact_mod_cast h1
  have price := Radius.integrated (P:=80*root r) (C:=2^11*root r*bits r) (m:=m)
    (Θ:=Θ) inc ok menu opt (by rw [ZMod.card]; have := s.roles; omega) bill
  dsimp only at price
  rw [pow_one,pow_one] at price
  apply le_trans _ price
  apply Nat.mul_le_mul_left; apply card_le_card
  intro w z
  obtain ⟨_,hit,small⟩ := mem_filter.mp z
  exact mem_filter.mpr ⟨mem_univ _,hit,fun i => small⟩

set_option maxHeartbeats 1000000 in
theorem joint (Θ : Type) [Fintype Θ] (s : SampleScale r M d h J)
    (embed : Point (d+3) K ↪ α) (q : Shape (d+1) M)
    (many : d+1 ≤ Fintype.card (Guards x a)) (st : M=m+Fintype.card (Guards x a)) (mp : 0<m)
    (overhead : (r:ℝ)*(4*r+Fintype.card (Guards x a)+2)/M≤0.009) (width : Fintype.card K ≤ r) :
    let U := Guards x a ↪ Sites M
    let V := Neighbour x a → Θ × ZMod r
    let A := (univ : Finset (U×V)).filter fun w => ∃ b, marked embed q r h w b
    m*A.card ≤ 2^20*r^3*bits r*Fintype.card (U×V) := by
  classical
  intro U V A
  let B (b : Neighbour x a) := (univ : Finset (U×V)).filter fun w => marked embed q r h w b
  have sub : A⊆univ.biUnion B := by
    intro w hw
    obtain ⟨b,e⟩ := (mem_filter.mp hw).2
    exact mem_biUnion.mpr ⟨b,mem_univ _,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  have count : Fintype.card (Neighbour x a) ≤ r^2 :=
    (neighbour_count x a).trans (by rw [s.labels,sq]; exact Nat.mul_le_mul_left _ width)
  have sq : root r*root r ≤ 4*r := by
    have hv := pow_le_pow_left₀ (by positivity)
      (root_bounds (show 1≤r by have := s.roles; omega)).2.2 2
    rw [mul_pow,Real.sq_sqrt (by positivity)] at hv
    exact_mod_cast (show (root r:ℝ) * root r ≤ 4*r by linarith)
  calc
    _ ≤ m * ∑ b, (B b).card := Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)
    _ = ∑ b, m*(B b).card := mul_sum ..
    _ ≤ ∑ _b : Neighbour x a, (80*root r)*(2^11*root r*bits r)*Fintype.card (U×V) :=
      sum_le_sum fun b _ => marked_cost Θ s b embed q many st mp overhead
    _ = 163840 * Fintype.card (Neighbour x a) * (root r*root r) * bits r * Fintype.card (U×V) := by
      rw [sum_const,card_univ,smul_eq_mul]; ring
    _ ≤ 163840 * r^2 * (4*r) * bits r * Fintype.card (U×V) := by gcongr
    _ = 655360 * r^3 * bits r * Fintype.card (U×V) := by ring
    _ ≤ _ := by gcongr; decide
end Crest
