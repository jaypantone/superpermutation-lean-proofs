import Round4.PaddedTimes

namespace Round4.AffineBlocks
open Finset Round4.Catalogue Round4.GuardPatterns Round4.GuardSampling Round4.RendererRanks Round4.PeriodicRepair
open CoefficientTwoPrecision.RepairIntervals
variable {K Θ : Type} [Field K] [Fintype K] [DecidableEq K] [Fintype Θ]
variable {M m d r h J : Nat} [NeZero M]
attribute [local instance 10] Classical.propDecidable

/-- Fix the current block catalogue first. Each other block's coordinate
in the remaining product still has the original single-shape marginal. -/
theorem coordinate_marginal {B V : Type} [Fintype B] [DecidableEq B] [DecidableEq V]
    (b : B) (cat : Θ → Finset V) (v : V) (N : Nat)
    (marg : N*(univ.filter (fun θ => v∈cat θ)).card≤Fintype.card Θ) :
    N*(univ.filter (fun θ : B → Θ => v∈cat (θ b))).card≤Fintype.card (B → Θ) := by
  classical
  let e := Equiv.funSplitAt b Θ
  let O := {z : B // z≠b} → Θ
  let hit := univ.filter (fun θ => v∈cat θ)
  let all := univ.filter (fun θ : B → Θ => v∈cat (θ b))
  have keep : all.map e.toEmbedding⊆hit ×ˢ (univ : Finset O) := by
    intro p hp; obtain ⟨θ,hθ,rfl⟩ := mem_map.mp hp
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hθ).2⟩,mem_univ _⟩
  have size := card_le_card keep
  rw [card_map,card_product,card_univ] at size
  change N*all.card≤_
  calc
    _ ≤ N*(hit.card*Fintype.card O) := Nat.mul_le_mul_left _ size
    _ ≤ Fintype.card Θ*Fintype.card O := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ marg
    _ = _ := by rw [← Fintype.card_prod]; exact (Fintype.card_congr e).symm

private theorem joint_count {U V : Type} [Fintype U] [Fintype V] (P : U → Prop) (Q : U → V → Prop) :
    ((univ : Finset (U×V)).filter (fun w => P w.1 ∧ Q w.1 w.2)).card=
      ∑ u∈univ.filter P, (univ.filter (Q u)).card := by
  classical
  simp only [card_filter,Fintype.sum_prod_type,sum_filter]
  apply sum_congr rfl; intro u _; by_cases h : P u <;> simp [h]

private theorem ordered_sum {U : Type} {A B : Finset U} {f g : U → Nat}
    (sub : A⊆B) (cost : ∀ w∈A, f w≤g w) : (∑ w∈A, f w)≤∑ w∈B, g w :=
  (sum_le_sum cost).trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))

private theorem padded_joint {U V I : Type} [Fintype U] [Fintype V] [Fintype I]
    (P : I → U → Prop) (Q : I → U → V → Prop) (label : I → ZMod M × Flag)
    (flags : U×V → Finset (ZMod M × Flag)) {W : Nat}
    (explains : ∀ w e, e∈flags w → ∃ i, label i=e ∧ P i w.1 ∧ Q i w.1 w.2)
    (count : Fintype.card I≤M*W*r^2)
    (each : ∀ i, m*(∑ w∈univ.filter (P i), (univ.filter (Q i w)).card)≤513*Fintype.card U*Fintype.card V) :
    m*((univ : Finset (U×V)).filter (fun w => M<100*r*(forbiddenCuts (flags w) 393).card)).card≤
      2^28*W*r^3*Fintype.card (U×V) := by
  classical
  let E (i : I) := (univ : Finset (U×V)).filter (fun w => P i w.1 ∧ Q i w.1 w.2)
  apply padded_loss flags E (fun _ => label) _ count
  · intro i
    change m*((univ : Finset (U×V)).filter (fun w => P i w.1 ∧ Q i w.1 w.2)).card≤_
    rw [joint_count (P i) (Q i),Fintype.card_prod,← Nat.mul_assoc]; exact each i
  · intro w e he; obtain ⟨i,eq,one,two⟩ := explains w e he
    simp only [mem_image,mem_filter,mem_univ,true_and,E]
    exact ⟨i,⟨one,two⟩,eq⟩

set_option maxHeartbeats 900000 in
/-- The d₅ budget after independent catalogue selection. Each actual
flag supplies its single-time decoding and native/gap test. Markov's
inequality charges only the union of the paid cuts. -/
theorem flag_budget {x : Fin (d+3) ↪ K} {a : Line K} (s : SampleScale r M d h J)
    (st : M=m+Fintype.card (Guards x a)) (mp : 0<m) (room : (d+2)^4≤m)
    (wide : (r:ℝ)*(4*r+2*0+Fintype.card (Guards x a)+2)/M≤0.25)
    (q : Shape (d+1) M) (rawQ : RawGeometry r h q) (stock : Finset (Shape (d+1) M))
    (cat : Θ → Finset (Shape (d+1) M)) (subset : ∀ θ, cat θ⊆stock)
    (geom : ∀ v∈stock, GapShape (h-1) v) (gp : 0<h-1) (size : 2*(d+2)<M)
    (marg : ∀ v, 72*r^2*(univ.filter (fun θ => v∈cat θ)).card≤Fintype.card Θ)
    (role : Neighbour x a → Option Nat) (slot : Fin (d+2) → Nat)
    (flags : (Guards x a ↪ Sites M) × (Neighbour x a → Θ) → Finset (ZMod M × Flag))
    (explains : ∀ w, ∀ e∈flags w, ∃ (b : Neighbour x a) (j u : Fin (d+2)),
      e.2=(role b,slot j) ∧ possibleMobile q e.1 b j u h r 0 w.1 ∧
      ∃ v∈cat (w.2 b), SingleTime q e.1 j u (fun l => site w.1 (privateGuards b l)) v) :
    let Ω := (Guards x a ↪ Sites M) × (Neighbour x a → Θ)
    let bad := (univ : Finset Ω).filter (fun w => M<100*r*(forbiddenCuts (flags w) 393).card)
    m*bad.card≤2^28*(r*Fintype.card K)*r^3*Fintype.card Ω := by
  classical
  intro Ω bad
  let I := ZMod M × Neighbour x a × Fin (d+2) × Fin (d+2)
  let P (i : I) (w : Guards x a ↪ Sites M) := possibleMobile q i.1 i.2.1 i.2.2.1 i.2.2.2 h r 0 w
  let Q (i : I) (w : Guards x a ↪ Sites M) (θ : Neighbour x a → Θ) :=
    ∃ v∈cat (θ i.2.1), SingleTime q i.1 i.2.2.1 i.2.2.2 (fun l => site w (privateGuards i.2.1 l)) v
  let label (i : I) := (i.1,(role i.2.1,slot i.2.2.1))
  apply padded_joint (M := M) (m := m) (r := r) (W := r*Fintype.card K) P Q label flags
  · intro w e he; obtain ⟨b,j,u,roles,hit,decode⟩ := explains w e he
    exact ⟨(e.1,b,j,u),Prod.ext rfl roles.symm,hit,decode⟩
  · simp only [I,Fintype.card_prod,ZMod.card,Fintype.card_fin]
    have dr := s.labels
    calc
      _ ≤ M*((r*Fintype.card K)*(r*r)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (dr ▸ neighbour_count x a) (Nat.mul_le_mul (by omega) (by omega)))
      _ = _ := by ring
  · rintro ⟨t,b,j,u⟩
    let chosen (θ : Neighbour x a → Θ) := cat (θ b)
    have bound := filtered_time_budget s st mp room wide q rawQ t b j u stock chosen
      (fun θ => subset (θ b)) geom gp size (fun v => coordinate_marginal b cat v _ (marg v))
    apply le_trans _ bound
    apply Nat.mul_le_mul_left; apply ordered_sum
    · intro w hw; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2⟩
    · intro w _; apply card_le_card; intro θ ht
      simp only [mem_filter,mem_univ,true_and] at ht ⊢; exact ht

end Round4.AffineBlocks

