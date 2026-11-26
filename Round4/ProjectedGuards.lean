import Round4.DisjointScreenBudget

namespace Round4.GuardSampling
open Finset Real Round4.Catalogue
variable {M r d h J m G : Nat} [NeZero M] {O : Type} [Fintype O]
attribute [local instance 10] Classical.propDecidable

/-- The disjoint screen in Section 2, with the actual marked guard, all
other stationary guard sites, and the centered sum from (3). -/
noncomputable def projectedGuards (O : Type) [Fintype O] (d M : Nat) [NeZero M]
    (mark : O) (t B : Nat) : Finset (GuardDraw O d M) :=
  univ.filter fun w =>
    let z := (w (.inl mark)).val
    let y (i : Fin (d+1)) := (w (.inr i)).val
    (∀ i, y i ∉ precedingArc z t) ∧ z+(∑ i, y i)-((d+2:Nat):ZMod M)*z ∈ signedBox M B

private theorem projected_subset (mark : O) (t B : Nat) :
    projectedGuards O d M mark t B ⊆ disjointHits O d M t B
      (fun y => (y mark).val) (fun y rest => (∑ i, rest i)-((d+1:Nat):ZMod M)*(y mark).val) := by
  intro w hw
  obtain ⟨avoid,center⟩ := (mem_filter.mp hw).2
  refine mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ?_⟩
  refine ⟨mem_univ _,fun i => avoid i.castSucc,?_⟩
  let z := (w (.inl mark)).val
  let y (i : Fin (d+1)) := (w (.inr i)).val
  change z+(∑ i, y i)-((d+2:Nat):ZMod M)*z ∈ _ at center
  change y (Fin.last d)+((∑ i : Fin d, y i.castSucc)-((d+1:Nat):ZMod M)*z) ∈ _
  rw [Fin.sum_univ_castSucc] at center
  convert center using 1
  push_cast; ring

/-- The normalized original-law mass of the union in (4), expressed with
integer guard placements and the ordinary real square root of r. -/
theorem projected_guard_budget {C Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (s : SampleScale r M d h J) (tot : G=Fintype.card O+d+1) (stage : M=m+G) (mp : 0<m)
    (overhead : (r:ℝ)*(4*r+G+2)/M ≤ 0.009) (D : Nat) (choices : Finset C)
    (count : choices.card ≤ D^2*r^2) (order : C → Ω ≃ GuardDraw O d M) (mark : C → O) :
    let B := 112*r*⌈√(r:ℝ)⌉₊
    let hit := choices.biUnion fun c => (projectedGuards O d M (mark c) (h-4*r) B).image (order c).symm
    (m:ℝ)*hit.card ≤ 80*(D:ℝ)^2*(r:ℝ)^2*√(r:ℝ)*Fintype.card Ω := by
  let B := 112*r*⌈√(r:ℝ)⌉₊
  let z (c : C) (y : O ↪ Sites M) := (y (mark c)).val
  let f (c : C) (y : O ↪ Sites M) (rest : Fin d → ZMod M) := (∑ i, rest i)-((d+1:Nat):ZMod M)*z c y
  let generous := choices.biUnion fun c => (disjointHits O d M (h-4*r) B (z c) (f c)).image (order c).symm
  let hit := choices.biUnion fun c => (projectedGuards O d M (mark c) (h-4*r) B).image (order c).symm
  have cover : hit ⊆ generous := by
    intro w hw; obtain ⟨c,hc,hm⟩ := mem_biUnion.mp hw
    exact mem_biUnion.mpr ⟨c,hc,image_subset_image (projected_subset (mark c) (h-4*r) B) hm⟩
  have cap := disjoint_screen_budget s tot stage mp overhead D choices count order z f
  change (m:ℝ)*hit.card ≤ _
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card cover)) (by positivity)).trans cap

end Round4.GuardSampling
