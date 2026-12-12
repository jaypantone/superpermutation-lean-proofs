import Round4.ContourSeparation
import Quantitative.ContourCollection

variable [Wave.Plan]

namespace Round4.AffineBlocks
open Round4.Catalogue Round4.GuardSampling Round4.PeriodicRepair CoefficientTwoPrecision
open FiniteRoles SourceFamilyAdapter SourceAdvancement SourceUniverse SuperpermutationUpperBound ContourCollection
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {M d r h : Nat} [NeZero M] {x : Fin (d+3) ≃ Option K} {controls old : List Nat}
variable {E : Finset (Equiv.Perm (Fin (d+2)))} {cats : Line K → Finset (Shape (d+1) M)}

private theorem sum_floors {alphabet : List Nat} {z : Nat} (L : List (SourceContour alphabet z))
    (a : Nat) (floor : ∀ C∈L, a≤25*C.rows.length) : L.length*a≤25*(sourceRows L).length := by
  induction L with
  | nil => simp [sourceRows]
  | cons C rest ih =>
    have first := floor C (by simp)
    have tail := ih (fun D h => floor D (List.mem_cons_of_mem _ h))
    simp only [List.length_cons,Nat.succ_mul,sourceRows,List.flatMap_cons,List.length_append,Nat.mul_add] at *
    omega

/-- The realized rows across every line, surviving cell and offset form
one canonical list. Its integer counts can be used directly by the
ordinary-word width constructor. -/
theorem contour_inventory (A : StageAlphabet x controls old M)
    (valid : ∀ a, ∀ q∈cats a, RawGeometry r h q ∧ BalancedShape r q)
    (compatible : ∀ a, ∀ q∈cats a, ∀ q'∈cats a, q≠q' → ∀ dir dir' n n' z z',
      ((sweepSites q dir n z)∩(sweepSites q' dir' n' z')).card<d+1)
    (sign : ∀ σ∈E, ∀ τ∈E, Equiv.Perm.sign (circlePerm (axis σ))=Equiv.Perm.sign (circlePerm (axis τ)))
    (rk : d+3=r) (hr : Wave.floor≤r) (odd : Odd r) (period : Radius.period∣r) (aligned : r∣M)
    (deep : 2^120*r^3≤M) (res : r%3=2) (positive : 0<old.length) (nd : (controls++old).Nodup) (sat : 9∉controls++old) :
    let N := Fintype.card (Cell A r h E cats × Fin (r/Radius.period))
    ∃ L : List (SourceContour (controls++old) (M+(d+2)-1)),
      (∀ row∈sourceRows L, InsertionAbove controls old row.base) ∧
      (sourceRows L).Pairwise (fun f g => ¬CyclicEq f.base g.base) ∧
      N*(25*(r-2)-1)*M^2≤25*(sourceRows L).length ∧
      ((sourceRows L).map Row.charge).sum=2*(r-1)*M*N ∧ (circles L).length≤2*(r-1)^2*N := by
  classical
  intro N
  have big := Wave.giant hr
  have hk : Arrow.Sized (d+2) := ⟨by omega,by omega⟩
  let P (i : Cell A r h E cats) := (cell_program A i rk hr period aligned deep hk (valid _ _ i.2.1.property).1 positive nd sat).some
  let T : Finset (Cell A r h E cats × Fin (r/Radius.period)) := Finset.univ
  let localC (i : T) := (local_contour (P i.val.1) i.val.2 (valid _ _ i.val.1.2.1.property).1).some
  let C (i : T) := (localC i).contour
  have tN : T.card=N := Finset.card_univ
  have nz : 2<M := by have hh := Nat.one_le_pow 3 r (by omega); omega
  letI : Fact (1<M) := ⟨by omega⟩
  have r1 : r-1=d+2 := by omega
  have r2 : r-2=d+2-1 := by omega
  have counts := collection_counts T C r M
    (fun i => by rw [r1]; exact (localC i).charge.trans (by ring)) (fun i => by rw [r1]; exact (localC i).ports)
  rw [tN] at counts
  refine ⟨collection T C,collection_insertion T C controls old (fun i => (localC i).insertions),
    collection_distinct T C (fun i => (localC i).distinct) ?_,?_,counts.1.trans (by ring),counts.2.trans_eq (by ring)⟩
  · intro i j ne f hf g hg hit
    obtain ⟨F⟩ := (localC i).emitted f hf
    obtain ⟨G⟩ := (localC j).emitted g hg
    exact ne (Subtype.ext (contour_index_unique P valid compatible sign rk (by omega) odd nz _ _ _ _ F G hit))
  · have each (i : T) : (25*(r-2)-1)*M^2≤25*(C i).rows.length := by
      have z := (localC i).floor; rw [← r2] at z
      have sub : 25*(r-2)=25*(r-2)-1+1 := by omega
      have e : 25*(r-2)*M^2=(25*(r-2)-1)*M^2+M^2 := by conv_lhs => rw [sub]; simp [Nat.add_mul]
      change _≤25*(localC i).contour.rows.length; omega
    have lower := sum_floors (collection T C) _ (collection_forall T C _ each)
    rwa [collection_length,tN,← Nat.mul_assoc] at lower

end Round4.AffineBlocks
