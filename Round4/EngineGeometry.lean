import Round4.SectionOne
import Round4.ChangedBatches
import Quantitative.PhysicalJointStates
import Quantitative.BatchSafety

namespace Round4.Catalogue
open Finset CoefficientTwoPrecision
open RobustMatching BatchSafety PhysicalJointStates JointStates

/-- Every raw shape in Section 1 meets the actual robust-frame hypothesis
of the pinned literal contour construction. -/
theorem raw_robust {d M r h : Nat} [NeZero M] {q : Shape (d+1) M} (raw : RawGeometry r h q) :
    Robust (fun i => cutValue (q i)) := by
  intro a b e lo hi eq
  let L := 1000000*r^2
  have bound : |e| ≤ 6*(L:ℤ)+20 := by rw [abs_le]; constructor <;> omega
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some j =>
      exfalso; apply raw.zeroSeparated j.val.2 j.val.1 j.property.symm (-e) (by simpa [L] using bound)
      simp only [difference,cutValue] at eq
      push_cast; linear_combination -eq
  | some i =>
    cases b with
    | none =>
      exfalso; apply raw.zeroSeparated i.val.2 i.val.1 i.property.symm e bound
      simpa [difference,cutValue] using eq
    | some j =>
      have matched := raw.coding.differences i.val.1 i.val.2 j.val.1 j.val.2 i.property j.property e bound
        (by simpa [difference,cutValue,sub_eq_iff_eq_add,add_comm] using eq)
      exact congrArg some (Subtype.ext (Prod.ext matched.1 matched.2))

/-- At every normal or fixed-order parking prefix, the pinned engine's
binary phases are exactly the corresponding sweep in physical slot order. -/
theorem physical_phase_sweep (k : Nat) (index : Index (k+1)) (ordinary : index.2.1=false) :
    ∃ (dir : Bool) (n : Nat), ∀ i : Fin (k+1),
      PhysicalJointStates.phase (k+1) index i = decide (i.val ∈ (sweepOrder (k+1) dir).take n) := by
  let ell := index.2.2.val
  have value (i) : PhysicalJointStates.phase (k+1) index i =
      decide (JointStates.phase (List.range (k+1)) ell i.rev.val=1) := by
    simp [PhysicalJointStates.phase,interpret,joint,menu,ordinary,ell]
  have count (xs : List Nat) (hx : xs.Nodup) (n i : Nat) :
      (xs.take n).count i=1 ↔ i∈xs.take n := by
    rw [(hx.sublist (List.take_sublist ..)).count]; split_ifs <;> simp_all
  by_cases first : ell<k+1
  · refine ⟨true,ell,fun i => ?_⟩
    rw [value]; apply decide_eq_decide.mpr
    simp only [JointStates.phase,List.length_range,ite_eq_left first]
    rw [count _ List.nodup_range,sweep_mem]
    simp [Fin.val_rev]
  · by_cases second : ell<2*(k+1)
    · refine ⟨false,ell-(k+1),fun i => ?_⟩
      rw [value]; apply decide_eq_decide.mpr
      simp only [JointStates.phase,List.length_range,ite_eq_right first,ite_eq_left second]
      rw [count _ (List.nodup_reverse.mpr List.nodup_range)]
      change i.rev.val ∈ (sweepOrder (k+1) true).take _ ↔ _
      rw [sweep_mem,sweep_mem]
      simp only [Bool.false_eq_true,ite_false,ite_true,Fin.val_rev]
      have := i.isLt; omega
    · refine ⟨false,0,fun i => ?_⟩
      simp [value,JointStates.phase,first,second]

end Round4.Catalogue


