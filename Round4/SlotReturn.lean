import Round4.OffsetOccupancy
import Quantitative.FiniteJointStates

namespace Round4.PeriodicRepair
open CoefficientTwoPrecision FiniteRoles MacroCatalogue
variable {k M : Nat} [NeZero M] {C : Type}

private theorem exec_append (l u : List (Fin k)) (A : Role k ≃ C) :
    FiniteRoles.execute (l++u) A=FiniteRoles.execute u (FiniteRoles.execute l A) := by
  induction l generalizing A with
  | nil => rfl
  | cons i l ih => exact ih _

private theorem resident_fixed (word : List (Fin k)) (A : Role k ≃ C) (i : Fin k) (never : i∉word) :
    FiniteRoles.execute word A (some i)=A (some i) := by
  induction word generalizing A with
  | nil => rfl
  | cons j word ih =>
    have ne : i≠j := fun eq => never (List.mem_cons.mpr (Or.inl eq))
    have absent : i∉word := fun yes => never (List.mem_cons_of_mem _ yes)
    exact (ih (FiniteRoles.update j A) absent).trans (FiniteRoles.update_other j i A ne)

/-- If a slot's two prefix counts agree modulo M, either the intervening
arc or its complementary arc never updates this slot. The closed program
then puts the same named resident there at both times. -/
theorem resident_of_equal_height (word : List (Fin k)) (A : Role k ≃ C) (closed : FiniteRoles.execute word A=A)
    (i : Fin k) (count : word.count i=M) (n n' : Nat)
    (height : (((word.take n).count i:Nat):ZMod M)=((word.take n').count i:Nat)) :
    FiniteRoles.execute (word.take n) A (some i)=FiniteRoles.execute (word.take n') A (some i) := by
  wlog order : n≤n' generalizing n n'
  · exact (this n' n height.symm (by omega)).symm
  let pre := word.take n; let mid := (word.take n').drop n; let tail := word.drop n'
  have eq : pre++mid=word.take n' := by
    have split := List.take_append_drop n (word.take n')
    simpa [pre,mid,List.take_take,Nat.min_eq_left order] using split
  have all : (pre++mid)++tail=word := eq ▸ List.take_append_drop n' word
  have total := count; rw [← all,List.count_append,List.count_append] at total
  have zero : (mid.count i:ZMod M)=0 := by
    rw [← eq,List.count_append,Nat.cast_add] at height; change (pre.count i:ZMod M)=_ at height
    linear_combination -height
  have dvd := (ZMod.natCast_eq_zero_iff ..).mp zero
  by_cases less : mid.count i<M
  · have no := List.count_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt dvd less)
    rw [← eq,exec_append]; exact (resident_fixed mid _ i no).symm
  · have before := List.count_eq_zero.mp (show pre.count i=0 by omega)
    have after := List.count_eq_zero.mp (show tail.count i=0 by omega)
    have final := congrArg (fun x : Role k ≃ C => x (some i)) closed
    rw [← all,exec_append,resident_fixed tail _ _ after] at final
    rw [← eq]; exact (resident_fixed pre A i before).trans final.symm

/-- This closed-trace lemma uses the true number of visits to each
engine slot, and includes comparisons straddling the circular seam. -/
theorem program_resident_of_height (p : List Macro) (count : batchCount p=M) (normal : k+1∣normalCount p)
    (A : Role k ≃ C) (i : Fin k) (n n' : Nat)
    (height : ((((FiniteProgram.word k p).take n).count i:Nat):ZMod M)=
      (((FiniteProgram.word k p).take n').count i:Nat)) :
    FiniteRoles.execute ((FiniteProgram.word k p).take n) A (some i)=
      FiniteRoles.execute ((FiniteProgram.word k p).take n') A (some i) := by
  apply resident_of_equal_height _ A _ i _ n n' height
  · apply Equiv.ext; intro role
    have ag := FiniteRoles.execute_lift_agrees (FiniteProgram.word k p) A
    rw [FiniteProgram.program_labels_return k p normal] at ag
    cases role with
    | none => exact ag.1.symm
    | some j => exact (ag.2 j).symm.trans (FiniteRoles.lift_stationary A j)
  · have total := MacroCatalogue.program_count k p i.val i.isLt
    rw [← FiniteProgram.word_map,List.count_map_of_injective _ Fin.val Fin.val_injective] at total
    exact total.trans count

end Round4.PeriodicRepair

