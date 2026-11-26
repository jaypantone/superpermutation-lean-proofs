import Round4.TraceFrames
import Quantitative.BatchTime

namespace Round4.PeriodicRepair
open PositiveParking Round4.RendererRanks CoefficientTwoPrecision MacroCatalogue
variable {C : Type} {M k H : Nat} [NeZero M]

/-- Track the position of a fixed named control under the actual finite
role swaps. The natural-number engine and the finite role bijection give
the same position at every target. -/
theorem token_position (word : List (Fin k)) (initial : FiniteRoles.Role k ≃ C) (v : C) :
    execute PositiveParking.star (word.map Fin.val) ((initial.symm v).map Fin.val)=
      (((FiniteRoles.execute word initial).symm v).map Fin.val) := by
  induction word generalizing initial with
  | nil => rfl
  | cons target rest ih =>
    let sw := Equiv.swap none (some target)
    have one (o : Option (Fin k)) : PositiveParking.star target.val (o.map Fin.val)=((sw o).map Fin.val) := by
      cases o with
      | none => simp [sw]
      | some i =>
        by_cases eq : i=target
        · subst i; simp [sw]
        · have ne : i.val≠target.val := fun h => eq (Fin.ext h)
          simp [sw,Equiv.swap_apply_of_ne_of_ne,eq,ne,PositiveParking.star]
    change execute PositiveParking.star (rest.map Fin.val) (PositiveParking.star target.val ((initial.symm v).map Fin.val))=_
    rw [one]; exact ih (FiniteRoles.update target initial)

def offsetWord (k offset : Nat) := (List.replicate offset (List.finRange k)).flatten

theorem offset_map (k offset : Nat) :
    (offsetWord k offset).map Fin.val=repeatWord offset (List.range k) := by
  induction offset with
  | zero => rfl
  | succ n ih => simp only [offsetWord,List.replicate_succ,List.flatten_cons,List.map_append,NormalContour.map_finRange_val,repeatWord] at ih ⊢; rw [ih]

/-- If the batch/role/slot triple was flagged at the phase-zero
linearization, no retained offset can place the flagged name there. -/
theorem occupied_excluded {p : List Macro} {cut : ZMod M} (hk : 0<k) (count : batchCount p=M)
    (flags : Finset (ZMod M × Flag)) (safe : ∀ e∈flags, ∀ u within : Nat, within≤k →
      execute PositiveParking.star ((programWord k p).take ((e.1-cut).val*k+within))
        (execute PositiveParking.star (repeatWord (H*u) (List.range k)) e.2.1)≠some e.2.2)
    (initial : FiniteRoles.Role k ≃ C) (u : Nat) (n : Nat) (hn : n<(FiniteProgram.word k p).length)
    (v : C) (j : Fin k) (flag : (cut+(n/k:Nat),((initial.symm v).map Fin.val,j.rev.val))∈flags) :
    FiniteRoles.execute ((FiniteProgram.word k p).take n) (FiniteRoles.execute (offsetWord k (H*u)) initial) (some j.rev)≠v := by
  let word := (FiniteProgram.word k p).take n
  let assignment := FiniteRoles.execute (offsetWord k (H*u)) initial
  have small := BatchTime.batch_time_lt hk (FiniteProgram.batches k p) (FiniteProgram.batches_orders k p)
    ((FiniteProgram.batches_length k p).trans count) n hn
  have avoid := safe _ flag u (n%k) (Nat.mod_lt _ hk).le
  have absolute : (cut+(n/k:Nat)-cut : ZMod M).val=n/k := by rw [add_sub_cancel_left,ZMod.val_natCast_of_lt small]
  change execute PositiveParking.star ((programWord k p).take ((cut+(n/k:Nat)-cut:ZMod M).val*k+n%k))
    (execute PositiveParking.star (repeatWord (H*u) (List.range k)) ((initial.symm v).map Fin.val))≠some j.rev.val at avoid
  rw [absolute,Nat.div_add_mod' n k,← offset_map,token_position] at avoid
  have map : word.map Fin.val=(programWord k p).take n := by simp [word,List.map_take,FiniteProgram.word_map]
  rw [← map,token_position] at avoid
  intro same
  have eq : (FiniteRoles.execute word assignment).symm v=some j.rev :=
    (FiniteRoles.execute word assignment).symm_apply_eq.mpr same.symm
  exact avoid (congrArg (Option.map Fin.val) eq)

end Round4.PeriodicRepair

