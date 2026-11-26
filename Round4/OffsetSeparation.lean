import Round4.SlotReturn

namespace Round4.PeriodicRepair
open CoefficientTwoPrecision FiniteRoles FiniteJointStates MacroCatalogue PositiveParking
variable {C : Type} {k M : Nat} [NeZero M]

/-- Distinct normal-start residues give different names at every fixed
role, independently of the initial linearization chosen for the circle. -/
theorem offset_separation (A : Role k ≃ C) (u v : Fin (k+1)) (role : Role k)
    (equal : FiniteRoles.execute (offsetWord k u) A role=FiniteRoles.execute (offsetWord k v) A role) : u=v := by
  let B := FiniteRoles.execute (offsetWord k u) A
  let C' := FiniteRoles.execute (offsetWord k v) A
  let name := B role
  have bm : B.symm name=role := B.symm_apply_apply _
  have cm : C'.symm name=role := C'.symm_apply_eq.mpr equal
  let p := (A.symm name).map Fin.val
  have hp : roleIndex p≤k := by
    dsimp [p]; cases e : A.symm name with
    | none => simp [roleIndex]
    | some i => simp [roleIndex]
  have index (z : Fin (k+1)) : roleIndex (((FiniteRoles.execute (offsetWord k z) A).symm name).map Fin.val)=
      (roleIndex p+z.val)%(k+1) := by
    rw [← token_position,offset_map]; exact normal_repeated_roleIndex k z p hp
  have left := index u; change roleIndex ((B.symm name).map Fin.val)=_ at left
  have right := index v; change roleIndex ((C'.symm name).map Fin.val)=_ at right
  rw [bm] at left; rw [cm] at right
  have eq : Nat.ModEq (k+1) u.val v.val := Nat.ModEq.add_left_cancel' (roleIndex p) (left.symm.trans right)
  exact Fin.ext (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt u.isLt,Nat.mod_eq_of_lt v.isLt] using eq)

/-- Shared-height matching is impossible for any two distinct retained
offsets of the same repaired program, even across a cyclic boundary. -/
theorem same_program_offset (p : List Macro) (count : batchCount p=M) (normal : k+1∣normalCount p)
    (A : Role k ≃ C) (u v : Fin (k+1)) (j : Fin k) (n n' : Nat)
    (height : ((((FiniteProgram.word k p).take n).count j:Nat):ZMod M)=(((FiniteProgram.word k p).take n').count j:Nat))
    (name : FiniteRoles.execute ((FiniteProgram.word k p).take n) (FiniteRoles.execute (offsetWord k u) A) (some j)=
      FiniteRoles.execute ((FiniteProgram.word k p).take n') (FiniteRoles.execute (offsetWord k v) A) (some j)) : u=v := by
  let word := FiniteProgram.word k p
  let action (t : Nat) := FiniteRoles.execute (word.take t) (Equiv.refl (Role k))
  have fixed : action n (some j)=action n' (some j) := program_resident_of_height p count normal _ j n n' height
  have read (t : Nat) (B : Role k ≃ C) : FiniteRoles.execute (word.take t) B (some j)=B (action t (some j)) :=
    congrArg (fun e : Role k ≃ C => e (some j)) (execute_trans (word.take t) (Equiv.refl _) B)
  change FiniteRoles.execute (word.take n) _ (some j)=FiniteRoles.execute (word.take n') _ (some j) at name
  rw [read,read,fixed] at name
  exact offset_separation A u v _ name

end Round4.PeriodicRepair

