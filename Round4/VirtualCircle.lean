import Round4.TracePhases
import Quantitative.FiniteRoleExecution

namespace Round4.PeriodicRepair
open CoefficientTwoPrecision FiniteRoles
variable {C : Type} {k : Nat}

/-- Read the residents in slot order with the mobile at the chosen
virtual gap. The physical insertion gap of a rendered row is independent. -/
def reading (pre post : List (Fin k)) (A : Role k ≃ C) : List C :=
  pre.map (fun i => A (some i)) ++ A none :: post.map (fun i => A (some i))

private theorem read_move (pre post : List (Fin k)) (i : Fin k) (A : Role k ≃ C)
    (left : i∉pre) (right : i∉post) :
    reading pre (i::post) A=reading (pre++[i]) post (update i A) := by
  have old (xs : List (Fin k)) (absent : i∉xs) :
      xs.map (fun j => update i A (some j))=xs.map (fun j => A (some j)) := by
    apply List.map_congr_left; intro j hj; exact update_other i j A (fun eq => absent (eq ▸ hj))
  simp [reading,List.map_append,old pre left,old post right]

/-- Sweeping a consecutive list moves the virtual gap across exactly
those slots, conserving the entire reading with its names in order. -/
theorem read_sweep (pre moves post : List (Fin k)) (A : Role k ≃ C) (nd : (pre++moves++post).Nodup) :
    reading pre (moves++post) A=reading (pre++moves) post (FiniteRoles.execute moves A) := by
  induction moves generalizing pre A with
  | nil => simp [FiniteRoles.execute]
  | cons i moves ih =>
    have different := List.nodup_append.mp (show (pre++(i::(moves++post))).Nodup by simpa [List.append_assoc] using nd)
    have left : i∉pre := fun yes => different.2.2 i yes i (by simp) rfl
    have right := (List.nodup_cons.mp different.2.1).1
    have tail : ((pre++[i])++moves++post).Nodup := by simpa [List.append_assoc] using nd
    rw [List.cons_append,read_move pre (moves++post) i A left right]
    simpa only [FiniteRoles.execute,List.append_assoc,List.singleton_append] using ih (pre++[i]) (update i A) tail

theorem reverse_reading (pre post : List (Fin k)) (A : Role k ≃ C) :
    (reading pre post A).reverse=reading post.reverse pre.reverse A := by
  simp [reading,List.reverse_append,List.reverse_cons,List.map_reverse,List.append_assoc]

theorem boundary_turn (all : List (Fin k)) (A : Role k ≃ C) :
    (reading all [] A).IsRotated (reading [] all A) := by
  simpa [reading] using (List.isRotated_append (l := all.map (fun i => A (some i))) (l' := [A none]))

/-- Every complete ascending or descending sweep preserves the initial
cyclic role reading. The final boundary is used as the next initial one. -/
theorem batch_circle (all order : List (Fin k)) (A : Role k ≃ C) (nd : all.Nodup)
    (sweep : order=all ∨ order=all.reverse) :
    (reading [] all A).IsRotated (reading [] all (FiniteRoles.execute order A)) := by
  have asc (xs : List (Fin k)) (nodup : xs.Nodup) :
      (reading [] xs A).IsRotated (reading [] xs (FiniteRoles.execute xs A)) := by
    have move := read_sweep [] xs [] A (by simpa using nodup)
    simp only [List.nil_append,List.append_nil] at move
    exact move ▸ boundary_turn xs _
  rcases sweep with rfl|rfl
  · exact asc _ nd
  · have rev := (asc _ (List.nodup_reverse.mpr nd)).reverse
    simp only [reverse_reading,List.reverse_reverse,List.reverse_nil] at rev
    exact (boundary_turn _ _).symm.trans (rev.trans (boundary_turn _ _))

/-- Reading a proper prefix uses its actual number of swaps in its own
sweep direction. The returned gap is given in ordinary ascending order. -/
theorem prefix_circle (all order : List (Fin k)) (A : Role k ≃ C) (nd : all.Nodup)
    (sweep : order=all ∨ order=all.reverse) (p : Nat) :
    let B := FiniteRoles.execute (order.take p) A
    (order=all ∧ (reading [] all A).IsRotated (reading (all.take p) (all.drop p) B)) ∨
      (order=all.reverse ∧ (reading [] all A).IsRotated
        (reading (all.reverse.drop p).reverse (all.reverse.take p).reverse B)) := by
  intro B
  have move (xs : List (Fin k)) (d : xs.Nodup) :
      reading [] xs A=reading (xs.take p) (xs.drop p) (FiniteRoles.execute (xs.take p) A) := by
    have walk := read_sweep [] (xs.take p) (xs.drop p) A (by simpa using d)
    simpa using walk
  rcases sweep with rfl|rfl
  · exact Or.inl ⟨rfl,(move _ nd) ▸ List.IsRotated.refl _⟩
  · refine Or.inr ⟨rfl,?_⟩
    have rev := congrArg List.reverse (move all.reverse (List.nodup_reverse.mpr nd))
    simp only [reverse_reading,List.reverse_reverse,List.reverse_nil] at rev
    exact (boundary_turn all A).symm.trans (rev ▸ List.IsRotated.refl _)

end Round4.PeriodicRepair

