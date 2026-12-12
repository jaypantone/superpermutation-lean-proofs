import Arrow.Sequence
import Quantitative.FiniteProgram

namespace Arrow
open CoefficientTwoPrecision FiniteRoles PositiveSchedule PositiveParking
variable {k M : ℕ} {C : Type}

theorem labels_back {α : Type} (embed : C → α) (A : Role k ≃ C) (word : List (Fin k))
    (closed : FiniteRoles.execute word A=A) :
    executeLabels word (fun p => embed (lift A p)) = (fun p => embed (lift A p)) := by
  rw [ActualPrefix.executeLabels_map]
  have ok := execute_lift_agrees word A
  rw [closed] at ok
  funext p
  apply congrArg embed
  cases p with
  | none => exact ok.1
  | some i =>
    by_cases h : i<k
    · exact (ok.2 ⟨i,h⟩).trans (lift_stationary A ⟨i,h⟩).symm
    · suffices ∀ (w : List (Fin k)) (f : Option ℕ → C), executeLabels w f (some i) = f (some i) from
        this word (lift A)
      intro w
      induction w with
      | nil => intro _; rfl
      | cons j w ih =>
        intro f
        rw [executeLabels,ih]
        simp [updateLabels,star_other j.val i (by omega)]

namespace Clock
variable (hk : Sized k) (c : Clock (k+1) M)

theorem start_order (pos : 0<M) : ∃ rest, c.word hk = List.finRange k++rest := by
  have d := c.first
  have one : c.slow 0=true := by simpa [slow] using d
  obtain ⟨b,e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  unfold word batches
  rw [show List.range M=0::(List.range b).map Nat.succ by rw [e]; exact List.range_succ_eq_map]
  rw [List.map_cons,List.flatten_cons,one,normal]
  exact ⟨_,rfl⟩

theorem end_order (pos : 0<M) :
    (c.word hk).getLast? = some (⟨k-1,by have := hk.big; omega⟩ : Fin k) := by
  have hp := hk.big
  have last : c.slow (M-1)=true := by
    unfold slow; rw [Nat.sub_add_cancel pos]; exact decide_eq_true c.last
  change (part hk c M).getLast?=_
  have eq := c.next hk (M-1)
  rw [Nat.sub_add_cancel pos,last,normal] at eq
  rw [eq,List.getLast?_append,FiniteProgram.finRange_last k (by omega)]
  rfl

end Clock
end Arrow
