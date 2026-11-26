import Round4.RepairProgram

namespace Round4.PeriodicRepair
open CoefficientTwoPrecision.MacroCatalogue

/-- Charge both batches of each parking macro, and the first normal batch
after a nonempty parking run. Consecutive parking macros share one cleanup. -/
def changedBatches : Bool → List Macro → Nat
  | _, [] => 0
  | parked, .normal :: xs => parked.toNat + changedBatches false xs
  | _, .parking _ :: xs => 2 + changedBatches true xs

private theorem leading_normals (n : Nat) (xs : List Macro) :
    changedBatches false (List.replicate n .normal ++ xs) = changedBatches false xs := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ, changedBatches] using ih

private theorem parked_before_normals (pairs n : Nat) (hn : 0 < n) (xs : List Macro) :
    changedBatches false (List.replicate pairs (.parking false) ++ List.replicate n .normal ++ xs)
      ≤ 2*pairs + 1 + changedBatches false xs := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h (i : Nat) (b : Bool) :
      changedBatches b (List.replicate i (.parking false) ++ List.replicate (m+1) .normal ++ xs)
      ≤ 2*i + 1 + changedBatches false xs := by
    induction i generalizing b with
    | zero =>
      simp [List.replicate_succ, changedBatches, leading_normals]
      cases b <;> simp
    | succ i ih =>
      simp only [List.replicate_succ, List.cons_append, changedBatches]
      have hprev := ih true
      simp only [List.replicate_succ] at hprev
      omega
  exact h pairs false

theorem changed_in_compiled {k H phase cost} {ws : List (Window k H)} {middle : List Macro}
    (compiled : Compiled phase ws middle cost) (rest : List Macro) :
    changedBatches false (middle ++ rest) ≤ cost + changedBatches false rest := by
  induction compiled with
  | nil => simp
  | @cons ph w ws a mid cost h tail ih =>
    rw [List.append_assoc]
    change changedBatches false (((_ ++ _) ++ _) ++ _) ≤ _
    rw [List.append_assoc, List.append_assoc, leading_normals, ← List.append_assoc]
    have hp := parked_before_normals a.pairs a.after_ h.cleanup (mid ++ rest)
    omega

theorem changed_in_closed {k H cost ws middle} (compiled : @Compiled k H 1 ws middle cost)
    (extra normals : Nat) (hn : 0 < normals) :
    changedBatches false (.normal :: (middle ++ List.replicate extra (.parking false) ++
      List.replicate normals .normal)) ≤ cost + 2*extra + 1 := by
  simp only [changedBatches, Bool.toNat_false, Nat.zero_add, List.append_assoc]
  have hm := changed_in_compiled compiled (List.replicate extra (.parking false) ++
    List.replicate normals .normal)
  have he := parked_before_normals extra normals hn []
  simp only [List.append_nil, changedBatches, Nat.add_zero] at he
  omega

end Round4.PeriodicRepair

namespace Round4.PeriodicRepair
open CoefficientTwoPrecision.MacroCatalogue

/-- Every compiled repair window uses the normal target order for parking.
This records the restriction required when applying physical_phase_sweep. -/
theorem compiled_parking_order {k H phase cost : Nat} {windows : List (Window k H)} {p : List Macro}
    (w : Compiled phase windows p cost) : Macro.parking true ∉ p := by
  induction w with
  | nil => simp
  | cons valid tail ih =>
    simp [IntervalRepair.program,ih]

end Round4.PeriodicRepair
