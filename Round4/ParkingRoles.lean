import Round4.PeriodicRepair
import PositiveParking

namespace Round4.PeriodicRepair
open PositiveParking

/-- On the return half of a parking pair, a token retraces the outward
path. This includes both endpoints and prefixes beyond the end. -/
private theorem prefix_of_pair (w : List Nat) (i : Nat) (p : Option Nat) :
    ∃ t, execute star ((w ++ w.reverse).take i) p = execute star (w.take t) p := by
  by_cases hi : i ≤ w.length
  · exact ⟨i, by rw [List.take_append_of_le_length hi]⟩
  · let t := w.length - (i - w.length)
    refine ⟨t, ?_⟩
    rw [List.take_append, List.take_of_length_le (by omega : w.length ≤ i), List.take_reverse]
    change execute star (w ++ (w.drop t).reverse) p = _
    calc
      _ = execute star (w.take t ++ (w.drop t ++ (w.drop t).reverse)) p := by
        rw [← List.append_assoc, List.take_append_drop]
      _ = _ := by rw [execute_append, execute_reverse_cancel star star_involutive]

private theorem prefix_of_pairs (w : List Nat) (n i : Nat) (p : Option Nat) :
    ∃ t, execute star ((repeatWord n (w ++ w.reverse)).take i) p =
      execute star (w.take t) p := by
  induction n generalizing i with
  | zero => exact ⟨0, by simp [repeatWord]⟩
  | succ n ih =>
    rw [repeatWord]
    by_cases h : i ≤ (w ++ w.reverse).length
    · rw [List.take_append_of_le_length h]
      exact prefix_of_pair w i p
    · rw [List.take_append, List.take_of_length_le (by omega : (w ++ w.reverse).length ≤ i),
        execute_append, execute_reverse_cancel star star_involutive]
      exact ih _

/-- Exact two possible entrance ranks of a token seen in stationary slot j
during any prefix of any number of ordinary forward/reverse parking pairs. -/
theorem two_entrance_ranks (k pairs i j : Nat) (p : Option Nat)
    (hhit : execute star ((repeatWord pairs (List.range k ++ (List.range k).reverse)).take i) p =
      some j) : roleIndex p = j ∨ roleIndex p = j + 1 := by
  obtain ⟨t, ht⟩ := prefix_of_pairs (List.range k) pairs i p
  rw [ht, List.take_range] at hhit
  have h := congrArg roleIndex hhit
  rw [normal_batch_roleIndex] at h
  change cyclicSuccessor _ _ = j+1 at h
  unfold cyclicSuccessor at h
  split at h <;> (try split at h) <;> omega

/-- Phase to avoid for a token starting in role rank a to enter rank j. -/
def forbiddenPhase (H a j : Nat) := j + (H - a % H)

private theorem subtract_rank {H a n j : Nat} (hH : 0 < H)
    (h : (a+n) % H = j % H) : n % H = forbiddenPhase H a j % H := by
  let b := H - a % H
  have ha := Nat.mod_lt a hH
  calc
    n % H = ((a % H + n) + b) % H := by
      rw [show a % H + n + b = H + n by dsimp [b]; omega, Nat.add_mod_left]
    _ = ((a+n) % H + b) % H := by simp [Nat.add_assoc]
    _ = _ := by rw [h]; simp [forbiddenPhase, b]

/-- A single waiting time protects every listed name/slot pair, at every
target prefix and every retained initial phase in the subgroup of offsets.
Each name is specified by its role at phase zero of this circle. -/
theorem avoid_all_parking_prefixes (k H base : Nat) (bad : List (Option Nat × Nat))
    (hH : H ∣ k+1) (hcount : 2*bad.length < H)
    (hroles : ∀ b ∈ bad, roleIndex b.1 ≤ k) :
    ∃ wait < H, ∀ b ∈ bad, ∀ u pairs i : Nat,
      let pos := execute star (repeatWord (base + wait + H*u) (List.range k)) b.1
      execute star ((repeatWord pairs (List.range k ++ (List.range k).reverse)).take i) pos ≠
        some b.2 := by
  let residues (b : Option Nat × Nat) :=
    (forbiddenPhase H (roleIndex b.1) b.2, forbiddenPhase H (roleIndex b.1) (b.2+1))
  obtain ⟨wait, hw, hsafe⟩ := choose_start (bad.map residues) (by simpa using hcount) base
  refine ⟨wait, hw, ?_⟩
  intro b hb u pairs i
  dsimp only
  intro hhit
  have both := hsafe (residues b) (List.mem_map.mpr ⟨b,hb,rfl⟩) u
  have hh := two_entrance_ranks k pairs i b.2 _ hhit
  rw [normal_repeated_roleIndex _ _ _ (hroles b hb)] at hh
  rcases hh with h | h
  · have h' := congrArg (· % H) h
    rw [Nat.mod_mod_of_dvd _ hH] at h'
    exact both.1 (subtract_rank (by omega) h')
  · have h' := congrArg (· % H) h
    rw [Nat.mod_mod_of_dvd _ hH] at h'
    exact both.2 (subtract_rank (by omega) h')

end Round4.PeriodicRepair
