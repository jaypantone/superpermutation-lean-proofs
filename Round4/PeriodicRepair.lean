import Std

/-!
Periodic-offset repairs in §2 of the first Round 4 proof of the 2/13 bound.
Positions and role phases start at zero. A parking pair consumes two batches.
-/

namespace Round4.PeriodicRepair

/-- Waiting fewer than one period realizes any prescribed phase, including
when previous repairs have already changed the normal count. -/
theorem wait_for_phase {period target : Nat} (ht : target < period) (base : Nat) :
    ∃ wait < period, (base + wait) % period = target := by
  let phase := base % period
  have hp : phase < period := Nat.mod_lt _ (by omega)
  by_cases h : phase ≤ target
  · refine ⟨target - phase, by omega, ?_⟩
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show target - phase < period by omega)]
    change (phase + (target - phase)) % period = target
    rw [show phase + (target - phase) = target by omega, Nat.mod_eq_of_lt ht]
  · refine ⟨period - phase + target, by omega, ?_⟩
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show period - phase + target < period by omega)]
    change (phase + (period - phase + target)) % period = target
    rw [show phase + (period - phase + target) = period + target by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt ht]

private theorem exists_unused {n : Nat} (bad : List Nat) (h : bad.length < n) :
    ∃ i < n, i ∉ bad := by
  apply Classical.byContradiction
  intro hn
  have sub : List.range n ⊆ bad := by
    intro i hi
    exact Classical.byContradiction fun hbad => hn ⟨i, List.mem_range.mp hi, hbad⟩
  have := List.nodup_range.length_le_of_subset sub
  simp at this
  omega

/-- For each forbidden resident/slot pair the two entries are the two
offsets that can put that resident in the slot during a parking pair. The
same wait works simultaneously for all starts offset by multiples of H. -/
theorem choose_start (bad : List (Nat × Nat)) {H : Nat}
    (hcount : 2 * bad.length < H) (base : Nat) :
    ∃ wait < H, ∀ p ∈ bad, ∀ u : Nat,
      (base + wait + H*u) % H ≠ p.1 % H ∧
      (base + wait + H*u) % H ≠ p.2 % H := by
  let residues := bad.map (fun p => p.1 % H) ++ bad.map (fun p => p.2 % H)
  have hlen : residues.length < H := by simp [residues]; omega
  obtain ⟨t, ht, hfresh⟩ := exists_unused residues hlen
  obtain ⟨wait, hw, ht'⟩ := wait_for_phase ht base
  refine ⟨wait, hw, ?_⟩
  intro p hp u
  have hmod : (base + wait + H*u) % H = t := by
    simpa [Nat.mul_comm H u] using ht'
  rw [hmod]
  constructor
  · intro he
    apply hfresh
    exact List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, he.symm⟩)
  · intro he
    apply hfresh
    exact List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, he.symm⟩)

/-- Pair counts suffice for the terminal correction. The reserved gap
supplies room for the correction, a cleanup and the last normal batch. -/
theorem terminal_correction {r M usedPairs tail : Nat} (hr : 0 < r)
    (hM : r ∣ M) (hroom : 2*r ≤ tail) (hbudget : 2*usedPairs + tail ≤ M) :
    ∃ extraPairs < r, 2*extraPairs + 2 ≤ tail ∧
      2 ≤ M - 2*(usedPairs + extraPairs) ∧ r ∣ M - 2*(usedPairs + extraPairs) := by
  obtain ⟨extra, he, hphase⟩ := wait_for_phase (target := 0) hr usedPairs
  have hclosed := Nat.dvd_of_mod_eq_zero hphase
  exact ⟨extra, he, by omega, by omega, Nat.dvd_sub hM (Nat.dvd_mul_left_of_dvd hclosed 2)⟩

end Round4.PeriodicRepair
