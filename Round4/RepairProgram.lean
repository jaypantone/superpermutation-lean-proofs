import Round4.ParkingRoles
import Quantitative.RepairProgram

/-! Repair compilation after cutting the time circle in a long unflagged gap.
Each interval has physical batch coordinates relative to its left endpoint.
All forbidden roles in a component are protected for the entire parking run. -/
namespace Round4.PeriodicRepair

open PositiveParking CoefficientTwoPrecision.MacroCatalogue CoefficientTwoPrecision.RepairProgram

/-- A padded component after the circular cut. Unflagged space between
components may be included at the left by increasing both flag coordinates. -/
structure Window (k H : Nat) where
  width : Nat
  first : Nat
  last : Nat
  bad : List (Option Nat × Nat)
  ordered : first ≤ last
  leftRoom : H ≤ first + 1
  rightRoom : last + 3 ≤ width
  sparse : 2 * bad.length < H
  roles : ∀ b ∈ bad, roleIndex b.1 ≤ k

structure IntervalRepair where
  before : Nat
  pairs : Nat
  after_ : Nat

def IntervalRepair.program (a : IntervalRepair) : List Macro :=
  List.replicate a.before .normal ++ List.replicate a.pairs (.parking false) ++
    List.replicate a.after_ .normal

theorem IntervalRepair.counts (a : IntervalRepair) :
    batchCount a.program = a.before + 2*a.pairs + a.after_ ∧
    normalCount a.program = a.before + a.after_ := by
  simp [IntervalRepair.program, batchCount_append, normalCount_append,
    batchCount_replicate_parking, batchCount_replicate_normal, normalCount_replicate_parking,
    normalCount_replicate_normal, Nat.add_assoc]

/-- The changed batches are the parked interval and its first cleanup.
Only the padded span around the flags is charged, even if the window
contains a long unflagged gap before the first flag. -/
structure ValidRepair {k H : Nat} (w : Window k H) (phase : Nat) (a : IntervalRepair) : Prop where
  fits : a.before + 2*a.pairs + a.after_ = w.width
  starts : a.before ≤ w.first
  coversLast : w.last < a.before + 2*a.pairs
  cleanup : 0 < a.after_
  changed : 2*a.pairs + 1 ≤ w.last - w.first + H + 2
  safe : ∀ b ∈ w.bad, ∀ u i : Nat,
    let pos := execute PositiveParking.star (repeatWord (phase + a.before + H*u) (List.range k)) b.1
    execute PositiveParking.star ((repeatWord a.pairs (List.range k ++ (List.range k).reverse)).take i) pos ≠ some b.2

theorem repair_window {k H : Nat} (period : H ∣ k+1) (w : Window k H) (phase : Nat) :
    ∃ a, ValidRepair w phase a := by
  let earliest := w.first + 1 - H
  obtain ⟨wait, hw, hs⟩ := avoid_all_parking_prefixes k H (phase + earliest)
    w.bad period w.sparse w.roles
  let start := earliest + wait
  let pairs := (w.last + 2 - start) / 2
  have hfirst := w.ordered
  have hleft := w.leftRoom
  have hright := w.rightRoom
  have hstart : start ≤ w.first := by dsimp [start, earliest]; omega
  have hp : w.last < start + 2*pairs ∧ start + 2*pairs ≤ w.last + 2 := by
    dsimp [pairs]; omega
  refine ⟨⟨start, pairs, w.width - (start + 2*pairs)⟩, ?_⟩
  constructor
  · dsimp; omega
  · exact hstart
  · exact hp.1
  · dsimp; omega
  · dsimp [pairs, start, earliest] at *; omega
  · intro b hb u i
    simpa only [start, Nat.add_assoc] using hs b hb u pairs i

/-- A witness includes the phase seen by each component. A later choice is
made with the actual accumulated normal count from the earlier choices. -/
inductive Compiled {k H : Nat} : Nat → List (Window k H) → List Macro → Nat → Prop where
  | nil (phase) : Compiled phase [] [] 0
  | cons {phase w ws a rest cost} (h : ValidRepair w phase a)
      (tail : Compiled (phase + normalCount a.program) ws rest cost) :
      Compiled phase (w :: ws) (a.program ++ rest) (2*a.pairs + 1 + cost)

def flagBudget {k H : Nat} (ws : List (Window k H)) : Nat :=
  (ws.map fun w => w.last - w.first + H + 2).sum

def totalWidth {k H : Nat} (ws : List (Window k H)) : Nat := (ws.map Window.width).sum

theorem compile_windows {k H : Nat} (period : H ∣ k+1) (ws : List (Window k H)) (phase : Nat) :
    ∃ program cost, Compiled phase ws program cost ∧ batchCount program = totalWidth ws ∧
      cost ≤ flagBudget ws := by
  induction ws generalizing phase with
  | nil => exact ⟨[], 0, .nil _, rfl, Nat.le_refl _⟩
  | cons w ws ih =>
    obtain ⟨a, ha⟩ := repair_window period w phase
    obtain ⟨tail, cost, htail, hwidth, hcost⟩ := ih (phase + normalCount a.program)
    refine ⟨a.program ++ tail, 2*a.pairs + 1 + cost, .cons ha htail, ?_, ?_⟩
    · rw [batchCount_append, a.counts.1, ha.fits, hwidth]; rfl
    · exact Nat.add_le_add ha.changed hcost

private theorem count_parking_pairs (p : List Macro) :
    ∃ count, batchCount p = normalCount p + 2*count := by
  induction p with
  | nil => exact ⟨0, rfl⟩
  | cons a rest ih =>
    obtain ⟨n, hn⟩ := ih
    cases a with
    | normal => exact ⟨n, by simp only [batchCount, normalCount]; omega⟩
    | parking c => exact ⟨n+1, by simp only [batchCount, normalCount]; omega⟩

/-- Given disjoint padded components in physical order and a reserved tail,
the returned macro list has exactly the four syntactic properties required
by LocalSourceContour.construct_program. The middle carries all avoidance
witnesses and its changed-batch count. -/
theorem closed_repair_program {k H M : Nat} (period : H ∣ k+1) (aligned : k+1 ∣ M)
    (ws : List (Window k H)) (space : 1 + totalWidth ws + 2*(k+1) ≤ M) :
    ∃ middle cost extra normals,
      Compiled 1 ws middle cost ∧ cost ≤ flagBudget ws ∧
      extra < k+1 ∧ 2 ≤ normals ∧ cost + 2*extra + 1 ≤ flagBudget ws + 2*(k+1) + 1 ∧
      let program := Macro.normal :: (middle ++ List.replicate extra (.parking false) ++
        List.replicate normals .normal)
      batchCount program = M ∧ k+1 ∣ normalCount program ∧
      (∃ tail, program = .normal :: tail) ∧ (∃ pre, program = pre ++ [.normal]) := by
  obtain ⟨middle, cost, compiled, hwidth, hcost⟩ := compile_windows period ws 1
  obtain ⟨used, hused⟩ := count_parking_pairs middle
  let tail := M - (1 + batchCount middle)
  have room : 2*(k+1) ≤ tail := by dsimp [tail]; omega
  have budget : 2*used + tail ≤ M := by dsimp [tail]; omega
  obtain ⟨extra, he, hend, _, hdiv⟩ := terminal_correction (by omega : 0 < k+1) aligned room budget
  let normals := tail - 2*extra
  refine ⟨middle, cost, extra, normals, compiled, hcost, he, by dsimp [normals]; omega, by omega, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ⟨_, rfl⟩, ?_⟩
  · simp only [batchCount, batchCount_append, batchCount_replicate_normal,
      batchCount_replicate_parking]
    dsimp [normals, tail] at *; omega
  · simp only [normalCount, normalCount_append, normalCount_replicate_normal,
      normalCount_replicate_parking, Nat.add_zero]
    convert hdiv using 1
    dsimp [normals, tail] at *
    omega
  · obtain ⟨n, hn⟩ : ∃ n, normals = n+1 := ⟨normals-1, by dsimp [normals]; omega⟩
    rw [hn, List.replicate_succ']
    exact ⟨.normal :: (middle ++ List.replicate extra (.parking false) ++ List.replicate n .normal),
      by simp [List.append_assoc]⟩

end Round4.PeriodicRepair
