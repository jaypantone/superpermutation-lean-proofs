import Triad.Detector
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Prod

/-! The complete prediction is a table with two possible stopping bits
for each of three weak tests, returning three pairs of trits per entry. -/
namespace Barrier
noncomputable section
open scoped Classical

abbrev Tests := Fin 3 → Digit × Digit
abbrev Message := Fin 3 → Bool → Tests
abbrev Answers := ℕ → Tests

def tests (x : Grades) (m : Mass) (g H : ℕ) : Tests :=
  fun i => signal x m g H (i.val+2)

def prediction (x : Grades) (g H : ℕ) (lookup : Answers) : Message :=
  fun i bit => lookup (forecast x g H (i.val+2) (bit = true))

theorem weak_index (i : Fin 3) : Weak (i.val+2) := by
  unfold Weak
  omega

theorem weak_complete {r : ℕ} (hr : Weak r) : ∃ i : Fin 3, i.val+2 = r := by
  unfold Weak at hr
  exact ⟨⟨r-2,by omega⟩,Nat.sub_add_cancel hr.1⟩

variable {g h H t k : ℕ} {x y z : Grades} {mx my mz : Mass}

theorem eq_prediction {L : Answers}
    (ev : ∀ r, Weak r → ∀ b, forecast x g H r b = forecast y g H r b) :
    prediction x g H L = prediction y g H L := by
  funext i b
  exact congrArg L (ev _ (weak_index i) _)

/-- Reading the old register and the record of the previous job recovers
the signals for the *actual* successor even with two different histories. -/
theorem read_previous (a : Arrival y x g h H) (b : Arrival y z g k H)
    {L M : Answers} {R : Message}
    (same : R + prediction x g H L = R + prediction z g H M) :
    L (barrier y g H) = M (barrier y g H) := by
  have u := add_left_cancel same
  obtain ⟨r,bit,hr,hx,hz⟩ := aligned a b
  obtain ⟨i,rfl⟩ := weak_complete hr
  have eq : (decide bit = true) = bit := propext (decide_eq_true_iff)
  have f := congrFun (congrFun u i) (decide bit)
  simpa only [prediction,eq,hx,hz] using f

/-- Both detector conclusions with a single 36-trit delayed equality.
The two answer functions may be completely different on unchosen branches. -/
theorem exclude {g₀ h₀ k₀ : ℕ} {x₀ y₀ z₀ : Grades}
    (p : Arrival y₀ x₀ g₀ h₀ H) (p' : Arrival y₀ z₀ g₀ k₀ H)
    {L M : Answers} {R : Message}
    (same : R + prediction x₀ g₀ H L = R + prediction z₀ g₀ H M)
    (lx : L (barrier y₀ g₀ H) = tests x mx g H)
    (lz : M (barrier y₀ g₀ H) = tests z mz g H)
    (a : Arrival y x g h H) (e : Edit y z t)
    (cx : MassEdit my mx h) (cz : MassEdit my mz t) :
    (g ≤ t ∧ t ≤ barrier y g H) ∧
    (t ≤ h → ∀ N : Answers, prediction x g H N = prediction z g H N) := by
  have u := read_previous p p' same
  rw [lx,lz] at u
  have s : ∀ r, Weak r → signal x mx g H r = signal z mz g H r := by
    intro r hr
    obtain ⟨i,rfl⟩ := weak_complete hr
    exact congrFun u i
  have d := detector a e cx cz s
  exact ⟨d.1,fun th _ => eq_prediction (d.2 th)⟩

def debit (m : Mass) (k : ℕ) : Mass := fun i => if i = k then m i - 1 else m i

theorem MassEdit.undo (cx : MassEdit my mx h) : mx = debit my h := by
  funext i
  unfold debit
  split
  · next eq => rw [eq,cx.add,add_sub_cancel_right]
  · next ne => exact cx.same i ne

/-- At a ready finish no inversion of the matching block is needed.
It suffices to subtract a unit at the barrier and keep the post-grade. -/
theorem seed (a : Arrival y x g h H) (cx : MassEdit my mx h)
    (at_barrier : h = barrier y g H) :
    (∀ L, prediction x g H L = prediction y g H L) ∧
    ∀ start, tests x mx start H = tests y (debit my (barrier y g H)) start H := by
  have ready : 6 ≤ y h := at_barrier.symm ▸ a.bounds.2.2
  refine ⟨fun _ => eq_prediction (fun _ hr => (a.ready_input ready hr).2),?_⟩
  intro start
  rw [cx.undo,← at_barrier]
  have eq : ∀ r, Weak r → ∀ i, (r ≤ x i ↔ r ≤ y i) :=
    fun _ hr => (a.ready_input ready hr).1
  funext i
  have eh : hit x start H (i.val+2) = hit y start H (i.val+2) := by
    unfold hit
    exact congrArg (seek start H) (funext fun j => propext (eq _ (weak_index i) j))
  have ef : strength x (i.val+2) = strength y (i.val+2) :=
    funext fun j => (strength_iff _).mpr (eq _ (weak_index i) j)
  simp only [tests,signal,eh,ef]

end
end Barrier
