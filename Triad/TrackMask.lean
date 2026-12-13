import Triad.StationaryCounts
import Triad.Excess

/-! The priority mask for tracks indexed from zero. Earlier tracks
and at most one later track use their corrected counts. -/
namespace Barrier.Tracks
noncomputable section
open Gap Passage Finset
open scoped Classical

abbrev Data (α : ℕ → Type*) (ι : Type*) := (i : ℕ) → Projection (α i) ι

def adjust (i : ℕ) (j : Option ℕ) := range i ∪ j.toFinset

theorem early {i k : ℕ} (j : Option ℕ) (e : i < k) : i∈adjust k j :=
  mem_union.mpr (Or.inl (mem_range.mpr e))

theorem named (i k : ℕ) : i∈adjust k (some i) :=
  mem_union.mpr (Or.inr (by simp))

theorem price (i : ℕ) (j : Option ℕ) : (adjust i j).card ≤ i+1 := by
  apply Nat.le_trans (card_union_le _ _)
  cases j <;> simp

variable {α : ℕ → Type*} {ι : Type*} [Fintype ι]

structure Policy (α : ℕ → Type*) (ι : Type*) where
  tracks : Finset ℕ
  checks : (i : ℕ) → Test (α i) ι
  accept : (i : ℕ) → Projection (α i) ι → (ι → ℕ) → Prop

namespace Policy
variable (P : Policy α ι) (X : Data α ι)

def occupancy (i : ℕ) := population (X i)
def fixed (i : ℕ) := (P.checks i).corrected (X i)
def used (i : ℕ) (j : Option ℕ) := mask (occupancy X) (P.fixed X) (P.tracks.erase i) (adjust i j)
def test (i : ℕ) (j : Option ℕ) := P.accept i (X i) (P.used X i j)

theorem below (i : ℕ) (j : Option ℕ) (g : ι) :
    P.used X i j g ≤ total (occupancy X) (P.tracks.erase i) g := by
  unfold used mask total
  apply sum_le_sum
  intro k _
  split
  · exact (P.checks k).bounded (X k) g
  exact le_rfl

theorem cost (i : ℕ) (j : Option ℕ) (S : Finset ι)
    (ok : ∀ g ∈ S, P.used X i j g=0) :
    ∑ g ∈ S, total (occupancy X) (P.tracks.erase i) g ≤ i+1 :=
  Nat.le_trans (Passage.excess (occupancy X) (P.fixed X) (P.tracks.erase i)
    (adjust i j) (fun k => (P.checks k).excess (X k)) S ok) (price i j)

variable {P X} {Y : Data α ι} {i : ℕ}

structure Shift (P : Policy α ι) (i : ℕ) (X Y : Data α ι) : Prop where
  others : ∀ k, k ≠ i → X k=Y k
  counts : P.fixed X i=P.fixed Y i

theorem Shift.equal (a : P.Shift i X Y) (k : ℕ) (j : Option ℕ)
    (rel : k=i ∨ i∈adjust k j) : P.used X k j=P.used Y k j := by
  funext g
  unfold used mask
  apply sum_congr rfl
  intro s l
  by_cases eq : s=i
  · subst s
    have nz := (mem_erase.mp l).1
    have ok := rel.resolve_left (Ne.symm nz)
    simp only [ite_eq_left ok,a.counts]
  simp only [occupancy,fixed,a.others s eq]

theorem Shift.invariant (a : P.Shift i X Y) (k : ℕ) (j : Option ℕ)
    (ne : k ≠ i) (rel : i∈adjust k j) : P.test X k j ↔ P.test Y k j := by
  rw [test,test,a.others _ ne,a.equal k j (Or.inr rel)]

theorem by_deletion {U V : Projection (α i) ι} {g h : ι} {x y : α i}
    (others : ∀ k, k ≠ i → X k=Y k)
    (a : Labels.Deletes (X i) g x U) (b : Labels.Deletes (Y i) h y V)
    (p : (P.checks i).lab.check (P.checks i).digit U=(P.checks i).residue)
    (q : (P.checks i).lab.check (P.checks i).digit V=(P.checks i).residue)
    (ux : ∀ g h z, z∈X i g → z∈X i h → g=h)
    (uy : ∀ g h z, z∈Y i g → z∈Y i h → g=h)
    (same : population U=population V) :
    P.Shift i X Y := by
  refine ⟨others,?_⟩
  rw [fixed,fixed,Test.counts a p ux,Test.counts b q uy,same]

end Policy
end
end Barrier.Tracks

