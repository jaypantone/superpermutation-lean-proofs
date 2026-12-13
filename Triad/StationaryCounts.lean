import Triad.PairInvariant

/-! Computing the stationary count vector before testing a track.
If the single residue does not name a deletion, keep the full counts.
Every satisfying deletion gives the same count vector. -/
namespace Barrier.Gap
noncomputable section
open Finset
open scoped Classical

abbrev Projection (α ι : Type*) := ι → List α

variable {α ι : Type*} [Fintype ι]

structure Test (α ι : Type*) where
  lab : Labels α
  digit : ι → α → Hue
  residue : ℤ

def population (W : Projection α ι) (g : ι) := (W g).length

namespace Test
variable (Q : Test α ι) (W : Projection α ι)

def restores (i : ι) := ∃ x U, Labels.Deletes W i x U ∧ Q.lab.check Q.digit U=Q.residue
def gap := if h : ∃ i, Q.restores W i then some (Classical.choose h) else none
def corrected (g : ι) := if Q.gap W=some g then population W g - 1 else population W g

theorem bounded (g : ι) : Q.corrected W g ≤ population W g := by unfold corrected; split <;> omega

theorem excess : ∑ g, (population W g-Q.corrected W g) ≤ 1 := by
  cases h : Q.gap W with
  | none => simp [corrected,h]
  | some i =>
    have z (j : ι) (ne : j ≠ i) : population W j-Q.corrected W j=0 := by
      simp [corrected,h,Ne.symm ne]
    rw [sum_eq_single i (fun j _ ne => z j ne) (fun a => (a (mem_univ i)).elim)]
    simp [corrected,h]
    omega

variable {Q W} {i : ι} {x : α} {U : Projection α ι}

theorem recovered (a : Labels.Deletes W i x U) (h : Q.lab.check Q.digit U=Q.residue)
    (unique : ∀ i j z, z∈W i → z∈W j → i=j) : Q.gap W=some i := by
  have ex : ∃ j, Q.restores W j := ⟨i,x,U,a,h⟩
  unfold gap
  rw [dite_eq_left ex]
  obtain ⟨y,V,b,w⟩ := Classical.choose_spec ex
  exact congrArg some (Labels.gap b a unique (w.trans h.symm))

theorem counts (a : Labels.Deletes W i x U) (h : Q.lab.check Q.digit U=Q.residue)
    (unique : ∀ i j z, z∈W i → z∈W j → i=j) : Q.corrected W=population U := by
  funext j
  rw [corrected,recovered a h unique]
  by_cases e : j=i
  · subst j
    obtain ⟨s,u,p,d⟩ := a.site
    simp only [ite_true,population,p,d,List.length_append,List.length_cons]
    omega
  simp [population,a.off _ e,Ne.symm e]

end Test
end
end Barrier.Gap

