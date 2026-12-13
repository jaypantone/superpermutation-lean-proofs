import Triad.Uniform
import Mathlib.Data.Finset.Prod

namespace Hooks
open scoped Fin.CommRing
open Classical Finset
noncomputable section

def expand (u : U) (p : Residue × F) : Residue :=
  fun i => p.1 i + spike u p.2 i

theorem expand_iff (u : U) (p : Residue × F) :
    Select (expand u p) u ↔ Select p.1 u := by
  unfold expand Select
  rw [total_add p.1 (spike u p.2),total_spike]
  constructor
  · intro h
    have h' := h.slide p.2
    rwa [add_assoc,dble,add_zero] at h'
  · exact fun h => h.slide _

def Rep (u : U) (H : Finset Residue) :=
  ∀ f : Residue, ∃! g, g ∈ H ∧ ∀ i, i ≠ u → g i = f i

theorem expand_count (G : Finset Residue) (full : ∀ f, f ∈ G)
    (u : U) (H : Finset Residue) (h : Rep u H)
    (T : Residue → Prop) [DecidablePred T]
    (ht : ∀ p, T (expand u p) ↔ T p.1) :
    (G.filter T).card = (H.filter T).card * 4 := by
  have e : (univ : Finset F).card = 4 := by simp [F]
  rw [← e,← card_product]
  symm
  apply card_bij' (fun p _ => expand u p)
    (fun f _ => ((h f).choose, f u + (h f).choose u))
  · intro p hp
    exact mem_filter.mpr ⟨full _, (ht _).mpr (mem_filter.mp (mem_product.mp hp).1).2⟩
  · intro f hf
    let g := (h f).choose
    have eg := (h f).choose_spec.1
    have a : expand u (g,f u+g u) = f := by
      funext i
      by_cases d : i=u
      · subst i
        simp only [expand,spike,ite_true,add_left_comm (g u),self,add_zero]
      · simp only [expand,spike,ite_eq_right d,add_zero]
        exact eg.2 i d
    refine mem_product.mpr ⟨mem_filter.mpr ⟨eg.1, (ht (g,f u+g u)).mp ?_⟩, mem_univ _⟩
    rw [a]
    exact (mem_filter.mp hf).2
  · intro p hp
    have a : p.1 = (h (expand u p)).choose := by
      apply (h _).choose_spec.2
      exact ⟨(mem_filter.mp (mem_product.mp hp).1).1,fun i ne => by simp [expand,spike,ne]⟩
    apply Prod.ext
    · exact a.symm
    · change expand u p u + _ = _
      rw [← a]
      simp [expand,spike,add_comm (p.1 u),add_assoc,self]
  · intro f _
    funext i
    by_cases d : i=u
    · subst i
      simp only [expand,spike,ite_true,add_left_comm ((h f).choose u),self,add_zero]
    · simp only [expand,spike,ite_eq_right d,add_zero]
      exact (h f).choose_spec.1.2 i d

theorem residents (u : U) (H : Finset Residue) (h : Rep u H) :
    16 * (selectCell H u).card = H.card := by
  suffices w : ∀ G : Finset Residue, (∀ f, f ∈ G) → 16 * (selectCell H u).card = H.card from
    w univ mem_univ
  intro G full
  have f := fraction G full u
  have g := expand_count G full u H h (fun _ => True) (fun _ => Iff.rfl)
  simp only [filter_true_of_mem fun _ _ => True.intro] at g
  have s : (selectCell G u).card = (selectCell H u).card * 4 :=
    expand_count G full u H h (fun a => Select a u) (expand_iff u)
  omega

end
end Hooks
