import Triad.CategoryWord

/-! Probability of each particular indexed array of gaps before
the original letter identities have been restored. -/
namespace Barrier.Sampling
noncomputable section
open Finset
open scoped Classical
open Triad Lift
variable {α β : Type} {s t g A b n : ℕ} {G I : α → Bool} {x y : α} {D E a : List α}
  {τ σ : α → β} {M : Plan α g} {W : Gaps α g}

variable {X : Field g s} {μ : Lottery (Field g s)} {r : Rates} {v : ℕ}

theorem IID.mass_of (e : IID (r.cell s v) μ)
    (l : ∀ j, (X j).length < v) (t : ∑ j, (tags (X j)).length=A)
    (h : ∑ j, others (X j)=b) :
    μ.prob (fun y => y=X)=mass r g A b s := by
  rw [e.atom]
  have u (i : Fin g) := r.cell_atom v (X i) (l i)
  simp only [u,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    prod_pow_eq_pow_sum,t,h,mass]

theorem IID.observed_mass (e : IID (r.cell s (a.length+3)) μ)
    (m : Clean G M W) (p : apart I G) (q : (word M W).Perm a) (τ : α → Tag s)
    (u : (a.filter I).length=A) (w : (a.filter (other G I)).length=b) :
    μ.prob (fun y => y=observed I τ W)=mass r g A b s := by
  refine e.mass_of ?_ ?_ ?_
  · intro j
    rw [observed,List.length_map]
    have := gap_size q j
    omega
  · simpa only [observed,observed_tags,List.length_map] using (census m p q).trans u
  have l : apart (other G I) G := by
    intro x t
    simp [other] at t
    exact t.1
  simp only [observed,show ∀ j, others ((W j).map (item I τ))=((W j).filter (other G I)).length
    from fun j => observed_others I τ (m.2 j)]
  exact (census m l q).trans w

variable {B : ℕ → Type} {F : Fleet α B} {i : ℕ}

theorem observe_fleet (F : Fleet α B) (i : ℕ) (W : Gaps α g) (tag : B i → Tag s) :
    Models (observed (F.belongs i) (tag ∘ F.name i) W) tag (F.data W i) (F.load i W) := by
  constructor
  · intro j
    rw [observed,observed_tags,Fleet.data,project,List.map_map]
  intro j h
  have u : ∀ x∈W j, F.belongs i x=true := by
    intro x t
    by_contra m
    exact List.count_eq_zero.mp h (List.mem_map.mpr ⟨x,t,ite_eq_right m⟩)
  unfold Fleet.load Passage.total
  refine sum_eq_zero fun k l => ?_
  have r := F.single i k (mem_erase.mp l).1.symm
  have y : (W j).filter (F.belongs k)=[] := List.filter_eq_nil_iff.mpr
    (fun x e => by rw [r _ (u _ e)];decide)
  rw [Tracks.Policy.occupancy,F.size,Gap.population,project,y]
  rfl

end
end Barrier.Sampling

