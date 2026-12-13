import Triad.Layers

namespace Triad
noncomputable section
open Classical Finset
variable {s t : ℕ}

def dead (x : Tag s) (t : ℕ) : Finset (Path s t) :=
  Fintype.piFinset (fun l => missed t (x l))

theorem dead_iff (x : Tag s) (w : Path s t) :
    w ∈ dead x t ↔ ¬ ∃ i, Forward w x i := by
  rw [dead,Fintype.mem_piFinset]
  constructor
  · rintro all ⟨i,_,e⟩
    exact (missed_iff.mp (all i.1)) ⟨_,e⟩
  · intro e l
    by_contra bad
    let A := Finset.univ.filter fun r => w r ∉ missed t (x r)
    have ns : A.Nonempty := ⟨l,mem_filter.mpr ⟨mem_univ _,bad⟩⟩
    let d := A.min' ns
    have h : w d ∉ missed t (x d) := (mem_filter.mp (min'_mem A ns)).2
    rw [missed_iff,not_not] at h
    obtain ⟨j,v⟩ := h
    apply e
    refine ⟨(d,j),?_,v⟩
    change Passed w x d
    intro k kd
    by_contra he
    exact kd.not_ge (min'_le A k (mem_filter.mpr ⟨mem_univ _,he⟩))

theorem dead_reverse (x : Tag s) (w : Path s t) :
    w ∈ dead x t ↔ ¬ ∃ i, Back w x i := by
  rw [dead_iff,path_used]

theorem dead_card (x : Tag s) (t : ℕ) :
    (dead x t).card = ∏ l, (missed t (x l)).card :=
  Fintype.card_piFinset _

theorem dead_bound (x : Tag s) (K : ℕ)
    (h : ∀ c, (missed t c).card * 3^K < 3^t) :
    (dead x t).card * (3^s)^K ≤ Fintype.card (Path s t) := by
  have u : (∏ l : Fin s, (missed t (x l)).card * 3^K) ≤ ∏ _ : Fin s, 3^t :=
    Finset.prod_le_prod fun l _ => (h _).le
  rw [Finset.prod_mul_distrib] at u
  rw [dead_card,← Nat.pow_mul,Nat.mul_comm s K,Nat.pow_mul]
  simpa [Path,Tape,Color] using u

theorem uniform_bound (K : ℕ) :
    ∃ t, 0 < t ∧ ∀ s, ∀ x : Tag s,
      (dead x t).card * (3^s)^K ≤ Fintype.card (Path s t) := by
  obtain ⟨t,ht,u⟩ := as_small_as K
  exact ⟨t,ht,fun _ x => dead_bound x K u⟩

end
end Triad
