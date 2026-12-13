import Triad.Composition

/-! Transfer a small exceptional probability by counting the
possible original labels in each fiber of the observation. -/
namespace Barrier.Sampling
noncomputable section
open Finset
open scoped Classical

variable {α β γ : Type} {k : ℕ} {w : ℝ}

theorem transfer (p : Lottery β) (T : Finset α) (E : β → Prop) (R : α → β → Prop)
    (e : ∀ x∈T, ∃ y, R x y ∧ E y ∧ p.prob (fun z => z=y)=w)
    (h : ∀ y, (T.filter (fun x => R x y)).card≤k) :
    T.card*w≤k*p.prob E := by
  let Q (x : α) (y : β) := R x y ∧ E y
  have a (x) (u : x∈T) : w≤p.prob (Q x) := by
    obtain ⟨y,r,s,q⟩ := e _ u
    rw [←q]
    exact p.prob_mono (by rintro _ rfl;exact ⟨r,s⟩)
  have b := sum_le_sum a
  rw [sum_const,nsmul_eq_mul,←p.count T Q] at b
  refine b.trans ?_
  rw [Lottery.prob,←p.mul]
  apply p.mono
  intro y
  by_cases t : E y
  · simp only [Q,t,and_true,flag,ite_true,mul_one]
    exact_mod_cast h y
  simp [Q,t,flag]

theorem by_labels (p : Lottery β) (T : Finset α) (E : β → Prop) (R : α → β → Prop)
    (U : Finset γ) (f : α → γ)
    (e : ∀ x∈T, ∃ y, R x y ∧ E y ∧ p.prob (fun z => z=y)=w)
    (m : ∀ x∈T, f x∈U)
    (h : ∀ x∈T, ∀ z∈T, f x=f z → ∀ y, R x y → R z y → x=z) :
    T.card*w≤U.card*p.prob E := by
  refine transfer p T E R e ?_
  intro y
  refine card_le_card_of_injOn f (fun x v => m x (mem_filter.mp v).1) ?_
  intro x a z b t
  obtain ⟨u,v⟩ := mem_filter.mp a
  obtain ⟨l,q⟩ := mem_filter.mp b
  exact h _ u _ l t _ v q

theorem uniform_sum (T : Finset α) [Fintype β] [Nonempty β] (E : α → β → Prop) :
    ∑ x∈T, (Lottery.all β).prob (E x) =
      (((T ×ˢ univ).filter (fun z : α × β => E z.1 z.2)).card:ℝ)/Fintype.card β := by
  simp only [Lottery.prob,Lottery.all_avg,div_eq_mul_inv,count_flags,sum_product,←sum_mul]

end
end Barrier.Sampling

