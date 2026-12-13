import Triad.Categories

/-! The indexed gaps determine the sequence of categories, and
their tag and outsider counts give the two prescribed totals. -/
namespace Barrier.Sampling
noncomputable section
open Finset
open scoped Classical
open Triad Lift
variable {α β : Type} {s t g A b n : ℕ} {G I : α → Bool} {x y : α} {D E a : List α}
  {τ σ : α → β} {M : Plan α g} {W : Gaps α g}

def observed (I : α → Bool) (τ : α → Tag s) (W : Gaps α g) : Field g s :=
  fun j => (W j).map (item I τ)

def flatten (X : Field g s) : List (Option (Option (Tag s))) :=
  (order g).flatMap (fun i => none::(X i).map some)

theorem flat (m : Clean G M W) (τ : α → Tag s) (I : α → Bool) :
    (word M W).map (symbol G I τ)=flatten (observed I τ W) := by
  rw [word,List.map_flatMap,flatten]
  refine List.flatMap_congr fun j _ => ?_
  simp only [band,List.map_cons,observed,List.map_map]
  rw [show symbol G I τ (M j)=none by simp [symbol,m.1]]
  exact congrArg (List.cons _) (List.map_congr_left (fun x e => by simp [symbol,m.2 j x e]))

theorem observed_tags (I : α → Bool) (τ : α → Tag s) (D : List α) :
    tags (D.map (item I τ))=(D.filter I).map τ := by
  induction D with
  | nil => rfl
  | cons x D ih => cases v : I x <;> simp [item,v] at ih ⊢ <;> exact ih

theorem observed_others (I : α → Bool) (τ : α → Tag s) (m : ∀ x∈D, G x=false) :
    others (D.map (item I τ))=(D.filter (other G I)).length := by
  induction D with
  | nil => rfl
  | cons x D ih =>
    have h := ih (fun _ t => m _ (List.mem_cons_of_mem _ t))
    have u := m x List.mem_cons_self
    cases v : I x <;> simp [item,other,u,v] at h ⊢ <;> exact h

theorem census (m : Clean G M W) (v : apart I G) (h : (word M W).Perm a) :
    ∑ j, ((W j).filter I).length=(a.filter I).length := by
  have q : (order g).toFinset=univ := eq_univ_of_forall fun j => List.mem_toFinset.mpr (order_all j)
  rw [←(h.filter I).length_eq,word,List.filter_flatMap,List.length_flatMap,
    ←q,List.sum_toFinset _ (order_once g)]
  refine congrArg List.sum (List.map_congr_left (fun j _ => ?_))
  have l : I (M j)≠true := fun w => Bool.false_ne_true ((v _ w).symm.trans (m.1 j))
  rw [band,List.filter_cons_of_neg l]

theorem gap_size (h : (word M W).Perm a) (j : Fin g) : (W j).length≤a.length := by
  rw [←h.length_eq,pieces M W j,List.length_append,List.length_append]
  omega

end
end Barrier.Sampling

