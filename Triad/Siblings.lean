import Triad.BreakBudget

/-! A bad edge excludes leaves through any one of its siblings.
The digits at and below the edge are unrestricted. -/
namespace Barrier.Lift.Growth
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring _root_.Barrier.Lift.Layout
open scoped Classical
set_option synthInstance.maxSize 4096
variable {S H n j i k l h g t B : ℕ} {b d m : Width} {K : Arity} {c : Config}

variable {K : Arity} {x y : Branch} {E : Finset Branch} {p : Job}
def merge (h : ℕ) (x y : Branch) : Branch := fun j => if j≤h then y j else x j
def excludes (K : Arity) (h : ℕ) (E : Finset Branch) :=
  E.biUnion fun x => (branches K h).image (merge h x)

theorem excluded (t : Leaf K H y) (a : h≤H) (v : x∈E)
    (e : ∀ j, h < j → x j=y j) : y∈excludes K h E := by
  let u : Branch := fun j => if j≤h then y j else 0
  have q : Leaf K h u := by
    constructor
    · intro j m l
      rw [show u j=y j from ite_eq_left l]
      exact t.bounded _ m (l.trans a)
    intro j z
    rcases z with rfl|w
    · simp [u,t.outside _ (Or.inl rfl)]
    exact ite_eq_right w.not_ge
  refine mem_biUnion.mpr ⟨_,v,mem_image.mpr ⟨_,branch_mem.mpr q,?_⟩⟩
  funext j
  by_cases z : j≤h
  · simp [merge,u,z]
  exact (show merge h x u j=x j from ite_eq_right z).trans (e _ (lt_of_not_ge z))

theorem excludes_card (K : Arity) (h : ℕ) (E : Finset Branch) :
    (excludes K h E).card≤E.card*(branches K h).card :=
  card_biUnion_le_card_mul _ _ _ (fun _ _ => card_image_le)

theorem edge_siblings (K : Arity) (u : 1≤h) (v : h≤H) :
    (edges K H h).card*(branches K h).card=K h*(branches K H).card := by
  rw [edge_product K u v,branch_card,branch_card]
  have t : ∏ i∈Icc 1 h, K i=(∏ i∈Icc 1 (h-1), K i)*K h := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h≠0)
    rw [prod_Icc_succ_top (by omega),Nat.succ_sub_one]
  rw [t];ac_rfl

theorem loss_level (u : 1≤h) (v : h≤H) (t : K h<3^upper S h)
    (e : rate S h*E.card≤(edges K H h).card) :
    3^h*(9*(excludes K h E).card)≤(branches K H).card := by
  have p := Nat.mul_le_mul_right (branches K h).card e
  rw [edge_siblings K u v] at p
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=upper S h) (by decide : 0<3))
  refine le_trans ?_ (p.trans (Nat.mul_le_mul_right _ t.le))
  rw [rate,pow_add,pow_add]
  refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (excludes_card _ _ _)))) ?_
  rw [show (3:ℕ)^2=9 by decide]
  exact le_of_eq (by ac_rfl)

end
end Barrier.Lift.Growth

