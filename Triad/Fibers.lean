import Triad.Power
import Mathlib.Data.Finset.Sigma

/-! Relative counting within one fixed class of qualifications. -/
namespace Triad
noncomputable section
open Classical Finset

theorem redistribution {X D : Type*} [Fintype D] [Nonempty D]
    (S : Finset X) (label : X → D) (bad : X → Finset D)
    (R : X → D → X) (K : ℕ)
    (inside : ∀ x ∈ S, ∀ d, R x d ∈ S)
    (shift : ∀ x ∈ S, ∀ d, label (R x d) = d)
    (save : ∀ x ∈ S, ∀ d, bad (R x d) = bad x)
    (back : ∀ x ∈ S, ∀ d, R (R x d) (label x) = x)
    (size : ∀ x ∈ S, (bad x).card * K ≤ Fintype.card D) :
    (S.filter (fun x => label x ∈ bad x)).card * K ≤ S.card := by
  let T := S.filter fun x => label x ∈ bad x
  let f : X × D → Sigma (fun _ : X => D) := fun p => ⟨R p.1 p.2,label p.1⟩
  let g : Sigma (fun _ : X => D) → X × D := fun p => (R p.1 p.2,label p.1)
  have bound : (T ×ˢ (univ : Finset D)).card ≤ (S.sigma bad).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · rintro ⟨x,d⟩ h
      obtain ⟨hx,j⟩ := mem_filter.mp (mem_product.mp h).1
      exact mem_sigma.mpr ⟨inside x hx d,by simpa only [f,save _ hx d] using j⟩
    · have e : ∀ p ∈ T ×ˢ (univ : Finset D), g (f p) = p := by
        rintro ⟨x,d⟩ h
        have hx : x ∈ S := (mem_filter.mp (mem_product.mp h).1).1
        exact Prod.ext (back x hx d) (shift x hx d)
      exact fun p hp q hq h => (e p hp).symm.trans ((congrArg g h).trans (e q hq))
  rw [card_product,card_univ,card_sigma] at bound
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := D))
  change T.card * K * Fintype.card D ≤ _
  calc
    _ = T.card * Fintype.card D * K := by ac_rfl
    _ ≤ (∑ x ∈ S, (bad x).card) * K := Nat.mul_le_mul_right _ bound
    _ = ∑ x ∈ S, (bad x).card * K := Finset.sum_mul _ _ _
    _ ≤ ∑ _ ∈ S, Fintype.card D := sum_le_sum size
    _ = S.card * Fintype.card D := by simp

theorem combine_fibers {X Y : Type*} (S : Finset X) (kind : X → Y) (p : X → Prop) [DecidablePred p]
    (K : ℕ)
    (h : ∀ y ∈ S.image kind, ((S.filter (fun x => kind x = y)).filter p).card * K ≤
        (S.filter (fun x => kind x = y)).card) :
    (S.filter p).card * K ≤ S.card := by
  have f (T : Finset X) (u : T ⊆ S) :
      ∑ y ∈ S.image kind, (T.filter (fun x => kind x = y)).card = T.card := by
    exact (card_eq_sum_card_fiberwise (s := T) (t := S.image kind) (f := kind)
      (fun x hx => mem_image_of_mem kind (u hx))).symm
  rw [← f (S.filter p) (filter_subset _ _),← f S (Subset.refl _),sum_mul]
  refine sum_le_sum fun y hy => ?_
  simpa only [filter_filter,and_comm] using h y hy
end
end Triad
