import Triad.Allocation

/-! Elementary finite product bounds for disjoint tests. -/
namespace Triad
open Classical Finset
noncomputable section
variable {X I D : Type*}

structure Trials (X I D : Type*) where
  observe : I → X → D
  put : I → X → D → X
  same : ∀ i x d, observe i (put i x d) = d
  other : ∀ i j, i ≠ j → ∀ x d, observe i (put j x d) = observe i x
  back : ∀ i x d, put i (put i x d) (observe i x) = x

namespace Trials
variable [Fintype X] [Fintype D] (T : Trials X I D)
def none (s : Finset I) (v : I → D) :=
  univ.filter fun x => ∀ i ∈ s, T.observe i x ≠ v i

theorem step (s : Finset I) (v : I → D) (i : I) (h : i ∉ s) :
    (T.none (insert i s) v).card * Fintype.card D ≤ (T.none s v).card * (Fintype.card D-1) := by
  let g : X × D → X × D := fun p => (T.put i p.1 p.2,T.observe i p.1)
  have hh : Function.Involutive g := fun p => Prod.ext (T.back i p.1 p.2) (T.same i p.1 p.2)
  let S := T.none (insert i s) v ×ˢ (univ : Finset D)
  let U := T.none s v ×ˢ ((univ : Finset D).erase (v i))
  have hcard : S.card ≤ U.card := by
    refine card_le_card_of_injOn g ?_ hh.injective.injOn
    rintro ⟨x,d⟩ hx
    have e := (mem_filter.mp (mem_product.mp hx).1).2
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,
      mem_erase.mpr ⟨e i (mem_insert_self _ _),mem_univ _⟩⟩
    intro j hj
    exact (T.other j i (ne_of_mem_of_not_mem hj h) x d).symm ▸ e j (mem_insert_of_mem hj)
  simpa only [S,U,card_product,card_erase_of_mem (mem_univ _),card_univ] using hcard

theorem bound (s : Finset I) (v : I → D) :
    (T.none s v).card * (Fintype.card D)^s.card ≤
     Fintype.card X * (Fintype.card D-1)^s.card := by
  induction s using Finset.induction_on with
  | empty => simp [none]
  | @insert i s h ih =>
    rw [card_insert_of_notMem h,pow_succ,pow_succ,← mul_assoc _ _ (Fintype.card D-1)]
    calc
      _ = (T.none (insert i s) v).card * Fintype.card D * (Fintype.card D)^s.card := by ac_rfl
      _ ≤ (T.none s v).card * (Fintype.card D-1) * (Fintype.card D)^s.card :=
        Nat.mul_le_mul_right _ (T.step s v i h)
      _ = (T.none s v).card * (Fintype.card D)^s.card * (Fintype.card D-1) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ ih
end Trials
end
end Triad

