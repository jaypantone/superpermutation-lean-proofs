import Triad.Sections

/-! Ranking an arbitrary finite strict partial order. Equal scores
can be resolved arbitrarily. -/
namespace Barrier.Lift.Layout
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring
open scoped Classical
set_option synthInstance.maxSize 4096
variable {ι : Type*} {S : Finset ι} {f n : ι → ℕ} {x y z : ι} {a b r g : ℕ}

def rankOf (S : Finset ι) (p : ι → ι → Prop) (x : ι) :=
  (S.filter (fun y => p y x)).card

theorem ranked {p : ι → ι → Prop} (e : ∀ x, ¬p x x) (t : ∀ x y z, p x y → p y z → p x z)
    (a : x∈S) (u : p x y) : rankOf S p x<rankOf S p y := by
  apply card_lt_card
  have r : S.filter (fun z => p z x)⊆S.filter (fun z => p z y) := by
    intro z b
    obtain ⟨l,h⟩ := mem_filter.mp b
    exact mem_filter.mpr ⟨l,t _ _ _ h u⟩
  exact (ssubset_iff_of_subset r).mpr ⟨x,mem_filter.mpr ⟨a,u⟩,fun q => e _ (mem_filter.mp q).2⟩

theorem serial {k : ℕ} (h : a<b) (p : r<k) : a*k+r < b*k+g := by
  have m := Nat.mul_le_mul_right k h
  rw [Nat.succ_mul] at m
  omega

def number (S : Finset ι) (f : ι → ℕ) (x : ι) :=
  f x*S.card + if h : x∈S then (Fintype.equivFin (↥S) ⟨x,h⟩).val else 0

theorem numbers (p : x∈S) (q : y∈S) (l : f x<f y) : number S f x<number S f y := by
  rw [number,number,dite_eq_left p,dite_eq_left q]
  exact serial l ((Fintype.equivFin (↥S) ⟨x,p⟩).isLt.trans_eq (Fintype.card_coe _))

theorem number_inj (p : x∈S) (q : y∈S) (l : number S f x=number S f y) : x=y := by
  rcases lt_trichotomy (f x) (f y) with t|t|t
  · exact ((numbers p q t).ne l).elim
  · rw [number,number,dite_eq_left p,dite_eq_left q,t] at l
    have w := Fin.ext (Nat.add_left_cancel l)
    exact congrArg Subtype.val ((Fintype.equivFin (↥S)).injective w)
  exact ((numbers q p t).ne l.symm).elim

end
end Barrier.Lift.Layout

