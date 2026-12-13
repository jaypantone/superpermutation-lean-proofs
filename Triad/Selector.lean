import Triad.Skew
import Mathlib.Algebra.BigOperators.Fin

namespace Hooks
open scoped Fin.CommRing
open Finset

abbrev Residue := U → F

def total (f : Residue) : P := ∑ i, axis i (f i)
def Select (f : Residue) (x : U) : Prop := Lies (total f) x

theorem total_add (f g : Residue) :
    total (fun i => f i+g i) = total f + total g := by
  simp [total,axis_add,sum_add_distrib]

set_option maxHeartbeats 4000000 in
theorem axes (b : F) : total (fun _ => b) = 0 := by
  simp only [total,U,F,Fintype.sum_prod_type,Fin.sum_univ_two]
  revert b
  decide +kernel

theorem rotate (f : Residue) (c : F) :
    total (fun u => f u + c) = total f := by
  rw [total_add f (fun _ => c),axes,add_zero]

def spike (u : U) (a : F) : Residue := fun i => if i=u then a else 0
theorem total_spike (u : U) (a : F) : total (spike u a) = axis u a := by
  unfold total
  rw [sum_eq_single u]
  · simp [spike]
  · intro j _ ne
    simp [spike,ne,axis_zero]
  · simp

theorem select_unique (f : Residue) : ∃! x, Select f x := point_covered _

theorem alter (f g : Residue) (u v : U) (ne : u ≠ v)
    (e : ∀ i, i ≠ u → i ≠ v → f i = g i) :
    total g = total f + axis u (g u+f u) + axis v (g v+f v) := by
  let su := spike u (g u+f u)
  let sv := spike v (g v+f v)
  have h : g = fun i => f i + su i + sv i := by
    funext i
    by_cases a : i=u
    · subst i
      simp [su,sv,spike,ne,add_left_comm (f u),self]
    by_cases b : i=v
    · subst i
      simp [su,sv,spike,ne.symm,add_left_comm (f v),self]
    simp [su,sv,spike,a,b,e i a b]
  exact (congrArg total h).trans (by rw [total_add _ sv,total_add f su,total_spike,total_spike])

theorem recognize {f g : Residue} {x y : U} (a : Select f x) (ne : x ≠ y)
    (eq : ∀ i, i ≠ x → i ≠ y → f i = g i) :
    ¬ Select g y ∧ (Select g x ↔ g y = f y) := by
  unfold Select at *
  rw [alter f g x y ne eq]
  refine ⟨fun b => ne (a.no_switch _ _ b),fun b => ?_,?_⟩
  · exact add_right_cancel ((a.fixed ne _ _ b).trans (self _).symm)
  · intro e
    rw [e,self,axis_zero,add_zero]
    exact a.slide _

end Hooks

