import Triad.Selector
import Mathlib.Data.Finset.Card

namespace Hooks
open scoped Fin.CommRing
open Classical Finset
noncomputable section

def one : F := (1,0)
def center : U := (0,0)
def north : U := (one,0)
def east : U := (0,one)

theorem to_three (z : P) : ∃ t a b, axis center t + axis north a + axis east b = z := by
  let b := prod (1,1) z.2.1
  let a := z.2.2 + b
  refine ⟨z.1+z.2.2,a,b,?_⟩
  apply Prod.ext
  · change z.1+z.2.2+(z.2.2+b)+b = z.1
    rw [add_assoc _ (z.2.2+b),add_assoc _ b,self,add_zero,add_assoc,self,add_zero]
  apply Prod.ext
  · change prod (z.1+z.2.2) (prod al 0) + prod a (prod al 0) + prod b (prod al one) = z.2.1
    have e : ∀ x, prod x (prod al 0) = 0 := by decide +kernel
    rw [e,e,zero_add,zero_add]
    exact (show ∀ c, prod (prod (1,1) c) (prod al one) = c by decide +kernel) _
  · change prod (z.1+z.2.2) (0+0) + prod a (one+0) + prod b (0+one) = z.2.2
    have e : ∀ x, prod x 0 = 0 := by decide +kernel
    have g : ∀ x, prod x one = x := by decide +kernel
    simp only [zero_add,add_zero,e,g,a,add_assoc,self]

theorem total_onto : Function.Surjective total := by
  intro z
  obtain ⟨a,b,c,h⟩ := to_three z
  refine ⟨fun u => spike center a u + spike north b u + spike east c u,?_⟩
  rw [total_add _ (spike east c),total_add (spike center a) (spike north b)]
  simpa only [total_spike] using h

variable (G : Finset Residue)

noncomputable def cell (w : P) := G.filter fun f => total f = w
noncomputable def selectCell (u : U) := G.filter fun f => Select f u

variable (full : ∀ f, f ∈ G)
include full

theorem size_same (w z : P) : (cell G w).card = (cell G z).card := by
  obtain ⟨g,e⟩ := total_onto (z+w)
  let q : Residue → Residue := fun f i => f i + g i
  have inv : Function.Involutive q := fun f => funext fun i => by
    change f i + g i + g i = f i
    rw [add_assoc,self,add_zero]
  have incl (x y : P) (h : total g = x+y) : (cell G y).card ≤ (cell G x).card := by
    apply card_le_card_of_injOn q _ inv.injective.injOn
    intro f hf
    have t := (mem_filter.mp hf).2
    refine mem_filter.mpr ⟨full _,?_⟩
    change total (fun i => f i + g i) = x
    change total f = y at t
    rw [total_add,t,h,add_left_comm,dble,add_zero]
  exact le_antisymm (incl z w e) (incl w z (e.trans (add_comm _ _)))

theorem size_line (u : U) : (selectCell G u).card = 4 * (cell G 0).card := by
  let H := selectCell G u
  have k : H.card = ∑ i : F, (H.filter (fun f => (total f).1 = i)).card :=
    card_eq_sum_card_fiberwise (s:=H) (t:=univ) (fun _ _ => mem_univ _)
  have t (i : F) : H.filter (fun f => (total f).1 = i) = cell G (pt u i) := by
    ext f
    unfold H selectCell cell
    rw [mem_filter,mem_filter,mem_filter]
    simp only [full,true_and,Select,Lies]
    constructor
    · rintro ⟨⟨t,e⟩,w⟩
      have z : t = i := by simpa [e,pt,axis] using w
      exact z ▸ e
    · exact fun e => ⟨⟨i,e⟩,by simp [e,pt,axis]⟩
  change H.card = _
  rw [k]
  simp_rw [t,fun i => size_same G full (pt u i) 0]
  rw [sum_const,card_univ,smul_eq_mul,show Fintype.card F = 4 by simp [F]]

theorem fraction (u : U) : 16 * (selectCell G u).card = G.card := by
  have k : G.card = ∑ i : P, (cell G i).card :=
    (card_eq_sum_card_fiberwise (s := G) (t:=univ)
       (f:=total) (fun _ _ => mem_univ _))
  rw [k,size_line G full]
  calc
    _ = ∑ _ : P, (cell G 0).card := by
      rw [sum_const,card_univ,smul_eq_mul,← mul_assoc]
      simp [P,U,F]
    _ = _ := sum_congr rfl (fun i _ => size_same G full 0 i)

end
end Hooks
