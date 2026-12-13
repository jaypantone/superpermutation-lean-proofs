import Triad.Film

/-! Extend a single reader at any cut to the whole run on a
fixed background. Propagate the display equation in both directions. -/
namespace Barrier.Lift
noncomputable section
open Triad Gap Finset Timeline.Job
open scoped Classical

namespace Film
variable {α U Z : Type} {s t g i j n k : ℕ} {P : Plot U g s t}
  {f : Flags g} {a b : Fin g} {M : Mask g} {W V : Gaps α g}
  {tag : α → Triad.Tag s} {L : Labels α}
  {v y : Local α g} {D E : ℕ → Local α g}
  {J K : Film α U Z g s t}
variable [AddCommGroup Z] [Module Digit Z] {Δ : Box → U → Z} {c : Z}

structure Motion (P : Plot U g s t) (tag : α → Tag s) (Δ : Box → U → Z)
    (f : Flags g) (M : Mask g) (J : Film α U Z g s t) : Prop where
  long : 2≤J.size
  ordered : ∀ i j, i<j → j<J.size → J.site i<J.site j
  real : ∀ i, i≤J.size → (J.board i).valid (extendTags tag)
  clear : ∀ i, i<J.size → M (J.site i)=0
  step : ∀ i, i<J.size → ∃ z u l, P.pick f (z,u,l) (J.site i) ∧
    Plot.Change (z,u,l) (J.board i) (J.board (i+1)) ∧
    J.screen (i+1)=J.screen i+Δ z u

structure Lit (P : Plot U g s t) (tag : α → Tag s) (L : Labels α) (Δ : Box → U → Z)
    (W : Gaps α g) (c : Z) (J : Film α U Z g s t) (i : ℕ) (v : Local α g) : Prop where
  board : P.Shows tag W (J.board i) v
  simple : v.simple (P.rule tag L)
  display : J.screen i=c+P.total Δ tag v.W

namespace Motion
variable (m : J.Motion P tag Δ (P.flags tag W) M)
include m

theorem next (l : i<J.size) (p : J.Lit P tag L Δ W c i v) :
    ∃ y, Act (P.rule tag L) v (J.site i) y ∧ J.Lit P tag L Δ W c (i+1) y := by
  obtain ⟨z,u,b,r,d,t⟩ := m.step i l
  obtain ⟨y,h,e⟩ := p.board.forth d (m.real _ l) r L
  rw [p.board.same.flags] at r
  refine ⟨y,h,e,h.perm.nodup_iff.mp p.simple,?_⟩
  rw [t,p.display,Plot.increase Δ h r,add_assoc]

theorem prev (l : i<J.size) (p : J.Lit P tag L Δ W c (i+1) y) :
    ∃ v, Act (P.rule tag L) v (J.site i) y ∧ J.Lit P tag L Δ W c i v := by
  obtain ⟨z,u,b,r,d,t⟩ := m.step i l
  obtain ⟨v,h,e⟩ := p.board.rewind d (m.real _ l.le) r L
  rw [e.same.flags] at r
  refine ⟨v,h,e,h.perm.nodup_iff.mpr p.simple,?_⟩
  apply add_right_cancel (b:=Δ z u)
  rw [←t,p.display,Plot.increase Δ h r,add_assoc]

theorem anywhere (l : i≤J.size) (p : J.Lit P tag L Δ W c i v) (j : ℕ) (h : j≤J.size) :
    ∃ y, J.Lit P tag L Δ W c j y := by
  rcases le_total i j with w|w
  · induction w with
    | refl => exact ⟨_,p⟩
    | @step b le ih =>
      obtain ⟨_,q⟩ := ih (by omega)
      obtain ⟨_,_,r⟩ := m.next h q
      exact ⟨_,r⟩
  induction w using Nat.decreasingInduction with
  | self => exact ⟨_,p⟩
  | of_succ k r ih =>
    obtain ⟨_,q⟩ := ih (by omega)
    obtain ⟨_,_,z⟩ := m.prev (by omega : k<J.size) q
    exact ⟨_,z⟩

end Motion
abbrev Realizes (J : Film α U Z g s t) (P : Plot U g s t) (tag : α → Tag s)
    (L : Labels α) (Δ : Box → U → Z) (W : Gaps α g) (c : Z) (D : ℕ → Local α g) :=
  ∀ i, i≤J.size → J.Lit P tag L Δ W c i (D i)

theorem Motion.runs (m : J.Motion P tag Δ (P.flags tag W) M) (l : i≤J.size)
    (p : J.Lit P tag L Δ W c i v) : ∃ D, J.Realizes P tag L Δ W c D ∧ D i=v := by
  have ex (j : ℕ) : ∃ y, j≤J.size → J.Lit P tag L Δ W c j y := by
    by_cases b : j≤J.size
    · obtain ⟨y,e⟩ := m.anywhere l p j b
      exact ⟨_,fun _ => e⟩
    exact ⟨v,fun t => (b t).elim⟩
  choose D d using ex
  exact ⟨_,d,(d _ l).board.unique p.board (.refl ..)⟩

theorem Motion.active (m : J.Motion P tag Δ (P.flags tag W) M)
    (d : J.Realizes P tag L Δ W c D) : Active (P.rule tag L) M (J.course D) := by
  refine ⟨J.follows D _,(d _ (Nat.zero_le _)).simple,?_⟩
  intro e v
  obtain ⟨i,a,rfl⟩ := List.mem_map.mp v
  have t := List.mem_range.mp a
  obtain ⟨y,h,p⟩ := m.next t (d _ t.le)
  rw [p.board.unique (d _ t).board (.refl ..)] at h
  exact ⟨h,m.clear i t⟩

end Film
end
end Barrier.Lift

