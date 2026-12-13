import Triad.FilmLight

/-! Compare two arbitrary realizations. Equal projected states
give identical backgrounds and displays. An active rotation gives
the prescribed difference of the displays at their own cuts. -/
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

namespace Lit

variable (d : J.Lit P tag L Δ W c i v) (e : K.Lit P tag L Δ V c j y)
include d e

theorem equal (q : v=y) : P.Like tag W V ∧ J.Same i K j := by
  subst y
  refine ⟨d.board.same.trans e.board.same.symm,d.display.trans e.display.symm,?_,?_⟩
  · rw [d.board.board,e.board.board];rfl
  rw [d.board.board,e.board.board];rfl

theorem alternative (q : Act (P.rule tag L) v a y) :
    P.Like tag W V ∧ ∃ z u r, P.pick (P.flags tag W) (z,u,r) a ∧
    Plot.Change (z,u,r) (J.board i) (K.board j) ∧ K.screen j=J.screen i+Δ z u := by
  obtain ⟨_,⟨z,u,r⟩,p⟩ := Plot.act_flags q
  refine ⟨d.board.same.trans ((Plot.same_background q).trans e.board.same.symm),z,u,r,
    by rwa [d.board.same.flags],?_,?_⟩
  · rw [d.board.board,e.board.board]
    exact Plot.changing p q _ _
  rw [d.display,e.display,Plot.increase Δ q p,add_assoc]

end Lit

theorem Agree.all_eq (q : J.Agree K)
    (d : J.Realizes P tag L Δ W c D) (e : K.Realizes P tag L Δ V c E)
    (w : P.Like tag W V) : J.course D=K.course E := by
  apply q.identical
  intro i h
  have p := (d i h).board
  rw [q.board i h] at p
  exact p.unique (e i (h.trans_eq q.size)).board w

def Before (r : Film α U Z g s t → Prop) (J : Film α U Z g s t) (i : ℕ) (a : Fin g) :=
  (0< i ∧ J.site (i-1)=a) ∨ (i=0 ∧ ∃ K, r K ∧ K.site (K.size-1)=a)

def After (r : Film α U Z g s t → Prop) (J : Film α U Z g s t) (i : ℕ) (a : Fin g) :=
  (i+1<J.size ∧ J.site (i+1)=a) ∨ (i+1=J.size ∧ ∃ K, r K ∧ K.site 0=a)

def Identifies (r : Film α U Z g s t → Prop) :=
  ∀ J K, r J → r K → ∀ i j, i≤J.size → j≤K.size → J.Same i K j →
    (i=j ∧ J.Agree K) ∨ (i=0 ∧ j=K.size) ∨ (i=J.size ∧ j=0)

def NoMeet (P : Plot U g s t) (Δ : Box → U → Z) (f : Flags g) (r : Film α U Z g s t → Prop) :=
  ∀ J K, r J → r K → ∀ i j a b, i<J.size → j<K.size → J.Before r i a → K.After r j b →
    ∀ z u l h, P.pick f (z,u,l) h → Plot.Change (z,u,l) (J.board i) (K.board (j+1)) →
    K.screen (j+1)=J.screen i+Δ z u →
    Circle.Visits a.val (J.site i).val ⟨h.val,2⟩ →
    Circle.Visits (K.site j).val b.val ⟨h.val,0⟩ → False

end Film
end
end Barrier.Lift

