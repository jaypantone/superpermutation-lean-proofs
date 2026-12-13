import Triad.TagRule

/-! Read the actual resident pairs into tagged boards. The added
letters fill unoccupied slots, and never appear in a turn. -/
namespace Barrier.Lift
noncomputable section
open Triad Gap Finset Timeline.Job
open scoped Classical

abbrev Extra (α : Type) (s : ℕ) := α ⊕ Tag s

variable {α : Type} {s : ℕ}

def extendTags (tag : α → Tag s) : Extra α s → Tag s := Sum.elim tag id

def pad (l : Block s) (c : Color) : Tag s := Function.update l.name l.level c

theorem pad_id (l : Block s) (c : Color) : Triad.key (pad l c) l.level=l := by
  suffices (fun r => if r<l.level then pad l c r else 0)=l.name by
    obtain ⟨i,v,e⟩ := l
    simp only [Triad.key] at *
    congr
  funext r
  split
  · next t => exact Function.update_of_ne t.ne _ _
  next t => exact (l.pad _ (le_of_not_gt t)).symm

def filler (α : Type) (l : Block s) : Extra α s × Extra α s :=
  (.inr (pad l 0),.inr (pad l 1))

theorem fill_ok (tag : α → Tag s) (l : Block s) :
    Fits (extendTags tag) l (filler α l).1 (filler α l).2 := by
  exact ⟨pad_id _ _,pad_id _ _,by
    change pad l 1 l.level=up (pad l 0 l.level)
    simp only [pad,Function.update_self];rfl⟩

def loadPair (l : Block s) : List α → Extra α s × Extra α s
  | [x,y] => (.inl x,.inl y)
  | _ => filler α l

namespace Plot
variable {U : Type} {t g : ℕ} (P : Plot U g s t) (tag : α → Tag s)
  {r : Patch U s t} {a b : Fin g} {z : Box} {u : U} {l : Block s}
  {k : Fin t} {W V : Gaps α g} {x y : α}

def read (W : Gaps α g) (r : Patch U s t) :=
  if m : ∃ a, P.pick (P.flags tag W) r a then loadPair r.2.2.1 (W m.choose)
  else filler α r.2.2.1

def data (v : Local α g) (L : Marker.Lights) : Stack (Extra α s) U s t :=
  ⟨.inl v.x,fun z u i => P.read tag v.W (z,u,i),L⟩

def paint (W : Gaps α g) (z : Box) : Paint U s t :=
  fun i => down (extendTags tag (P.read tag W (z,i)).1 i.2.1.level)

variable {P tag}
theorem pick.pair (p : P.pick (P.flags tag W) r a) :
    P.read tag W r=loadPair r.2.2.1 (W a) := by
  have m : ∃ j, P.pick (P.flags tag W) r j := ⟨a,p⟩
  rw [read,dite_eq_left m,m.choose_spec.unique p]

theorem pick.read (p : P.pick (P.flags tag W) r a) (e : W a=[x,y]) :
    P.read tag W r=(.inl x,.inl y) := by rw [p.pair,e];rfl

theorem read_ok (W : Gaps α g) (r : Patch U s t) : Fits (extendTags tag) r.2.2.1
    (P.read tag W r).1 (P.read tag W r).2 := by
  by_cases m : ∃ j, P.pick (P.flags tag W) r j
  · obtain ⟨a,p⟩ := m
    obtain ⟨x,y,e,b,c,d⟩ := p.good
    rw [p.read e]
    exact ⟨b,c,d⟩
  rw [read,dite_eq_right m];exact fill_ok _ _

theorem valid (v : Local α g) (L : Marker.Lights) : (P.data tag v L).valid (extendTags tag) :=
  fun z u i => read_ok v.W (z,u,i)

theorem data_paint (v : Local α g) (L : Marker.Lights) (z : Box) :
    (P.data tag v L).paint (extendTags tag) z=P.paint tag v.W z := rfl

end Plot
end
end Barrier.Lift

