import Triad.Plots

/-! The qualification and erasure rules come from a single allocation.
The color of a gap with no allocated slot can be fixed arbitrarily. -/
namespace Barrier.Lift
noncomputable section
open Triad Gap Finset Timeline.Job
open scoped Classical

variable {α U : Type} {s t g : ℕ}
def Fits (tag : α → Tag s) (l : Block s) (x y : α) :=
  Triad.key (tag x) l.level=l ∧ Triad.key (tag y) l.level=l ∧
  tag y l.level=up (tag x l.level)
def Accept (tag : α → Tag s) (l : Block s) (v : List α) :=
  ∃ x y, v=[x,y] ∧ Fits tag l x y

theorem Accept.pair {tag : α → Tag s} {l : Block s} {x y : α}
    (p : Accept tag l [x,y]) : Fits tag l x y := by
  obtain ⟨u,v,e,f⟩ := p
  simp only [List.cons.injEq,and_true] at e
  obtain ⟨rfl,rfl⟩ := e
  exact f

namespace Plot
variable (P : Plot U g s t) (tag : α → Tag s)
  {r : Patch U s t} {a b : Fin g} {z : Box} {u : U} {l : Block s}
  {k : Fin t} {W V : Gaps α g} {x y : α}

def digit (a : Fin g) (x : α) : Hue :=
  if m : ∃ r, a∈P.raw r then tag x m.choose.2.2.1.level else 0

def test (a : Fin g) (v : List α) : Bool :=
  decide (∃ r, a∈P.raw r ∧ Accept tag r.2.2.1 v)

def flags (W : Gaps α g) : Flags g := fun a => P.test tag a (W a)

variable {P tag}
theorem digit_of (p : a∈P.raw r) : P.digit tag a x=tag x r.2.2.1.level := by
  have m : ∃ r, a∈P.raw r := ⟨_,p⟩
  rw [digit,dite_eq_left m,P.disjoint _ _ _ m.choose_spec p]

theorem test_of (p : a∈P.raw r) {v : List α} :
    P.test tag a v=true ↔ Accept tag r.2.2.1 v := by
  refine ⟨fun t => ?_,fun q => decide_eq_true ⟨_,p,q⟩⟩
  obtain ⟨w,h,q⟩ := of_decide_eq_true t
  rwa [P.disjoint _ _ _ h p] at q

theorem pick.good (t : P.pick (P.flags tag W) r a) :
    Accept tag r.2.2.1 (W a) := (test_of t.raw).mp t.passes

theorem pick.fit (t : P.pick (P.flags tag W) r a) (e : W a=[x,y]) :
    Fits tag r.2.2.1 x y := Accept.pair (e ▸ t.good)

theorem empty_same (q : W a=[x]) : P.flags tag W=P.flags tag (emptyAt W a) := by
  funext i
  by_cases t : i=a
  · subst i
    simp [flags,test,emptyAt,q,Accept]
  simp [flags,emptyAt,t]

theorem pick.same (p : P.pick (P.flags tag W) r a) (q : Accept tag r.2.2.1 (V a))
    (off : ∀ j, j≠a → V j=W j) : P.flags tag W=P.flags tag V := by
  funext j
  by_cases t : j=a
  · subst j
    exact p.passes.trans ((test_of p.raw).mpr q).symm
  simp only [flags,off _ t]

variable (P tag)
def rule (L : Labels α) : Gap.Rule α (Fin g) where
  lab := L
  digit := P.digit tag
  order := order g
  all := order_all
  once := order_once g
  test := P.test tag
  select := P.select
  qualified := by
    intro j v p
    obtain ⟨r,m,x,y,e,_,_,q⟩ := of_decide_eq_true p
    exact ⟨x,y,e,by rw [digit_of m,digit_of m,q];exact ne_up _⟩
  real := by
    intro f j p
    obtain ⟨_,q⟩ := selected p
    exact q.passes

variable {P tag} {L : Labels α} {v w : Local α g}

theorem act_flags (e : Act (P.rule tag L) v a w) :
    P.flags tag v.W=P.flags tag w.W ∧ ∃ r, P.pick (P.flags tag v.W) r a := by
  obtain ⟨r,h⟩ := selected (P:=P) (f:=P.flags tag v.W) e.pre
  obtain ⟨b,o⟩ := selected (P:=P) (f:=P.flags tag w.W) e.post
  rw [← h.owned o] at o
  obtain ⟨_,_,_,off⟩ := e.rot
  exact ⟨h.same o.good off,_,h⟩

end Plot
end
end Barrier.Lift

