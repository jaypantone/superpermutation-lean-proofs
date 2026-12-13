import Triad.GradeLoss

/-! Keep all unrepresented gap data fixed. Every displayed board
over such a background determines the full projected state. -/
namespace Barrier.Lift
noncomputable section
open Triad Gap Finset Timeline.Job
open scoped Classical

namespace Plot
variable {α U : Type} {s t g : ℕ} {P : Plot U g s t}
  {f h : Flags g} {r w : Patch U s t} {a b : Fin g}
  {z : Box} {u : U} {i : Site s t} {l : Block s} {k : Fin t}
  {M : Mask g} {W V : Gaps α g} {tag : α → Tag s} {L : Labels α} {v y : Local α g}
  {X Y : Stack (Extra α s) U s t}

structure Like (P : Plot U g s t) (tag : α → Tag s) (W V : Gaps α g) : Prop where
  flags : P.flags tag W=P.flags tag V
  rest : ∀ a, P.select (P.flags tag W) a=false → W a=V a

theorem Like.refl (P : Plot U g s t) (tag : α → Tag s) (W : Gaps α g) :
    P.Like tag W W := ⟨rfl,fun _ _ => rfl⟩
theorem Like.symm (d : P.Like tag W V) : P.Like tag V W :=
  ⟨d.flags.symm,fun _ e => (d.rest _ (by rwa [d.flags])).symm⟩
theorem Like.trans {Z} (d : P.Like tag W V) (e : P.Like tag V Z) : P.Like tag W Z :=
  ⟨d.flags.trans e.flags,fun a h => (d.rest a h).trans (e.rest a (by rwa [←d.flags]))⟩

theorem same_background (e : Act (P.rule tag L) v a y) : P.Like tag v.W y.W := by
  obtain ⟨m,_,p⟩ := act_flags e
  refine ⟨m,?_⟩
  intro j n
  have ne : j≠a := by rintro rfl;rw [p.sel] at n;contradiction
  obtain ⟨_,_,_,q⟩ := e.rot
  exact (q _ ne).symm

theorem recover (d : P.Like tag W V) (e : P.read tag W=P.read tag V) : W=V := by
  funext a
  cases t : P.select (P.flags tag W) a with
  | false => exact d.rest a t
  | true =>
    obtain ⟨r,p⟩ := selected t
    have q := p
    rw [d.flags] at q
    obtain ⟨x,y,w,_⟩ := p.good
    obtain ⟨b,c,v,_⟩ := q.good
    have k := congrFun e r
    rw [p.read w,q.read v] at k
    simp only [Prod.mk.injEq,Sum.inl.injEq] at k
    rw [w,v,k.1,k.2]

structure Shows (P : Plot U g s t) (tag : α → Tag s) (W : Gaps α g)
    (X : Stack (Extra α s) U s t) (v : Local α g) : Prop where
  same : P.Like tag W v.W
  board : X=P.data tag v X.light

theorem Shows.unique {V : Gaps α g} (d : P.Shows tag W X v)
    (p : P.Shows tag V X y) (e : P.Like tag W V) : v=y := by
  have r := d.board.symm.trans p.board
  have u : v.x=y.x := Sum.inl.inj (congrArg Stack.mobile r)
  have j : P.read tag v.W=P.read tag y.W := by
    funext ⟨z,c,i⟩
    exact congrArg (fun x => x.pair z c i) r
  have z := recover (d.same.symm.trans (e.trans p.same)) j
  cases v; cases y; congr

theorem Shows.real (d : P.Shows tag W X v) : X.valid (extendTags tag) := by
  rw [d.board]
  exact valid _ _

theorem read_away (p : P.pick (P.flags tag W) r a) (ne : w≠r)
    (e : ∀ j, j≠a → V j=W j) : P.read tag V w=P.read tag W w := by
  apply sameOn.read
  refine sameOn.eq (fun j h => e _ ?_)
  rintro rfl;exact ne (P.disjoint _ _ _ h p.raw)

end Plot
end
end Barrier.Lift

