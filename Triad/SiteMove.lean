import Triad.Mount

/-! Read a unique moved site from the raw boards themselves.
The two residents have different tag digits, hence the front
entry really changes at the selected pair. -/
namespace Barrier.Lift
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail Triad Circle
open scoped Classical

namespace Plot
variable {α U : Type} {s t g : ℕ} {P : Plot U g s t}
  {f h : Flags g} {r w : Patch U s t} {a b : Fin g}
  {z : Box} {u : U} {i : Site s t} {l : Block s} {k : Fin t}
  {M : Mask g} {W V : Gaps α g} {tag : α → Tag s} {L : Gap.Labels α} {v y : Local α g}
  {X Y : Stack (Extra α s) U s t}

theorem Change.pair (d : Change (z,u,i) X Y) :
    Y.pair z u i=((X.pair z u i).2,X.mobile) := by
  rw [d]
  simp [Stack.plain,Stack.turn]

theorem Change.elsewhere (d : Change r X Y) (m : w≠r) :
    Y.pair w.1 w.2.1 w.2.2=X.pair w.1 w.2.1 w.2.2 := by
  obtain ⟨z,u,i⟩ := r
  obtain ⟨b,v,l⟩ := w
  rw [d]
  change (X.plain z u i).pair b v l=_
  by_cases e : b=z
  · subst b
    by_cases h : v=u
    · subst v
      have ne : l≠i := by intro w;apply m;rw [w]
      simp [Stack.plain,Stack.turn,ne]
    simp [Stack.plain,Stack.turn,h]
  simp [Stack.plain,Stack.turn,e]

theorem Change.unique (d : Change r X Y) (e : Change w X Y)
    (good : X.valid (extendTags tag)) : r=w := by
  by_contra ne
  obtain ⟨z,u,i⟩ := r
  have eq : Y.pair z u i=X.pair z u i := e.elsewhere ne
  have p := (good z u i).2.2
  have t : (X.pair z u i).2=(X.pair z u i).1 := congrArg Prod.fst (d.pair.symm.trans eq)
  simp [Board.rear,Board.front,Stack.board,t] at p

end Plot

namespace Mount
variable {α U : Type} {g s t i j h k : ℕ} {D : Mount U g s t}
  {tag : α → Triad.Tag s} {f : Flags g} {M : Mask g}
  {J Q : D.Hike tag f M} {z : Box} {u : U} {l : Site s t} {b a : Fin g}

def moves (J : D.Hike tag f M) (i : ℕ) (b : Fin g) :=
  ∃ z u l, D.P.pick f (z,u,l) b ∧ M b=0 ∧ Plot.Change (z,u,l) (J.board i).val (J.board (i+1)).val

theorem moves.unique (p : moves J i b) (q : moves J i a) : b=a := by
  obtain ⟨z,u,l,v,_,j⟩ := p
  obtain ⟨x,y,m,w,_,h⟩ := q
  have t := j.unique h (tag:=tag) (J.board i).property
  rw [t] at v
  exact v.unique w

theorem main_move (p : J.Hit i h l) :
    ∃ b, moves J i b ∧ D.P.pick f ((J.f i).box h,J.request i h,l) b := by
  obtain ⟨b,q,r⟩ := live (D:=D) (f:=f) (M:=M) p.enabled l.2
  refine ⟨b,⟨_,_,_,q,r,?_⟩,q⟩
  rw [p.action];rfl

theorem extra_move (p : (D.setup tag f M).Step i l (J.endgame i) (J.endgame (i+1))) :
    ∃ b, moves J (J.n+1+i) b ∧ D.P.pick f (D.c.box i,
      (D.setup tag f M).sectionAt i (J.endgame i),l) b := by
  obtain ⟨b,q,r⟩ := live (D:=D) (f:=f) (M:=M) (emit.live p.turn.emits) l.2
  refine ⟨b,⟨_,_,_,q,r,?_⟩,q⟩
  rw [Nat.add_assoc (J.n+1),J.tail_at,J.tail_at,p.turn.action]
  rfl

theorem allows (l : i<J.size) : ∃ b, moves J i b := by
  rcases Rig.Journey.parts l with w|⟨q,w,rfl⟩
  · obtain ⟨_,_,p⟩ := J.find w
    obtain ⟨_,r,_⟩ := main_move p
    exact ⟨_,r⟩
  obtain ⟨_,p⟩ := J.step q w
  obtain ⟨_,r,_⟩ := extra_move (J:=J) p
  exact ⟨_,r⟩

def site (J : D.Hike tag f M) (i : ℕ) : Fin g :=
  if m : i<J.size then (allows m).choose else (allows (show 0<J.size by have := J.long;omega)).choose

theorem moved (l : i<J.size) : moves J i (site J i) := by
  rw [site,dite_eq_left l]
  exact (allows l).choose_spec

end Mount
end
end Barrier.Lift

