import Triad.TreeHit
import Triad.Reels

/-! The physical layout and two request maps. Neither the
qualification flags nor the outside mask enter these maps. -/
namespace Barrier.Lift
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail Triad Circle
open scoped Classical

structure Mount (U : Type) (g s t : ℕ) where
  P : Plot U g s t
  K : Arity
  c : Config
  tree : Tree K c.H
  root : c.K=K c.H
  assign : Box → Ticket → U
  tail : ℕ → Tail.Label → U
  valid : ∀ z w, P.allowed z (assign z w)
  validEnd : ∀ i, i<length c.k → ∀ l, P.allowed (c.box i) (tail i l)
  floor : Flags g → Floor U s t
  locate : ∀ f z u l b, P.pick f (z,u,l) b → (floor f).spot z u l=b.val
  treeBox : ∀ f p, Proper K c.H p → ∀ h, p.d≤h → h≤c.H → ∀ u l b, P.pick f (p.box h,u,l) b →
    (floor f).inside (p.box h) b.val
  finalBox : ∀ f i, i<length c.k → ∀ u l b, P.pick f (c.box i,u,l) b →
    (floor f).toArena.Final b.val
  laterBox : ∀ f i j, i<j → j<length c.k → ∀ u v l m a b, P.pick f (c.box i,u,l) a →
    P.pick f (c.box j,v,m) b → a<b

namespace Mount
variable {α U : Type} {g s t : ℕ} (D : Mount U g s t)
  (tag : α → Triad.Tag s) (f : Flags g) (M : Mask g)

def rig : Rig (Extra α s) U s t where
  tag := extendTags tag
  tray := D.P.panel f M
  limit := D.P.limit
  mono := D.P.mono
  band _ _ _ := Plot.in_band
  assign := D.assign
  valid := D.valid

def setup : Tail.Setup (D.rig tag f M).static D.c := ⟨D.tail,D.validEnd⟩
abbrev Hike := Rig.Journey (D.rig tag f M) D.K D.c (D.setup tag f M)

variable {D tag f M} {p : Job} {i h : ℕ} {u : U} {l : Site s t} {a b : Fin g} {z : Box}

theorem displays (t : Proper D.K D.c.H p) :
    (D.rig tag f M).static.Displayed (D.floor f) p D.c.H := by
  intro h u v x i e
  obtain ⟨b,d⟩ := (Plot.listed (P:=D.P) (f:=f) (M:=M)).mp e
  rw [D.locate f _ _ _ _ d]
  exact D.treeBox _ _ t _ u v _ _ _ d

theorem live {i' : Block s} (l : (D.P.panel f M z).enabled u i') (k : Fin t) :
    ∃ b, D.P.pick f (z,u,i',k) b ∧ M b=0 := l k

end Mount
end
end Barrier.Lift

