import Triad.BoundedCut
import Triad.Reject

/-! Local obligations for the physical encoder. The direct steps
need only apply to the prescribed requests. The converse test
must apply at every allocated site. -/
namespace Barrier.Lift
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail Triad Circle
open scoped Classical

structure Encoder (Z : Type) where
  deck : Finset Z
  room : deck.Nonempty
  write : Badge → Z
  clock : Z → ℕ

structure TreeTransfer (K : Arity) (c : Config) (p : Job) (h : ℕ) (X Y : Badge) (w : Demand) : Prop where
  job : Proper K c.H p
  lo : p.d≤h
  hi : h≤c.H
  pre : X.place=p.source ∧ X.sign=firstSig p K X.light
  post : Y.place=p.target ∧ Y.sign=lastSig p K Y.light
  time : Y.time=(X.time+1)%64
  latent : Y.B=X.B
  count : Y.clock=X.clock
  light : Y.light=raised X.light (Marker.whereAt p h)
  pay : Apply X.time X.log Y.log w

structure EndTransfer (c : Config) (i : ℕ) (X Y : Badge) (w : Demand) : Prop where
  valid : i<length c.k
  pre : X.place=Badge.pos c i ∧ X.sign=c.mark i X.clock (c.signal X.light)
  post : Y.place=Badge.pos c (i+1) ∧ Y.sign=c.mark (i+1) Y.clock (c.signal Y.light)
  time : Y.time=(X.time+1)%64
  latent : Y.B=X.B
  count : Y.clock=forward c.A i X.clock
  light : Y.light=X.light
  pay : Apply X.time X.log Y.log w
  retired : w.page.fresh=none

def treeCode (K : Arity) (p : Job) (X : Badge) (w : Demand) :=
  wanted X.time p K X.B X.light w
def finalCode (c : Config) (i : ℕ) (X : Badge) (w : Demand) :=
  stamp X.time (X.B (c.phases i)) (X.B (c.phases (i+1)))
    (c.mark i X.clock (c.signal X.light))
    (c.mark (i+1) (forward c.A i X.clock) (c.signal X.light)) w

namespace Mount
variable {α U : Type} {g s t i j h k : ℕ} {D : Mount U g s t}
  {tag : α → Triad.Tag s} {f : Flags g} {M : Mask g}
  {J Q : D.Hike tag f M} {z : Box} {u : U} {l : Site s t} {b a : Fin g}

structure Book (D : Mount U g s t) (A : Stock D.K D.c) {Z : Type} [AddCommGroup Z]
    [Module Digit Z] (E : Encoder Z) where
  inc : Box → U → Z
  issued : ∀ X, Badge.Good A X → E.write X∈E.deck
  read : ∀ X Y, Badge.Good A X → Badge.Good A Y → E.write X=E.write Y → X=Y
  clock : ∀ X, Badge.Good A X → E.clock (E.write X)=X.clock
  offset : ∀ {α : Type} (tag : α → Triad.Tag s) W u, u∈E.deck → u-D.P.total inc tag W∈E.deck
  tree : ∀ p h X Y w, Badge.Good A X → Badge.Good A Y → TreeTransfer D.K D.c p h X Y w →
    E.write Y=E.write X+inc (p.box h) (D.assign (p.box h) (treeCode D.K p X w))
  finish : ∀ i X Y w, Badge.Good A X → Badge.Good A Y → EndTransfer D.c i X Y w →
    E.write Y=E.write X+inc (D.c.box i) (D.tail i (finalCode D.c i X w))
  shift : ∀ f z u l a, D.P.pick f (z,u,l) a → ∀ X Y, Badge.Good A X → Badge.Good A Y →
    E.write Y=E.write X+inc z u → D.Shift z u X Y

end Mount
end
end Barrier.Lift

