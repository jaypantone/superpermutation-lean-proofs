import Triad.SiteReserve

/-! Use the same plot for all the choices of labels and tags. -/
namespace Barrier.Lift.Layout
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring
open scoped Classical
set_option synthInstance.maxSize 4096
variable {g s t n i j k h : ℕ} {R : Manifest Display g s t} {K : Arity} {c : Config}
  {d b : Width} {p : Job} {z : Box} {u : Display}

structure Install (R : Manifest Display g s t) (K : Arity) (c : Config) (d b : Width) : Prop where
  dims : Sized K c d b
  correct : R.allow=Wiring.allowed (stock K c) d
  list : ∀ z u, R.live z u → R.allow z u

namespace Install
variable (a : Install R K c d b)

def mount : Mount Display g s t where
  P := R.plot
  K := K
  c := c
  tree := a.dims.tree
  root := a.dims.root
  assign := Wiring.assign (stock K c) d
  tail := assignEnd (stock K c) d
  valid := by
    intro z w
    change R.allow z _
    rw [a.correct]
    exact grant
  validEnd := by
    intro i _ l
    change R.allow (c.box i) _
    rw [a.correct];exact endGrant
  floor := R.floor
  locate _ _ _ _ _ e := Manifest.located e
  treeBox _ p t h _ _ u l b v := ⟨Nat.lt_succ_of_le t.legal.kind,u,l,b,v.raw,rfl⟩
  finalBox _ i _ _ _ _ e := Manifest.final e.raw (show 4≤4+i by omega)
  laterBox _ i j l _ _ _ _ _ _ _ e w :=
    Manifest.after e.raw w.raw (show 4≤4+i by omega) (show 4+i<4+j by omega)

theorem placed : Listed a.mount (stock K c) d := by
  refine ⟨rfl,rfl,?_⟩
  intro f z u l i e
  change R.plot.pick f (z,u,l) i at e
  have r := a.list _ _ (Manifest.member e.raw).1
  rw [a.correct] at r
  exact r

theorem equipped (u : ∀ i, 1≤ i → i≤c.H → i+2≤d i)
    (v : n^6≤c.A^c.k) : Equipped a.mount d b n :=
  ⟨a.dims,u,a.placed,v⟩

end Install
end
end Barrier.Lift.Layout

