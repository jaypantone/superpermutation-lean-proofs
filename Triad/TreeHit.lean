import Triad.CutUnique

/-! Actual selected sites in the tree, expressed in the same
terms as the comparison theorem for two histories. -/
namespace Barrier.Rig
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail Triad
open scoped Classical
namespace Journey
variable {α U : Type} {s t : ℕ} {R : Rig α U s t} {K : Arity} {c : Config}
  {a : Setup R.static c} {n i j h k : ℕ} {p : Job} {l : Site s t}
  {x y : R.StateAt} {f : Log} {v : ℕ → Virtual R.State Entry}
  {J Q : Journey R K c a}

variable (J : Journey R K c a)

def request (i h : ℕ) := R.assign ((J.f i).box h) (J.command i)
def bill (i : ℕ) := J.sys.demand c.H J.f J.start.time J.v i

structure Hit (i h : ℕ) (l : Site s t) : Prop where
  time : i<J.n+1
  whereAt : (J.sys.layout c.H J.f).At i (J.command i) h (J.v i).raw (J.v (i+1)).raw
  chose : R.static.Takes (J.f i) (J.command i) h l (J.v i).raw (J.v (i+1)).raw

theorem find (w : i<J.n+1) : ∃ h l, J.Hit i h l := by
  obtain ⟨h,e⟩ := (J.trace.step i w).2.2.2
  obtain ⟨l,u,v⟩ := id e.chosen
  exact ⟨h,l,w,e,u,v⟩

variable {J}
namespace Hit
variable (d : J.Hit i h l)
include d

theorem proper : Proper K c.H (J.f i) := J.tree.tree.1.proper d.time
theorem low : (J.f i).g≤h := d.whereAt.lo
theorem lo : (J.f i).d≤h := Nat.le_trans d.proper.legal.first d.low
theorem hi : h≤c.H := d.whereAt.hi
theorem high : h≤(J.f i).b :=
  d.whereAt.le_bound (J.trace.law.good J.trace.walk d.time) (J.trace.step _ d.time).2.1
theorem active : (J.request i h,l)∈(R.tray ((J.f i).box h)).sites := d.chose.spin.active
theorem enabled : (R.tray ((J.f i).box h)).enabled (J.request i h) l.1 :=
  emit.live d.chose.1

theorem action :
    (J.board (i+1)).val=(J.board i).val.turn ((J.f i).box h) (J.request i h)
      (Marker.whereAt (J.f i) h) l := by
  rw [J.tree_at d.time,J.tree_at d.time.le,←Kit.where_eq d.lo]
  exact d.chose.2

theorem lights : (J.v (i+1)).raw.val.light=raised (J.v i).raw.val.light (Marker.whereAt (J.f i) h) := by
  have w := congrArg Stack.light d.action
  rw [J.tree_at d.time,J.tree_at d.time.le] at w
  exact w

theorem request_eq :
    J.request i h=R.assign ((J.f i).box h)
      (wanted (J.start.time+i) (J.f i) K J.start.B (J.v i).raw.val.light (J.bill i)) :=
  Kit.assigned (R.calibrated K J.f J.start.time J.start.B i) J.trace d.time d.lo

end Hit

theorem billed (J : Journey R K c a) (i : ℕ) : Apply (J.start.time+i) (J.account i) (J.account (i+1)) (J.bill i) :=
  J.sys.add_demand c.H J.f J.start.time J.v i

end Journey
end
end Barrier.Rig

